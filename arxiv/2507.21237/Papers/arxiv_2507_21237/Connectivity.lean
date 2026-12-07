module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: François Arnault, Philippe Gaborit, Nicolas
   Saussay, "(2,2)-GB Codes: Classification and Comparison With Weight-4 Surface Codes",
   arXiv:2507.21237, https://arxiv.org/abs/2507.21237v1, DOI:
   https://doi.org/10.1109/tit.2026.3691161. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_21237.Foundations
public import PaperLib.Combinatorics.StructuralDecomposition.WhitneyUniqueness
public import TauCeti.Combinatorics.Graph.Connectivity.VertexConnectivity

import Mathlib.Data.ZMod.QuotientGroup

/-!
# $3$-Vertex-Connectivity of Cayley and Periodic Surface-Code Multigraphs

This module formalizes the $3$-vertex-connectivity results of Section 5 and Section 6.1 of
Arnault, Gaborit, and Saussay, *"(2,2)-GB Codes: Classification and Comparison With Weight-4 Surface
Codes"* (`arXiv:2507.21237v1`).

## Main declarations

- `cayley_ZMod_isLooplessThreeConn_one`: for $2 \le \alpha \le N - 2$ (which forces $N \ge 4$),
  the cyclic Cayley multigraph $(\mathbb{Z}/N\mathbb{Z}, \bar{1}, \bar{\alpha})$ is loopless and
  $3$-vertex-connected.
- `lemma_ZMod_2r2_three_connected`: specialization to
  $(\mathbb{Z}/2r^2\mathbb{Z}, \bar{1}, \overline{2r - 1})$ for $r \ge 3$.
- `lemma_ZMod_n2_three_connected`: specialization to
  $(\mathbb{Z}/n^2\mathbb{Z}, \bar{1}, \bar{n})$ for $n \ge 3$.
- `cayley_ZMod_isLooplessThreeConn_general`: general $3$-vertex-connectivity criterion for
  $(\mathbb{Z}/n\mathbb{Z}, \bar{a}, \bar{b})$ when $n \ge 4$, $\gcd(a, b, n) = 1$,
  $\bar{a} \ne 0$, $\bar{b} \ne 0$, $\bar{a} \ne \bar{b}$, and $\bar{a} \ne -\bar{b}$.
- `cayley_ZMod_not_isLooplessThreeConn_of_add_eq_zero` and
  `not_isLooplessThreeConn_cayley_ZMod5_2_3`: failure of $3$-vertex-connectivity whenever
  $\bar{a} = -\bar{b}$, witnessed concretely at $(n, a, b) = (5, 2, 3)$.
- `lemma_2D_surface_pair_three_connected` and `lemma_2D_surface_pair_alt_three_connected`:
  $3$-vertex-connectivity of the periodic 2D surface-code Cayley multigraph on the even-distance
  Bombin–Delgado lattice for $r \ge 3$.
- `lemma_kita_standard_three_connected`: $3$-vertex-connectivity of the periodic 2D surface-code
  Cayley multigraph on the standard Kitaev lattice for $n \ge 3$.

## Source correspondence

- `one-column.tex` `L1212`:
  `lemma_ZMod_2r2_three_connected`.
- `one-column.tex` `L1279–1281`:
  `lemma_2D_surface_pair_three_connected`, `lemma_2D_surface_pair_alt_three_connected`.
- `one-column.tex` `L1975`:
  `lemma_ZMod_n2_three_connected`.
- `one-column.tex` `L1982` (`Remarks` on $GB(1 + X, 1 + X^\alpha, N)$):
  `cayley_ZMod_isLooplessThreeConn_one`.
- `one-column.tex` `L1986`:
  `lemma_kita_standard_three_connected`.
- `one-column.tex` `L2358` (Section 6.1 general $3$-connectivity criterion for
  $(\mathbb{Z}/n\mathbb{Z}, \bar{a}, \bar{b})$): `cayley_ZMod_isLooplessThreeConn_general`,
  `cayley_ZMod_not_isLooplessThreeConn_of_add_eq_zero`, `not_isLooplessThreeConn_cayley_ZMod5_2_3`.

## Formalization notes

At `one-column.tex` `L2358` (`arXiv:2507.21237v1`), the prose states that $1 \le a < b \le n - 2$
(together with $\gcd(a, b, n) = 1$) suffices for $(\mathbb{Z}/n\mathbb{Z}, \bar{a}, \bar{b})$ to be
loopless and $3$-connected. When $a + b = n$ (for instance $n = 5, a = 2, b = 3$),
$\bar{b} = -\bar{a}$ generates the same cyclic walks in the opposite direction, so the Cayley
multigraph is a doubled $n$-cycle of simple degree $2$ and is disconnected after deleting
$\{\bar{a}, -\bar{a}\}$ (`cayley_ZMod_not_isLooplessThreeConn_of_add_eq_zero`,
`not_isLooplessThreeConn_cayley_ZMod5_2_3`). Adding the condition $\bar{a} \ne -\bar{b}$ yields
the exact $3$-connectivity criterion (`cayley_ZMod_isLooplessThreeConn_general`).
-/

namespace Papers.arxiv_2507_21237

public section

open scoped Graph

/-! ### 1. Vertex-Deletion and Symmetry Reductions for Cayley Multigraphs -/

private lemma mem_vertexSet_cayley {G : Type*} [AddCommGroup G] (g₁ g₂ x : G) :
    x ∈ V(cayleyMultigraph G g₁ g₂) := by
  simp

private lemma cayley_deleteVerts_mem {G : Type*} [AddCommGroup G] (g₁ g₂ : G) {X : Set G} {x : G}
    (hx : x ∉ X) : x ∈ V((cayleyMultigraph G g₁ g₂).deleteVerts X) := by
  simp [Graph.vertexSet_deleteVerts, hx]

private lemma cayley_deleteVerts_reachable_add_left {G : Type*} [AddCommGroup G] {g₁ g₂ : G}
    {X : Set G} {x : G} (hx : x ∉ X) (hy : x + g₁ ∉ X) :
    ((cayleyMultigraph G g₁ g₂).deleteVerts X).Reachable x (x + g₁) := by
  have hlink : ((cayleyMultigraph G g₁ g₂).deleteVerts X).IsLink (Sum.inl x) x (x + g₁) :=
    (Graph.deleteVerts_isLink _ _).mpr ⟨(cayleyMultigraph_isLink_inl _ _ _ _ _).mpr rfl, hx, hy⟩
  exact hlink.reachable

private lemma cayley_deleteVerts_reachable_add_right {G : Type*} [AddCommGroup G] {g₁ g₂ : G}
    {X : Set G} {x : G} (hx : x ∉ X) (hy : x + g₂ ∉ X) :
    ((cayleyMultigraph G g₁ g₂).deleteVerts X).Reachable x (x + g₂) := by
  have hlink : ((cayleyMultigraph G g₁ g₂).deleteVerts X).IsLink (Sum.inr x) x (x + g₂) :=
    (Graph.deleteVerts_isLink _ _).mpr ⟨(cayleyMultigraph_isLink_inr _ _ _ _ _).mpr rfl, hx, hy⟩
  exact hlink.reachable

private lemma cayley_deleteVerts_reachable_mono {G : Type*} [AddCommGroup G] {g₁ g₂ : G}
    {X Y : Set G} (hXY : X ⊆ Y) {x y : G}
    (h : ((cayleyMultigraph G g₁ g₂).deleteVerts Y).Reachable x y) :
    ((cayleyMultigraph G g₁ g₂).deleteVerts X).Reachable x y := by
  rcases Graph.reachable_def.mp h with ⟨hxV, ⟨p⟩⟩
  have hx : x ∉ X := fun hxX ↦ (Graph.vertexSet_deleteVerts _ Y ▸ hxV).2 (hXY hxX)
  refine Graph.reachable_def.mpr ⟨cayley_deleteVerts_mem g₁ g₂ hx, ?_⟩
  clear hxV hx h
  induction p with
  | nil => exact ⟨.nil⟩
  | @cons u v w e he q ih =>
    rw [Graph.deleteVerts_isLink] at he
    obtain ⟨q'⟩ := ih
    exact ⟨.cons e ((Graph.deleteVerts_isLink _ _).mpr
      ⟨he.1, fun h ↦ he.2.1 (hXY h), fun h ↦ he.2.2 (hXY h)⟩) q'⟩

private lemma cayley_isLink_translate {G : Type*} [AddCommGroup G] {g₁ g₂ : G} (t : G)
    {e : G ⊕ G} {u v : G} (he : (cayleyMultigraph G g₁ g₂).IsLink e u v) :
    (cayleyMultigraph G g₁ g₂).IsLink (Sum.map (· + t) (· + t) e) (u + t) (v + t) := by
  cases e with
  | inl h =>
    simp only [Sum.map_inl, cayleyMultigraph_isLink_inl, Sym2.eq_iff] at he ⊢
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left; exact ⟨rfl, by abel⟩
    · right; exact ⟨by abel, rfl⟩
  | inr h =>
    simp only [Sum.map_inr, cayleyMultigraph_isLink_inr, Sym2.eq_iff] at he ⊢
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left; exact ⟨rfl, by abel⟩
    · right; exact ⟨by abel, rfl⟩

private lemma cayley_deleteVerts_reachable_translate {G : Type*} [AddCommGroup G] {g₁ g₂ : G}
    {X : Set G} {t x y : G}
    (h : ((cayleyMultigraph G g₁ g₂).deleteVerts {z | z + t ∈ X}).Reachable x y) :
    ((cayleyMultigraph G g₁ g₂).deleteVerts X).Reachable (x + t) (y + t) := by
  rcases Graph.reachable_def.mp h with ⟨hxV, ⟨p⟩⟩
  have hx : x + t ∉ X := (Graph.vertexSet_deleteVerts _ _ ▸ hxV).2
  refine Graph.reachable_def.mpr ⟨cayley_deleteVerts_mem g₁ g₂ hx, ?_⟩
  clear hxV hx h
  induction p with
  | nil => exact ⟨.nil⟩
  | @cons u v w e he q ih =>
    rw [Graph.deleteVerts_isLink] at he
    obtain ⟨q'⟩ := ih
    exact ⟨.cons (Sum.map (· + t) (· + t) e) ((Graph.deleteVerts_isLink _ _).mpr
      ⟨cayley_isLink_translate t he.1, he.2.1, he.2.2⟩) q'⟩

private lemma cayley_isLink_swap {G : Type*} [AddCommGroup G] {g₁ g₂ : G}
    {e : G ⊕ G} {u v : G} (he : (cayleyMultigraph G g₁ g₂).IsLink e u v) :
    (cayleyMultigraph G g₂ g₁).IsLink e.swap u v := by
  cases e with
  | inl h => simpa using he
  | inr h => simpa using he

private lemma cayley_deleteVerts_reachable_swap {G : Type*} [AddCommGroup G] {g₁ g₂ : G}
    {X : Set G} {x y : G}
    (h : ((cayleyMultigraph G g₁ g₂).deleteVerts X).Reachable x y) :
    ((cayleyMultigraph G g₂ g₁).deleteVerts X).Reachable x y := by
  rcases Graph.reachable_def.mp h with ⟨hxV, ⟨p⟩⟩
  have hx : x ∉ X := (Graph.vertexSet_deleteVerts _ _ ▸ hxV).2
  refine Graph.reachable_def.mpr ⟨cayley_deleteVerts_mem g₂ g₁ hx, ?_⟩
  clear hxV hx h
  induction p with
  | nil => exact ⟨.nil⟩
  | @cons u v w e he q ih =>
    rw [Graph.deleteVerts_isLink] at he
    obtain ⟨q'⟩ := ih
    exact ⟨.cons e.swap ((Graph.deleteVerts_isLink _ _).mpr
      ⟨cayley_isLink_swap he.1, he.2.1, he.2.2⟩) q'⟩

private lemma cayley_isLooplessThreeConn_swap {G : Type*} [AddCommGroup G] {g₁ g₂ : G}
    (h : (cayleyMultigraph G g₁ g₂).IsLooplessThreeConn) :
    (cayleyMultigraph G g₂ g₁).IsLooplessThreeConn := by
  rw [Graph.isLooplessThreeConn_iff] at h ⊢
  rcases h with ⟨hloop, hcard, hconn⟩
  rw [cayleyMultigraph_loopless_iff] at hloop ⊢
  refine ⟨⟨hloop.2, hloop.1⟩, by simpa using hcard, ?_⟩
  rcases SimpleGraph.isVertexConnected_def.mp hconn with ⟨hcardE, hvreach⟩
  refine SimpleGraph.isVertexConnected_def.mpr
    ⟨?_, fun u v ↦ Graph.isVertexReachable_iff.mpr fun X hX hu hv ↦ ?_⟩
  · have heq : ENat.card V(cayleyMultigraph G g₂ g₁) = ENat.card V(cayleyMultigraph G g₁ g₂) := by
      rw [vertexSet_cayleyMultigraph, vertexSet_cayleyMultigraph]
    rwa [heq]
  · have hr := (Graph.isVertexReachable_iff.mp
      (hvreach ⟨u.1, mem_vertexSet_cayley g₁ g₂ u.1⟩
        ⟨v.1, mem_vertexSet_cayley g₁ g₂ v.1⟩)) hX hu hv
    exact cayley_deleteVerts_reachable_swap hr

private lemma cayley_isLink_map_addEquiv {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    {g₁ g₂ : G} {h₁ h₂ : H} (φ : G ≃+ H) (hφ1 : φ g₁ = h₁) (hφ2 : φ g₂ = h₂)
    {e : G ⊕ G} {u v : G} (he : (cayleyMultigraph G g₁ g₂).IsLink e u v) :
    (cayleyMultigraph H h₁ h₂).IsLink (Sum.map φ φ e) (φ u) (φ v) := by
  cases e with
  | inl x =>
    simp only [Sum.map_inl, cayleyMultigraph_isLink_inl, Sym2.eq_iff] at he ⊢
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [left; right] <;> simp [map_add, hφ1]
  | inr x =>
    simp only [Sum.map_inr, cayleyMultigraph_isLink_inr, Sym2.eq_iff] at he ⊢
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [left; right] <;> simp [map_add, hφ2]

private lemma cayley_deleteVerts_reachable_of_addEquiv {G H : Type*} [AddCommGroup G]
    [AddCommGroup H] {g₁ g₂ : G} {h₁ h₂ : H} (φ : G ≃+ H) (hφ1 : φ g₁ = h₁) (hφ2 : φ g₂ = h₂)
    {X : Set G} {x y : G}
    (hr : ((cayleyMultigraph H h₁ h₂).deleteVerts (φ '' X)).Reachable (φ x) (φ y)) :
    ((cayleyMultigraph G g₁ g₂).deleteVerts X).Reachable x y := by
  have hsymm1 : φ.symm h₁ = g₁ := φ.injective (by simp [hφ1])
  have hsymm2 : φ.symm h₂ = g₂ := φ.injective (by simp [hφ2])
  rcases Graph.reachable_def.mp hr with ⟨hxV, ⟨p⟩⟩
  have hx : x ∉ X := fun hxX ↦ (Graph.vertexSet_deleteVerts _ _ ▸ hxV).2 ⟨x, hxX, rfl⟩
  refine Graph.reachable_def.mpr ⟨cayley_deleteVerts_mem g₁ g₂ hx, ?_⟩
  suffices hwalk : ∀ {a b : H}, ((cayleyMultigraph H h₁ h₂).deleteVerts (φ '' X)).Walk a b →
      Nonempty (((cayleyMultigraph G g₁ g₂).deleteVerts X).Walk (φ.symm a) (φ.symm b)) by
    obtain ⟨q⟩ := hwalk p
    exact ⟨q.copy (φ.symm_apply_apply x) (φ.symm_apply_apply y)⟩
  intro a b w
  induction w with
  | nil => exact ⟨.nil⟩
  | @cons u v z e he q ih =>
    rw [Graph.deleteVerts_isLink] at he
    obtain ⟨q'⟩ := ih
    have huX : φ.symm u ∉ X := fun h ↦ he.2.1 ⟨φ.symm u, h, φ.apply_symm_apply u⟩
    have hvX : φ.symm v ∉ X := fun h ↦ he.2.2 ⟨φ.symm v, h, φ.apply_symm_apply v⟩
    exact ⟨.cons (Sum.map φ.symm φ.symm e) ((Graph.deleteVerts_isLink _ _).mpr
      ⟨cayley_isLink_map_addEquiv φ.symm hsymm1 hsymm2 he.1, huX, hvX⟩) q'⟩

private lemma cayley_isLooplessThreeConn_of_addEquiv {G H : Type*} [AddCommGroup G]
    [AddCommGroup H] {g₁ g₂ : G} {h₁ h₂ : H} (φ : G ≃+ H) (hφ1 : φ g₁ = h₁) (hφ2 : φ g₂ = h₂)
    (hconn : (cayleyMultigraph H h₁ h₂).IsLooplessThreeConn) :
    (cayleyMultigraph G g₁ g₂).IsLooplessThreeConn := by
  rw [Graph.isLooplessThreeConn_iff] at hconn ⊢
  rcases hconn with ⟨hloop, hcard, hvconn⟩
  rw [cayleyMultigraph_loopless_iff] at hloop ⊢
  refine ⟨⟨fun h0 ↦ hloop.1 (by rw [← hφ1, h0, map_zero]),
    fun h0 ↦ hloop.2 (by rw [← hφ2, h0, map_zero])⟩, ?_, ?_⟩
  · simp only [vertexSet_cayleyMultigraph, Set.ncard_univ] at hcard ⊢
    rwa [Nat.card_congr φ.toEquiv]
  · rcases SimpleGraph.isVertexConnected_def.mp hvconn with ⟨hcardE, hvreach⟩
    refine SimpleGraph.isVertexConnected_def.mpr
      ⟨?_, fun u v ↦ Graph.isVertexReachable_iff.mpr fun X hX hu hv ↦ ?_⟩
    · rw [vertexSet_cayleyMultigraph] at hcardE ⊢
      have heq : ENat.card (Set.univ : Set G) = ENat.card (Set.univ : Set H) :=
        ENat.card_congr ((Equiv.Set.univ G).trans (φ.toEquiv.trans (Equiv.Set.univ H).symm))
      rwa [heq]
    · have hX' : (φ '' X).encard < (3 : ℕ) := by rwa [φ.injective.encard_image]
      have hu' : φ u.1 ∉ φ '' X := by simpa [φ.injective.eq_iff] using hu
      have hv' : φ v.1 ∉ φ '' X := by simpa [φ.injective.eq_iff] using hv
      have hr := (Graph.isVertexReachable_iff.mp
        (hvreach ⟨φ u.1, mem_vertexSet_cayley h₁ h₂ (φ u.1)⟩
          ⟨φ v.1, mem_vertexSet_cayley h₁ h₂ (φ v.1)⟩)) hX' hu' hv'
      exact cayley_deleteVerts_reachable_of_addEquiv φ hφ1 hφ2 hr

private lemma exists_notMem_of_ncard_lt_univ {G : Type*} [Fintype G] {S : Set G}
    (hlt : S.ncard < Fintype.card G) : ∃ x : G, x ∉ S := by
  by_contra hall
  push Not at hall
  have hEq : S = Set.univ := Set.eq_univ_of_forall hall
  rw [hEq, Set.ncard_univ, Nat.card_eq_fintype_card] at hlt
  exact lt_irrefl _ hlt

private lemma exists_pair_superset_disjoint {G : Type*} [Fintype G] (hcard : 4 ≤ Fintype.card G)
    {X : Set G} (hX : X.encard < (3 : ℕ)) {u v : G} (hu : u ∉ X) (hv : v ∉ X) :
    ∃ p q : G, p ≠ q ∧ X ⊆ ({p, q} : Set G) ∧ u ∉ ({p, q} : Set G) ∧ v ∉ ({p, q} : Set G) := by
  have hXfin : X.Finite := Set.toFinite X
  have hXncard : X.ncard ≤ 2 := by
    have hlt : (X.ncard : ℕ∞) < (3 : ℕ) := by rwa [hXfin.cast_ncard_eq]
    have hlt' : X.ncard < 3 := by exact_mod_cast hlt
    omega
  rcases (by omega : X.ncard = 0 ∨ X.ncard = 1 ∨ X.ncard = 2) with h0 | h1 | h2
  · have hXemp : X = ∅ := (Set.ncard_eq_zero (s := X) hXfin).mp h0
    have hS1 : ({u, v} : Set G).ncard ≤ 2 := (Set.ncard_insert_le u {v}).trans (by simp)
    obtain ⟨p, hp⟩ := exists_notMem_of_ncard_lt_univ (by omega : ({u, v} : Set G).ncard < _)
    have hS2 : ({p, u, v} : Set G).ncard ≤ 3 := (Set.ncard_insert_le p {u, v}).trans (by omega)
    obtain ⟨q, hq⟩ := exists_notMem_of_ncard_lt_univ (by omega : ({p, u, v} : Set G).ncard < _)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hp hq
    exact ⟨p, q, Ne.symm hq.1, by simp [hXemp],
      by simp [Ne.symm hp.1, Ne.symm hq.2.1], by simp [Ne.symm hp.2, Ne.symm hq.2.2]⟩
  · obtain ⟨p, rfl⟩ := Set.ncard_eq_one.mp h1
    have hS : ({p, u, v} : Set G).ncard ≤ 3 := by
      calc
        ({p, u, v} : Set G).ncard ≤ ({u, v} : Set G).ncard + 1 := Set.ncard_insert_le p {u, v}
        _ ≤ ({v} : Set G).ncard + 1 + 1 := by gcongr; exact Set.ncard_insert_le u {v}
        _ = 3 := by simp
    obtain ⟨q, hq⟩ := exists_notMem_of_ncard_lt_univ (by omega : ({p, u, v} : Set G).ncard < _)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hq hu hv
    exact ⟨p, q, Ne.symm hq.1, by simp, by simp [hu, Ne.symm hq.2.1], by simp [hv, Ne.symm hq.2.2]⟩
  · obtain ⟨p, q, hpq, rfl⟩ := Set.ncard_eq_two.mp h2
    exact ⟨p, q, hpq, Set.Subset.rfl, hu, hv⟩

/-- Master vertex-transitivity criterion: if `G` is finite of order $\ge 4$, `g₁, g₂ ≠ 0`, and
deleting `{0, q}` leaves `(G, g₁, g₂)` connected for every nonzero `q`, then `(G, g₁, g₂)` is
loopless and $3$-vertex-connected. -/
private lemma cayley_isLooplessThreeConn_of_delete_zero_pair {G : Type*} [AddCommGroup G]
    [Fintype G] {g₁ g₂ : G} (hg₁ : g₁ ≠ 0) (hg₂ : g₂ ≠ 0) (hcard : 4 ≤ Fintype.card G)
    (hpair : ∀ q : G, q ≠ 0 → ∀ u v : G, u ∉ ({0, q} : Set G) → v ∉ ({0, q} : Set G) →
      ((cayleyMultigraph G g₁ g₂).deleteVerts ({0, q} : Set G)).Reachable u v) :
    (cayleyMultigraph G g₁ g₂).IsLooplessThreeConn := by
  rw [Graph.isLooplessThreeConn_iff, cayleyMultigraph_loopless_iff]
  refine ⟨⟨hg₁, hg₂⟩, ?_, ?_⟩
  · simp [Set.ncard_univ, Nat.card_eq_fintype_card, hcard]
  · refine SimpleGraph.isVertexConnected_def.mpr
      ⟨?_, fun u v ↦ Graph.isVertexReachable_iff.mpr fun X hX hu hv ↦ ?_⟩
    · have hc : ENat.card V(cayleyMultigraph G g₁ g₂) = (Fintype.card G : ℕ∞) := by
        rw [vertexSet_cayleyMultigraph]
        exact (ENat.card_congr (Equiv.Set.univ G)).trans ENat.card_eq_coe_fintype_card
      rw [hc]
      exact_mod_cast hcard
    · obtain ⟨p, q, hpq, hXsub, hupq, hvpq⟩ := exists_pair_superset_disjoint hcard hX hu hv
      have hq' : q - p ≠ 0 := sub_ne_zero.mpr hpq.symm
      have hu' : u.1 - p ∉ ({0, q - p} : Set G) := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, sub_eq_zero, sub_left_inj]
        exact hupq
      have hv' : v.1 - p ∉ ({0, q - p} : Set G) := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, sub_eq_zero, sub_left_inj]
        exact hvpq
      have hr0 := hpair (q - p) hq' (u.1 - p) (v.1 - p) hu' hv'
      have hset : {z : G | z + p ∈ ({p, q} : Set G)} = ({0, q - p} : Set G) := by
        ext z
        simp only [Set.mem_ofPred, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro (h | h)
          · left; exact add_eq_right.mp h
          · right; exact eq_sub_of_add_eq h
        · rintro (rfl | rfl)
          · left; simp
          · right; exact sub_add_cancel q p
      rw [← hset] at hr0
      have hr1 := cayley_deleteVerts_reachable_translate hr0
      simp only [sub_add_cancel] at hr1
      exact cayley_deleteVerts_reachable_mono hXsub hr1

/-! ### 2. Cyclic Cayley Multigraphs $(\mathbb{Z}/N\mathbb{Z}, \bar{1}, \bar{\alpha})$ -/

private lemma zmod_arc_reachable {N : ℕ} {α : ZMod N} {X : Set (ZMod N)}
    {a b : ℕ} (hab : a ≤ b) (havoid : ∀ k : ℕ, a ≤ k → k ≤ b → (k : ZMod N) ∉ X) :
    ((cayleyMultigraph (ZMod N) (1 : ZMod N) α).deleteVerts X).Reachable
      (a : ZMod N) (b : ZMod N) := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0
    exact Graph.Reachable.refl (cayley_deleteVerts_mem _ _ (havoid 0 le_rfl le_rfl))
  | succ m ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact Graph.Reachable.refl (cayley_deleteVerts_mem _ _ (havoid (m + 1) le_rfl le_rfl))
    · have h1 : ((cayleyMultigraph (ZMod N) (1 : ZMod N) α).deleteVerts X).Reachable
          (a : ZMod N) (m : ZMod N) :=
        ih (by omega) (fun k hk1 hk2 ↦ havoid k hk1 (by omega))
      have h2 : ((cayleyMultigraph (ZMod N) (1 : ZMod N) α).deleteVerts X).Reachable
          (m : ZMod N) ((m : ZMod N) + 1) :=
        cayley_deleteVerts_reachable_add_left (havoid m (by omega) (by omega))
          (by simpa [Nat.cast_add] using havoid (m + 1) (by omega) le_rfl)
      simpa [Nat.cast_add] using h1.trans h2

private lemma zmod_natCast_notMem_zero_pair {N k : ℕ} {q : ZMod N}
    (hk1 : 1 ≤ k) (hk2 : k < N) (hkq : k ≠ q.val) :
    (k : ZMod N) ∉ ({0, q} : Set (ZMod N)) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  have hval : ((k : ZMod N)).val = k := ZMod.val_natCast_of_lt hk2
  refine ⟨fun h0 ↦ ?_, fun hq ↦ ?_⟩
  · rw [h0, ZMod.val_zero] at hval; omega
  · rw [hq] at hval; exact hkq hval.symm

/-- For $2 \le \alpha \le N - 2$ (which forces $N \ge 4$), the cyclic Cayley multigraph
$(\mathbb{Z}/N\mathbb{Z}, \bar{1}, \bar{\alpha})$ is loopless and $3$-vertex-connected
(`one-column.tex` `L1982–1984`). -/
theorem cayley_ZMod_isLooplessThreeConn_one {N α : ℕ} (hα1 : 2 ≤ α) (hα2 : α ≤ N - 2) :
    (cayleyMultigraph (ZMod N) (1 : ZMod N) (α : ZMod N)).IsLooplessThreeConn := by
  have hN : 4 ≤ N := by omega
  have : NeZero N := ⟨by omega⟩
  have h1_ne : (1 : ZMod N) ≠ 0 := by
    intro h0
    have hv := congrArg ZMod.val h0
    rw [ZMod.val_one_eq_one_mod, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hv
    omega
  have hα_ne : (α : ZMod N) ≠ 0 := by
    intro h0
    have hv := congrArg ZMod.val h0
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv
    omega
  refine cayley_isLooplessThreeConn_of_delete_zero_pair h1_ne hα_ne (by simpa using hN) ?_
  intro q hq0 u v hu hv
  set b := q.val
  have hb_lt : b < N := q.val_lt
  have hb_pos : 1 ≤ b := by
    have hne : b ≠ 0 := fun h ↦ hq0 ((ZMod.val_eq_zero q).mp h)
    omega
  have mem_bounds : ∀ w : ZMod N, w ∉ ({0, q} : Set (ZMod N)) →
      (1 ≤ w.val ∧ w.val < b) ∨ (b < w.val ∧ w.val < N) := by
    intro w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hw
    have hw0 : w.val ≠ 0 := fun h ↦ hw.1 ((ZMod.val_eq_zero w).mp h)
    have hwb : w.val ≠ b := fun h ↦ hw.2 (ZMod.val_injective N h)
    have hwN : w.val < N := w.val_lt
    omega
  rcases eq_or_lt_of_le hb_pos with hb1 | hb2
  · have hall : ∀ w : ZMod N, w ∉ ({0, q} : Set (ZMod N)) →
        ((cayleyMultigraph (ZMod N) (1 : ZMod N) (α : ZMod N)).deleteVerts
          ({0, q} : Set (ZMod N))).Reachable ((2 : ℕ) : ZMod N) w := by
      intro w hw
      have hbw : 2 ≤ w.val ∧ w.val < N := by
        rcases mem_bounds w hw with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      have hr := zmod_arc_reachable (N := N) (α := (α : ZMod N)) (X := ({0, q} : Set (ZMod N)))
        hbw.1 (fun k hk1 hk2 ↦ zmod_natCast_notMem_zero_pair (N := N) (q := q)
          (by omega) (by omega) (by omega))
      simpa using hr
    exact (hall u hu).symm.trans (hall v hv)
  · rcases eq_or_lt_of_le (by omega : b ≤ N - 1) with hbN | hb_mid
    · have hall : ∀ w : ZMod N, w ∉ ({0, q} : Set (ZMod N)) →
          ((cayleyMultigraph (ZMod N) (1 : ZMod N) (α : ZMod N)).deleteVerts
            ({0, q} : Set (ZMod N))).Reachable ((1 : ℕ) : ZMod N) w := by
        intro w hw
        have hbw : 1 ≤ w.val ∧ w.val < b := by
          rcases mem_bounds w hw with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
        have hr := zmod_arc_reachable (N := N) (α := (α : ZMod N)) (X := ({0, q} : Set (ZMod N)))
          hbw.1 (fun k hk1 hk2 ↦ zmod_natCast_notMem_zero_pair (N := N) (q := q)
            hk1 (by omega) (by omega))
        simpa using hr
      exact (hall u hu).symm.trans (hall v hv)
    · have harc1 : ∀ k : ℕ, 1 ≤ k → k ≤ b - 1 →
          ((cayleyMultigraph (ZMod N) (1 : ZMod N) (α : ZMod N)).deleteVerts
            ({0, q} : Set (ZMod N))).Reachable ((1 : ℕ) : ZMod N) (k : ZMod N) :=
        fun k hk1 hk2 ↦ zmod_arc_reachable hk1
          (fun j hj1 hj2 ↦ zmod_natCast_notMem_zero_pair hj1 (by omega) (by omega))
      have harc2 : ∀ k : ℕ, b + 1 ≤ k → k ≤ N - 1 →
          ((cayleyMultigraph (ZMod N) (1 : ZMod N) (α : ZMod N)).deleteVerts
            ({0, q} : Set (ZMod N))).Reachable ((b + 1 : ℕ) : ZMod N) (k : ZMod N) :=
        fun k hk1 hk2 ↦ zmod_arc_reachable hk1
          (fun j hj1 hj2 ↦ zmod_natCast_notMem_zero_pair (by omega) (by omega) (by omega))
      have hbridge : ((cayleyMultigraph (ZMod N) (1 : ZMod N) (α : ZMod N)).deleteVerts
          ({0, q} : Set (ZMod N))).Reachable ((1 : ℕ) : ZMod N) ((b + 1 : ℕ) : ZMod N) := by
        rcases le_or_gt α b with hαb | hbα
        · set i := b + 1 - α
          have hi_arc := harc1 i (by omega) (by omega)
          have hij : (i : ZMod N) + (α : ZMod N) = ((b + 1 : ℕ) : ZMod N) := by
            rw [← Nat.cast_add]; congr 1; omega
          have hstep : ((cayleyMultigraph (ZMod N) (1 : ZMod N) (α : ZMod N)).deleteVerts
              ({0, q} : Set (ZMod N))).Reachable (i : ZMod N) ((i : ZMod N) + (α : ZMod N)) :=
            cayley_deleteVerts_reachable_add_right
              (zmod_natCast_notMem_zero_pair (by omega) (by omega) (by omega))
              (hij ▸ zmod_natCast_notMem_zero_pair (by omega) (by omega) (by omega))
          exact hi_arc.trans (hij ▸ hstep)
        · rcases eq_or_lt_of_le (by omega : b + 1 ≤ α) with hα_eq | hα_gt
          · have hi_arc := harc1 (b - 1) (by omega) le_rfl
            have hj_arc := harc2 (N - 2) (by omega) (by omega)
            have hmod : ((N - 2 : ℕ) : ZMod N) + (α : ZMod N) = ((b - 1 : ℕ) : ZMod N) := by
              have hnat : (N - 2) + α = N + (b - 1) := by omega
              calc
                ((N - 2 : ℕ) : ZMod N) + (α : ZMod N) = (((N - 2) + α : ℕ) : ZMod N) :=
                  (Nat.cast_add _ _).symm
                _ = ((N + (b - 1) : ℕ) : ZMod N) := by rw [hnat]
                _ = (N : ZMod N) + ((b - 1 : ℕ) : ZMod N) := Nat.cast_add _ _
                _ = ((b - 1 : ℕ) : ZMod N) := by simp
            have hstep : ((cayleyMultigraph (ZMod N) (1 : ZMod N) (α : ZMod N)).deleteVerts
                ({0, q} : Set (ZMod N))).Reachable
                ((N - 2 : ℕ) : ZMod N) (((N - 2 : ℕ) : ZMod N) + (α : ZMod N)) :=
              cayley_deleteVerts_reachable_add_right
                (zmod_natCast_notMem_zero_pair (by omega) (by omega) (by omega))
                (hmod ▸ zmod_natCast_notMem_zero_pair (by omega) (by omega) (by omega))
            exact hi_arc.trans ((hmod ▸ hstep).symm.trans hj_arc.symm)
          · have hj_arc := harc2 (1 + α) (by omega) (by omega)
            have h1α : ((1 : ℕ) : ZMod N) + (α : ZMod N) = ((1 + α : ℕ) : ZMod N) :=
              (Nat.cast_add 1 α).symm
            have hstep : ((cayleyMultigraph (ZMod N) (1 : ZMod N) (α : ZMod N)).deleteVerts
                ({0, q} : Set (ZMod N))).Reachable
                ((1 : ℕ) : ZMod N) (((1 : ℕ) : ZMod N) + (α : ZMod N)) :=
              cayley_deleteVerts_reachable_add_right
                (zmod_natCast_notMem_zero_pair le_rfl (by omega) (by omega))
                (h1α ▸ zmod_natCast_notMem_zero_pair (by omega) (by omega) (by omega))
            exact (h1α ▸ hstep).trans hj_arc.symm
      have hall : ∀ w : ZMod N, w ∉ ({0, q} : Set (ZMod N)) →
          ((cayleyMultigraph (ZMod N) (1 : ZMod N) (α : ZMod N)).deleteVerts
            ({0, q} : Set (ZMod N))).Reachable ((1 : ℕ) : ZMod N) w := by
        intro w hw
        rcases mem_bounds w hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simpa using harc1 w.val h1 (by omega)
        · exact hbridge.trans (by simpa using harc2 w.val (by omega) (by omega))
      exact (hall u hu).symm.trans (hall v hv)

/-- For $r \ge 3$, the cyclic Cayley multigraph
$(\mathbb{Z}/2r^2\mathbb{Z}, \bar{1}, \overline{2r - 1})$ is loopless and $3$-vertex-connected. -/
theorem lemma_ZMod_2r2_three_connected {r : ℕ} (hr : 3 ≤ r) :
    (cayleyMultigraph (ZMod (2 * r ^ 2)) (1 : ZMod (2 * r ^ 2))
      ((2 * r - 1 : ℕ) : ZMod (2 * r ^ 2))).IsLooplessThreeConn := by
  have hr_le : 2 * r + 2 ≤ 2 * r ^ 2 := by nlinarith
  exact cayley_ZMod_isLooplessThreeConn_one (by omega) (by omega)

/-- For $n \ge 3$, the cyclic Cayley multigraph
$(\mathbb{Z}/n^2\mathbb{Z}, \bar{1}, \bar{n})$ is loopless and $3$-vertex-connected. -/
theorem lemma_ZMod_n2_three_connected {n : ℕ} (hn : 3 ≤ n) :
    (cayleyMultigraph (ZMod (n ^ 2)) (1 : ZMod (n ^ 2))
      (n : ZMod (n ^ 2))).IsLooplessThreeConn := by
  have hn_le : n + 2 ≤ n ^ 2 := by nlinarith
  exact cayley_ZMod_isLooplessThreeConn_one (by omega) (by omega)

/-! ### 3. Fiber-Cycle and Coset-Stepping Criterion -/

private lemma fiber_arc_reachable {G : Type*} [AddCommGroup G] {g₁ g₂ : G} {X : Set G}
    (z : G) {a b : ℕ} (hab : a ≤ b) (havoid : ∀ k : ℕ, a ≤ k → k ≤ b → z + k • g₁ ∉ X) :
    ((cayleyMultigraph G g₁ g₂).deleteVerts X).Reachable (z + a • g₁) (z + b • g₁) := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0
    exact Graph.Reachable.refl (cayley_deleteVerts_mem _ _ (havoid 0 le_rfl le_rfl))
  | succ m ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact Graph.Reachable.refl (cayley_deleteVerts_mem _ _ (havoid (m + 1) le_rfl le_rfl))
    · have h1 := ih (by omega) (fun k hk1 hk2 ↦ havoid k hk1 (by omega))
      have hnext : (z + m • g₁) + g₁ = z + (m + 1) • g₁ := by
        rw [add_nsmul, one_nsmul, add_assoc]
      have h2 := cayley_deleteVerts_reachable_add_left (g₂ := g₂)
        (havoid m (by omega) (by omega)) (hnext ▸ havoid (m + 1) (by omega) le_rfl)
      exact h1.trans (hnext ▸ h2)

private lemma punctured_fiber_reachable {G : Type*} [AddCommGroup G] {d m : ℕ}
    {g₁ g₂ : G} (π : G →+ ZMod d) (hπ1 : π g₁ = 0) (hm : 3 ≤ m)
    (hord : ∀ k : ℕ, 1 ≤ k → k < m → k • g₁ ≠ 0)
    (hfiber : ∀ x y : G, π x = π y → ∃ k : ℕ, k < m ∧ y = x + k • g₁)
    {X : Set G} {c : ZMod d} {z : G} (hπz : π z = c) (huniq : ∀ w ∈ X, π w = c → w = z) :
    z + g₁ ∉ X ∧ ∀ y : G, y ∉ X → π y = c →
      ((cayleyMultigraph G g₁ g₂).deleteVerts X).Reachable (z + g₁) y := by
  have hk_avoid : ∀ k : ℕ, 1 ≤ k → k < m → z + k • g₁ ∉ X := by
    intro k hk1 hk2 hmem
    have hπk : π (z + k • g₁) = c := by simp [map_add, hπz, hπ1]
    have heq : z + k • g₁ = z := huniq _ hmem hπk
    exact hord k hk1 hk2 (add_eq_left.mp heq)
  have hz1 : z + g₁ ∉ X := by simpa using hk_avoid 1 le_rfl (by omega)
  refine ⟨hz1, fun y hyX hπy ↦ ?_⟩
  obtain ⟨k, hk_lt, rfl⟩ := hfiber z y (hπz.trans hπy.symm)
  rcases eq_zero_or_pos k with rfl | hk_pos
  · simp only [zero_nsmul, add_zero] at hyX ⊢
    exact (cayley_deleteVerts_reachable_add_left hyX hz1).symm
  · simpa using fiber_arc_reachable z (Nat.succ_le_of_lt hk_pos)
      (fun j hj1 hj2 ↦ hk_avoid j hj1 (by omega))

private lemma fiber_cycles_reachable_of_proj_eq_zero {G : Type*} [AddCommGroup G]
    {d m : ℕ} [NeZero d] {g₁ g₂ q u v : G} (π : G →+ ZMod d)
    (hd : 2 ≤ d) (hm : 3 ≤ m) (hπ1 : π g₁ = 0) (hπ2 : π g₂ = 1)
    (hord : ∀ k : ℕ, 1 ≤ k → k < m → k • g₁ ≠ 0)
    (hfiber : ∀ x y : G, π x = π y → ∃ k : ℕ, k < m ∧ y = x + k • g₁)
    (hπq : π q = 0) (hu : u ∉ ({0, q} : Set G)) (hv : v ∉ ({0, q} : Set G)) :
    ((cayleyMultigraph G g₁ g₂).deleteVerts ({0, q} : Set G)).Reachable u v := by
  have : Fact (1 < d) := ⟨hd⟩
  have h10 : (1 : ZMod d) ≠ 0 := one_ne_zero
  set X : Set G := {0, q}
  have ht_ne : ∀ t : ℕ, 1 ≤ t → t < d → (t : ZMod d) ≠ 0 := by
    intro t ht1 ht2 h0
    have hv0 := congrArg ZMod.val h0
    rw [ZMod.val_natCast_of_lt ht2, ZMod.val_zero] at hv0
    omega
  have ht_notMem : ∀ t : ℕ, 1 ≤ t → t < d → t • g₂ ∉ X := by
    intro t ht1 ht2 hmem
    have hπt : π (t • g₂) = (t : ZMod d) := by simp [hπ2]
    rcases hmem with h0 | hq
    · exact ht_ne t ht1 ht2 (by rw [← hπt, h0, map_zero])
    · exact ht_ne t ht1 ht2 (by rw [← hπt, hq, hπq])
  have hspine : ∀ t : ℕ, 1 ≤ t → t < d →
      ((cayleyMultigraph G g₁ g₂).deleteVerts X).Reachable g₂ (t • g₂) := by
    intro t ht1 ht2
    induction t with
    | zero => omega
    | succ k ih =>
      rcases eq_zero_or_pos k with rfl | hk_pos
      · simpa using Graph.Reachable.refl (cayley_deleteVerts_mem g₁ g₂ (ht_notMem 1 le_rfl hd))
      · have h1 := ih hk_pos (by omega)
        have hnext : k • g₂ + g₂ = (k + 1) • g₂ := by rw [add_nsmul, one_nsmul]
        have h2 := cayley_deleteVerts_reachable_add_right (g₁ := g₁)
          (ht_notMem k hk_pos (by omega)) (hnext ▸ ht_notMem (k + 1) (by omega) ht2)
        exact h1.trans (hnext ▸ h2)
  have hall_nonzero_fiber : ∀ w : G, π w ≠ 0 →
      ((cayleyMultigraph G g₁ g₂).deleteVerts X).Reachable g₂ w := by
    intro w hπw
    have hwX : w ∉ X := by
      rintro (rfl | rfl)
      · exact hπw (map_zero π)
      · exact hπw hπq
    set t := (π w).val
    have ht1 : 1 ≤ t := by
      have hne : t ≠ 0 := fun h ↦ hπw ((ZMod.val_eq_zero (π w)).mp h)
      omega
    have ht2 : t < d := (π w).val_lt
    have hπz : π (t • g₂) = (t : ZMod d) := by simp [hπ2]
    have huniq : ∀ x ∈ X, π x = (t : ZMod d) → x = t • g₂ := by
      rintro x (rfl | rfl) hx
      · exact False.elim (ht_ne t ht1 ht2 (by simpa using hx.symm))
      · exact False.elim (ht_ne t ht1 ht2 (by simpa [hπq] using hx.symm))
    obtain ⟨hz1, hpunc⟩ := punctured_fiber_reachable (g₂ := g₂) π hπ1 hm hord hfiber hπz huniq
    have hr_zt := cayley_deleteVerts_reachable_add_left (g₂ := g₂) (ht_notMem t ht1 ht2) hz1
    have hr_tw := hpunc w hwX (ZMod.natCast_zmod_val (π w)).symm
    exact (hspine t ht1 ht2).trans (hr_zt.trans hr_tw)
  have hall : ∀ w : G, w ∉ X →
      ((cayleyMultigraph G g₁ g₂).deleteVerts X).Reachable g₂ w := by
    intro w hwX
    by_cases hπw : π w = 0
    · have hπwg : π (w + g₂) ≠ 0 := by simp [map_add, hπw, hπ2, h10]
      have hwgX : w + g₂ ∉ X := by
        rintro (h0 | hq)
        · exact hπwg (h0 ▸ map_zero π)
        · exact hπwg (hq ▸ hπq)
      exact (hall_nonzero_fiber (w + g₂) hπwg).trans
        (cayley_deleteVerts_reachable_add_right hwX hwgX).symm
    · exact hall_nonzero_fiber w hπw
  exact (hall u hu).symm.trans (hall v hv)

private lemma fiber_cycles_reachable_of_proj_ne_zero {G : Type*} [AddCommGroup G]
    {d m : ℕ} [NeZero d] {g₁ g₂ q u v : G} (π : G →+ ZMod d)
    (hm : 3 ≤ m) (hπ1 : π g₁ = 0) (hπ2 : π g₂ = 1)
    (hord : ∀ k : ℕ, 1 ≤ k → k < m → k • g₁ ≠ 0)
    (hfiber : ∀ x y : G, π x = π y → ∃ k : ℕ, k < m ∧ y = x + k • g₁)
    (hπq : π q ≠ 0) (hu : u ∉ ({0, q} : Set G)) (hv : v ∉ ({0, q} : Set G)) :
    ((cayleyMultigraph G g₁ g₂).deleteVerts ({0, q} : Set G)).Reachable u v := by
  have hg₁ : g₁ ≠ 0 := by simpa using hord 1 le_rfl (by omega)
  set X : Set G := {0, q}
  let anchor : ℕ → G := fun t ↦
    if t = 0 then 0 else if (t : ZMod d) = π q then q else t • g₂
  have hπ_anchor : ∀ t : ℕ, π (anchor t) = (t : ZMod d) := by
    intro t
    dsimp only [anchor]
    split_ifs with ht0 htq
    · simp [ht0]
    · exact htq.symm
    · simp [hπ2]
  have huniq_anchor : ∀ t : ℕ, t < d → ∀ w ∈ X, π w = (t : ZMod d) → w = anchor t := by
    intro t ht w hw hπw
    have ht0_iff : (t : ZMod d) = 0 ↔ t = 0 := by
      constructor
      · intro h0
        have hv0 := congrArg ZMod.val h0
        rwa [ZMod.val_natCast_of_lt ht, ZMod.val_zero] at hv0
      · rintro rfl; simp
    dsimp only [anchor]
    rcases hw with rfl | rfl
    · have ht0 : t = 0 := ht0_iff.mp (by simpa using hπw.symm)
      simp [ht0]
    · have ht_ne0 : t ≠ 0 := fun h ↦ hπq (by simpa [h] using hπw)
      simp [ht_ne0, hπw.symm]
  let rep : ℕ → G := fun t ↦ anchor t + g₁
  have hstep_rep : ∀ t : ℕ, t + 1 < d →
      ((cayleyMultigraph G g₁ g₂).deleteVerts X).Reachable (rep t) (rep (t + 1)) := by
    intro t ht1
    have hpunc_t := (punctured_fiber_reachable (g₂ := g₂) π hπ1 hm hord hfiber
      (hπ_anchor t) (huniq_anchor t (by omega))).2
    have hpunc_next := (punctured_fiber_reachable (g₂ := g₂) π hπ1 hm hord hfiber
      (hπ_anchor (t + 1)) (huniq_anchor (t + 1) ht1)).2
    let y₁ : G := anchor t + g₁
    let y₂ : G := anchor t + 2 • g₁
    have hy₁X : y₁ ∉ X := fun hmem ↦ hg₁ (add_eq_left.mp
      (huniq_anchor t (by omega) y₁ hmem (by simp [y₁, map_add, hπ_anchor t, hπ1])))
    have hy₂X : y₂ ∉ X := fun hmem ↦ hord 2 (by omega) (by omega) (add_eq_left.mp
      (huniq_anchor t (by omega) y₂ hmem (by simp [y₂, map_add, hπ_anchor t, hπ1])))
    have hy_ne : y₁ + g₂ ≠ y₂ + g₂ := by
      intro heq
      have h12 : g₁ = 2 • g₁ := add_left_cancel (add_right_cancel heq)
      rw [two_nsmul] at h12
      exact hg₁ (add_eq_left.mp h12.symm)
    by_cases h1_anchor : y₁ + g₂ = anchor (t + 1)
    · have h2_ne : y₂ + g₂ ≠ anchor (t + 1) := fun h2 ↦ hy_ne (h1_anchor.trans h2.symm)
      have hπ_y2g : π (y₂ + g₂) = ((t + 1 : ℕ) : ZMod d) := by
        simp [y₂, map_add, hπ_anchor t, hπ1, hπ2, Nat.cast_add]
      have hy₂gX : y₂ + g₂ ∉ X := fun hmem ↦ h2_ne (huniq_anchor (t + 1) ht1 _ hmem hπ_y2g)
      have hr1 : ((cayleyMultigraph G g₁ g₂).deleteVerts X).Reachable (rep t) y₂ :=
        hpunc_t y₂ hy₂X (by simp [y₂, map_add, hπ_anchor t, hπ1])
      have hr2 := cayley_deleteVerts_reachable_add_right (g₁ := g₁) hy₂X hy₂gX
      have hr3 := (hpunc_next (y₂ + g₂) hy₂gX hπ_y2g).symm
      exact hr1.trans (hr2.trans hr3)
    · have hπ_y1g : π (y₁ + g₂) = ((t + 1 : ℕ) : ZMod d) := by
        simp [y₁, map_add, hπ_anchor t, hπ1, hπ2, Nat.cast_add]
      have hy₁gX : y₁ + g₂ ∉ X := fun hmem ↦ h1_anchor (huniq_anchor (t + 1) ht1 _ hmem hπ_y1g)
      have hr2 := cayley_deleteVerts_reachable_add_right (g₁ := g₁) hy₁X hy₁gX
      have hr3 := (hpunc_next (y₁ + g₂) hy₁gX hπ_y1g).symm
      exact hr2.trans hr3
  have hrep_chain : ∀ t : ℕ, t < d →
      ((cayleyMultigraph G g₁ g₂).deleteVerts X).Reachable (rep 0) (rep t) := by
    intro t ht
    induction t with
    | zero =>
      have hz1 := (punctured_fiber_reachable (g₂ := g₂) π hπ1 hm hord hfiber
        (hπ_anchor 0) (huniq_anchor 0 (by omega))).1
      exact Graph.Reachable.refl (cayley_deleteVerts_mem g₁ g₂ hz1)
    | succ k ih =>
      exact (ih (by omega)).trans (hstep_rep k ht)
  have hall : ∀ w : G, w ∉ X →
      ((cayleyMultigraph G g₁ g₂).deleteVerts X).Reachable (rep 0) w := by
    intro w hwX
    set t := (π w).val
    have ht : t < d := (π w).val_lt
    have hpunc_t := (punctured_fiber_reachable (g₂ := g₂) π hπ1 hm hord hfiber
      (hπ_anchor t) (huniq_anchor t ht)).2
    exact (hrep_chain t ht).trans (hpunc_t w hwX (ZMod.natCast_zmod_val (π w)).symm)
  exact (hall u hu).symm.trans (hall v hv)

private lemma cayley_isLooplessThreeConn_of_fiber_cycles {G : Type*} [AddCommGroup G] [Finite G]
    {d m : ℕ} [NeZero d] {g₁ g₂ : G} (π : G →+ ZMod d)
    (hd : 2 ≤ d) (hm : 3 ≤ m) (hπ1 : π g₁ = 0) (hπ2 : π g₂ = 1)
    (hord : ∀ k : ℕ, 1 ≤ k → k < m → k • g₁ ≠ 0)
    (hfiber : ∀ x y : G, π x = π y → ∃ k : ℕ, k < m ∧ y = x + k • g₁) :
    (cayleyMultigraph G g₁ g₂).IsLooplessThreeConn := by
  cases nonempty_fintype G
  have : Fact (1 < d) := ⟨hd⟩
  have h10 : (1 : ZMod d) ≠ 0 := one_ne_zero
  have hg₁ : g₁ ≠ 0 := by simpa using hord 1 le_rfl (by omega)
  have hg₂ : g₂ ≠ 0 := fun h0 ↦ h10 (by rw [← hπ2, h0, map_zero])
  have hcard : 4 ≤ Fintype.card G := by
    let f : Fin 4 → G := ![0, g₁, g₂, g₁ + g₂]
    have hinj : Function.Injective f := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · rfl
      · exact False.elim (hg₁ hij.symm)
      · exact False.elim (h10 (by simpa [f, hπ2] using (congrArg π hij).symm))
      · exact False.elim (h10 (by simpa [f, hπ1, hπ2] using (congrArg π hij).symm))
      · exact False.elim (hg₁ hij)
      · rfl
      · exact False.elim (h10 (by simpa [f, hπ1, hπ2] using (congrArg π hij).symm))
      · exact False.elim (hg₂ (by simpa [f] using hij))
      · exact False.elim (h10 (by simpa [f, hπ2] using congrArg π hij))
      · exact False.elim (h10 (by simpa [f, hπ1, hπ2] using congrArg π hij))
      · rfl
      · exact False.elim (hg₁ (by simpa [f] using hij.symm))
      · exact False.elim (h10 (by simpa [f, hπ1, hπ2] using congrArg π hij))
      · exact False.elim (hg₂ (by simpa [f] using hij.symm))
      · exact False.elim (hg₁ (by simpa [f] using hij))
      · rfl
    simpa using Fintype.card_le_of_injective f hinj
  refine cayley_isLooplessThreeConn_of_delete_zero_pair hg₁ hg₂ hcard fun q _hq0 u v hu hv ↦ ?_
  by_cases hπq : π q = 0
  · exact fiber_cycles_reachable_of_proj_eq_zero π hd hm hπ1 hπ2 hord hfiber hπq hu hv
  · exact fiber_cycles_reachable_of_proj_ne_zero π hm hπ1 hπ2 hord hfiber hπq hu hv

/-! ### 4. General Cyclic Cayley Multigraphs $(\mathbb{Z}/n\mathbb{Z}, \bar{a}, \bar{b})$ -/

private lemma cayley_ZMod_isLooplessThreeConn_of_three_le_div {n a b : ℕ} [NeZero n] (hn : 4 ≤ n)
    (hgcd : Nat.gcd (Nat.gcd a b) n = 1) (hb0 : (b : ZMod n) ≠ 0)
    (hab_ne : (a : ZMod n) ≠ (b : ZMod n)) (hab_sum : (a : ZMod n) ≠ -(b : ZMod n))
    (hm : 3 ≤ n / Nat.gcd a n) :
    (cayleyMultigraph (ZMod n) (a : ZMod n) (b : ZMod n)).IsLooplessThreeConn := by
  set d := Nat.gcd a n
  set m := n / d
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right a (by omega)
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hd_pos) with hd1 | hd2
  · have hcop : Nat.Coprime a n := hd1.symm
    let u : (ZMod n)ˣ := ZMod.unitOfCoprime a hcop
    have hu_coe : (u : ZMod n) = (a : ZMod n) := ZMod.coe_unitOfCoprime a hcop
    let z : ZMod n := (↑u⁻¹ : ZMod n) * (b : ZMod n)
    set α := z.val
    have hα_cast : (α : ZMod n) = z := ZMod.natCast_zmod_val z
    have hα_lt : α < n := z.val_lt
    have huz : (u : ZMod n) * z = (b : ZMod n) := by simp [z]
    have hα_ne0 : α ≠ 0 := by
      intro h0
      have hz0 : z = 0 := by rw [← hα_cast, h0, Nat.cast_zero]
      exact hb0 (by rw [← huz, hz0, mul_zero])
    have hα_ne1 : α ≠ 1 := by
      intro h1
      have hz1 : z = 1 := by rw [← hα_cast, h1, Nat.cast_one]
      exact hab_ne (by rw [← huz, hz1, mul_one, hu_coe])
    have hα_ne_last : α ≠ n - 1 := by
      intro hlast
      have hz_neg1 : z = -1 := by
        have hnat : α + 1 = n := by omega
        have hadd : (α : ZMod n) + 1 = 0 := by
          calc
            (α : ZMod n) + 1 = ((α + 1 : ℕ) : ZMod n) := by simp
            _ = (n : ZMod n) := by rw [hnat]
            _ = 0 := ZMod.natCast_self n
        rw [← hα_cast]
        exact eq_neg_of_add_eq_zero_left hadd
      have hb_neg : (b : ZMod n) = -(a : ZMod n) := by
        rw [← huz, hz_neg1, mul_neg, mul_one, hu_coe]
      exact hab_sum (by rw [hb_neg, neg_neg])
    let φ : ZMod n ≃+ ZMod n :=
      { toFun := fun x ↦ (↑u⁻¹ : ZMod n) * x
        invFun := fun y ↦ (u : ZMod n) * y
        left_inv := fun x ↦ by simp [← mul_assoc]
        right_inv := fun y ↦ by simp [← mul_assoc]
        map_add' := fun x y ↦ mul_add _ x y }
    have hφa : φ (a : ZMod n) = 1 := by simp [φ, ← hu_coe]
    have hφb : φ (b : ZMod n) = (α : ZMod n) := by simp [φ, hα_cast, z]
    exact cayley_isLooplessThreeConn_of_addEquiv φ hφa hφb
      (cayley_ZMod_isLooplessThreeConn_one (by omega) (by omega))
  · have : NeZero d := ⟨by omega⟩
    have : NeZero m := ⟨by omega⟩
    have hd_dvd_a : d ∣ a := Nat.gcd_dvd_left a n
    have hd_dvd_n : d ∣ n := Nat.gcd_dvd_right a n
    have hdm : d * m = n := Nat.mul_div_cancel' hd_dvd_n
    set a₀ := a / d
    have hda₀ : d * a₀ = a := Nat.mul_div_cancel' hd_dvd_a
    have hcop_am : Nat.Coprime a₀ m := by
      rw [Nat.Coprime, show a₀ = a / d from rfl, show m = n / d from rfl,
        Nat.gcd_div hd_dvd_a hd_dvd_n, Nat.div_self hd_pos]
    have hcop_bd : Nat.Coprime b d := by
      rw [Nat.Coprime, show d = Nat.gcd a n from rfl, ← Nat.gcd_assoc, Nat.gcd_comm b a, hgcd]
    let ub : (ZMod d)ˣ := ZMod.unitOfCoprime b hcop_bd
    have hub_coe : (ub : ZMod d) = (b : ZMod d) := ZMod.coe_unitOfCoprime b hcop_bd
    let π₀ : ZMod n →+* ZMod d := ZMod.castHom hd_dvd_n (ZMod d)
    let π : ZMod n →+ ZMod d :=
      { toFun := fun x ↦ (↑ub⁻¹ : ZMod d) * π₀ x
        map_zero' := by simp
        map_add' := fun x y ↦ by simp [map_add, mul_add] }
    have hπ1 : π (a : ZMod n) = 0 := by
      have ha_d : π₀ (a : ZMod n) = 0 := by
        rw [map_natCast]
        exact (ZMod.natCast_eq_zero_iff a d).mpr hd_dvd_a
      change (↑ub⁻¹ : ZMod d) * π₀ (a : ZMod n) = 0
      rw [ha_d, mul_zero]
    have hπ2 : π (b : ZMod n) = 1 := by
      change (↑ub⁻¹ : ZMod d) * π₀ (b : ZMod n) = 1
      rw [map_natCast, ← hub_coe, Units.inv_mul]
    have hord : ∀ k : ℕ, 1 ≤ k → k < m → k • (a : ZMod n) ≠ 0 := by
      intro k hk1 hk2 hk0
      have hcast : ((k * a : ℕ) : ZMod n) = 0 := by simpa [nsmul_eq_mul] using hk0
      have hdvd : n ∣ k * a := (ZMod.natCast_eq_zero_iff (k * a) n).mp hcast
      rw [← hdm, ← hda₀, show k * (d * a₀) = d * (k * a₀) by ring] at hdvd
      have hmdvd_ka : m ∣ k * a₀ := Nat.dvd_of_mul_dvd_mul_left hd_pos hdvd
      have hmdvd_k : m ∣ k := hcop_am.symm.dvd_of_dvd_mul_right hmdvd_ka
      have hle : m ≤ k := Nat.le_of_dvd (by omega) hmdvd_k
      omega
    have hfiber : ∀ x y : ZMod n, π x = π y → ∃ k : ℕ, k < m ∧ y = x + k • (a : ZMod n) := by
      intro x y hxy
      have hπ₀_sub : π₀ (y - x) = 0 := by
        have hmul : (ub : ZMod d) * π (y - x) = 0 := by
          rw [map_sub, sub_eq_zero.mpr hxy.symm, mul_zero]
        simpa [π, ← mul_assoc] using hmul
      set w := y - x
      have hw_cast : ((w.val : ℕ) : ZMod d) = 0 := by
        have h1 : π₀ ((w.val : ℕ) : ZMod n) = 0 := by simpa using hπ₀_sub
        rwa [map_natCast] at h1
      obtain ⟨q, hq⟩ := (ZMod.natCast_eq_zero_iff w.val d).mp hw_cast
      let va : (ZMod m)ˣ := ZMod.unitOfCoprime a₀ hcop_am
      have hva_coe : (va : ZMod m) = (a₀ : ZMod m) := ZMod.coe_unitOfCoprime a₀ hcop_am
      let km : ZMod m := (↑va⁻¹ : ZMod m) * (q : ZMod m)
      set k := km.val
      refine ⟨k, km.val_lt, ?_⟩
      have hkm : ((k : ZMod m) * (a₀ : ZMod m)) = (q : ZMod m) := by
        rw [ZMod.natCast_zmod_val km, show km = (↑va⁻¹ : ZMod m) * (q : ZMod m) from rfl,
          ← hva_coe, mul_right_comm, Units.inv_mul, one_mul]
      have hmod_m : (((k : ℤ) * (a₀ : ℤ) - (q : ℤ) : ℤ) : ZMod m) = 0 := by
        simpa [sub_eq_zero] using hkm
      obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp hmod_m
      have hdvd_n : (n : ℤ) ∣ ((k : ℤ) * (a : ℤ) - (w.val : ℤ)) := by
        refine ⟨t, ?_⟩
        have hdm_z : (n : ℤ) = (d : ℤ) * (m : ℤ) := by exact_mod_cast hdm.symm
        have hda_z : (a : ℤ) = (d : ℤ) * (a₀ : ℤ) := by exact_mod_cast hda₀.symm
        have hdw_z : (w.val : ℤ) = (d : ℤ) * (q : ℤ) := by exact_mod_cast hq
        rw [hdm_z, hda_z, hdw_z]
        calc
          (k : ℤ) * ((d : ℤ) * (a₀ : ℤ)) - (d : ℤ) * (q : ℤ) =
              (d : ℤ) * ((k : ℤ) * (a₀ : ℤ) - (q : ℤ)) := by ring
          _ = (d : ℤ) * ((m : ℤ) * t) := by rw [ht]
          _ = (d : ℤ) * (m : ℤ) * t := by ring
      have hzero_n : (((k : ℤ) * (a : ℤ) - (w.val : ℤ) : ℤ) : ZMod n) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mpr hdvd_n
      have hk_eq_w : k • (a : ZMod n) = w := by
        have hsub0 : (k : ZMod n) * (a : ZMod n) - ((w.val : ℕ) : ZMod n) = 0 := by
          simpa using hzero_n
        rw [nsmul_eq_mul, sub_eq_zero.mp hsub0, ZMod.natCast_zmod_val]
      rw [hk_eq_w, show w = y - x from rfl, add_sub_cancel]
    exact cayley_isLooplessThreeConn_of_fiber_cycles π hd2 hm hπ1 hπ2 hord hfiber

private lemma zmod_eq_half_of_div_eq_two {n a : ℕ} (ha0 : (a : ZMod n) ≠ 0)
    (hdiv : n / Nat.gcd a n = 2) :
    n = 2 * Nat.gcd a n ∧ (a : ZMod n) = (Nat.gcd a n : ZMod n) := by
  have hd_dvd_n : Nat.gcd a n ∣ n := Nat.gcd_dvd_right a n
  have hmul : Nat.gcd a n * (n / Nat.gcd a n) = n := Nat.mul_div_cancel' hd_dvd_n
  rw [hdiv] at hmul
  have hn_eq : n = 2 * Nat.gcd a n := by omega
  obtain ⟨q, hq⟩ := Nat.gcd_dvd_left a n
  have hq_odd : q % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one q with h0 | h1
    · exfalso
      obtain ⟨r, hr⟩ := Nat.dvd_of_mod_eq_zero h0
      have hdvd : n ∣ a := ⟨r, by
        calc
          a = Nat.gcd a n * q := hq
          _ = Nat.gcd a n * (2 * r) := by rw [hr]
          _ = (2 * Nat.gcd a n) * r := by ring
          _ = n * r := by rw [← hn_eq]⟩
      exact ha0 ((ZMod.natCast_eq_zero_iff a n).mpr hdvd)
    · exact h1
  set s := q / 2
  have hq_decomp : q = 2 * s + 1 := by omega
  have ha_decomp : a = n * s + Nat.gcd a n := by
    calc
      a = Nat.gcd a n * q := hq
      _ = Nat.gcd a n * (2 * s + 1) := by rw [hq_decomp]
      _ = (2 * Nat.gcd a n) * s + Nat.gcd a n := by ring
      _ = n * s + Nat.gcd a n := by rw [← hn_eq]
  refine ⟨hn_eq, ?_⟩
  conv_lhs => rw [ha_decomp]
  rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]

/-- For $n \ge 4$ and $\gcd(a, b, n) = 1$ with $\bar{a} \ne 0$, $\bar{b} \ne 0$,
$\bar{a} \ne \bar{b}$, and $\bar{a} \ne -\bar{b}$ in $\mathbb{Z}/n\mathbb{Z}$, the cyclic Cayley
multigraph $(\mathbb{Z}/n\mathbb{Z}, \bar{a}, \bar{b})$ is loopless and $3$-vertex-connected. -/
theorem cayley_ZMod_isLooplessThreeConn_general {n a b : ℕ} [NeZero n] (hn : 4 ≤ n)
    (hgcd : Nat.gcd (Nat.gcd a b) n = 1) (ha0 : (a : ZMod n) ≠ 0) (hb0 : (b : ZMod n) ≠ 0)
    (hab_ne : (a : ZMod n) ≠ (b : ZMod n)) (hab_sum : (a : ZMod n) ≠ -(b : ZMod n)) :
    (cayleyMultigraph (ZMod n) (a : ZMod n) (b : ZMod n)).IsLooplessThreeConn := by
  rcases le_or_gt 3 (n / Nat.gcd a n) with hma | hma_lt
  · exact cayley_ZMod_isLooplessThreeConn_of_three_le_div hn hgcd hb0 hab_ne hab_sum hma
  · rcases le_or_gt 3 (n / Nat.gcd b n) with hmb | hmb_lt
    · have hgcd' : Nat.gcd (Nat.gcd b a) n = 1 := by rwa [Nat.gcd_comm b a]
      have hab_sum' : (b : ZMod n) ≠ -(a : ZMod n) := fun h ↦ hab_sum (by rw [h, neg_neg])
      exact cayley_isLooplessThreeConn_swap
        (cayley_ZMod_isLooplessThreeConn_of_three_le_div hn hgcd' ha0 hab_ne.symm hab_sum' hmb)
    · exfalso
      have hda_le : Nat.gcd a n ≤ n := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right a n)
      have hda_pos : 0 < Nat.gcd a n := Nat.gcd_pos_of_pos_right a (by omega)
      have hda_ne : Nat.gcd a n ≠ n := fun h ↦
        ha0 ((ZMod.natCast_eq_zero_iff a n).mpr (h ▸ Nat.gcd_dvd_left a n))
      have hdiv_a : n / Nat.gcd a n = 2 := by
        have h1 : 1 ≤ n / Nat.gcd a n := Nat.div_pos hda_le hda_pos
        have hne1 : n / Nat.gcd a n ≠ 1 := by
          intro h1eq
          have hmul := Nat.mul_div_cancel' (Nat.gcd_dvd_right a n)
          rw [h1eq, mul_one] at hmul
          exact hda_ne hmul
        omega
      have hdb_le : Nat.gcd b n ≤ n := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right b n)
      have hdb_pos : 0 < Nat.gcd b n := Nat.gcd_pos_of_pos_right b (by omega)
      have hdb_ne : Nat.gcd b n ≠ n := fun h ↦
        hb0 ((ZMod.natCast_eq_zero_iff b n).mpr (h ▸ Nat.gcd_dvd_left b n))
      have hdiv_b : n / Nat.gcd b n = 2 := by
        have h1 : 1 ≤ n / Nat.gcd b n := Nat.div_pos hdb_le hdb_pos
        have hne1 : n / Nat.gcd b n ≠ 1 := by
          intro h1eq
          have hmul := Nat.mul_div_cancel' (Nat.gcd_dvd_right b n)
          rw [h1eq, mul_one] at hmul
          exact hdb_ne hmul
        omega
      obtain ⟨hna, ha_eq⟩ := zmod_eq_half_of_div_eq_two ha0 hdiv_a
      obtain ⟨hnb, hb_eq⟩ := zmod_eq_half_of_div_eq_two hb0 hdiv_b
      have hd_eq : Nat.gcd a n = Nat.gcd b n := by omega
      exact hab_ne (ha_eq.trans (hd_eq ▸ hb_eq.symm))

private lemma not_isLooplessThreeConn_cayley_neg {G : Type*} [AddCommGroup G] (g : G) :
    ¬ (cayleyMultigraph G g (-g)).IsLooplessThreeConn := by
  intro h3
  have hloop := (cayleyMultigraph_loopless_iff g (-g)).mp h3.loopless
  have hcard := h3.four_le_ncard_vertexSet
  rw [vertexSet_cayleyMultigraph] at hcard
  have hS_le : ({0, g, -g} : Set G).ncard ≤ 3 := by
    calc
      ({0, g, -g} : Set G).ncard ≤ ({g, -g} : Set G).ncard + 1 := Set.ncard_insert_le 0 _
      _ ≤ ({-g} : Set G).ncard + 1 + 1 := by gcongr; exact Set.ncard_insert_le g _
      _ = 3 := by simp
  have hex : ∃ v : G, v ∉ ({0, g, -g} : Set G) := by
    by_contra hall
    push Not at hall
    have hEq : ({0, g, -g} : Set G) = Set.univ := Set.eq_univ_of_forall hall
    rw [hEq] at hS_le
    omega
  obtain ⟨v, hv⟩ := hex
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hv
  set X : Set G := {g, -g}
  have hX_lt : X.encard < (3 : ℕ) := by
    have hle : X.encard ≤ 2 :=
      (Set.encard_insert_le {-g} g).trans (by rw [Set.encard_singleton]; decide)
    exact hle.trans_lt (by decide)
  have h0X : (0 : G) ∉ X := by simp [X, hloop.1.symm, hloop.2.symm]
  have hvX : v ∉ X := by simp [X, hv.2.1, hv.2.2]
  have hr := (Graph.isVertexReachable_iff.mp
    (h3.isVertexConnected_three.isVertexReachable
      ⟨0, mem_vertexSet_cayley g (-g) 0⟩ ⟨v, mem_vertexSet_cayley g (-g) v⟩))
    hX_lt h0X hvX
  rcases Graph.reachable_def.mp hr with ⟨h0V, ⟨p⟩⟩
  cases p with
  | nil => exact hv.1 rfl
  | @cons u w z e he q =>
    rw [Graph.deleteVerts_isLink] at he
    have hadj : (cayleyMultigraph G g (-g)).Adj 0 w := ⟨e, he.1⟩
    rw [cayleyMultigraph_adj_iff] at hadj
    rcases hadj with rfl | rfl | rfl | rfl <;> simp [X] at he

/-- Whenever $\bar{a} = -\bar{b}$ in $\mathbb{Z}/n\mathbb{Z}$, the Cayley multigraph
$(\mathbb{Z}/n\mathbb{Z}, \bar{a}, \bar{b})$ has simple-graph degree at most $2$ and is therefore
not $3$-vertex-connected. -/
theorem cayley_ZMod_not_isLooplessThreeConn_of_add_eq_zero {n a b : ℕ}
    (hsum : (a : ZMod n) = -(b : ZMod n)) :
    ¬ (cayleyMultigraph (ZMod n) (a : ZMod n) (b : ZMod n)).IsLooplessThreeConn := by
  intro h3
  have hswap := cayley_isLooplessThreeConn_swap h3
  rw [hsum] at hswap
  exact not_isLooplessThreeConn_cayley_neg (b : ZMod n) hswap

/-- For $(n, a, b) = (5, 2, 3)$, one has $1 \le 2 < 3 \le 5 - 2$ and $\gcd(2, 3, 5) = 1$, yet
$(\mathbb{Z}/5\mathbb{Z}, \bar{2}, \bar{3})$ is a doubled $5$-cycle and is not
$3$-vertex-connected because $\bar{2} = -\bar{3}$ in $\mathbb{Z}/5\mathbb{Z}$. -/
theorem not_isLooplessThreeConn_cayley_ZMod5_2_3 :
    ¬ (cayleyMultigraph (ZMod 5) (2 : ZMod 5) (3 : ZMod 5)).IsLooplessThreeConn :=
  cayley_ZMod_not_isLooplessThreeConn_of_add_eq_zero (by decide)

/-! ### 5. Periodic 2D Surface Code Torus Multigraphs -/

private lemma prod_ZMod_isLooplessThreeConn {M K : ℕ} [NeZero M] [NeZero K]
    (hM : 3 ≤ M) (hK : 3 ≤ K) (s : ZMod M) :
    (cayleyMultigraph (ZMod M × ZMod K) ((1 : ZMod M), (0 : ZMod K))
      (s, (1 : ZMod K))).IsLooplessThreeConn := by
  let π : ZMod M × ZMod K →+ ZMod K := AddMonoidHom.snd (ZMod M) (ZMod K)
  have hord : ∀ k : ℕ, 1 ≤ k → k < M → k • ((1 : ZMod M), (0 : ZMod K)) ≠ 0 := by
    intro k hk1 hk2 h0
    have hk_fst : (k : ZMod M) = 0 := by simpa using congrArg Prod.fst h0
    have hv := congrArg ZMod.val hk_fst
    rw [ZMod.val_natCast_of_lt hk2, ZMod.val_zero] at hv
    omega
  have hfiber : ∀ x y : ZMod M × ZMod K, π x = π y →
      ∃ k : ℕ, k < M ∧ y = x + k • ((1 : ZMod M), (0 : ZMod K)) := by
    intro x y hxy
    set δ : ZMod M := y.1 - x.1
    refine ⟨δ.val, δ.val_lt, ?_⟩
    ext
    · simp [δ]
    · simpa [π] using hxy.symm
  exact cayley_isLooplessThreeConn_of_fiber_cycles π (by omega) hM rfl rfl hord hfiber

private def bd07EvenSpanQuotEquiv (r : ℕ) [NeZero r] [NeZero (2 * r)] :
    ((Fin 2 → ℤ) ⧸ latticeSpan (vec2 r r) (vec2 (2 * r) 0)) ≃+ ZMod (2 * r) × ZMod r :=
  let L := latticeSpan (vec2 r r) (vec2 (2 * r) 0)
  let f₀ : (Fin 2 → ℤ) →+ ZMod (2 * r) × ZMod r :=
    { toFun := fun w ↦ (((w 0 - w 1 : ℤ) : ZMod (2 * r)), (w 1 : ZMod r))
      map_zero' := by simp
      map_add' := fun u v ↦ by
        ext
        · simp only [Pi.add_apply, Prod.fst_add]; push_cast; ring
        · simp }
  have hker : ∀ w ∈ L, f₀ w = 0 := by
    intro w hw
    rw [mem_latticeSpan_iff] at hw
    rcases hw with ⟨x, y, rfl⟩
    simp only [f₀, AddMonoidHom.coe_mk, ZeroHom.coe_mk, vec2_zsmul, vec2_add,
      vec2_zero_idx, vec2_one_idx, mul_zero, add_zero]
    ext
    · have hsub : x * (r : ℤ) + y * (2 * (r : ℤ)) - x * (r : ℤ) =
          ((2 * r : ℕ) : ℤ) * y := by push_cast; ring
      rw [hsub]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 * r)).mpr ⟨y, rfl⟩
    · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ r).mpr ⟨x, mul_comm _ _⟩
  let f : ((Fin 2 → ℤ) ⧸ L) →+ ZMod (2 * r) × ZMod r := QuotientAddGroup.lift L f₀ hker
  let g : ZMod (2 * r) × ZMod r → (Fin 2 → ℤ) ⧸ L :=
    fun p ↦ (vec2 ((p.1.val : ℤ) + (p.2.val : ℤ)) (p.2.val : ℤ) : (Fin 2 → ℤ) ⧸ L)
  { f with
    invFun := g
    left_inv := fun q ↦ by
      refine QuotientAddGroup.induction_on q fun w ↦ ?_
      apply QuotientAddGroup.eq.mpr
      rw [mem_latticeSpan_iff]
      set u : ZMod (2 * r) := ((w 0 - w 1 : ℤ) : ZMod (2 * r))
      set v : ZMod r := (w 1 : ZMod r)
      have hv_zero : ((w 1 - (v.val : ℤ) : ℤ) : ZMod r) = 0 := by simp [v]
      obtain ⟨x, hx⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ r).mp hv_zero
      have hu_zero : (((w 0 - w 1) - (u.val : ℤ) : ℤ) : ZMod (2 * r)) = 0 := by simp [u]
      obtain ⟨y, hy⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 * r)).mp hu_zero
      have hfu : (f.toFun (QuotientAddGroup.mk w)).1 = u :=
        congrArg Prod.fst (QuotientAddGroup.lift_mk' L hker w)
      have hfv : (f.toFun (QuotientAddGroup.mk w)).2 = v :=
        congrArg Prod.snd (QuotientAddGroup.lift_mk' L hker w)
      refine ⟨x, y, ?_⟩
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, Pi.add_apply, Pi.neg_apply, vec2_zsmul, vec2_zero_idx]
        rw [hfu, hfv]
        push_cast at hy
        linarith
      · simp only [Fin.mk_one, Pi.add_apply, Pi.neg_apply, vec2_zsmul, vec2_one_idx,
          mul_zero, add_zero]
        rw [hfv]
        linarith
    right_inv := fun p ↦ Prod.ext
      (by
        change (((vec2 ((p.1.val : ℤ) + (p.2.val : ℤ)) (p.2.val : ℤ) 0 -
          vec2 ((p.1.val : ℤ) + (p.2.val : ℤ)) (p.2.val : ℤ) 1 : ℤ) : ZMod (2 * r)) = p.1)
        simp)
      (by
        change ((vec2 ((p.1.val : ℤ) + (p.2.val : ℤ)) (p.2.val : ℤ) 1 : ZMod r) = p.2)
        simp) }

@[simp]
private lemma bd07EvenSpanQuotEquiv_mk (r : ℕ) [NeZero r] [NeZero (2 * r)] (w : Fin 2 → ℤ) :
    bd07EvenSpanQuotEquiv r (QuotientAddGroup.mk w) =
      (((w 0 - w 1 : ℤ) : ZMod (2 * r)), (w 1 : ZMod r)) := rfl

private lemma bd07EvenSpan_three_connected {r : ℕ} (hr : 3 ≤ r) :
    (cayleyMultigraph ((Fin 2 → ℤ) ⧸ latticeSpan (vec2 r r) (vec2 (2 * r) 0))
      (QuotientAddGroup.mk (vec2 1 0)) (QuotientAddGroup.mk (vec2 0 1))).IsLooplessThreeConn := by
  have : NeZero r := ⟨by omega⟩
  have : NeZero (2 * r) := ⟨by omega⟩
  let φ := bd07EvenSpanQuotEquiv r
  have hφ1 : φ (QuotientAddGroup.mk (vec2 1 0)) = ((1 : ZMod (2 * r)), (0 : ZMod r)) := by
    simp [φ]
  have hφ2 : φ (QuotientAddGroup.mk (vec2 0 1)) = ((-1 : ZMod (2 * r)), (1 : ZMod r)) := by
    simp [φ]
  exact cayley_isLooplessThreeConn_of_addEquiv φ hφ1 hφ2
    (prod_ZMod_isLooplessThreeConn (by omega) hr (-1))

private def kitaevSpanQuotEquiv (n : ℕ) [NeZero n] :
    ((Fin 2 → ℤ) ⧸ latticeSpan (vec2 n 0) (vec2 0 n)) ≃+ ZMod n × ZMod n :=
  let L := latticeSpan (vec2 n 0) (vec2 0 n)
  let f₀ : (Fin 2 → ℤ) →+ ZMod n × ZMod n :=
    { toFun := fun w ↦ ((w 0 : ZMod n), (w 1 : ZMod n))
      map_zero' := by simp
      map_add' := fun u v ↦ by ext <;> simp }
  have hker : ∀ w ∈ L, f₀ w = 0 := by
    intro w hw
    rw [mem_latticeSpan_iff] at hw
    rcases hw with ⟨x, y, rfl⟩
    simp only [f₀, AddMonoidHom.coe_mk, ZeroHom.coe_mk, vec2_zsmul, vec2_add,
      vec2_zero_idx, vec2_one_idx, mul_zero, add_zero, zero_add]
    ext
    · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mpr ⟨x, mul_comm _ _⟩
    · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mpr ⟨y, mul_comm _ _⟩
  let f : ((Fin 2 → ℤ) ⧸ L) →+ ZMod n × ZMod n := QuotientAddGroup.lift L f₀ hker
  let g : ZMod n × ZMod n → (Fin 2 → ℤ) ⧸ L :=
    fun p ↦ (vec2 (p.1.val : ℤ) (p.2.val : ℤ) : (Fin 2 → ℤ) ⧸ L)
  { f with
    invFun := g
    left_inv := fun q ↦ by
      refine QuotientAddGroup.induction_on q fun w ↦ ?_
      apply QuotientAddGroup.eq.mpr
      rw [mem_latticeSpan_iff]
      set u : ZMod n := (w 0 : ZMod n)
      set v : ZMod n := (w 1 : ZMod n)
      have hu_zero : ((w 0 - (u.val : ℤ) : ℤ) : ZMod n) = 0 := by simp [u]
      obtain ⟨x, hx⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mp hu_zero
      have hv_zero : ((w 1 - (v.val : ℤ) : ℤ) : ZMod n) = 0 := by simp [v]
      obtain ⟨y, hy⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mp hv_zero
      have hfu : (f.toFun (QuotientAddGroup.mk w)).1 = u :=
        congrArg Prod.fst (QuotientAddGroup.lift_mk' L hker w)
      have hfv : (f.toFun (QuotientAddGroup.mk w)).2 = v :=
        congrArg Prod.snd (QuotientAddGroup.lift_mk' L hker w)
      refine ⟨x, y, ?_⟩
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, Pi.add_apply, Pi.neg_apply, vec2_zsmul, vec2_zero_idx,
          mul_zero, add_zero]
        rw [hfu]
        linarith
      · simp only [Fin.mk_one, Pi.add_apply, Pi.neg_apply, vec2_zsmul, vec2_one_idx,
          mul_zero, zero_add]
        rw [hfv]
        linarith
    right_inv := fun p ↦ Prod.ext
      (by change ((vec2 (p.1.val : ℤ) (p.2.val : ℤ) 0 : ZMod n) = p.1); simp)
      (by change ((vec2 (p.1.val : ℤ) (p.2.val : ℤ) 1 : ZMod n) = p.2); simp) }

@[simp]
private lemma kitaevSpanQuotEquiv_mk (n : ℕ) [NeZero n] (w : Fin 2 → ℤ) :
    kitaevSpanQuotEquiv n (QuotientAddGroup.mk w) = ((w 0 : ZMod n), (w 1 : ZMod n)) := rfl

private lemma kitaevSpan_three_connected {n : ℕ} (hn : 3 ≤ n) :
    (cayleyMultigraph ((Fin 2 → ℤ) ⧸ latticeSpan (vec2 n 0) (vec2 0 n))
      (QuotientAddGroup.mk (vec2 1 0)) (QuotientAddGroup.mk (vec2 0 1))).IsLooplessThreeConn := by
  have : NeZero n := ⟨by omega⟩
  let φ := kitaevSpanQuotEquiv n
  have hφ1 : φ (QuotientAddGroup.mk (vec2 1 0)) = ((1 : ZMod n), (0 : ZMod n)) := by
    simp [φ]
  have hφ2 : φ (QuotientAddGroup.mk (vec2 0 1)) = ((0 : ZMod n), (1 : ZMod n)) := by
    simp [φ]
  exact cayley_isLooplessThreeConn_of_addEquiv φ hφ1 hφ2
    (prod_ZMod_isLooplessThreeConn hn hn 0)

/-- For $r \ge 3$, the periodic 2D surface-code Cayley multigraph
$(\mathbb{Z}^2 / \Lambda, e_1 \bmod \Lambda, e_2 \bmod \Lambda)$ on the even-distance
Bombin–Delgado lattice $\Lambda = \mathbb{Z}(r, r) \oplus \mathbb{Z}(r, -r)$ is loopless and
$3$-vertex-connected. -/
theorem lemma_2D_surface_pair_three_connected {r : ℕ} (hr : 3 ≤ r) :
    (torusCayleyGraph (bd07EvenLattice r)).IsLooplessThreeConn := by
  rw [bd07EvenLattice_eq_alt, torusCayleyGraph_def, torusGen1_def, torusGen2_def,
    bd07EvenLatticeAlt_def]
  exact bd07EvenSpan_three_connected hr

/-- For $r \ge 3$, the periodic 2D surface-code Cayley multigraph
$(\mathbb{Z}^2 / \Lambda, e_1 \bmod \Lambda, e_2 \bmod \Lambda)$ on the upper-triangular
even-distance Bombin–Delgado lattice $\Lambda = \mathbb{Z}(r, r) \oplus \mathbb{Z}(2r, 0)$ is
loopless and $3$-vertex-connected. -/
theorem lemma_2D_surface_pair_alt_three_connected {r : ℕ} (hr : 3 ≤ r) :
    (torusCayleyGraph (bd07EvenLatticeAlt r)).IsLooplessThreeConn := by
  rw [torusCayleyGraph_def, torusGen1_def, torusGen2_def, bd07EvenLatticeAlt_def]
  exact bd07EvenSpan_three_connected hr

/-- For $n \ge 3$, the periodic 2D surface-code Cayley multigraph
$(\mathbb{Z}^2 / \Lambda, e_1 \bmod \Lambda, e_2 \bmod \Lambda)$ on the standard Kitaev lattice
$\Lambda = \mathbb{Z}(n, 0) \oplus \mathbb{Z}(0, n)$ is loopless and $3$-vertex-connected. -/
theorem lemma_kita_standard_three_connected {n : ℕ} (hn : 3 ≤ n) :
    (torusCayleyGraph (kitaevLattice n)).IsLooplessThreeConn := by
  rw [torusCayleyGraph_def, torusGen1_def, torusGen2_def, kitaevLattice_def]
  exact kitaevSpan_three_connected hn

end

end Papers.arxiv_2507_21237
