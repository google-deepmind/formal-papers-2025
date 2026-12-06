module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hartosh Singh Bal, "Perfecting the Line
   Graph", arXiv:2507.23231, https://arxiv.org/abs/2507.23231. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.LineGraph.Krausz
public import Papers.arxiv_2507_23231.Defs

/-!
# Connectivity, Regularity, and Quotient Structure of Edge-Stage Lifts

This module formalizes the structural theorems of Sections 2.1, 2.2, and 3 (opening) of
*Perfecting the Line Graph* (`arXiv:2507.23231`):
- **Theorem 1 (`thm:linegraph-connectivity`)**: $L(H)$ is connected iff $H^\ast$ (obtained by
  deleting isolated vertices) is connected.
- **Corollary 1 (`cor:HL2-connectivity`)**: $\mathrm{HL}_2(G, \phi)$ is connected iff
  $B_{\mathrm{HL}}(G, \phi)^\ast$ is connected.
- **Theorem 2 (`thm:symmetric-connectedness`)**: for a connected graph $G$ with at least one edge,
  $\mathrm{HL}'_2(G)$ is connected if $G$ is not bipartite, and has exactly two connected
  components if $G$ is bipartite.
- **Theorem 3 (`thm:symmetric-regularity`)**: if $G$ is $d$-regular, then $\mathrm{HL}'_2(G)$ is
  $(2d - 2)$-regular.
- **Theorem 7 (`thm:quotient-is-linegraph`)**: the quotient of $\mathrm{HL}'_2(G)$ by the canonical
  involution $\iota(u, v) = (v, u)$ is isomorphic to the ordinary line graph $L(G)$.
-/

@[expose] public section

namespace Papers.arxiv_2507_23231

open SimpleGraph

/-! ### 1. Line-Graph Connectivity and Ordered-Lift Criterion (Theorem 1 & Corollary 1) -/

section LineGraphConnectivity

variable {V : Type*}

/-- The set of non-isolated vertices of `H : SimpleGraph V`. -/
def nonIsolatedSet (H : SimpleGraph V) : Set V :=
  {v : V | (H.neighborSet v).Nonempty}

@[simp]
theorem mem_nonIsolatedSet_iff (H : SimpleGraph V) (v : V) :
    v ∈ nonIsolatedSet H ↔ (H.neighborSet v).Nonempty :=
  Iff.rfl

/-- The graph $H^\ast$ obtained from `H` by deleting all isolated vertices. -/
def deleteIsolated (H : SimpleGraph V) : SimpleGraph (nonIsolatedSet H) :=
  H.induce (nonIsolatedSet H)

@[simp]
theorem deleteIsolated_adj_iff (H : SimpleGraph V) (x y : nonIsolatedSet H) :
    (deleteIsolated H).Adj x y ↔ H.Adj x.1 y.1 :=
  Iff.rfl

private lemma mem_nonIsolatedSet_of_mem_edge {H : SimpleGraph V} (e : H.edgeSet) {u : V}
    (hu : u ∈ (e : Sym2 V)) : u ∈ nonIsolatedSet H := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ a b =>
    rw [mem_edgeSet] at he
    rcases Sym2.mem_iff.mp hu with rfl | rfl
    · exact ⟨b, he⟩
    · exact ⟨a, he.symm⟩

private lemma deleteIsolated_reachable_of_same_edge {H : SimpleGraph V} (e : H.edgeSet)
    {u v : V} (hu : u ∈ (e : Sym2 V)) (hv : v ∈ (e : Sym2 V))
    (hu' : u ∈ nonIsolatedSet H) (hv' : v ∈ nonIsolatedSet H) :
    (deleteIsolated H).Reachable ⟨u, hu'⟩ ⟨v, hv'⟩ := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ a b =>
    rw [mem_edgeSet] at he
    rcases Sym2.mem_iff.mp hu with rfl | rfl <;> rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact Reachable.refl _
    · exact Adj.reachable he
    · exact Adj.reachable he.symm
    · exact Reachable.refl _

private lemma deleteIsolated_reachable_of_lineGraph_walk {H : SimpleGraph V}
    {e₁ e₂ : H.edgeSet} (p : H.lineGraph.Walk e₁ e₂) :
    ∀ {u v : V}, u ∈ (e₁ : Sym2 V) → v ∈ (e₂ : Sym2 V) →
      ∀ (hu' : u ∈ nonIsolatedSet H) (hv' : v ∈ nonIsolatedSet H),
      (deleteIsolated H).Reachable ⟨u, hu'⟩ ⟨v, hv'⟩ := by
  induction p with
  | nil =>
    intro u v hu hv hu' hv'
    exact deleteIsolated_reachable_of_same_edge _ hu hv hu' hv'
  | @cons ea eb _ hab _ ih =>
    intro u v hu hv hu' hv'
    obtain ⟨-, z, hza, hzb⟩ := lineGraph_adj_iff_exists.mp hab
    have hz' : z ∈ nonIsolatedSet H := mem_nonIsolatedSet_of_mem_edge ea hza
    exact (deleteIsolated_reachable_of_same_edge ea hu hza hu' hz').trans
      (ih hzb hv hz' hv')

private lemma lineGraph_reachable_of_share_vertex {H : SimpleGraph V} {e₁ e₂ : H.edgeSet}
    {u : V} (h₁ : u ∈ (e₁ : Sym2 V)) (h₂ : u ∈ (e₂ : Sym2 V)) :
    H.lineGraph.Reachable e₁ e₂ := by
  by_cases h : e₁ = e₂
  · exact h ▸ Reachable.refl e₁
  · exact (lineGraph_adj_iff_exists.mpr ⟨h, u, h₁, h₂⟩).reachable

private lemma lineGraph_reachable_of_deleteIsolated_walk {H : SimpleGraph V}
    {x y : nonIsolatedSet H} (p : (deleteIsolated H).Walk x y) :
    ∀ {e₁ e₂ : H.edgeSet}, x.1 ∈ (e₁ : Sym2 V) → y.1 ∈ (e₂ : Sym2 V) →
      H.lineGraph.Reachable e₁ e₂ := by
  induction p with
  | nil =>
    intro e₁ e₂ h₁ h₂
    exact lineGraph_reachable_of_share_vertex h₁ h₂
  | @cons a b _ hab _ ih =>
    intro e₁ e₂ h₁ h₂
    let g : H.edgeSet := ⟨s(a.1, b.1), hab⟩
    exact (lineGraph_reachable_of_share_vertex (e₂ := g) h₁ (Sym2.mem_mk_left a.1 b.1)).trans
      (ih (e₁ := g) (Sym2.mem_mk_right a.1 b.1) h₂)

/-- **Theorem 1 (`\label{thm:linegraph-connectivity}`, Line-graph connectivity)**:
For any simple graph `H`, its line graph `H.lineGraph` is connected if and only if the graph
`deleteIsolated H` ($H^\ast$, obtained by deleting all isolated vertices) is connected. -/
theorem lineGraph_connected_iff_deleteIsolated_connected (H : SimpleGraph V) :
    H.lineGraph.Connected ↔ (deleteIsolated H).Connected := by
  constructor
  · intro hL
    obtain ⟨⟨e₀, he₀⟩⟩ := hL.nonempty
    have hne : Nonempty (nonIsolatedSet H) := by
      induction e₀ using Sym2.ind with
      | _ a b => exact ⟨⟨a, b, he₀⟩⟩
    refine { preconnected := fun x y ↦ ?_, nonempty := hne }
    obtain ⟨w₁, hxw₁⟩ := x.2
    obtain ⟨w₂, hyw₂⟩ := y.2
    let e₁ : H.edgeSet := ⟨s(x.1, w₁), hxw₁⟩
    let e₂ : H.edgeSet := ⟨s(y.1, w₂), hyw₂⟩
    obtain ⟨p⟩ := hL.preconnected e₁ e₂
    exact deleteIsolated_reachable_of_lineGraph_walk p
      (Sym2.mem_mk_left x.1 w₁) (Sym2.mem_mk_left y.1 w₂) x.2 y.2
  · intro hD
    obtain ⟨⟨x₀, y₀, hxy₀⟩⟩ := hD.nonempty
    refine { preconnected := fun e₁ e₂ ↦ ?_, nonempty := ⟨⟨s(x₀, y₀), hxy₀⟩⟩ }
    rcases e₁ with ⟨s₁, hs₁⟩
    rcases e₂ with ⟨s₂, hs₂⟩
    induction s₁ using Sym2.ind with
    | _ u₁ v₁ =>
      induction s₂ using Sym2.ind with
      | _ u₂ v₂ =>
        have hu₁ : u₁ ∈ nonIsolatedSet H := ⟨v₁, hs₁⟩
        have hu₂ : u₂ ∈ nonIsolatedSet H := ⟨v₂, hs₂⟩
        obtain ⟨p⟩ := hD.preconnected ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩
        exact lineGraph_reachable_of_deleteIsolated_walk p
          (Sym2.mem_mk_left u₁ v₁) (Sym2.mem_mk_left u₂ v₂)

/-- **Corollary 1 (`\label{cor:HL2-connectivity}`, Connectivity criterion for the ordered lift)**:
For any graph `G` and labeling `φ : V → ℕ`, the ordered lift `orderedLift G φ = L(B_HL(G, φ))` is
connected if and only if `deleteIsolated (orderedBipartiteCover G φ)` is connected. -/
theorem orderedLift_connected_iff (G : SimpleGraph V) (φ : V → ℕ) :
    (orderedLift G φ).Connected ↔ (deleteIsolated (orderedBipartiteCover G φ)).Connected :=
  lineGraph_connected_iff_deleteIsolated_connected (orderedBipartiteCover G φ)

end LineGraphConnectivity

/-! ### 2. Connectedness of the Symmetric Lift `HL'₂(G)` (Theorem 2) -/

section SymmetricConnectedness

variable {V : Type*}

/-- Sheet-swap automorphism `.inl v ↔ .inr v` on `G.bipartiteDoubleCover`. -/
def doubleCoverSwapIso (G : SimpleGraph V) :
    G.bipartiteDoubleCover ≃g G.bipartiteDoubleCover where
  toEquiv := Equiv.sumComm V V
  map_rel_iff' := by
    intro x y
    cases x <;> cases y <;> simp

private lemma reachable_bipartiteDoubleCover_swap {G : SimpleGraph V} {x y : V ⊕ V}
    (h : G.bipartiteDoubleCover.Reachable x y) :
    G.bipartiteDoubleCover.Reachable (Equiv.sumComm V V x) (Equiv.sumComm V V y) := by
  obtain ⟨p⟩ := h
  exact ⟨p.map (doubleCoverSwapIso G).toHom⟩

private lemma reachable_bipartiteDoubleCover_of_walk {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) :
    (Even p.length → G.bipartiteDoubleCover.Reachable (.inl u) (.inl v) ∧
      G.bipartiteDoubleCover.Reachable (.inr u) (.inr v)) ∧
    (Odd p.length → G.bipartiteDoubleCover.Reachable (.inl u) (.inr v) ∧
      G.bipartiteDoubleCover.Reachable (.inr u) (.inl v)) := by
  induction p with
  | nil =>
    refine ⟨fun _ ↦ ⟨Reachable.refl _, Reachable.refl _⟩, fun hodd ↦ ?_⟩
    simp at hodd
  | @cons a b c hab q ih =>
    have h1 : G.bipartiteDoubleCover.Adj (.inl a) (.inr b) := hab
    have h2 : G.bipartiteDoubleCover.Adj (.inr a) (.inl b) := hab
    refine ⟨fun hev ↦ ?_, fun hodd ↦ ?_⟩
    · have hq : Odd q.length := by
        rw [Walk.length_cons, Nat.even_add_one, Nat.not_even_iff_odd] at hev
        exact hev
      exact ⟨h1.reachable.trans (ih.2 hq).2, h2.reachable.trans (ih.2 hq).1⟩
    · have hq : Even q.length := by
        rw [Walk.length_cons] at hodd
        obtain ⟨k, hk⟩ := hodd
        exact ⟨k, by omega⟩
      exact ⟨h1.reachable.trans (ih.1 hq).2, h2.reachable.trans (ih.1 hq).1⟩

theorem nonempty_neighborSet_of_connected_nonempty_edgeSet {G : SimpleGraph V}
    (hconn : G.Connected) (hne : G.edgeSet.Nonempty) (v : V) :
    (G.neighborSet v).Nonempty := by
  obtain ⟨e, he⟩ := hne
  induction e using Sym2.ind with
  | _ a b =>
    rw [mem_edgeSet] at he
    by_cases hva : v = a
    · exact ⟨b, hva ▸ he⟩
    · obtain ⟨p⟩ := hconn.preconnected v a
      cases p with
      | nil => exact False.elim (hva rfl)
      | @cons _ w _ hvw _ => exact ⟨w, hvw⟩

private lemma nonempty_neighborSet_bipartiteDoubleCover {G : SimpleGraph V}
    (hconn : G.Connected) (hne : G.edgeSet.Nonempty) (x : V ⊕ V) :
    (G.bipartiteDoubleCover.neighborSet x).Nonempty := by
  cases x with
  | inl v =>
    obtain ⟨w, hvw⟩ := nonempty_neighborSet_of_connected_nonempty_edgeSet hconn hne v
    exact ⟨.inr w, hvw⟩
  | inr v =>
    obtain ⟨w, hvw⟩ := nonempty_neighborSet_of_connected_nonempty_edgeSet hconn hne v
    exact ⟨.inl w, hvw⟩

private def deleteIsolatedIsoOfNoIsolated {W : Type*} (H : SimpleGraph W)
    (hno : ∀ w : W, (H.neighborSet w).Nonempty) :
    deleteIsolated H ≃g H where
  toEquiv :=
    { toFun := Subtype.val
      invFun := fun w ↦ ⟨w, hno w⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  map_rel_iff' := Iff.rfl

/-- **Theorem 2(1) (`\label{thm:symmetric-connectedness}`, non-bipartite case)**:
If `G` is connected, has at least one edge, and is not bipartite, then the symmetric lift
`symmetricLift G` ($\mathrm{HL}'_2(G)$) is connected. -/
theorem symmetricLift_connected_of_not_isBipartite {G : SimpleGraph V}
    (hconn : G.Connected) (hne : G.edgeSet.Nonempty) (hnbip : ¬ G.IsBipartite) :
    (symmetricLift G).Connected := by
  obtain ⟨u₀⟩ := hconn.nonempty
  have hcross : G.bipartiteDoubleCover.Reachable (.inl u₀) (.inr u₀) := by
    by_contra hnot
    have hor : ∀ v : V, G.bipartiteDoubleCover.Reachable (.inl u₀) (.inl v) ∨
        G.bipartiteDoubleCover.Reachable (.inl u₀) (.inr v) := by
      intro v
      obtain ⟨p⟩ := hconn.preconnected u₀ v
      rcases Nat.even_or_odd p.length with hev | hodd
      · exact Or.inl ((reachable_bipartiteDoubleCover_of_walk p).1 hev).1
      · exact Or.inr ((reachable_bipartiteDoubleCover_of_walk p).2 hodd).1
    have hnand : ∀ v : V, ¬ (G.bipartiteDoubleCover.Reachable (.inl u₀) (.inl v) ∧
        G.bipartiteDoubleCover.Reachable (.inl u₀) (.inr v)) := by
      rintro v ⟨h₁, h₂⟩
      have h₂' : G.bipartiteDoubleCover.Reachable (.inr u₀) (.inl v) :=
        reachable_bipartiteDoubleCover_swap h₂
      exact hnot (h₁.trans h₂'.symm)
    have hbip : G.IsBipartite := by
      let P : V → Prop := fun v ↦ G.bipartiteDoubleCover.Reachable (.inl u₀) (.inl v)
      refine ⟨Coloring.mk (fun v ↦ if (Classical.propDecidable (P v)).decide then (0 : Fin 2)
        else 1) ?_⟩
      intro v w hvw
      by_cases hv : P v <;> by_cases hw : P w
      · have hvw' : G.bipartiteDoubleCover.Adj (.inl w) (.inr v) := hvw.symm
        exact False.elim (hnand v ⟨hv, hw.trans hvw'.reachable⟩)
      · simp [hv, hw]
      · simp [hv, hw]
      · have hv_inr : G.bipartiteDoubleCover.Reachable (.inl u₀) (.inr v) :=
          (hor v).resolve_left hv
        have hvw' : G.bipartiteDoubleCover.Adj (.inr v) (.inl w) := hvw
        exact False.elim (hw (hv_inr.trans hvw'.reachable))
    exact hnbip hbip
  have hcov_conn : G.bipartiteDoubleCover.Connected := by
    refine { preconnected := fun x y ↦ ?_, nonempty := ⟨.inl u₀⟩ }
    have hreach_u₀ : ∀ z : V ⊕ V, G.bipartiteDoubleCover.Reachable (.inl u₀) z := by
      intro z
      cases z with
      | inl v =>
        obtain ⟨p⟩ := hconn.preconnected u₀ v
        rcases Nat.even_or_odd p.length with hev | hodd
        · exact ((reachable_bipartiteDoubleCover_of_walk p).1 hev).1
        · exact hcross.trans ((reachable_bipartiteDoubleCover_of_walk p).2 hodd).2
      | inr v =>
        obtain ⟨p⟩ := hconn.preconnected u₀ v
        rcases Nat.even_or_odd p.length with hev | hodd
        · exact hcross.trans ((reachable_bipartiteDoubleCover_of_walk p).1 hev).2
        · exact ((reachable_bipartiteDoubleCover_of_walk p).2 hodd).1
    exact (hreach_u₀ x).symm.trans (hreach_u₀ y)
  let hiso := deleteIsolatedIsoOfNoIsolated G.bipartiteDoubleCover
    (nonempty_neighborSet_bipartiteDoubleCover hconn hne)
  have hdel_conn : (deleteIsolated G.bipartiteDoubleCover).Connected :=
    { preconnected := fun a b ↦ by
        obtain ⟨p⟩ := hcov_conn.preconnected (hiso a) (hiso b)
        exact ⟨(p.map hiso.symm.toHom).copy (hiso.symm_apply_apply a) (hiso.symm_apply_apply b)⟩
      nonempty := ⟨hiso.symm (.inl u₀)⟩ }
  exact (lineGraph_connected_iff_deleteIsolated_connected G.bipartiteDoubleCover).mpr hdel_conn

private lemma coloring_fin_two_walk_parity {G : SimpleGraph V} (c : G.Coloring (Fin 2))
    {u v : V} (p : G.Walk u v) :
    (c v = c u ↔ Even p.length) ∧ (c v ≠ c u ↔ Odd p.length) := by
  induction p with
  | nil => simp
  | @cons a b w hab q ih =>
    have hba : c b ≠ c a := (c.valid hab).symm
    have hfin2 : ∀ x y z : Fin 2, y ≠ x → ((z = x ↔ z ≠ y) ∧ (z ≠ x ↔ z = y)) := by decide
    obtain ⟨h1, h2⟩ := hfin2 (c a) (c b) (c w) hba
    refine ⟨?_, ?_⟩
    · rw [h1, ih.2, Walk.length_cons]
      exact ⟨fun ⟨k, hk⟩ ↦ ⟨k + 1, by omega⟩, fun ⟨k, hk⟩ ↦ by
        rcases k with _ | k
        · omega
        · exact ⟨k, by omega⟩⟩
    · rw [h2, ih.1, Walk.length_cons, Nat.odd_iff, Nat.even_iff]
      omega

/-- **Theorem 2(2) (`\label{thm:symmetric-connectedness}`, bipartite case)**:
If `G` is connected, has at least one edge, and is bipartite, then the symmetric lift
`symmetricLift G` ($\mathrm{HL}'_2(G)$) has exactly two connected components. -/
theorem natCard_connectedComponent_symmetricLift_of_isBipartite {G : SimpleGraph V}
    (hconn : G.Connected) (hne : G.edgeSet.Nonempty) (hbip : G.IsBipartite) :
    Nat.card (symmetricLift G).ConnectedComponent = 2 := by
  obtain ⟨c⟩ := hbip
  obtain ⟨u₀⟩ := hconn.nonempty
  let sheet : V ⊕ V → Bool := fun x ↦ match x with
    | .inl v => decide (c v = c u₀)
    | .inr v => !decide (c v = c u₀)
  have hsheet_adj : ∀ {x y : V ⊕ V}, G.bipartiteDoubleCover.Adj x y → sheet x = sheet y := by
    intro x y hadj
    have hfin2 : ∀ a b base : Fin 2, a ≠ b → decide (a = base) = !decide (b = base) := by decide
    cases x with
    | inl v =>
      cases y with
      | inl w => exact False.elim hadj
      | inr w => exact hfin2 (c v) (c w) (c u₀) (c.valid hadj)
    | inr v =>
      cases y with
      | inl w => exact (hfin2 (c w) (c v) (c u₀) (c.valid hadj.symm)).symm
      | inr w => exact False.elim hadj
  have hsheet_walk : ∀ {x y : V ⊕ V}, G.bipartiteDoubleCover.Walk x y → sheet x = sheet y := by
    intro x y p
    induction p with
    | nil => rfl
    | cons hab _ ih => exact (hsheet_adj hab).trans ih
  let toBool : G.bipartiteDoubleCover.ConnectedComponent → Bool :=
    ConnectedComponent.lift sheet fun _ _ p _ ↦ hsheet_walk p
  let fromBool : Bool → G.bipartiteDoubleCover.ConnectedComponent := fun b ↦
    if b then G.bipartiteDoubleCover.connectedComponentMk (.inl u₀)
    else G.bipartiteDoubleCover.connectedComponentMk (.inr u₀)
  have hreach_sheet : ∀ x : V ⊕ V,
      (sheet x = true → G.bipartiteDoubleCover.Reachable (.inl u₀) x) ∧
      (sheet x = false → G.bipartiteDoubleCover.Reachable (.inr u₀) x) := by
    intro x
    cases x with
    | inl v =>
      obtain ⟨p⟩ := hconn.preconnected u₀ v
      refine ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩
      · have heq : c v = c u₀ := of_decide_eq_true hs
        have hev := ((coloring_fin_two_walk_parity c p).1).mp heq
        exact ((reachable_bipartiteDoubleCover_of_walk p).1 hev).1
      · have hne_c : c v ≠ c u₀ := of_decide_eq_false hs
        have hodd := ((coloring_fin_two_walk_parity c p).2).mp hne_c
        exact ((reachable_bipartiteDoubleCover_of_walk p).2 hodd).2
    | inr v =>
      obtain ⟨p⟩ := hconn.preconnected u₀ v
      refine ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩
      · have hs' : decide (c v = c u₀) = false := by simpa [sheet] using hs
        have hne_c : c v ≠ c u₀ := of_decide_eq_false hs'
        have hodd := ((coloring_fin_two_walk_parity c p).2).mp hne_c
        exact ((reachable_bipartiteDoubleCover_of_walk p).2 hodd).1
      · have hs' : decide (c v = c u₀) = true := by simpa [sheet] using hs
        have heq : c v = c u₀ := of_decide_eq_true hs'
        have hev := ((coloring_fin_two_walk_parity c p).1).mp heq
        exact ((reachable_bipartiteDoubleCover_of_walk p).1 hev).2
  have hcomp_equiv : G.bipartiteDoubleCover.ConnectedComponent ≃ Bool :=
    { toFun := toBool
      invFun := fromBool
      left_inv := ConnectedComponent.ind fun x ↦ by
        change fromBool (sheet x) = G.bipartiteDoubleCover.connectedComponentMk x
        cases hs : sheet x
        · exact ConnectedComponent.sound ((hreach_sheet x).2 hs)
        · exact ConnectedComponent.sound ((hreach_sheet x).1 hs)
      right_inv := fun b ↦ by
        cases b
        · change sheet (Sum.inr u₀) = false
          simp [sheet]
        · change sheet (Sum.inl u₀) = true
          simp [sheet] }
  let lineEq := PaperLib.SimpleGraph.ConnectedComponent.lineGraphEquiv G.bipartiteDoubleCover
    (nonempty_neighborSet_bipartiteDoubleCover hconn hne)
  exact (Nat.card_congr (lineEq.symm.trans hcomp_equiv)).trans (by simp)

/-- **Theorem 2 (`\label{thm:symmetric-connectedness}`, combined statement)**:
Let `G` be a connected simple graph with at least one edge. Then:
1. if `G` is not bipartite, `symmetricLift G` is connected;
2. if `G` is bipartite, `symmetricLift G` has exactly two connected components. -/
theorem symmetricLift_connectedness {G : SimpleGraph V}
    (hconn : G.Connected) (hne : G.edgeSet.Nonempty) :
    (¬ G.IsBipartite → (symmetricLift G).Connected) ∧
    (G.IsBipartite → Nat.card (symmetricLift G).ConnectedComponent = 2) :=
  ⟨symmetricLift_connected_of_not_isBipartite hconn hne,
   natCard_connectedComponent_symmetricLift_of_isBipartite hconn hne⟩

/-- **Section 2.2.1 Symmetric-Lift Example (`perfect_anew__18_.tex:L407-L417`)**:
Since `pathGraph 3` is connected, has edges, and is bipartite, its symmetric lift
`symmetricLift (pathGraph 3)` has exactly `2` connected components. -/
theorem natCard_connectedComponent_symmetricLift_pathThree :
    Nat.card (symmetricLift (pathGraph 3)).ConnectedComponent = 2 := by
  have hconn : (pathGraph 3).Connected := connected_pathGraph_add_one 2
  have hne : (pathGraph 3).edgeSet.Nonempty := ⟨s(0, 1), by decide⟩
  have hbip : (pathGraph 3).IsBipartite := by
    refine ⟨⟨![0, 1, 0], ?_⟩⟩
    decide
  exact natCard_connectedComponent_symmetricLift_of_isBipartite hconn hne hbip

end SymmetricConnectedness

/-! ### 3. Regularity of the Symmetric Lift (Theorem 3) -/

section SymmetricRegularity

variable {V : Type*}

/-- Vertex degree in `symmetricLiftIntrinsic G`: an ordered edge `(u, v)` has degree
`(G.degree u - 1) + (G.degree v - 1)`. -/
theorem degree_symmetricLiftIntrinsic [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (p : SymLiftVert G) :
    (symmetricLiftIntrinsic G).degree p = (G.degree p.1.1 - 1) + (G.degree p.1.2 - 1) := by
  rcases p with ⟨⟨u, v⟩, huv⟩
  rw [← (symmetricLiftIntrinsic G).card_neighborFinset_eq_degree]
  let tailSet : Finset (SymLiftVert G) :=
    ((G.neighborFinset u).erase v).attach.map
      ⟨fun w ↦ ⟨(u, w.1), (G.mem_neighborFinset u w.1).mp (Finset.mem_of_mem_erase w.2)⟩,
       fun a b h ↦ Subtype.ext (congrArg (fun z : SymLiftVert G ↦ z.1.2) h)⟩
  let headSet : Finset (SymLiftVert G) :=
    ((G.neighborFinset v).erase u).attach.map
      ⟨fun x ↦ ⟨(x.1, v), ((G.mem_neighborFinset v x.1).mp (Finset.mem_of_mem_erase x.2)).symm⟩,
       fun a b h ↦ Subtype.ext (congrArg (fun z : SymLiftVert G ↦ z.1.1) h)⟩
  have hdisj : Disjoint tailSet headSet := by
    rw [Finset.disjoint_left]
    intro q hqt hqh
    simp only [tailSet, headSet, Finset.mem_map, Finset.mem_attach, true_and] at hqt hqh
    obtain ⟨w, rfl⟩ := hqt
    obtain ⟨x, hxq⟩ := hqh
    have hwv : w.1 = v := congrArg (fun z : SymLiftVert G ↦ z.1.2) hxq.symm
    exact (Finset.mem_erase.mp w.2).1 hwv
  have hunion : (symmetricLiftIntrinsic G).neighborFinset ⟨(u, v), huv⟩ = tailSet ∪ headSet := by
    ext ⟨⟨x, y⟩, hxy⟩
    simp only [mem_neighborFinset, symmetricLiftIntrinsic_adj_iff, ne_eq, Subtype.ext_iff,
      Prod.mk.injEq, not_and, Finset.mem_union, tailSet, headSet, Finset.mem_map,
      Finset.mem_attach, true_and]
    constructor
    · rintro ⟨hne, rfl | rfl⟩
      · left
        refine ⟨⟨y, Finset.mem_erase.mpr ⟨Ne.symm (hne rfl), (G.mem_neighborFinset u y).mpr hxy⟩⟩,
          rfl⟩
      · right
        have hxu : x ≠ u := fun h ↦ hne h.symm rfl
        refine ⟨⟨x, Finset.mem_erase.mpr ⟨hxu, (G.mem_neighborFinset v x).mpr hxy.symm⟩⟩, rfl⟩
    · rintro (⟨⟨w, hw⟩, rfl, rfl⟩ | ⟨⟨z, hz⟩, rfl, rfl⟩)
      · exact ⟨fun _ hv ↦ (Finset.mem_erase.mp hw).1 hv.symm, Or.inl rfl⟩
      · exact ⟨fun hu _ ↦ (Finset.mem_erase.mp hz).1 hu.symm, Or.inr rfl⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj]
  simp only [tailSet, headSet, Finset.card_map, Finset.card_attach,
    Finset.card_erase_of_mem ((G.mem_neighborFinset u v).mpr huv),
    Finset.card_erase_of_mem ((G.mem_neighborFinset v u).mpr huv.symm),
    card_neighborFinset_eq_degree]

/-- **Theorem 3**:
If `G` is `d`-regular, then the symmetric lift `symmetricLift G` ($\mathrm{HL}'_2(G)$) is
`(2 * d - 2)`-regular. -/
theorem isRegularOfDegree_symmetricLift [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [LocallyFinite (symmetricLift G)] {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    (symmetricLift G).IsRegularOfDegree (2 * d - 2) := by
  classical
  have hint : (symmetricLiftIntrinsic G).IsRegularOfDegree (2 * d - 2) := by
    intro p
    rcases d with _ | d'
    · exfalso
      have hdeg := hreg p.1.1
      rw [← G.card_neighborFinset_eq_degree, Finset.card_eq_zero] at hdeg
      exact Finset.notMem_empty p.1.2 (hdeg ▸ (G.mem_neighborFinset p.1.1 p.1.2).mpr p.2)
    · rw [degree_symmetricLiftIntrinsic, hreg p.1.1, hreg p.1.2]
      omega
  intro e
  rw [← (symmetricLiftIsoIntrinsic G).degree_eq e]
  exact hint ((symmetricLiftIsoIntrinsic G) e)

end SymmetricRegularity

/-! ### 4. Canonical Involution and Quotient Isomorphism to `L(G)` (Theorem 7) -/

section QuotientIsLineGraph

variable {V : Type*}

/-- Canonical order-`2` graph automorphism $\iota(u, v) = (v, u)$ on `symmetricLiftIntrinsic G`. -/
def liftInvolutionIntrinsic (G : SimpleGraph V) :
    symmetricLiftIntrinsic G ≃g symmetricLiftIntrinsic G where
  toEquiv :=
    { toFun := fun p ↦ ⟨(p.1.2, p.1.1), p.2.symm⟩
      invFun := fun p ↦ ⟨(p.1.2, p.1.1), p.2.symm⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  map_rel_iff' {p₁ p₂} := by
    simp only [symmetricLiftIntrinsic_adj_iff, ne_eq, Subtype.ext_iff, Prod.ext_iff,
      Equiv.coe_fn_mk]
    tauto

theorem liftInvolutionIntrinsic_apply (G : SimpleGraph V) (p : SymLiftVert G) :
    liftInvolutionIntrinsic G p = ⟨(p.1.2, p.1.1), p.2.symm⟩ :=
  rfl

@[simp]
theorem liftInvolutionIntrinsic_symm_eq (G : SimpleGraph V) :
    (liftInvolutionIntrinsic G).symm = liftInvolutionIntrinsic G :=
  rfl

@[simp]
theorem liftInvolutionIntrinsic_apply_apply (G : SimpleGraph V) (p : SymLiftVert G) :
    liftInvolutionIntrinsic G (liftInvolutionIntrinsic G p) = p :=
  rfl

theorem liftInvolutionIntrinsic_ne_self (G : SimpleGraph V) (p : SymLiftVert G) :
    liftInvolutionIntrinsic G p ≠ p := by
  intro h
  exact G.ne_of_adj p.2 (congrArg (fun q : SymLiftVert G ↦ q.1.1) h).symm

/-- Canonical order-`2` graph automorphism $\iota$ on `symmetricLift G`, transporting
`s(.inl u, .inr v)` to `s(.inl v, .inr u)`. -/
def liftInvolution (G : SimpleGraph V) : symmetricLift G ≃g symmetricLift G :=
  ((symmetricLiftIsoIntrinsic G).trans (liftInvolutionIntrinsic G)).trans
    (symmetricLiftIsoIntrinsic G).symm

theorem symmetricLiftIsoIntrinsic_symLiftVertEquiv (G : SimpleGraph V) (p : SymLiftVert G) :
    symmetricLiftIsoIntrinsic G (symLiftVertEquivEdgeSet G p) = p :=
  (symLiftVertEquivEdgeSet G).symm_apply_apply p

theorem liftInvolution_symLiftVertEquiv (G : SimpleGraph V) (p : SymLiftVert G) :
    liftInvolution G (symLiftVertEquivEdgeSet G p) =
      symLiftVertEquivEdgeSet G (liftInvolutionIntrinsic G p) := by
  change (symmetricLiftIsoIntrinsic G).symm
    (liftInvolutionIntrinsic G (symmetricLiftIsoIntrinsic G (symLiftVertEquivEdgeSet G p))) = _
  rw [symmetricLiftIsoIntrinsic_symLiftVertEquiv, symmetricLiftIsoIntrinsic_symm_apply]

theorem liftInvolution_apply_apply (G : SimpleGraph V) (e : G.bipartiteDoubleCover.edgeSet) :
    liftInvolution G (liftInvolution G e) = e := by
  obtain ⟨p, rfl⟩ := (symLiftVertEquivEdgeSet G).surjective e
  rw [liftInvolution_symLiftVertEquiv, liftInvolution_symLiftVertEquiv,
    liftInvolutionIntrinsic_apply_apply]

theorem liftInvolution_ne_self (G : SimpleGraph V) (e : G.bipartiteDoubleCover.edgeSet) :
    liftInvolution G e ≠ e := by
  obtain ⟨p, rfl⟩ := (symLiftVertEquivEdgeSet G).surjective e
  rw [liftInvolution_symLiftVertEquiv]
  intro h
  exact liftInvolutionIntrinsic_ne_self G p ((symLiftVertEquivEdgeSet G).injective h)

/-- Orbit equivalence relation on `V(HL'₂(G))` identifying each `e` with `liftInvolution G e`. -/
def liftOrbitSetoid (G : SimpleGraph V) : Setoid G.bipartiteDoubleCover.edgeSet where
  r e₁ e₂ := e₁ = e₂ ∨ e₁ = liftInvolution G e₂
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := by
        rintro e₁ e₂ (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr (liftInvolution_apply_apply G e₂).symm
      trans := by
        rintro e₁ e₂ e₃ (rfl | rfl) (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inr rfl
        · exact Or.inl (liftInvolution_apply_apply G e₃) }

/-- Quotient graph $\mathrm{HL}'_2(G) / \iota$ whose vertices are the $\iota$-orbits, with two
distinct orbits adjacent iff they admit adjacent representatives in $\mathrm{HL}'_2(G)$. -/
def symmetricLiftQuotient (G : SimpleGraph V) :
    SimpleGraph (Quotient (liftOrbitSetoid G)) where
  Adj q₁ q₂ :=
    q₁ ≠ q₂ ∧
      ∃ e₁ e₂ : G.bipartiteDoubleCover.edgeSet,
        Quotient.mk (liftOrbitSetoid G) e₁ = q₁ ∧
        Quotient.mk (liftOrbitSetoid G) e₂ = q₂ ∧
        (symmetricLift G).Adj e₁ e₂
  symm := ⟨by
    rintro q₁ q₂ ⟨hne, e₁, e₂, h₁, h₂, hadj⟩
    exact ⟨hne.symm, e₂, e₁, h₂, h₁, hadj.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Canonical `2`-to-`1` projection from `V(HL'₂(G))` onto `G.edgeSet`. -/
def symmetricLiftToEdgeSet (G : SimpleGraph V) (e : G.bipartiteDoubleCover.edgeSet) :
    G.edgeSet :=
  let p := (symLiftVertEquivEdgeSet G).symm e
  ⟨s(p.1.1, p.1.2), p.2⟩

theorem symmetricLiftToEdgeSet_symLiftVertEquiv (G : SimpleGraph V) (p : SymLiftVert G) :
    symmetricLiftToEdgeSet G (symLiftVertEquivEdgeSet G p) = ⟨s(p.1.1, p.1.2), p.2⟩ := by
  apply Subtype.ext
  dsimp only [symmetricLiftToEdgeSet]
  rw [(symLiftVertEquivEdgeSet G).symm_apply_apply]

theorem symmetricLiftToEdgeSet_liftInvolution (G : SimpleGraph V)
    (e : G.bipartiteDoubleCover.edgeSet) :
    symmetricLiftToEdgeSet G (liftInvolution G e) = symmetricLiftToEdgeSet G e := by
  obtain ⟨p, rfl⟩ := (symLiftVertEquivEdgeSet G).surjective e
  rw [liftInvolution_symLiftVertEquiv, liftInvolutionIntrinsic_apply,
    symmetricLiftToEdgeSet_symLiftVertEquiv, symmetricLiftToEdgeSet_symLiftVertEquiv]
  exact Subtype.ext Sym2.eq_swap

theorem symmetricLiftToEdgeSet_eq_iff (G : SimpleGraph V)
    (e₁ e₂ : G.bipartiteDoubleCover.edgeSet) :
    symmetricLiftToEdgeSet G e₁ = symmetricLiftToEdgeSet G e₂ ↔
      (liftOrbitSetoid G).r e₁ e₂ := by
  obtain ⟨p₁, rfl⟩ := (symLiftVertEquivEdgeSet G).surjective e₁
  obtain ⟨p₂, rfl⟩ := (symLiftVertEquivEdgeSet G).surjective e₂
  rw [symmetricLiftToEdgeSet_symLiftVertEquiv, symmetricLiftToEdgeSet_symLiftVertEquiv,
    Subtype.ext_iff, Sym2.eq_iff]
  change (p₁.1.1 = p₂.1.1 ∧ p₁.1.2 = p₂.1.2 ∨ p₁.1.1 = p₂.1.2 ∧ p₁.1.2 = p₂.1.1) ↔
    symLiftVertEquivEdgeSet G p₁ = symLiftVertEquivEdgeSet G p₂ ∨
      symLiftVertEquivEdgeSet G p₁ = liftInvolution G (symLiftVertEquivEdgeSet G p₂)
  rw [liftInvolution_symLiftVertEquiv, (symLiftVertEquivEdgeSet G).injective.eq_iff,
    (symLiftVertEquivEdgeSet G).injective.eq_iff, Subtype.ext_iff, Subtype.ext_iff,
    liftInvolutionIntrinsic_apply, Prod.ext_iff, Prod.ext_iff]

/-- **Theorem 7**:
For every simple graph `G`, the quotient graph `symmetricLiftQuotient G` ($\mathrm{HL}'_2(G)/\iota$)
by the canonical involution $\iota(u, v) = (v, u)$ is isomorphic to the ordinary line graph
`G.lineGraph` ($L(G)$). -/
noncomputable def symmetricLiftQuotientIsoLineGraph (G : SimpleGraph V) :
    symmetricLiftQuotient G ≃g G.lineGraph where
  toEquiv :=
    Equiv.ofBijective
      (Quotient.lift (symmetricLiftToEdgeSet G) fun e₁ e₂ h ↦
        (symmetricLiftToEdgeSet_eq_iff G e₁ e₂).mpr h)
      ⟨Quotient.ind₂ fun e₁ e₂ h ↦
        Quotient.sound ((symmetricLiftToEdgeSet_eq_iff G e₁ e₂).mp h),
       fun ⟨e, he⟩ ↦ by
        induction e using Sym2.ind with
        | _ u v =>
          rw [mem_edgeSet] at he
          refine ⟨Quotient.mk (liftOrbitSetoid G) (symLiftVertEquivEdgeSet G ⟨(u, v), he⟩), ?_⟩
          rw [Quotient.lift_mk, symmetricLiftToEdgeSet_symLiftVertEquiv]⟩
  map_rel_iff' {q₁ q₂} :=
    Quotient.inductionOn₂ q₁ q₂ fun e₁ e₂ ↦ by
      obtain ⟨p₁, rfl⟩ := (symLiftVertEquivEdgeSet G).surjective e₁
      obtain ⟨p₂, rfl⟩ := (symLiftVertEquivEdgeSet G).surjective e₂
      change G.lineGraph.Adj
          (symmetricLiftToEdgeSet G (symLiftVertEquivEdgeSet G p₁))
          (symmetricLiftToEdgeSet G (symLiftVertEquivEdgeSet G p₂)) ↔
        (symmetricLiftQuotient G).Adj
          (Quotient.mk (liftOrbitSetoid G) (symLiftVertEquivEdgeSet G p₁))
          (Quotient.mk (liftOrbitSetoid G) (symLiftVertEquivEdgeSet G p₂))
      rw [symmetricLiftToEdgeSet_symLiftVertEquiv, symmetricLiftToEdgeSet_symLiftVertEquiv,
        lineGraph_adj_iff_exists]
      dsimp only [symmetricLiftQuotient]
      constructor
      · rintro ⟨hne, z, hz₁, hz₂⟩
        have hq_ne :
            Quotient.mk (liftOrbitSetoid G) (symLiftVertEquivEdgeSet G p₁) ≠
              Quotient.mk (liftOrbitSetoid G) (symLiftVertEquivEdgeSet G p₂) := by
          intro hq
          apply hne
          exact (symmetricLiftToEdgeSet_eq_iff G _ _).mpr (Quotient.exact hq)
        refine ⟨hq_ne, ?_⟩
        change z ∈ s(p₁.1.1, p₁.1.2) at hz₁
        change z ∈ s(p₂.1.1, p₂.1.2) at hz₂
        simp only [Sym2.mem_iff] at hz₁ hz₂
        have hp_ne : ∀ (r₁ r₂ : SymLiftVert G),
            Quotient.mk (liftOrbitSetoid G) (symLiftVertEquivEdgeSet G r₁) ≠
              Quotient.mk (liftOrbitSetoid G) (symLiftVertEquivEdgeSet G r₂) → r₁ ≠ r₂ :=
          fun _ _ h heq ↦ h (heq ▸ rfl)
        rcases hz₁ with rfl | rfl <;> rcases hz₂ with h | h
        · refine ⟨symLiftVertEquivEdgeSet G p₁, symLiftVertEquivEdgeSet G p₂, rfl, rfl, ?_⟩
          exact (symmetricLiftIsoIntrinsic G).map_adj_iff.mp
            (by simpa using ⟨hp_ne p₁ p₂ hq_ne, Or.inl h⟩)
        · let p₂' : SymLiftVert G := liftInvolutionIntrinsic G p₂
          have hq₂ : Quotient.mk (liftOrbitSetoid G) (symLiftVertEquivEdgeSet G p₂') =
              Quotient.mk (liftOrbitSetoid G) (symLiftVertEquivEdgeSet G p₂) :=
            Quotient.sound (Or.inr (liftInvolution_symLiftVertEquiv G p₂).symm)
          refine ⟨symLiftVertEquivEdgeSet G p₁, symLiftVertEquivEdgeSet G p₂', rfl, hq₂, ?_⟩
          exact (symmetricLiftIsoIntrinsic G).map_adj_iff.mp
            (by simpa using ⟨hp_ne p₁ p₂' (hq₂.symm ▸ hq_ne), Or.inl h⟩)
        · let p₂' : SymLiftVert G := liftInvolutionIntrinsic G p₂
          have hq₂ : Quotient.mk (liftOrbitSetoid G) (symLiftVertEquivEdgeSet G p₂') =
              Quotient.mk (liftOrbitSetoid G) (symLiftVertEquivEdgeSet G p₂) :=
            Quotient.sound (Or.inr (liftInvolution_symLiftVertEquiv G p₂).symm)
          refine ⟨symLiftVertEquivEdgeSet G p₁, symLiftVertEquivEdgeSet G p₂', rfl, hq₂, ?_⟩
          exact (symmetricLiftIsoIntrinsic G).map_adj_iff.mp
            (by simpa using ⟨hp_ne p₁ p₂' (hq₂.symm ▸ hq_ne), Or.inr h⟩)
        · refine ⟨symLiftVertEquivEdgeSet G p₁, symLiftVertEquivEdgeSet G p₂, rfl, rfl, ?_⟩
          exact (symmetricLiftIsoIntrinsic G).map_adj_iff.mp
            (by simpa using ⟨hp_ne p₁ p₂ hq_ne, Or.inr h⟩)
      · rintro ⟨hq_ne, f₁, f₂, hf₁, hf₂, hadj⟩
        have hne_edge : (⟨s(p₁.1.1, p₁.1.2), p₁.2⟩ : G.edgeSet) ≠ ⟨s(p₂.1.1, p₂.1.2), p₂.2⟩ := by
          intro heq
          apply hq_ne
          apply Quotient.sound
          apply (symmetricLiftToEdgeSet_eq_iff G _ _).mp
          rw [symmetricLiftToEdgeSet_symLiftVertEquiv, symmetricLiftToEdgeSet_symLiftVertEquiv]
          exact heq
        obtain ⟨r₁, rfl⟩ := (symLiftVertEquivEdgeSet G).surjective f₁
        obtain ⟨r₂, rfl⟩ := (symLiftVertEquivEdgeSet G).surjective f₂
        have hadj_q : (symmetricLiftIntrinsic G).Adj r₁ r₂ := by
          have h := (symmetricLiftIsoIntrinsic G).map_adj_iff.mpr hadj
          rwa [symmetricLiftIsoIntrinsic_symLiftVertEquiv,
            symmetricLiftIsoIntrinsic_symLiftVertEquiv] at h
        have heq₁ : s(r₁.1.1, r₁.1.2) = s(p₁.1.1, p₁.1.2) := by
          have h := (symmetricLiftToEdgeSet_eq_iff G _ _).mpr (Quotient.exact hf₁)
          rw [symmetricLiftToEdgeSet_symLiftVertEquiv,
            symmetricLiftToEdgeSet_symLiftVertEquiv] at h
          exact congrArg Subtype.val h
        have heq₂ : s(r₂.1.1, r₂.1.2) = s(p₂.1.1, p₂.1.2) := by
          have h := (symmetricLiftToEdgeSet_eq_iff G _ _).mpr (Quotient.exact hf₂)
          rw [symmetricLiftToEdgeSet_symLiftVertEquiv,
            symmetricLiftToEdgeSet_symLiftVertEquiv] at h
          exact congrArg Subtype.val h
        refine ⟨hne_edge, ?_⟩
        rcases hadj_q.2 with hu | hv
        · exact ⟨r₁.1.1, heq₁ ▸ Sym2.mem_mk_left _ _, heq₂ ▸ (hu ▸ Sym2.mem_mk_left _ _)⟩
        · exact ⟨r₁.1.2, heq₁ ▸ Sym2.mem_mk_right _ _, heq₂ ▸ (hv ▸ Sym2.mem_mk_right _ _)⟩

end QuotientIsLineGraph

end Papers.arxiv_2507_23231
