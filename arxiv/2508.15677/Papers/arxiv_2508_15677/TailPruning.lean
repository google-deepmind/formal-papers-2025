module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debanjana Kundu, Katharina Mueller,
   "Understanding ramification of branched {$\mathbb{Z}_p$}-covers", arXiv:2508.15677,
   https://arxiv.org/abs/2508.15677. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_15677.SegmentDecomposition

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases

/-!
# Tail Pruning and the At-Most-Two-Ramified-Vertices Criterion

This module builds on `Papers.arxiv_2508_15677.SegmentDecomposition` to formalize:

1. **Iterative tail pruning**: `exists_tailFree_subgraph` constructs an injective Serre graph
   homomorphism from a finite tail-free induced subgraph preserving connectedness and the
   cardinality of the ramified locus.
2. **Repaired at-most-two-ramified-vertices criterion**:
   `segmentDecomposition_of_card_ramified_le_two` proves that every graph with at most two ramified
   vertices and admissible edge coverage admits a segment decomposition and is SeAl-segmentable.
3. **Counterexamples without admissible edge coverage**: `lemma_4_4_counterexample_zero_ramified`,
   `lemma_4_4_counterexample_one_ramified`, and `lemma_4_4_counterexample_two_ramified` exhibit
   finite, connected, tail-free graphs in all three ramified-vertex cardinality regimes
   (`|R| = 0, 1, 2`) that fail segmentability when some edge lies on no admissible path.

## Formalization notes

In `arXiv:2508.15677`, the claim that every tail-free graph with at most two ramified vertices is
segmentable fails for `|R| = 0, 1, 2` when some edges lie on no admissible path (formalized by
`lemma_4_4_counterexample_zero_ramified`, `lemma_4_4_counterexample_one_ramified`, and
`lemma_4_4_counterexample_two_ramified`). Adding admissible edge coverage yields
`segmentDecomposition_of_card_ramified_le_two`.
-/

public section

namespace Papers.arxiv_2508_15677

open TauCeti

section TailPruningAndTwoRamifiedLemma

private def idHom (Δ : SerreGraph) : Δ.Hom Δ where
  mapV := id
  mapE := id
  map_src _ := rfl
  map_rev _ := rfl

private def compHom {Γ Δ Θ : SerreGraph} (g : Δ.Hom Θ) (f : Γ.Hom Δ) : Γ.Hom Θ where
  mapV := g.mapV ∘ f.mapV
  mapE := g.mapE ∘ f.mapE
  map_src e := by simp [g.map_src, f.map_src]
  map_rev e := by simp [g.map_rev, f.map_rev]

private def pruneTailGraph (Γ : SerreGraph) (u : Γ.V) (q₀ : Γ.Edge)
    (huniq : ∀ e : Γ.E, Γ.src e = u → Γ.edge e = q₀) : SerreGraph where
  V := {w : Γ.V // w ≠ u}
  E := {e : Γ.E // Γ.edge e ≠ q₀}
  src e := ⟨Γ.src e.1, fun h ↦ e.2 (huniq e.1 h)⟩
  rev e := ⟨Γ.rev e.1, by simpa using e.2⟩
  rev_rev e := Subtype.ext (Γ.rev_rev e.1)
  rev_ne e he := Γ.rev_ne e.1 (congrArg Subtype.val he)

private def pruneTailHom (Γ : SerreGraph) (u : Γ.V) (q₀ : Γ.Edge)
    (huniq : ∀ e : Γ.E, Γ.src e = u → Γ.edge e = q₀) :
    (pruneTailGraph Γ u q₀ huniq).Hom Γ where
  mapV := Subtype.val
  mapE := Subtype.val
  map_src _ := rfl
  map_rev _ := rfl

private theorem pruneTailGraph_connected (Γ : SerreGraph) (u v : Γ.V) (hvu : v ≠ u)
    (q₀ : Γ.Edge) (htgt : ∀ d : Γ.E, Γ.src d = u → Γ.tgt d = v)
    (hq₀_ends : Γ.edgeEnds q₀ = s(u, v))
    (huniq : ∀ e : Γ.E, Γ.src e = u → Γ.edge e = q₀)
    (hΓ : Γ.Connected) :
    (pruneTailGraph Γ u q₀ huniq).Connected := by
  let Γ' := pruneTailGraph Γ u q₀ huniq
  refine (SerreGraph.connected_iff Γ').mpr ⟨⟨⟨v, hvu⟩⟩,
    SerreGraph.preconnected_of_forall_nonempty_path Γ' ⟨v, hvu⟩ fun ⟨b, hb⟩ ↦ ?_⟩
  obtain ⟨p⟩ := (SerreGraph.preconnected_iff Γ).mp ((SerreGraph.connected_iff Γ).mp hΓ).2 v b
  obtain ⟨q, hq_nd, _, _⟩ := Path.exists_simple_subpath Γ p
  have hu_not : u ∉ Path.vertices Γ q := by
    intro hu_mem
    obtain ⟨q₁, q₂, hq_eq⟩ := Path.exists_comp_of_mem_vertices Γ q hu_mem
    have hq₁_pos : 0 < q₁.length := by
      by_contra h0
      exact hvu (q₁.eq_of_length_zero (Nat.eq_zero_of_not_pos h0))
    have hq₂_pos : 0 < q₂.length := by
      by_contra h0
      exact hb (q₂.eq_of_length_zero (Nat.eq_zero_of_not_pos h0)).symm
    cases q₁ with
    | nil => simp at hq₁_pos
    | @cons x u q₁' d₁ =>
      obtain ⟨y, d₂, q₂', hq₂_eq⟩ := Path.exists_toPath_comp_of_pos Γ q₂ hq₂_pos
      have hx_v : x = v := by
        have hsrc_rev : Γ.src (Γ.rev d₁.1) = u := by simp [d₁.2.2]
        calc x = Γ.src d₁.1 := d₁.2.1.symm
          _ = Γ.tgt (Γ.rev d₁.1) := (Γ.tgt_rev d₁.1).symm
          _ = v := htgt (Γ.rev d₁.1) hsrc_rev
      have hy_v : y = v := d₂.2.2.symm.trans (htgt d₂.1 d₂.2.1)
      have hnd' := hq_nd
      rw [hq_eq, hq₂_eq, Path.vertices_comp, Path.vertices_cons, Path.vertices_toPath_comp,
        List.tail_cons] at hnd'
      have hv_left : v ∈ Path.vertices Γ q₁' ++ [u] :=
        List.mem_append_left _ (hx_v ▸ Path.end_mem_vertices Γ q₁')
      have hv_right : v ∈ Path.vertices Γ q₂' :=
        hy_v ▸ Path.start_mem_vertices Γ q₂'
      exact (List.nodup_append.mp hnd').2.2 v hv_left v hv_right rfl
  have liftQ : ∀ {x y : Γ.V} (r : Γ.Path x y) (hx : x ≠ u) (hy : y ≠ u),
      u ∉ Path.vertices Γ r → Nonempty (Γ'.Path ⟨x, hx⟩ ⟨y, hy⟩) := by
    intro x y r
    induction r with
    | nil =>
      intro hx hy _
      exact ⟨.nil⟩
    | @cons z y r' e ih =>
      intro hx hy hu_r
      rw [Path.vertices_cons, List.mem_append, List.mem_singleton, not_or] at hu_r
      have hz : z ≠ u := fun h ↦ hu_r.1 (h ▸ Path.end_mem_vertices Γ r')
      obtain ⟨r''⟩ := ih hx hz hu_r.1
      have he_ne : Γ.edge e.1 ≠ q₀ := by
        intro heq
        have hds : Γ.edgeEnds (Γ.edge e.1) = s(z, y) := by
          rw [Γ.edgeEnds_edge, e.2.1, e.2.2]
        have hsym : s(z, y) = s(u, v) := hds.symm.trans (heq ▸ hq₀_ends)
        rcases Sym2.eq_iff.mp hsym with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hz h1
        · exact hy h2
      exact ⟨r''.cons ⟨⟨e.1, he_ne⟩, Subtype.ext e.2.1, Subtype.ext e.2.2⟩⟩
  exact liftQ q hvu hb hu_not

universe uV uE

private theorem exists_tailFree_subgraph_aux :
    ∀ (n : ℕ) (Δ : SerreGraph.{uV, uE}) (hFV : Fintype Δ.V) (_hFE : Fintype Δ.E) (S : Set Δ.V),
      @Fintype.card Δ.V hFV ≤ n →
      ∃ (Δ' : SerreGraph.{uV, uE}) (_ : Fintype Δ'.V) (_ : Fintype Δ'.E) (φ : Δ'.Hom Δ),
        Function.Injective φ.mapV ∧ Function.Injective φ.mapE ∧
        IsTailFree Δ' {u : Δ'.V | φ.mapV u ∈ S} ∧
        (Δ.Connected → Δ'.Connected) ∧
        Nat.card {u : Δ'.V | φ.mapV u ∈ S} = Nat.card S := by
  intro n
  induction n with
  | zero =>
    intro Δ hFV hFE S hn
    have hemp : IsEmpty Δ.V := (@Fintype.card_eq_zero_iff Δ.V hFV).mp (Nat.le_zero.mp hn)
    refine ⟨Δ, hFV, hFE, idHom Δ,
      Function.injective_id, Function.injective_id, fun u ↦ hemp.elim u, id, rfl⟩
  | succ n ih =>
    intro Δ hFV hFE S hn
    classical
    by_cases htf : IsTailFree Δ S
    · refine ⟨Δ, hFV, hFE, idHom Δ,
        Function.injective_id, Function.injective_id, htf, id, rfl⟩
    · rw [isTailFree_iff, not_forall] at htf
      obtain ⟨u, hu⟩ := htf
      rw [not_not, isTailVertex_iff] at hu
      obtain ⟨huS, v, hvu, htgt, q₀, hq₀_ends, huniq_q⟩ := hu
      have huniq : ∀ e : Δ.E, Δ.src e = u → Δ.edge e = q₀ := by
        intro e he
        refine huniq_q (Δ.edge e) ?_
        change Δ.edgeEnds (Δ.edge e) = s(u, v)
        rw [Δ.edgeEnds_edge, he, htgt e he]
      let Δ₁ := pruneTailGraph Δ u q₀ huniq
      let φ₁ := pruneTailHom Δ u q₀ huniq
      obtain ⟨hFV₁⟩ : Nonempty (Fintype Δ₁.V) :=
        ⟨@Subtype.fintype Δ.V (fun w : Δ.V ↦ w ≠ u) _ hFV⟩
      obtain ⟨hFE₁⟩ : Nonempty (Fintype Δ₁.E) :=
        ⟨@Subtype.fintype Δ.E (fun e : Δ.E ↦ Δ.edge e ≠ q₀) _ hFE⟩
      have hcard₁ : @Fintype.card Δ₁.V hFV₁ ≤ n := by
        have hlt : @Fintype.card Δ₁.V hFV₁ < @Fintype.card Δ.V hFV :=
          @Fintype.card_lt_of_injective_of_notMem Δ₁.V Δ.V hFV₁ hFV Subtype.val
            Subtype.val_injective u (fun ⟨⟨_, hne⟩, hw⟩ ↦ hne hw)
        omega
      obtain ⟨Δ', hFV', hFE', φ₂, hV₂, hE₂, htf', hconn', hcardS'⟩ :=
        ih Δ₁ hFV₁ hFE₁ {w : Δ₁.V | φ₁.mapV w ∈ S} hcard₁
      refine ⟨Δ', hFV', hFE', compHom φ₁ φ₂,
        Subtype.val_injective.comp hV₂, Subtype.val_injective.comp hE₂, htf',
        fun hΔ ↦ hconn' (pruneTailGraph_connected Δ u v hvu q₀ htgt hq₀_ends huniq hΔ), ?_⟩
      have hset : {u_1 : Δ'.V | (compHom φ₁ φ₂).mapV u_1 ∈ S} =
          {u_1 : Δ'.V | φ₂.mapV u_1 ∈ {w : Δ₁.V | φ₁.mapV w ∈ S}} := rfl
      rw [hset, hcardS']
      let eS : {w : Δ₁.V | φ₁.mapV w ∈ S} ≃ S :=
        { toFun := fun ⟨⟨w, _⟩, hwS⟩ ↦ ⟨w, hwS⟩
          invFun := fun ⟨w, hwS⟩ ↦ ⟨⟨w, fun h ↦ huS (h ▸ hwS)⟩, hwS⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      exact Nat.card_congr eS

/-- Every finite graph `(Γ, R)` admits an injective Serre graph morphism from a finite tail-free
induced subgraph `(Γ', R')` preserving connectedness and the cardinality of the ramified locus. -/
theorem exists_tailFree_subgraph (Γ : SerreGraph.{uV, uE}) [Finite Γ.V] [Finite Γ.E]
    (R : Set Γ.V) :
    ∃ (Γ' : SerreGraph.{uV, uE}) (_ : Fintype Γ'.V) (_ : Fintype Γ'.E) (φ : Γ'.Hom Γ),
      Function.Injective φ.mapV ∧ Function.Injective φ.mapE ∧
      IsTailFree Γ' {u : Γ'.V | φ.mapV u ∈ R} ∧
      (Γ.Connected → Γ'.Connected) ∧
      Nat.card {u : Γ'.V | φ.mapV u ∈ R} = Nat.card R := by
  obtain ⟨hFV⟩ : Nonempty (Fintype Γ.V) := ⟨Fintype.ofFinite Γ.V⟩
  obtain ⟨hFE⟩ : Nonempty (Fintype Γ.E) := ⟨Fintype.ofFinite Γ.E⟩
  exact exists_tailFree_subgraph_aux (@Fintype.card Γ.V hFV) Γ hFV hFE R (le_refl _)

/-- Repaired at-most-two-ramified-vertices criterion: if `(Γ, R)` has finitely many ramified
vertices with `Nat.card R ≤ 2` and satisfies admissible edge coverage, then `(Γ, R)` has a
segment decomposition and is SeAl-segmentable. -/
theorem segmentDecomposition_of_card_ramified_le_two (Γ : SerreGraph) (R : Set Γ.V)
    (hfin : R.Finite) (hcard : Nat.card R ≤ 2) (hcov : HasAdmissibleEdgeCoverage Γ R) :
    HasSegmentDecomposition Γ R ∧ IsSealSegmentable Γ R := by
  have hweak : HasWeakSegmentDecomposition Γ R := by
    intro x y _
    by_contra hpair
    obtain ⟨hFR⟩ : Nonempty (Fintype R) := ⟨hfin.fintype⟩
    have hpos : 0 < Nat.card R := by
      rw [@Nat.card_eq_fintype_card R hFR]
      exact (@Fintype.card_pos_iff R hFR).mpr ⟨⟨x.1, x.2.2.2.1⟩⟩
    have hxne : (⟨x.1, x.2.2.2.1⟩ : R) ≠ ⟨x.2.1, x.2.2.2.2.1⟩ :=
      fun h ↦ x.2.2.2.2.2.1 (congrArg Subtype.val h)
    rcases x with ⟨xa, xb, px⟩
    rcases y with ⟨ya, yb, py⟩
    dsimp only at hxne hpair
    by_cases hy1_in : ya = xa ∨ ya = xb
    · have hy2_not : yb ≠ xa ∧ yb ≠ xb := by
        refine ⟨fun h ↦ hpair ?_, fun h ↦ hpair ?_⟩
        · rcases hy1_in with h1 | h1
          · exact absurd (h1.trans h.symm) py.2.2.2.1
          · rw [h1, h, Sym2.eq_swap]
        · rcases hy1_in with h1 | h1
          · rw [h1, h]
          · exact absurd (h1.trans h.symm) py.2.2.2.1
      exact not_card_le_two_of_three_distinct hcard hpos hxne
        (a := ⟨xa, px.2.1⟩) (b := ⟨xb, px.2.2.1⟩) (c := ⟨yb, py.2.2.1⟩)
        (fun h ↦ hy2_not.1 (congrArg Subtype.val h).symm)
        (fun h ↦ hy2_not.2 (congrArg Subtype.val h).symm)
    · push Not at hy1_in
      exact not_card_le_two_of_three_distinct hcard hpos hxne
        (a := ⟨xa, px.2.1⟩) (b := ⟨xb, px.2.2.1⟩) (c := ⟨ya, py.2.1⟩)
        (fun h ↦ hy1_in.1 (congrArg Subtype.val h).symm)
        (fun h ↦ hy1_in.2 (congrArg Subtype.val h).symm)
  have hseg : HasSegmentDecomposition Γ R :=
    (hasSegmentDecomposition_iff_weak_and_covered Γ R).mpr ⟨hweak, hcov⟩
  exact ⟨hseg, (hasSegmentDecomposition_iff_isSealSegmentable Γ R).mp hseg⟩

private def c2Graph : SerreGraph where
  V := Fin 2
  E := Fin 2 × Fin 2
  src e := e.1
  rev e := (e.1 + 1, e.2)
  rev_rev e := by
    rcases e with ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> rfl
  rev_ne e he := by
    rcases e with ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> cases he

private theorem c2Graph_connected : c2Graph.Connected := by
  let v₀ : c2Graph.V := Fin.mk 0 (by decide)
  let e₀ : c2Graph.E := (Fin.mk 0 (by decide), Fin.mk 0 (by decide))
  refine (SerreGraph.connected_iff c2Graph).mpr ⟨⟨v₀⟩,
    SerreGraph.preconnected_of_forall_nonempty_path c2Graph v₀ fun b ↦ ?_⟩
  rcases b with ⟨b, hb⟩
  rcases b with _ | _ | b
  · exact ⟨.nil⟩
  · exact ⟨Quiver.Path.nil.cons ⟨e₀, rfl, rfl⟩⟩
  · omega

private theorem c2Graph_tailFree :
    IsTailFree c2Graph (∅ : Set c2Graph.V) := by
  rw [isTailFree_iff]
  intro u
  rw [isTailVertex_iff]
  rintro ⟨_, v, _, htgt, q, _, huniq⟩
  let e₀ : c2Graph.E := (u, Fin.mk 0 (by decide))
  let e₁ : c2Graph.E := (u, Fin.mk 1 (by decide))
  have hv0 : c2Graph.tgt e₀ = v := htgt e₀ rfl
  have hq0 : c2Graph.edge e₀ = q := huniq (c2Graph.edge e₀) (by
    change c2Graph.edgeEnds (c2Graph.edge e₀) = s(u, v)
    rw [c2Graph.edgeEnds_edge]
    exact congrArg (fun x ↦ s(u, x)) hv0)
  have hq1 : c2Graph.edge e₁ = q := huniq (c2Graph.edge e₁) (by
    change c2Graph.edgeEnds (c2Graph.edge e₁) = s(u, v)
    rw [c2Graph.edgeEnds_edge]
    have hv1 : c2Graph.tgt e₁ = v := htgt e₁ rfl
    exact congrArg (fun x ↦ s(u, x)) hv1)
  have hedge : c2Graph.edge e₀ = c2Graph.edge e₁ := hq0.trans hq1.symm
  rcases (c2Graph.edge_eq_iff e₀ e₁).mp hedge with h | h
  · have h' : (0 : ℕ) = 1 := congrArg (fun x : c2Graph.E ↦ x.2.1) h
    contradiction
  · rcases u with ⟨u, hu⟩
    rcases u with _ | _ | u
    · have h' : (0 : ℕ) = 1 := congrArg (fun x : c2Graph.E ↦ x.1.1) h
      contradiction
    · have h' : (1 : ℕ) = 0 := congrArg (fun x : c2Graph.E ↦ x.1.1) h
      contradiction
    · omega

/-- Counterexample for `|R| = 0`: the 2-cycle with no ramified vertices is finite, connected,
tail-free, and satisfies `|R| ≤ 2`, yet has no segment decomposition and is not SeAl-segmentable. -/
theorem lemma_4_4_counterexample_zero_ramified :
    ∃ (Γ : SerreGraph.{0, 0}) (_ : Fintype Γ.V) (_ : Fintype Γ.E) (R : Set Γ.V),
      Γ.Connected ∧ IsTailFree Γ R ∧ R.Finite ∧ Nat.card R = 0 ∧
      ¬ HasSegmentDecomposition Γ R ∧ ¬ IsSealSegmentable Γ R := by
  let eV : Fin 2 ≃ c2Graph.V :=
    { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let eE : (Fin 2 × Fin 2) ≃ c2Graph.E :=
    { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hFV : Fintype c2Graph.V := Fintype.ofEquiv (Fin 2) eV
  have hFE : Fintype c2Graph.E := Fintype.ofEquiv (Fin 2 × Fin 2) eE
  let e₀ : c2Graph.E := (Fin.mk 0 (by decide), Fin.mk 0 (by decide))
  refine ⟨c2Graph, hFV, hFE, ∅, c2Graph_connected, c2Graph_tailFree,
    Set.finite_empty, by simp, ?_, ?_⟩
  · rw [hasSegmentDecomposition_iff_weak_and_covered]
    rintro ⟨_, hcov⟩
    rw [hasAdmissibleEdgeCoverage_iff] at hcov
    rcases hcov (c2Graph.edge e₀) with ⟨_, _, _, hp, _⟩ | ⟨_, _, hp, _⟩
    · exact hp.1
    · exact hp.1.1
  · rw [← hasSegmentDecomposition_iff_isSealSegmentable,
      hasSegmentDecomposition_iff_weak_and_covered]
    rintro ⟨_, hcov⟩
    rw [hasAdmissibleEdgeCoverage_iff] at hcov
    rcases hcov (c2Graph.edge e₀) with ⟨_, _, _, hp, _⟩ | ⟨_, _, hp, _⟩
    · exact hp.1
    · exact hp.1.1

private theorem bridge_loop_contradiction {Γ : SerreGraph} {v₀ v₁ : Γ.V} (hne : v₁ ≠ v₀)
    (e₁ : Quiver.Hom v₀ v₁) (p' : Γ.Path v₁ v₀)
    (hred : SerreGraph.Path.IsReduced Γ (e₁.toPath.comp p'))
    (htail : (Path.vertices Γ (e₁.toPath.comp p')).tail.Nodup)
    (hp' : ∀ {y : Γ.V} (p'' : Γ.Path v₁ y) (e : Quiver.Hom y v₀),
      p' = p''.cons e → y = v₁ ∧ e.1 = Γ.rev e₁.1) : False := by
  cases p' with
  | nil => exact hne rfl
  | @cons y z p'' e =>
    obtain ⟨hy, hrev⟩ := hp' p'' e rfl
    subst y
    cases p'' with
    | nil =>
      change SerreGraph.Path.IsReduced Γ ((Quiver.Path.nil.cons e₁).cons e) at hred
      rw [SerreGraph.Path.isReduced_cons_cons] at hred
      exact hred.2 hrev
    | @cons w z' q f =>
      change (Path.vertices Γ ((e₁.toPath.comp (q.cons f)).cons e)).tail.Nodup at htail
      rw [Path.vertices_cons, Path.vertices_toPath_comp, Path.vertices_cons,
        List.cons_append, List.tail_cons] at htail
      exact (List.nodup_append.mp htail.of_append_left).2.2 v₁
        (Path.start_mem_vertices Γ q) v₁ (List.mem_singleton_self v₁) rfl

private def lollipopSrc : Fin 6 → Fin 3
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 2
  | 4 => 1
  | 5 => 2

private def lollipopRev : Fin 6 → Fin 6
  | 0 => 1
  | 1 => 0
  | 2 => 3
  | 3 => 2
  | 4 => 5
  | 5 => 4

private def lollipopGraph : SerreGraph where
  V := Fin 3
  E := Fin 6
  src := lollipopSrc
  rev := lollipopRev
  rev_rev e := by fin_cases e <;> rfl
  rev_ne e he := by fin_cases e <;> cases he

private theorem lollipopGraph_connected : lollipopGraph.Connected := by
  let v₀ : lollipopGraph.V := Fin.mk 0 (by decide)
  let e₀ : lollipopGraph.E := Fin.mk 0 (by decide)
  let e₂ : lollipopGraph.E := Fin.mk 2 (by decide)
  refine (SerreGraph.connected_iff lollipopGraph).mpr ⟨⟨v₀⟩,
    SerreGraph.preconnected_of_forall_nonempty_path lollipopGraph v₀ fun b ↦ ?_⟩
  rcases Nat.lt_trichotomy b.1 1 with h0 | h1 | h2
  · have hbv : b = v₀ := Fin.ext (Nat.lt_one_iff.mp h0)
    rw [hbv]; exact ⟨.nil⟩
  · have hbv : b = lollipopGraph.tgt e₀ := Fin.ext h1
    rw [hbv]; exact ⟨Quiver.Path.nil.cons ⟨e₀, rfl, rfl⟩⟩
  · have hbv : b = lollipopGraph.tgt e₂ := Fin.ext (show b.1 = 2 by omega)
    rw [hbv]
    let p₁ : lollipopGraph.Path v₀ (lollipopGraph.tgt e₀) :=
      Quiver.Path.nil.cons ⟨e₀, rfl, rfl⟩
    exact ⟨p₁.cons ⟨e₂, rfl, rfl⟩⟩

private theorem lollipopGraph_tailFree
    (v₀ : lollipopGraph.V) (hv₀ : v₀.1 = 0) :
    IsTailFree lollipopGraph ({v₀} : Set lollipopGraph.V) := by
  let v₂ : lollipopGraph.V := Fin.mk 2 (by decide)
  let e₁ : lollipopGraph.E := Fin.mk 1 (by decide)
  let e₂ : lollipopGraph.E := Fin.mk 2 (by decide)
  let e₃ : lollipopGraph.E := Fin.mk 3 (by decide)
  let e₅ : lollipopGraph.E := Fin.mk 5 (by decide)
  rw [isTailFree_iff]
  intro u
  rw [isTailVertex_iff]
  rintro ⟨huR, v, _, htgt, q, _, huniq⟩
  obtain ⟨u, hu, rfl⟩ : ∃ (n : ℕ) (hn : n < 3), u = (⟨n, hn⟩ : Fin 3) :=
    ⟨u.1, u.2, Fin.ext rfl⟩
  rcases u with _ | _ | _ | u
  · exact huR (Fin.ext hv₀.symm)
  · have h1 : (0 : ℕ) = 2 := congrArg Fin.val ((htgt e₁ rfl).trans (htgt e₂ rfl).symm)
    contradiction
  · have hq3 : lollipopGraph.edge e₃ = q := huniq (lollipopGraph.edge e₃) (by
      change lollipopGraph.edgeEnds (lollipopGraph.edge e₃) = s(v₂, v)
      rw [lollipopGraph.edgeEnds_edge]
      exact congrArg (fun x ↦ s(v₂, x)) (htgt e₃ rfl))
    have hq5 : lollipopGraph.edge e₅ = q := huniq (lollipopGraph.edge e₅) (by
      change lollipopGraph.edgeEnds (lollipopGraph.edge e₅) = s(v₂, v)
      rw [lollipopGraph.edgeEnds_edge]
      exact congrArg (fun x ↦ s(v₂, x)) (htgt e₅ rfl))
    have hedge : lollipopGraph.edge e₃ = lollipopGraph.edge e₅ := hq3.trans hq5.symm
    rcases (lollipopGraph.edge_eq_iff e₃ e₅).mp hedge with h | h
    · have h' : (3 : ℕ) = 5 := congrArg Fin.val h; contradiction
    · have h' : (3 : ℕ) = 4 := congrArg Fin.val h; contradiction
  · omega

private theorem lollipop_no_closed_at_zero (v₀ v₁ : lollipopGraph.V)
    (hv₀ : v₀.1 = 0) (hv₁ : v₁.1 = 1) (p : lollipopGraph.Path v₀ v₀) :
    ¬ IsSimpleClosedPathAt lollipopGraph ({v₀} : Set lollipopGraph.V) v₀ p := by
  let e₀ : lollipopGraph.E := Fin.mk 0 (by decide)
  have hne10 : v₁ ≠ v₀ := fun h ↦ by
    have h' : (1 : ℕ) = 0 := hv₁.symm.trans ((congrArg Fin.val h).trans hv₀)
    contradiction
  rw [isSimpleClosedPathAt_iff]
  rintro ⟨_, hpos, hred, htail, _⟩
  obtain ⟨x, e₁, p', hp_eq⟩ := Path.exists_toPath_comp_of_pos lollipopGraph p hpos
  rcases e₁ with ⟨⟨e₁, he1b⟩, hs1, ht1⟩
  have he₁ : e₁ = 0 := by
    rcases e₁ with _ | _ | _ | _ | _ | _ | e₁
    · rfl
    · have h' : (1 : ℕ) = 0 := (congrArg Fin.val hs1).trans hv₀; contradiction
    · have h' : (1 : ℕ) = 0 := (congrArg Fin.val hs1).trans hv₀; contradiction
    · have h' : (2 : ℕ) = 0 := (congrArg Fin.val hs1).trans hv₀; contradiction
    · have h' : (1 : ℕ) = 0 := (congrArg Fin.val hs1).trans hv₀; contradiction
    · have h' : (2 : ℕ) = 0 := (congrArg Fin.val hs1).trans hv₀; contradiction
    · omega
  subst he₁
  have hx : v₁ = x := Fin.ext (hv₁.trans (congrArg Fin.val ht1))
  subst hx
  refine bridge_loop_contradiction hne10 ⟨e₀, hs1, ht1⟩ p'
    (hp_eq ▸ hred) (hp_eq ▸ htail) (fun p'' ⟨⟨e₂, he2b⟩, hs2, ht2⟩ _ ↦ ?_)
  have he₂ : e₂ = 1 := by
    rcases e₂ with _ | _ | _ | _ | _ | _ | e₂
    · have h' : (1 : ℕ) = 0 := (congrArg Fin.val ht2).trans hv₀; contradiction
    · rfl
    · have h' : (2 : ℕ) = 0 := (congrArg Fin.val ht2).trans hv₀; contradiction
    · have h' : (1 : ℕ) = 0 := (congrArg Fin.val ht2).trans hv₀; contradiction
    · have h' : (2 : ℕ) = 0 := (congrArg Fin.val ht2).trans hv₀; contradiction
    · have h' : (1 : ℕ) = 0 := (congrArg Fin.val ht2).trans hv₀; contradiction
    · omega
  subst he₂
  have hy : _ = v₁ := Fin.ext ((congrArg Fin.val hs2).symm.trans hv₁.symm)
  exact ⟨hy, rfl⟩

/-- Counterexample for `|R| = 1`: a lollipop graph with one ramified vertex and an attached
unramified 2-cycle is finite, connected, tail-free, and satisfies `|R| = 1 ≤ 2`, yet has no
segment decomposition and is not SeAl-segmentable. -/
theorem lemma_4_4_counterexample_one_ramified :
    ∃ (Γ : SerreGraph.{0, 0}) (_ : Fintype Γ.V) (_ : Fintype Γ.E) (R : Set Γ.V),
      Γ.Connected ∧ IsTailFree Γ R ∧ R.Finite ∧ Nat.card R = 1 ∧
      ¬ HasSegmentDecomposition Γ R ∧ ¬ IsSealSegmentable Γ R := by
  let eV : Fin 3 ≃ lollipopGraph.V :=
    { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let eE : Fin 6 ≃ lollipopGraph.E :=
    { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hFV : Fintype lollipopGraph.V := Fintype.ofEquiv (Fin 3) eV
  have hFE : Fintype lollipopGraph.E := Fintype.ofEquiv (Fin 6) eE
  let v₀ : lollipopGraph.V := Fin.mk 0 (by decide)
  let v₁ : lollipopGraph.V := Fin.mk 1 (by decide)
  let e₀ : lollipopGraph.E := Fin.mk 0 (by decide)
  let R : Set lollipopGraph.V := {v₀}
  have hnot_cov : ¬ HasAdmissibleEdgeCoverage lollipopGraph R := by
    rw [hasAdmissibleEdgeCoverage_iff]
    intro hcov
    rcases hcov (lollipopGraph.edge e₀) with ⟨v, v', p, hp, _⟩ | ⟨v, p, hp, _⟩
    · have hv : v = v₀ := hp.1
      have hv' : v' = v₀ := hp.2.1
      exact hp.2.2.1 (hv.trans hv'.symm)
    · have hv : v = v₀ := hp.1.1
      subst hv
      exact lollipop_no_closed_at_zero v₀ v₁ rfl rfl p hp.1
  have hcard : Nat.card R = 1 := by
    let e : Unit ≃ R :=
      { toFun := fun _ ↦ ⟨v₀, rfl⟩
        invFun := fun _ ↦ ()
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨_, hu⟩ ↦ Subtype.ext hu.symm }
    rw [← Nat.card_congr e]
    simp
  refine ⟨lollipopGraph, hFV, hFE, R, lollipopGraph_connected,
    lollipopGraph_tailFree v₀ rfl, Set.finite_singleton v₀, hcard, ?_, ?_⟩
  · rw [hasSegmentDecomposition_iff_weak_and_covered]
    exact fun ⟨_, hcov⟩ ↦ hnot_cov hcov
  · rw [← hasSegmentDecomposition_iff_isSealSegmentable,
      hasSegmentDecomposition_iff_weak_and_covered]
    exact fun ⟨_, hcov⟩ ↦ hnot_cov hcov

private def twoRamifiedSrc : Fin 8 → Fin 4
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 2
  | 4 => 1
  | 5 => 2
  | 6 => 0
  | 7 => 3

private def twoRamifiedRev : Fin 8 → Fin 8
  | 0 => 1
  | 1 => 0
  | 2 => 3
  | 3 => 2
  | 4 => 5
  | 5 => 4
  | 6 => 7
  | 7 => 6

private def twoRamifiedGraph : SerreGraph where
  V := Fin 4
  E := Fin 8
  src := twoRamifiedSrc
  rev := twoRamifiedRev
  rev_rev e := by fin_cases e <;> rfl
  rev_ne e he := by fin_cases e <;> cases he

private theorem twoRamifiedGraph_connected : twoRamifiedGraph.Connected := by
  let v₀ : twoRamifiedGraph.V := Fin.mk 0 (by decide)
  let e₀ : twoRamifiedGraph.E := Fin.mk 0 (by decide)
  let e₂ : twoRamifiedGraph.E := Fin.mk 2 (by decide)
  let e₆ : twoRamifiedGraph.E := Fin.mk 6 (by decide)
  refine (SerreGraph.connected_iff twoRamifiedGraph).mpr ⟨⟨v₀⟩,
    SerreGraph.preconnected_of_forall_nonempty_path twoRamifiedGraph v₀ fun b ↦ ?_⟩
  rcases Nat.lt_trichotomy b.1 1 with h0 | h1 | hgt1
  · have hbv : b = v₀ := Fin.ext (Nat.lt_one_iff.mp h0)
    rw [hbv]; exact ⟨.nil⟩
  · have hbv : b = twoRamifiedGraph.tgt e₀ := Fin.ext h1
    rw [hbv]; exact ⟨Quiver.Path.nil.cons ⟨e₀, rfl, rfl⟩⟩
  · rcases Nat.lt_trichotomy b.1 2 with hlt2 | h2 | hgt2
    · omega
    · have hbv : b = twoRamifiedGraph.tgt e₂ := Fin.ext h2
      rw [hbv]
      let p₁ : twoRamifiedGraph.Path v₀ (twoRamifiedGraph.tgt e₀) :=
        Quiver.Path.nil.cons ⟨e₀, rfl, rfl⟩
      exact ⟨p₁.cons ⟨e₂, rfl, rfl⟩⟩
    · have hbv : b = twoRamifiedGraph.tgt e₆ := Fin.ext (show b.1 = 3 by omega)
      rw [hbv]
      refine ⟨?_⟩
      exact Quiver.Path.nil.cons ⟨e₆, rfl, rfl⟩

private theorem twoRamifiedGraph_tailFree
    (v₀ v₃ : twoRamifiedGraph.V) (hv₀ : v₀.1 = 0) (hv₃ : v₃.1 = 3) :
    IsTailFree twoRamifiedGraph ({v₀, v₃} : Set twoRamifiedGraph.V) := by
  let v₂ : twoRamifiedGraph.V := Fin.mk 2 (by decide)
  let e₁ : twoRamifiedGraph.E := Fin.mk 1 (by decide)
  let e₂ : twoRamifiedGraph.E := Fin.mk 2 (by decide)
  let e₃ : twoRamifiedGraph.E := Fin.mk 3 (by decide)
  let e₅ : twoRamifiedGraph.E := Fin.mk 5 (by decide)
  rw [isTailFree_iff]
  intro u
  rw [isTailVertex_iff]
  rintro ⟨huR, v, _, htgt, q, _, huniq⟩
  obtain ⟨u, hu, rfl⟩ : ∃ (n : ℕ) (hn : n < 4), u = (⟨n, hn⟩ : Fin 4) :=
    ⟨u.1, u.2, Fin.ext rfl⟩
  rcases u with _ | _ | _ | _ | u
  · exact huR (Or.inl (Fin.ext hv₀.symm))
  · have h1 : (0 : ℕ) = 2 := congrArg Fin.val ((htgt e₁ rfl).trans (htgt e₂ rfl).symm)
    contradiction
  · have hq3 : twoRamifiedGraph.edge e₃ = q :=
      huniq (twoRamifiedGraph.edge e₃) (by
        change twoRamifiedGraph.edgeEnds (twoRamifiedGraph.edge e₃) = s(v₂, v)
        rw [twoRamifiedGraph.edgeEnds_edge]
        exact congrArg (fun x ↦ s(v₂, x)) (htgt e₃ rfl))
    have hq5 : twoRamifiedGraph.edge e₅ = q :=
      huniq (twoRamifiedGraph.edge e₅) (by
        change twoRamifiedGraph.edgeEnds (twoRamifiedGraph.edge e₅) = s(v₂, v)
        rw [twoRamifiedGraph.edgeEnds_edge]
        exact congrArg (fun x ↦ s(v₂, x)) (htgt e₅ rfl))
    have hedge : twoRamifiedGraph.edge e₃ = twoRamifiedGraph.edge e₅ := hq3.trans hq5.symm
    rcases (twoRamifiedGraph.edge_eq_iff e₃ e₅).mp hedge with h | h
    · have h' : (3 : ℕ) = 5 := congrArg Fin.val h; contradiction
    · have h' : (3 : ℕ) = 4 := congrArg Fin.val h; contradiction
  · exact huR (Or.inr (Fin.ext hv₃.symm))
  · omega

private theorem twoRamified_zero_mem_of_path_to_three
    {v₀ v₁ v₂ v₃ a : twoRamifiedGraph.V}
    (hv₀ : v₀.1 = 0) (hv₁ : v₁.1 = 1) (hv₂ : v₂.1 = 2) (hv₃ : v₃.1 = 3)
    (ha : a = v₁ ∨ a = v₂) (p : twoRamifiedGraph.Path a v₃) :
    v₀ ∈ Path.vertices twoRamifiedGraph p := by
  cases p with
  | nil =>
    rcases ha with h | h
    · have h' : (3 : ℕ) = 1 := hv₃.symm.trans ((congrArg Fin.val h).trans hv₁); contradiction
    · have h' : (3 : ℕ) = 2 := hv₃.symm.trans ((congrArg Fin.val h).trans hv₂); contradiction
  | @cons y z p' e =>
    rcases e with ⟨⟨e, heb⟩, hs, ht⟩
    have hy : y = v₀ := by
      rcases e with _ | _ | _ | _ | _ | _ | _ | _ | e
      · have h' : (1 : ℕ) = 3 := (congrArg Fin.val ht).trans hv₃; contradiction
      · have h' : (0 : ℕ) = 3 := (congrArg Fin.val ht).trans hv₃; contradiction
      · have h' : (2 : ℕ) = 3 := (congrArg Fin.val ht).trans hv₃; contradiction
      · have h' : (1 : ℕ) = 3 := (congrArg Fin.val ht).trans hv₃; contradiction
      · have h' : (2 : ℕ) = 3 := (congrArg Fin.val ht).trans hv₃; contradiction
      · have h' : (1 : ℕ) = 3 := (congrArg Fin.val ht).trans hv₃; contradiction
      · exact Fin.ext ((congrArg Fin.val hs).symm.trans hv₀.symm)
      · have h' : (0 : ℕ) = 3 := (congrArg Fin.val ht).trans hv₃; contradiction
      · omega
    rw [Path.vertices_cons]
    exact List.mem_append_left _ (hy ▸ Path.end_mem_vertices twoRamifiedGraph p')

private theorem twoRamified_zero_mem_of_path_from_three
    {v₀ v₁ v₂ v₃ b : twoRamifiedGraph.V}
    (hv₀ : v₀.1 = 0) (hv₁ : v₁.1 = 1) (hv₂ : v₂.1 = 2) (hv₃ : v₃.1 = 3)
    (hb : b = v₁ ∨ b = v₂) (p : twoRamifiedGraph.Path v₃ b) :
    v₀ ∈ Path.vertices twoRamifiedGraph p := by
  have hmem := twoRamified_zero_mem_of_path_to_three hv₀ hv₁ hv₂ hv₃ hb p.reverse
  rw [Path.vertices_reverse, List.mem_reverse] at hmem
  exact hmem

private theorem twoRamified_bridge_not_on_open
    (v₀ v₁ v₂ v₃ : twoRamifiedGraph.V)
    (hv₀ : v₀.1 = 0) (hv₁ : v₁.1 = 1) (hv₂ : v₂.1 = 2) (hv₃ : v₃.1 = 3)
    {v v' : twoRamifiedGraph.V} (p : twoRamifiedGraph.Path v v')
    (hp : IsOpenAdmissiblePath twoRamifiedGraph ({v₀, v₃} : Set twoRamifiedGraph.V) v v' p) :
    twoRamifiedGraph.edge (Fin.mk 0 (by decide)) ∉ Path.edgeSet twoRamifiedGraph p := by
  have hne10 : v₁ ≠ v₀ := fun h ↦ by
    have h' : (1 : ℕ) = 0 := hv₁.symm.trans ((congrArg Fin.val h).trans hv₀); contradiction
  intro hedge
  obtain ⟨_, ht⟩ := Path.endpoints_mem_of_mem_edgeSet twoRamifiedGraph p hedge
  have h1eq : twoRamifiedGraph.tgt (Fin.mk 0 (by decide)) = v₁ := Fin.ext hv₁.symm
  have h1mem : v₁ ∈ Path.vertices twoRamifiedGraph p := h1eq ▸ ht
  obtain ⟨q, r, rfl⟩ := Path.exists_comp_of_mem_vertices twoRamifiedGraph p h1mem
  have hnd := hp.2.2.2.1
  rcases hp.1 with hv | hv <;> subst v <;> rcases hp.2.1 with hv' | hv' <;> subst v'
  · exact hp.2.2.1 rfl
  · have hq_pos : 0 < q.length := by
      by_contra h0
      exact hne10 (q.eq_of_length_zero (Nat.eq_zero_of_not_pos h0)).symm
    have h0r : v₀ ∈ Path.vertices twoRamifiedGraph r :=
      twoRamified_zero_mem_of_path_to_three hv₀ hv₁ hv₂ hv₃ (Or.inl rfl) r
    have h0q : v₀ ∈ (Path.vertices twoRamifiedGraph q).dropLast := by
      cases q with
      | nil => simp at hq_pos
      | @cons y _ q' f =>
        rw [Path.vertices_cons, List.dropLast_concat]
        exact Path.start_mem_vertices twoRamifiedGraph q'
    rw [Path.vertices_comp_eq_dropLast] at hnd
    exact (List.nodup_append.mp hnd).2.2 v₀ h0q v₀ h0r rfl
  · have hr_pos : 0 < r.length := by
      by_contra h0
      exact hne10 (r.eq_of_length_zero (Nat.eq_zero_of_not_pos h0))
    have h0q : v₀ ∈ Path.vertices twoRamifiedGraph q :=
      twoRamified_zero_mem_of_path_from_three hv₀ hv₁ hv₂ hv₃ (Or.inl rfl) q
    rw [Path.vertices_comp] at hnd
    cases r with
    | nil => simp at hr_pos
    | @cons y _ r' e =>
      rw [Path.vertices_eq_cons_internalVertices_append twoRamifiedGraph (r'.cons e) (by simp),
        List.tail_cons] at hnd
      exact (List.nodup_append.mp hnd).2.2 v₀ h0q v₀
        (List.mem_append_right _ (List.mem_singleton_self v₀)) rfl
  · exact hp.2.2.1 rfl

private theorem twoRamified_no_three_of_closed_zero
    (v₀ v₃ : twoRamifiedGraph.V) (hv₀ : v₀.1 = 0) (hv₃ : v₃.1 = 3)
    (p : twoRamifiedGraph.Path v₀ v₀)
    (hp : IsSimpleClosedPathAt twoRamifiedGraph ({v₀, v₃} : Set twoRamifiedGraph.V) v₀ p) :
    v₃ ∉ Path.vertices twoRamifiedGraph p := by
  have hne30 : v₃ ≠ v₀ := fun h ↦ by
    have h' : (3 : ℕ) = 0 := hv₃.symm.trans ((congrArg Fin.val h).trans hv₀)
    contradiction
  intro h3
  exact hp.2.2.2.2 v₃
    (Path.mem_internalVertices_of_mem_vertices twoRamifiedGraph p h3 hne30 hne30)
    (Or.inr rfl)

private theorem twoRamified_bridge_not_on_closed
    (v₀ v₁ v₂ v₃ : twoRamifiedGraph.V)
    (hv₀ : v₀.1 = 0) (hv₁ : v₁.1 = 1) (hv₂ : v₂.1 = 2) (hv₃ : v₃.1 = 3)
    {v : twoRamifiedGraph.V} (p : twoRamifiedGraph.Path v v)
    (hp : IsSimpleClosedPathAt twoRamifiedGraph ({v₀, v₃} : Set twoRamifiedGraph.V) v p) :
    twoRamifiedGraph.edge (Fin.mk 0 (by decide)) ∉ Path.edgeSet twoRamifiedGraph p := by
  let e₀ : twoRamifiedGraph.E := Fin.mk 0 (by decide)
  have hne10 : v₁ ≠ v₀ := fun h ↦ by
    have h' : (1 : ℕ) = 0 := hv₁.symm.trans ((congrArg Fin.val h).trans hv₀); contradiction
  have hne30 : v₃ ≠ v₀ := fun h ↦ by
    have h' : (3 : ℕ) = 0 := hv₃.symm.trans ((congrArg Fin.val h).trans hv₀); contradiction
  have hne31 : v₃ ≠ v₁ := fun h ↦ by
    have h' : (3 : ℕ) = 1 := hv₃.symm.trans ((congrArg Fin.val h).trans hv₁); contradiction
  intro hedge
  obtain ⟨_, ht⟩ := Path.endpoints_mem_of_mem_edgeSet twoRamifiedGraph p hedge
  have h1eq : twoRamifiedGraph.tgt (Fin.mk 0 (by decide)) = v₁ := Fin.ext hv₁.symm
  have h1mem : v₁ ∈ Path.vertices twoRamifiedGraph p := h1eq ▸ ht
  rcases hp.1 with hv | hv <;> subst v
  · have hno3 := twoRamified_no_three_of_closed_zero v₀ v₃ hv₀ hv₃ p hp
    rcases hp with ⟨_, hpos, hred, htail, _⟩
    obtain ⟨x, e₁, p', hp_eq⟩ := Path.exists_toPath_comp_of_pos twoRamifiedGraph p hpos
    rcases e₁ with ⟨⟨e₁, he1b⟩, hs1, ht1⟩
    have he₁ : e₁ = 0 := by
      rcases e₁ with _ | _ | _ | _ | _ | _ | _ | _ | e₁
      · rfl
      · have h' : (1 : ℕ) = 0 := (congrArg Fin.val hs1).trans hv₀; contradiction
      · have h' : (1 : ℕ) = 0 := (congrArg Fin.val hs1).trans hv₀; contradiction
      · have h' : (2 : ℕ) = 0 := (congrArg Fin.val hs1).trans hv₀; contradiction
      · have h' : (1 : ℕ) = 0 := (congrArg Fin.val hs1).trans hv₀; contradiction
      · have h' : (2 : ℕ) = 0 := (congrArg Fin.val hs1).trans hv₀; contradiction
      · exfalso
        apply hno3
        have hxt : x = v₃ := Fin.ext ((congrArg Fin.val ht1).symm.trans hv₃.symm)
        rw [hp_eq, Path.vertices_toPath_comp]
        exact List.mem_cons_of_mem _ (hxt ▸ Path.start_mem_vertices twoRamifiedGraph p')
      · have h' : (3 : ℕ) = 0 := (congrArg Fin.val hs1).trans hv₀; contradiction
      · omega
    subst he₁
    have hx : v₁ = x := Fin.ext (hv₁.trans (congrArg Fin.val ht1))
    subst hx
    refine bridge_loop_contradiction hne10 ⟨e₀, hs1, ht1⟩ p'
      (hp_eq ▸ hred) (hp_eq ▸ htail) (fun p'' ⟨⟨e₂, he2b⟩, hs2, ht2⟩ hp'_eq ↦ ?_)
    have he₂ : e₂ = 1 := by
      rcases e₂ with _ | _ | _ | _ | _ | _ | _ | _ | e₂
      · have h' : (1 : ℕ) = 0 := (congrArg Fin.val ht2).trans hv₀; contradiction
      · rfl
      · have h' : (2 : ℕ) = 0 := (congrArg Fin.val ht2).trans hv₀; contradiction
      · have h' : (1 : ℕ) = 0 := (congrArg Fin.val ht2).trans hv₀; contradiction
      · have h' : (2 : ℕ) = 0 := (congrArg Fin.val ht2).trans hv₀; contradiction
      · have h' : (1 : ℕ) = 0 := (congrArg Fin.val ht2).trans hv₀; contradiction
      · have h' : (3 : ℕ) = 0 := (congrArg Fin.val ht2).trans hv₀; contradiction
      · exfalso
        apply hno3
        have hys : _ = v₃ := Fin.ext ((congrArg Fin.val hs2).symm.trans hv₃.symm)
        rw [hp_eq, hp'_eq, Path.vertices_toPath_comp, Path.vertices_cons]
        exact List.mem_cons_of_mem _
          (List.mem_append_left _ (hys ▸ Path.end_mem_vertices twoRamifiedGraph p''))
      · omega
    subst he₂
    have hy : _ = v₁ := Fin.ext ((congrArg Fin.val hs2).symm.trans hv₁.symm)
    exact ⟨hy, rfl⟩
  · obtain ⟨q, r, rfl⟩ := Path.exists_comp_of_mem_vertices twoRamifiedGraph p h1mem
    have hq_pos : 0 < q.length := by
      by_contra h0
      exact hne31 (q.eq_of_length_zero (Nat.eq_zero_of_not_pos h0))
    have hr_pos : 0 < r.length := by
      by_contra h0
      exact hne31 (r.eq_of_length_zero (Nat.eq_zero_of_not_pos h0)).symm
    have h0q : v₀ ∈ Path.vertices twoRamifiedGraph q :=
      twoRamified_zero_mem_of_path_from_three hv₀ hv₁ hv₂ hv₃ (Or.inl rfl) q
    have h0_int : v₀ ∈ Path.internalVertices twoRamifiedGraph (q.comp r) := by
      rw [Path.internalVertices_comp twoRamifiedGraph q r hq_pos hr_pos]
      exact List.mem_append_left _ (List.mem_append_left _
        (Path.mem_internalVertices_of_mem_vertices twoRamifiedGraph q h0q hne30.symm hne10.symm))
    exact hp.2.2.2.2 v₀ h0_int (Or.inl rfl)

/-- Counterexample for `|R| = 2`: a graph with two ramified vertices connected by an edge and
an unramified 2-cycle attached by a bridge is finite, connected, tail-free, and satisfies
`|R| = 2 ≤ 2`, yet has no segment decomposition and is not SeAl-segmentable. -/
theorem lemma_4_4_counterexample_two_ramified :
    ∃ (Γ : SerreGraph.{0, 0}) (_ : Fintype Γ.V) (_ : Fintype Γ.E) (R : Set Γ.V),
      Γ.Connected ∧ IsTailFree Γ R ∧ R.Finite ∧ Nat.card R = 2 ∧
      ¬ HasSegmentDecomposition Γ R ∧ ¬ IsSealSegmentable Γ R := by
  let eV : Fin 4 ≃ twoRamifiedGraph.V :=
    { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let eE : Fin 8 ≃ twoRamifiedGraph.E :=
    { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hFV : Fintype twoRamifiedGraph.V := Fintype.ofEquiv (Fin 4) eV
  have hFE : Fintype twoRamifiedGraph.E := Fintype.ofEquiv (Fin 8) eE
  let v₀ : twoRamifiedGraph.V := Fin.mk 0 (by decide)
  let v₁ : twoRamifiedGraph.V := Fin.mk 1 (by decide)
  let v₂ : twoRamifiedGraph.V := Fin.mk 2 (by decide)
  let v₃ : twoRamifiedGraph.V := Fin.mk 3 (by decide)
  let e₀ : twoRamifiedGraph.E := Fin.mk 0 (by decide)
  have hne30 : v₃ ≠ v₀ := fun h ↦ absurd (congrArg Fin.val h) (by decide)
  let R : Set twoRamifiedGraph.V := {v₀, v₃}
  have hnot_cov : ¬ HasAdmissibleEdgeCoverage twoRamifiedGraph R := by
    rw [hasAdmissibleEdgeCoverage_iff]
    intro hcov
    rcases hcov (twoRamifiedGraph.edge e₀) with
        ⟨v, v', p, hp, hedge⟩ | ⟨v, p, hp, hedge⟩
    · exact twoRamified_bridge_not_on_open v₀ v₁ v₂ v₃ rfl rfl rfl rfl p hp hedge
    · exact twoRamified_bridge_not_on_closed v₀ v₁ v₂ v₃ rfl rfl rfl rfl p hp.1 hedge
  have hcard : Nat.card R = 2 := by
    let e : Bool ≃ R :=
      { toFun := fun b ↦ Bool.rec ⟨v₃, Or.inr rfl⟩ ⟨v₀, Or.inl rfl⟩ b
        invFun := fun ⟨u, _⟩ ↦ @decide (u = v₀) (instDecidableEqFin 4 u v₀)
        left_inv := fun b ↦ by
          cases b
          · exact @decide_eq_false (v₃ = v₀) (instDecidableEqFin 4 v₃ v₀) hne30
          · rfl
        right_inv := fun ⟨u, hu⟩ ↦ by
          rcases hu with rfl | rfl
          · rfl
          · dsimp only
            rw [@decide_eq_false (v₃ = v₀) (instDecidableEqFin 4 v₃ v₀) hne30] }
    rw [← Nat.card_congr e]
    simp
  refine ⟨twoRamifiedGraph, hFV, hFE, R, twoRamifiedGraph_connected,
    twoRamifiedGraph_tailFree v₀ v₃ rfl rfl, (Set.finite_singleton v₃).insert v₀, hcard, ?_, ?_⟩
  · rw [hasSegmentDecomposition_iff_weak_and_covered]
    exact fun ⟨_, hcov⟩ ↦ hnot_cov hcov
  · rw [← hasSegmentDecomposition_iff_isSealSegmentable,
      hasSegmentDecomposition_iff_weak_and_covered]
    exact fun ⟨_, hcov⟩ ↦ hnot_cov hcov

end TailPruningAndTwoRamifiedLemma

end Papers.arxiv_2508_15677
