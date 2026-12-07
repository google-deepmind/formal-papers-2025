module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jozsef Solymosi, "On the Turán number of the $G_{3\times 3}$ in linear hypergraphs",
arXiv:2504.16973v3, https://arxiv.org/abs/2504.16973. Original paper copyright (c) 2025 Jozsef
Solymosi, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2504_16973.GishbolinerShapira
public import Papers.arxiv_2504_16973.SubsetCovering

import Mathlib.Data.Nat.Nth

/-!
# Selected-Subset Two-Parabola Hypergraph and Solymosi's `(1/12 - o(1)) n^2` Theorem

Formalization of the selected-subset two-parabola hypergraph and Theorem 1 from
Section 2 of József Solymosi, *On the Turán number of the $G_{3\times 3}$ in linear hypergraphs*
(`arXiv:2504.16973v3`):

1. **Selected-subset two-parabola hypergraph**: `selectedParabolaHypergraph F S` on
   `F ⊕ {y : F // y ∈ S}` preserving linearity (`isLinear_selectedParabolaHypergraph`) and
   $G_{3\times 3}$-freeness in characteristic $\ne 2$
   (`not_embeds_gridHypergraph_three_selectedParabolaHypergraph`) with exact edge count
   `coveringCount (secantPairsOnV2 F) S`.
2. **Theorem 1 and concrete witnesses**: finite-field density sandwich
   `exists_selectedParabolaHypergraph_density_bounds`, the `(1/12 - o(1)) n^2` headline theorems
   `solymosi_main_theorem_tendsto`, `solymosi_main_theorem`, and
   `solymosi_main_theorem_linearExtremalNumber`, and a `10`-vertex witness on `ZMod 7`
   (`selectedParabolaHypergraph_zmod_seven_witness`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2504_16973`:

- `selectedVertexEmb`, `selectedSecantEdge`, `card_selectedSecantEdge`,
  `selectedParabolaHypergraph`, `mem_edges_selectedParabolaHypergraph_iff`,
  `card_edges_selectedParabolaHypergraph`, `isLinear_selectedParabolaHypergraph`,
  `not_embeds_gridHypergraph_three_selectedParabolaHypergraph`
- `exists_selectedParabolaHypergraph_density_bounds`, `solymosi_main_theorem_tendsto`,
  `solymosi_main_theorem`, `solymosi_main_theorem_linearExtremalNumber`,
  `selectedParabolaHypergraph_zmod_seven_witness`

## Source correspondence

- `main.tex` (Section 2, lines 105--189):
  - Selected-subset hypergraph on $V_1 \sqcup S$ (lines 131--137):
    `selectedParabolaHypergraph`, `card_edges_selectedParabolaHypergraph`,
    `isLinear_selectedParabolaHypergraph`,
    `not_embeds_gridHypergraph_three_selectedParabolaHypergraph`.
  - Theorem 1 (`\label{main}`, lines 105--108):
    `exists_selectedParabolaHypergraph_density_bounds`, `solymosi_main_theorem_tendsto`,
    `solymosi_main_theorem`, `solymosi_main_theorem_linearExtremalNumber`.

## Formalization notes

None in the main statements; see `CoveringErrata.lean` and `README.md` (`## Formalization Notes`)
for the covering-lemma error term bound $\delta_N \le 4/(9N^2)$ (`main.tex`, line 186) and minor
typos (lines 137, 144).
-/

public section

namespace Papers.arxiv_2504_16973

open Finset TauCeti

/-! ### Selected-subset two-parabola hypergraph on `F ⊕ {y : F // y ∈ S}` -/

section SelectedParabolaHypergraph

/-- Canonical embedding `F ⊕ {y : F // y ∈ S} ↪ F ⊕ F` sending `V_1` identically to `V_1` and
`S ⊆ V_2` via subtype inclusion into `V_2`. -/
def selectedVertexEmb (F : Type*) (S : Finset F) : F ⊕ {y : F // y ∈ S} ↪ F ⊕ F :=
  ⟨Sum.map id Subtype.val, Sum.map_injective.mpr ⟨Function.injective_id, Subtype.coe_injective⟩⟩

/-- Definitional unfolding of `selectedVertexEmb`. -/
lemma selectedVertexEmb_def (F : Type*) (S : Finset F) :
    selectedVertexEmb F S =
      ⟨Sum.map id Subtype.val,
        Sum.map_injective.mpr ⟨Function.injective_id, Subtype.coe_injective⟩⟩ := by rfl

/-- Evaluation of `selectedVertexEmb F S` on `Sum.inl x`. -/
@[simp, grind =]
theorem selectedVertexEmb_inl (F : Type*) (S : Finset F) (x : F) :
    selectedVertexEmb F S (Sum.inl x) = Sum.inl x := by rfl

/-- Evaluation of `selectedVertexEmb F S` on `Sum.inr y`. -/
@[simp, grind =]
theorem selectedVertexEmb_inr (F : Type*) (S : Finset F) (y : {y : F // y ∈ S}) :
    selectedVertexEmb F S (Sum.inr y) = Sum.inr y.1 := by rfl

/-- Hyperedge on `F ⊕ {y : F // y ∈ S}` attached to a two-point secant intersection pair
`q ∈ secantPairsOnV2 F` meeting `S`: picks `c ∈ S ∩ q` and the unique `2`-element secant pair
`p` on $V_1$ with `secantRoots p = q`, forming `insert (Sum.inr ⟨c, hcS⟩) (p.image Sum.inl)`. -/
noncomputable def selectedSecantEdge {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (S : Finset F) (q : Finset F) : Finset (F ⊕ {y : F // y ∈ S}) :=
  if h : q ∈ secantPairsOnV2 F ∧ (S ∩ q).Nonempty then
    let p := (existsUnique_secantPair_of_mem_secantPairsOnV2 h.1).choose
    let c := h.2.choose
    have hcS : c ∈ S := (Finset.mem_inter.mp h.2.choose_spec).1
    insert (Sum.inr ⟨c, hcS⟩) (p.image Sum.inl)
  else ∅

/-- Definitional unfolding of `selectedSecantEdge`. -/
lemma selectedSecantEdge_def {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (S : Finset F) (q : Finset F) :
    selectedSecantEdge S q =
      if h : q ∈ secantPairsOnV2 F ∧ (S ∩ q).Nonempty then
        let p := (existsUnique_secantPair_of_mem_secantPairsOnV2 h.1).choose
        let c := h.2.choose
        have hcS : c ∈ S := (Finset.mem_inter.mp h.2.choose_spec).1
        insert (Sum.inr ⟨c, hcS⟩) (p.image Sum.inl)
      else ∅ := by rfl

private lemma filter_isLeft_selectedSecantEdge {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {S q : Finset F} (hq : q ∈ secantPairsOnV2 F) (hSq : (S ∩ q).Nonempty) :
    (selectedSecantEdge S q).filter (fun v ↦ v.isLeft = true) =
      (existsUnique_secantPair_of_mem_secantPairsOnV2 hq).choose.image Sum.inl := by
  rw [selectedSecantEdge_def]
  split_ifs with h
  · ext v; simp only [mem_filter, mem_insert, mem_image]
    exact ⟨fun ⟨hmem, hv⟩ ↦ hmem.elim (fun hr ↦ by simp [hr] at hv) id,
      fun ⟨a, ha, ha'⟩ ↦ ⟨Or.inr ⟨a, ha, ha'⟩, by simp [← ha']⟩⟩
  · exact absurd ⟨hq, hSq⟩ h

/-- Every `selectedSecantEdge S q` for `q ∈ secantPairsOnV2 F` with `(S ∩ q).Nonempty` has
cardinality `3`. -/
theorem card_selectedSecantEdge {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {S q : Finset F} (hq : q ∈ secantPairsOnV2 F) (hSq : (S ∩ q).Nonempty) :
    #(selectedSecantEdge S q) = 3 := by
  rw [selectedSecantEdge_def]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp), card_image_of_injective _ Sum.inl_injective,
      (existsUnique_secantPair_of_mem_secantPairsOnV2 h.1).choose_spec.1.1]
  · exact absurd ⟨hq, hSq⟩ h

/-- The **selected-subset two-parabola `3`-uniform hypergraph** on `F ⊕ {y : F // y ∈ S}`
(Section 2 of Solymosi): vertices are $V_1 \sqcup S$, and each two-point secant intersection pair
`q ∈ secantPairsOnV2 F` meeting `S` contributes one edge `{Sum.inl a, Sum.inl b, Sum.inr c}`. -/
noncomputable def selectedParabolaHypergraph (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (S : Finset F) : UniformHypergraph 3 (F ⊕ {y : F // y ∈ S}) where
  edges := ((secantPairsOnV2 F).filter fun q ↦ (S ∩ q).Nonempty).image (selectedSecantEdge S)
  edge_card e he := by
    rcases mem_image.mp he with ⟨q, hq, rfl⟩
    exact card_selectedSecantEdge (mem_filter.mp hq).1 (mem_filter.mp hq).2

/-- Definitional unfolding of `selectedParabolaHypergraph`. -/
lemma selectedParabolaHypergraph_def (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (S : Finset F) :
    (selectedParabolaHypergraph F S).edges =
      ((secantPairsOnV2 F).filter fun q ↦ (S ∩ q).Nonempty).image (selectedSecantEdge S) := by
  rfl

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Characterization of hyperedges of `selectedParabolaHypergraph F S`. -/
theorem mem_edges_selectedParabolaHypergraph_iff {S : Finset F}
    {e : Finset (F ⊕ {y : F // y ∈ S})} :
    e ∈ (selectedParabolaHypergraph F S).edges ↔
      ∃ q ∈ secantPairsOnV2 F, (S ∩ q).Nonempty ∧ selectedSecantEdge S q = e := by
  rw [selectedParabolaHypergraph_def, mem_image]; simp only [mem_filter, and_assoc]

private lemma selectedSecantEdge_injOn (S : Finset F) :
    Set.InjOn (selectedSecantEdge S)
      ((secantPairsOnV2 F).filter fun q ↦ (S ∩ q).Nonempty) := by
  intro q₁ hq₁ q₂ hq₂ hEq
  rcases mem_filter.mp hq₁ with ⟨hq₁V, hq₁S⟩
  rcases mem_filter.mp hq₂ with ⟨hq₂V, hq₂S⟩
  have hL :
      (existsUnique_secantPair_of_mem_secantPairsOnV2 hq₁V).choose.image
          (Sum.inl : F → F ⊕ {y : F // y ∈ S}) =
        (existsUnique_secantPair_of_mem_secantPairsOnV2 hq₂V).choose.image Sum.inl := by
    rw [← filter_isLeft_selectedSecantEdge hq₁V hq₁S,
      ← filter_isLeft_selectedSecantEdge hq₂V hq₂S, hEq]
  have hp := image_injective Sum.inl_injective hL
  rw [← (existsUnique_secantPair_of_mem_secantPairsOnV2 hq₁V).choose_spec.1.2,
    ← (existsUnique_secantPair_of_mem_secantPairsOnV2 hq₂V).choose_spec.1.2, hp]

/-- Exact edge count of `selectedParabolaHypergraph F S`:
equals `coveringCount (secantPairsOnV2 F) S`. -/
theorem card_edges_selectedParabolaHypergraph (S : Finset F) :
    #(selectedParabolaHypergraph F S).edges = coveringCount (secantPairsOnV2 F) S := by
  rw [selectedParabolaHypergraph_def, coveringCount_def,
    card_image_of_injOn (selectedSecantEdge_injOn S)]

private lemma isEmbed_mapEmb {r : ℕ} {U V : Type*} [DecidableEq V]
    (H : UniformHypergraph r U) (f : U ↪ V) : H.IsEmbed (H.mapEmb f) f :=
  UniformHypergraph.isEmbed_iff.mpr ⟨f.injective,
    UniformHypergraph.isHom_iff.mpr fun e he ↦ by
      rw [← map_eq_image f e]
      exact UniformHypergraph.mem_mapEmb_edges_iff.mpr ⟨e, he, rfl⟩⟩

private lemma isLinear_of_isEmbed {r : ℕ} {U V : Type*} [DecidableEq V]
    {H : UniformHypergraph r U} {G : UniformHypergraph r V} {f : U ↪ V}
    (hf : H.IsEmbed G f) (hG : G.IsLinear) : H.IsLinear := by
  rcases UniformHypergraph.isEmbed_iff.mp hf with ⟨_, hhom⟩
  rw [UniformHypergraph.isLinear_iff_forall_ne_not_mem_both]
  intro e₁ he₁ e₂ he₂ hne u v huv ⟨hu₁, hv₁, hu₂, hv₂⟩
  exact UniformHypergraph.isLinear_iff_forall_ne_not_mem_both.mp hG
    (hhom.image_mem he₁) (hhom.image_mem he₂) (fun hEq ↦ hne (image_injective f.injective hEq))
    (f.injective.ne huv) ⟨mem_image_of_mem f hu₁, mem_image_of_mem f hv₁,
      mem_image_of_mem f hu₂, mem_image_of_mem f hv₂⟩

private lemma selectedSecantEdge_map_eq {S q : Finset F}
    (hqV : q ∈ secantPairsOnV2 F) (hSq : (S ∩ q).Nonempty) :
    (selectedSecantEdge S q).map (selectedVertexEmb F S) =
      insert (Sum.inr hSq.choose)
        ((existsUnique_secantPair_of_mem_secantPairsOnV2 hqV).choose.image Sum.inl) := by
  rw [selectedSecantEdge_def]
  split_ifs with h
  · ext v; simp only [mem_map, mem_insert, mem_image]
    constructor
    · rintro ⟨w, rfl | ⟨x, hx, rfl⟩, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨x, hx, rfl⟩
    · rintro (rfl | ⟨x, hx, rfl⟩)
      · exact ⟨Sum.inr ⟨hSq.choose, (mem_inter.mp hSq.choose_spec).1⟩, Or.inl rfl, rfl⟩
      · exact ⟨Sum.inl x, Or.inr ⟨x, hx, rfl⟩, rfl⟩
  · exact absurd ⟨hqV, hSq⟩ h

private lemma filter_isLeft_selectedSecantEdge_map {S q : Finset F}
    (hqV : q ∈ secantPairsOnV2 F) (hSq : (S ∩ q).Nonempty) :
    ((selectedSecantEdge S q).map (selectedVertexEmb F S)).filter (fun v ↦ v.isLeft = true) =
      (existsUnique_secantPair_of_mem_secantPairsOnV2 hqV).choose.image Sum.inl := by
  rw [selectedSecantEdge_map_eq hqV hSq]
  ext v; simp only [mem_filter, mem_insert, mem_image]
  exact ⟨fun ⟨hmem, hv⟩ ↦ hmem.elim (fun hr ↦ by simp [hr] at hv) id,
    fun ⟨a, ha, ha'⟩ ↦ ⟨Or.inr ⟨a, ha, ha'⟩, by simp [← ha']⟩⟩

private lemma mapEmb_selectedParabolaHypergraph_props (S : Finset F) :
    let H' := (selectedParabolaHypergraph F S).mapEmb (selectedVertexEmb F S)
    (∀ e ∈ H'.edges, Collinear F (twoParabolaPt '' (e : Set (F ⊕ F)))) ∧
    (∀ e ∈ H'.edges, #(e.filter (fun v ↦ v.isLeft = true)) = 2) ∧
    (∀ ⦃e₁ e₂ : Finset (F ⊕ F)⦄, e₁ ∈ H'.edges → e₂ ∈ H'.edges →
      e₁.filter (fun v ↦ v.isLeft = true) = e₂.filter (fun v ↦ v.isLeft = true) → e₁ = e₂) := by
  intro H'
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    rcases UniformHypergraph.mem_mapEmb_edges_iff.mp he with ⟨e₀, he₀, rfl⟩
    rcases mem_edges_selectedParabolaHypergraph_iff.mp he₀ with ⟨q, hqV, hSq, rfl⟩
    rw [selectedSecantEdge_map_eq hqV hSq]
    have hp_spec := (existsUnique_secantPair_of_mem_secantPairsOnV2 hqV).choose_spec.1
    rcases card_eq_two.mp hp_spec.1 with ⟨a, b, hab, hpab⟩
    have hcol := (mem_secantRoots_pair_iff hab hSq.choose).mp
      (by rw [← hpab, hp_spec.2]; exact (mem_inter.mp hSq.choose_spec).2)
    have himg : twoParabolaPt ''
        ((insert (Sum.inr hSq.choose)
          ((existsUnique_secantPair_of_mem_secantPairsOnV2 hqV).choose.image
            (Sum.inl : F → F ⊕ F)) : Finset (F ⊕ F)) : Set (F ⊕ F)) =
        {parabolaPt a, parabolaPt b, shiftedParabolaPt hSq.choose} := by
      rw [hpab]; ext pt
      simp only [Set.mem_image, mem_coe, mem_insert, mem_image, mem_singleton,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨v, rfl | ⟨x, rfl | rfl, rfl⟩, rfl⟩ <;> simp [twoParabolaPt_inr, twoParabolaPt_inl]
      · rintro (rfl | rfl | rfl)
        exacts [⟨Sum.inl a, Or.inr ⟨a, Or.inl rfl, rfl⟩, twoParabolaPt_inl a⟩,
          ⟨Sum.inl b, Or.inr ⟨b, Or.inr rfl, rfl⟩, twoParabolaPt_inl b⟩,
          ⟨Sum.inr hSq.choose, Or.inl rfl, twoParabolaPt_inr hSq.choose⟩]
    rwa [himg]
  · intro e he
    rcases UniformHypergraph.mem_mapEmb_edges_iff.mp he with ⟨e₀, he₀, rfl⟩
    rcases mem_edges_selectedParabolaHypergraph_iff.mp he₀ with ⟨q, hqV, hSq, rfl⟩
    rw [filter_isLeft_selectedSecantEdge_map hqV hSq, card_image_of_injective _ Sum.inl_injective]
    exact (existsUnique_secantPair_of_mem_secantPairsOnV2 hqV).choose_spec.1.1
  · intro e₁ e₂ he₁ he₂ hL
    rcases UniformHypergraph.mem_mapEmb_edges_iff.mp he₁ with ⟨f₁, hf₁, rfl⟩
    rcases UniformHypergraph.mem_mapEmb_edges_iff.mp he₂ with ⟨f₂, hf₂, rfl⟩
    rcases mem_edges_selectedParabolaHypergraph_iff.mp hf₁ with ⟨q₁, hq₁V, hq₁S, rfl⟩
    rcases mem_edges_selectedParabolaHypergraph_iff.mp hf₂ with ⟨q₂, hq₂V, hq₂S, rfl⟩
    rw [filter_isLeft_selectedSecantEdge_map hq₁V hq₁S,
      filter_isLeft_selectedSecantEdge_map hq₂V hq₂S] at hL
    have hp := image_injective Sum.inl_injective hL
    have hq_eq : q₁ = q₂ := by
      rw [← (existsUnique_secantPair_of_mem_secantPairsOnV2 hq₁V).choose_spec.1.2,
        ← (existsUnique_secantPair_of_mem_secantPairsOnV2 hq₂V).choose_spec.1.2, hp]
    subst hq_eq; rfl

/-- `selectedParabolaHypergraph F S` is linear for every finite field `F` and subset `S`. -/
theorem isLinear_selectedParabolaHypergraph (S : Finset F) :
    (selectedParabolaHypergraph F S).IsLinear := by
  have hprops := mapEmb_selectedParabolaHypergraph_props S
  exact isLinear_of_isEmbed (isEmbed_mapEmb _ (selectedVertexEmb F S))
    (isLinear_of_two_inl_collinear hprops.1 hprops.2.1 hprops.2.2)

/-- Over any finite field `F` with `(2 : F) ≠ 0`, `selectedParabolaHypergraph F S` avoids the
`3 × 3` grid `gridHypergraph 3`. -/
theorem not_embeds_gridHypergraph_three_selectedParabolaHypergraph
    (h2 : (2 : F) ≠ 0) (S : Finset F) :
    ¬ (UniformHypergraph.gridHypergraph 3).Embeds (selectedParabolaHypergraph F S) := by
  intro hemb
  rcases UniformHypergraph.embeds_iff.mp hemb with ⟨f, hf⟩
  have hprops := mapEmb_selectedParabolaHypergraph_props S
  exact not_embeds_gridHypergraph_three_of_two_inl h2 hprops.1 hprops.2.1
    ((isEmbed_mapEmb _ (selectedVertexEmb F S)).comp hf).embeds

end SelectedParabolaHypergraph

/-! ### Theorem 1: `(1/12 - o(1)) n^2` bound and concrete witnesses -/

section SolymosiMainTheorem

private lemma density_bounds_of_nat_bounds {q : ℕ} (hq3 : 3 ≤ q) {E Hcard : ℝ}
    (hHnn : 0 ≤ Hcard)
    (hH_lo : (q : ℝ) * ((q : ℝ) - 5) ≤ 4 * Hcard) (hH_hi : 4 * Hcard ≤ (q : ℝ) ^ 2)
    (hloR : Hcard * (2 * ((q / 2 : ℕ) : ℝ) * (q : ℝ) - ((q / 2 : ℕ) : ℝ) ^ 2 -
        ((q / 2 : ℕ) : ℝ)) ≤ E * ((q : ℝ) * ((q : ℝ) - 1)))
    (hhiR : E * ((q : ℝ) * ((q : ℝ) - 1)) ≤
      Hcard * (2 * ((q / 2 : ℕ) : ℝ) * (q : ℝ) - ((q / 2 : ℕ) : ℝ) ^ 2 - ((q / 2 : ℕ) : ℝ)) +
        ((q : ℝ) + 1) * (q : ℝ) * ((q : ℝ) - 1)) :
    1 / 12 - 1 / (3 * ((q : ℝ) - 1)) - 1 / (12 * (q : ℝ)) ≤
        E / ((q : ℝ) + ((q / 2 : ℕ) : ℝ)) ^ 2 ∧
      E / ((q : ℝ) + ((q / 2 : ℕ) : ℝ)) ^ 2 ≤
        1 / 12 + 1 / (12 * ((q : ℝ) - 1)) + 2 / (q : ℝ) := by
  let k : ℕ := q / 2
  let poly : ℝ := 2 * (k : ℝ) * (q : ℝ) - (k : ℝ) ^ 2 - (k : ℝ)
  have hqR : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hk_leR : (k : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.div_le_self q 2
  have hpoly_nn : 0 ≤ poly := by
    have : (k : ℝ) ^ 2 + (k : ℝ) ≤ 2 * (k : ℝ) * (q : ℝ) := by nlinarith
    dsimp only [poly]; linarith
  have herr := coveringExpectationDensity_error_bounds (by omega : 2 ≤ q) (rfl : k = q / 2)
  have h4n_pos : (0 : ℝ) < ((q : ℝ) + (k : ℝ)) ^ 2 := by positivity
  have hid : poly / ((q : ℝ) + (k : ℝ)) ^ 2 = 4 * (poly / (4 * ((q : ℝ) + (k : ℝ)) ^ 2)) := by
    dsimp only [poly]; field_simp
  have hq_frac : 4 * (1 / (12 * (q : ℝ))) = 1 / (3 * (q : ℝ)) := by field_simp; ring
  have hpoly_lo : 1 / 3 - 1 / (3 * (q : ℝ)) ≤ poly / ((q : ℝ) + (k : ℝ)) ^ 2 := by
    have := herr.2; dsimp only [poly] at hid ⊢; linarith
  have hpoly_hi : poly / ((q : ℝ) + (k : ℝ)) ^ 2 < 1 / 3 := by
    have := herr.1; dsimp only [poly] at hid ⊢; linarith
  constructor
  · have hE_ge : Hcard / ((q : ℝ) * ((q : ℝ) - 1)) * (poly / ((q : ℝ) + (k : ℝ)) ^ 2) ≤
        E / ((q : ℝ) + (k : ℝ)) ^ 2 := by
      calc Hcard / ((q : ℝ) * ((q : ℝ) - 1)) * (poly / ((q : ℝ) + (k : ℝ)) ^ 2)
          = (Hcard * poly / ((q : ℝ) * ((q : ℝ) - 1))) / ((q : ℝ) + (k : ℝ)) ^ 2 := by ring
        _ ≤ E / ((q : ℝ) + (k : ℝ)) ^ 2 := div_le_div_of_nonneg_right
            ((div_le_iff₀ (mul_pos hq_pos hq1_pos)).mpr hloR) h4n_pos.le
    have hH_div_lo : 1 / 4 - 1 / ((q : ℝ) - 1) ≤ Hcard / ((q : ℝ) * ((q : ℝ) - 1)) := by
      rw [le_div_iff₀ (mul_pos hq_pos hq1_pos), show (1 / 4 - 1 / ((q : ℝ) - 1)) *
        ((q : ℝ) * ((q : ℝ) - 1)) = (q : ℝ) * ((q : ℝ) - 5) / 4 by field_simp; ring]; linarith
    have h13_nn : (0 : ℝ) ≤ 1 / 3 - 1 / (3 * (q : ℝ)) := by
      have : 1 / (3 * (q : ℝ)) ≤ 1 / 3 :=
        (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)
      linarith
    have hmul_lo := (mul_le_mul_of_nonneg_right hH_div_lo h13_nn).trans
      (mul_le_mul_of_nonneg_left hpoly_lo (div_nonneg hHnn (mul_pos hq_pos hq1_pos).le))
    have hmul_exp : (1 / 4 - 1 / ((q : ℝ) - 1)) * (1 / 3 - 1 / (3 * (q : ℝ))) =
        1 / 12 - 1 / (3 * ((q : ℝ) - 1)) - 1 / (12 * (q : ℝ)) +
          1 / ((q : ℝ) - 1) * (1 / (3 * (q : ℝ))) := by field_simp; ring
    have hpos_prod : 0 ≤ 1 / ((q : ℝ) - 1) * (1 / (3 * (q : ℝ))) := by positivity
    dsimp only [k] at hE_ge hmul_lo ⊢; linarith
  · have hE_le : E ≤ Hcard * poly / ((q : ℝ) * ((q : ℝ) - 1)) + ((q : ℝ) + 1) := by
      refine le_of_mul_le_mul_right ?_ (mul_pos hq_pos hq1_pos)
      rw [show (Hcard * poly / ((q : ℝ) * ((q : ℝ) - 1)) + ((q : ℝ) + 1)) *
        ((q : ℝ) * ((q : ℝ) - 1)) = Hcard * poly + ((q : ℝ) + 1) * (q : ℝ) * ((q : ℝ) - 1) by
        field_simp]
      exact hhiR
    have hH_div_hi : Hcard / ((q : ℝ) * ((q : ℝ) - 1)) ≤ (q : ℝ) / (4 * ((q : ℝ) - 1)) := by
      rw [div_le_div_iff₀ (mul_pos hq_pos hq1_pos) (by positivity)]; nlinarith
    have hterm1 : Hcard * poly / ((q : ℝ) * ((q : ℝ) - 1)) / ((q : ℝ) + (k : ℝ)) ^ 2 ≤
        1 / 12 + 1 / (12 * ((q : ℝ) - 1)) := by
      calc Hcard * poly / ((q : ℝ) * ((q : ℝ) - 1)) / ((q : ℝ) + (k : ℝ)) ^ 2
          = (Hcard / ((q : ℝ) * ((q : ℝ) - 1))) * (poly / ((q : ℝ) + (k : ℝ)) ^ 2) := by ring
        _ ≤ ((q : ℝ) / (4 * ((q : ℝ) - 1))) * (1 / 3) :=
            mul_le_mul hH_div_hi hpoly_hi.le (div_nonneg hpoly_nn h4n_pos.le) (by positivity)
        _ = 1 / 12 + 1 / (12 * ((q : ℝ) - 1)) := by field_simp; ring
    have hterm2 : ((q : ℝ) + 1) / ((q : ℝ) + (k : ℝ)) ^ 2 ≤ 2 / (q : ℝ) := by
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hsq_ge : (q : ℝ) ^ 2 ≤ ((q : ℝ) + (k : ℝ)) ^ 2 := by nlinarith
      calc ((q : ℝ) + 1) / ((q : ℝ) + (k : ℝ)) ^ 2
          ≤ ((q : ℝ) + 1) / (q : ℝ) ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hsq_ge
        _ ≤ (2 * (q : ℝ)) / (q : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ = 2 / (q : ℝ) := by field_simp
    calc E / ((q : ℝ) + ((q / 2 : ℕ) : ℝ)) ^ 2
        ≤ (Hcard * poly / ((q : ℝ) * ((q : ℝ) - 1)) + ((q : ℝ) + 1)) /
            ((q : ℝ) + (k : ℝ)) ^ 2 := div_le_div_of_nonneg_right hE_le h4n_pos.le
      _ = Hcard * poly / ((q : ℝ) * ((q : ℝ) - 1)) / ((q : ℝ) + (k : ℝ)) ^ 2 +
            ((q : ℝ) + 1) / ((q : ℝ) + (k : ℝ)) ^ 2 := by ring
      _ ≤ (1 / 12 + 1 / (12 * ((q : ℝ) - 1))) + 2 / (q : ℝ) := add_le_add hterm1 hterm2

/-- Over any finite field `F` of characteristic $\ne 2$ (`q = Fintype.card F`), there exists
`S : Finset F` of size `q / 2` such that `selectedParabolaHypergraph F S` is linear,
`gridHypergraph 3`-free, and has density sandwiched between `1/12 - O(1/q)` and `1/12 + O(1/q)`. -/
theorem exists_selectedParabolaHypergraph_density_bounds
    (F : Type*) [Field F] [Fintype F] [DecidableEq F] (hF : ringChar F ≠ 2) :
    let q := Fintype.card F
    let n := q + q / 2
    ∃ S : Finset F, #S = q / 2 ∧
      (selectedParabolaHypergraph F S).IsLinear ∧
      ¬ (UniformHypergraph.gridHypergraph 3).Embeds (selectedParabolaHypergraph F S) ∧
      #(selectedParabolaHypergraph F S).edges = coveringCount (secantPairsOnV2 F) S ∧
      1 / 12 - 1 / (3 * ((q : ℝ) - 1)) - 1 / (12 * (q : ℝ)) ≤
        (#(selectedParabolaHypergraph F S).edges : ℝ) / (n : ℝ) ^ 2 ∧
      (#(selectedParabolaHypergraph F S).edges : ℝ) / (n : ℝ) ^ 2 ≤
        1 / 12 + 1 / (12 * ((q : ℝ) - 1)) + 2 / (q : ℝ) := by
  intro q n
  have h1 := Fintype.one_lt_card (α := F)
  have hodd := FiniteField.odd_card_of_char_ne_two hF
  have hq3 : 3 ≤ q := by omega
  have hk_le : q / 2 ≤ q := Nat.div_le_self q 2
  obtain ⟨S, hS, hlo_ch, hhi_ch⟩ :=
    exists_subset_coveringCount_between hk_le (secantPairsOnV2_subset_powersetCard (F := F))
  have hχ_lo : -1 ≤ quadraticChar F (-1 : F) := by
    rcases quadraticChar_isQuadratic F (-1 : F) with h | h | h <;> omega
  have hχ_hi : quadraticChar F (-1 : F) ≤ 1 := by
    rcases quadraticChar_isQuadratic F (-1 : F) with h | h | h <;> omega
  have h4R : (4 : ℝ) * (#(secantPairsOnV2 F) : ℝ) =
      (q : ℝ) * ((q : ℝ) - 4 - (quadraticChar F (-1) : ℝ)) := by
    have hz : ((4 : ℤ) * (#(secantPairsOnV2 F) : ℤ) : ℝ) =
        ((Fintype.card F : ℤ) * ((Fintype.card F : ℤ) - 4 - quadraticChar F (-1)) : ℝ) := by
      exact_mod_cast four_mul_card_secantPairsOnV2 (F := F) hF
    push_cast at hz; exact hz
  have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  have hH_lo : (q : ℝ) * ((q : ℝ) - 5) ≤ 4 * (#(secantPairsOnV2 F) : ℝ) := by
    have : (quadraticChar F (-1) : ℝ) ≤ 1 := by exact_mod_cast hχ_hi
    nlinarith
  have hH_hi : 4 * (#(secantPairsOnV2 F) : ℝ) ≤ (q : ℝ) ^ 2 := by
    have : (-1 : ℝ) ≤ (quadraticChar F (-1) : ℝ) := by exact_mod_cast hχ_lo
    nlinarith
  have hnR : (n : ℝ) = (q : ℝ) + ((q / 2 : ℕ) : ℝ) := by dsimp only [n, q]; rw [Nat.cast_add]
  refine ⟨S, hS, isLinear_selectedParabolaHypergraph S,
    not_embeds_gridHypergraph_three_selectedParabolaHypergraph (Ring.two_ne_zero hF) S,
    card_edges_selectedParabolaHypergraph S, ?_⟩
  rw [card_edges_selectedParabolaHypergraph S, hnR]
  have hloR := cast_poly_mul_le hk_le (by omega) (nat_poly_mul_le_of_choose_mul_le hk_le hlo_ch)
  have hhiR := cast_mul_le_poly_add hk_le (by omega)
    (nat_mul_le_poly_add_of_choose_mul_le hk_le hhi_ch)
  dsimp only [q] at hloR hhiR; rw [Nat.cast_add, Nat.cast_one] at hhiR
  exact density_bounds_of_nat_bounds hq3 (Nat.cast_nonneg _) hH_lo hH_hi hloR hhiR

private lemma odd_prime_nth_succ_main (k : ℕ) :
    Nat.Prime (Nat.nth Nat.Prime (k + 1)) ∧ Nat.nth Nat.Prime (k + 1) ≠ 2 := by
  have hinf : (Set.ofPred Nat.Prime).Infinite := Nat.infinite_setOfPred_prime
  have h0 : Nat.nth Nat.Prime 0 < Nat.nth Nat.Prime (k + 1) :=
    Nat.nth_strictMono hinf (Nat.succ_pos k)
  have h2 : 2 ≤ Nat.nth Nat.Prime 0 := (Nat.nth_mem_of_infinite hinf 0).two_le
  exact ⟨Nat.nth_mem_of_infinite hinf (k + 1), by omega⟩

private noncomputable def oddPrimeCoveringWitness (k : ℕ) :
    Σ' H : UniformHypergraph 3 (Fin (Nat.nth Nat.Prime (k + 1) +
        Nat.nth Nat.Prime (k + 1) / 2)),
      H.IsLinear ∧ ¬ (UniformHypergraph.gridHypergraph 3).Embeds H ∧
        1 / 12 - 1 / (3 * ((Nat.nth Nat.Prime (k + 1) : ℝ) - 1)) -
            1 / (12 * (Nat.nth Nat.Prime (k + 1) : ℝ)) ≤
          (#H.edges : ℝ) /
            ((Nat.nth Nat.Prime (k + 1) + Nat.nth Nat.Prime (k + 1) / 2 : ℕ) : ℝ) ^ 2 ∧
        (#H.edges : ℝ) /
            ((Nat.nth Nat.Prime (k + 1) + Nat.nth Nat.Prime (k + 1) / 2 : ℕ) : ℝ) ^ 2 ≤
          1 / 12 + 1 / (12 * ((Nat.nth Nat.Prime (k + 1) : ℝ) - 1)) +
            2 / (Nat.nth Nat.Prime (k + 1) : ℝ) := by
  let p := Nat.nth Nat.Prime (k + 1)
  have hp : Fact (Nat.Prime p) := ⟨(odd_prime_nth_succ_main k).1⟩
  have hF : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]; exact (odd_prime_nth_succ_main k).2
  have hex := exists_selectedParabolaHypergraph_density_bounds (ZMod p) hF
  let S := hex.choose
  have hS := hex.choose_spec
  let σ : ZMod p ⊕ {y : ZMod p // y ∈ S} ≃ Fin (p + p / 2) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_sum, Fintype.card_coe, hS.1, ZMod.card])
  let H := (selectedParabolaHypergraph (ZMod p) S).mapEquiv σ
  have hcard : #H.edges = #(selectedParabolaHypergraph (ZMod p) S).edges :=
    UniformHypergraph.card_edges_mapEquiv σ _
  have hno : ¬ (UniformHypergraph.gridHypergraph 3).Embeds H := by
    intro hemb
    rcases UniformHypergraph.embeds_iff.mp hemb with ⟨f, hf⟩
    have hσ_emb : H.IsEmbed (selectedParabolaHypergraph (ZMod p) S) σ.symm :=
      UniformHypergraph.isEmbed_iff.mpr ⟨σ.symm.injective,
        UniformHypergraph.isHom_iff.mpr fun e he ↦ by
          have himg : e.image σ.symm = e.map σ.symm.toEmbedding := by rw [Finset.map_eq_image]; rfl
          rw [himg]; exact (UniformHypergraph.mem_mapEquiv_edges_iff).mp he⟩
    exact hS.2.2.1 (hσ_emb.comp hf).embeds
  refine ⟨H, hS.2.1.mapEquiv σ, hno, ?_, ?_⟩
  · simpa only [ZMod.card, hcard] using hS.2.2.2.2.1
  · simpa only [ZMod.card, hcard] using hS.2.2.2.2.2

/-- **Solymosi's Theorem (asymptotic sequence form, Theorem 1)**: there exists a
strictly increasing sequence `n k = p_{k+1} + ⌊p_{k+1}/2⌋` and linear $G_{3\times 3}$-free
`3`-uniform hypergraphs `H k` on `Fin (n k)` whose edge density relative to `(n k)^2` converges to
`1/12`. -/
theorem solymosi_main_theorem_tendsto :
    ∃ n : ℕ → ℕ, ∃ H : ∀ k, UniformHypergraph 3 (Fin (n k)),
      StrictMono n ∧ (∀ k, (H k).IsLinear) ∧
      (∀ k, ¬ (UniformHypergraph.gridHypergraph 3).Embeds (H k)) ∧
      Filter.Tendsto (fun k ↦ (#(H k).edges : ℝ) / (n k : ℝ) ^ 2)
        Filter.atTop (nhds (1 / 12)) := by
  let p : ℕ → ℕ := fun k ↦ Nat.nth Nat.Prime (k + 1)
  have hp_mono : StrictMono p := fun a b hab ↦
    Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.add_lt_add_right hab 1)
  let n : ℕ → ℕ := fun k ↦ p k + p k / 2
  have hn_mono : StrictMono n := fun a b hab ↦
    Nat.add_lt_add_of_lt_of_le (hp_mono hab) (Nat.div_le_div_right (hp_mono hab).le)
  refine ⟨n, fun k ↦ (oddPrimeCoveringWitness k).1, hn_mono,
    fun k ↦ (oddPrimeCoveringWitness k).2.1, fun k ↦ (oddPrimeCoveringWitness k).2.2.1, ?_⟩
  have hp_top : Filter.Tendsto (fun k ↦ (p k : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp hp_mono.tendsto_atTop
  have hpm1_top : Filter.Tendsto (fun k ↦ (p k : ℝ) - 1) Filter.atTop Filter.atTop :=
    hp_top.atTop_add tendsto_const_nhds
  have hinv_p : ∀ c : ℝ, 0 < c →
      Filter.Tendsto (fun k ↦ 1 / (c * (p k : ℝ))) Filter.atTop (nhds 0) := fun c hc ↦
    tendsto_const_nhds.div_atTop (hp_top.const_mul_atTop hc)
  have hinv_pm1 : ∀ c : ℝ, 0 < c →
      Filter.Tendsto (fun k ↦ 1 / (c * ((p k : ℝ) - 1))) Filter.atTop (nhds 0) := fun c hc ↦
    tendsto_const_nhds.div_atTop (hpm1_top.const_mul_atTop hc)
  have hlo : Filter.Tendsto
      (fun k ↦ 1 / 12 - 1 / (3 * ((p k : ℝ) - 1)) - 1 / (12 * (p k : ℝ)))
      Filter.atTop (nhds (1 / 12)) := by
    simpa using (tendsto_const_nhds.sub (hinv_pm1 3 (by norm_num))).sub
      (hinv_p 12 (by norm_num))
  have hhi : Filter.Tendsto
      (fun k ↦ 1 / 12 + 1 / (12 * ((p k : ℝ) - 1)) + 2 / (p k : ℝ))
      Filter.atTop (nhds (1 / 12)) := by
    simpa using (tendsto_const_nhds.add (hinv_pm1 12 (by norm_num))).add
      (tendsto_const_nhds.div_atTop hp_top)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi
    (fun k ↦ (oddPrimeCoveringWitness k).2.2.2.1)
    (fun k ↦ (oddPrimeCoveringWitness k).2.2.2.2)

/-- **Solymosi's Theorem ($\varepsilon$-$N_0$ form, Theorem 1, lines 105--108)**:
for every `ε > 0` and threshold `N₀`, there exists `n ≥ N₀` and a linear $G_{3\times 3}$-free
`3`-uniform hypergraph `H` on `Fin n` with at least `(1/12 - ε) * n^2` hyperedges. -/
theorem solymosi_main_theorem {ε : ℝ} (hε : 0 < ε) (N₀ : ℕ) :
    ∃ n ≥ N₀, ∃ H : UniformHypergraph 3 (Fin n),
      H.IsLinear ∧ ¬ (UniformHypergraph.gridHypergraph 3).Embeds H ∧
      (1 / 12 - ε) * (n : ℝ) ^ 2 ≤ (#H.edges : ℝ) := by
  obtain ⟨n, H, hn_mono, hlin, hfree, hlim⟩ := solymosi_main_theorem_tendsto
  have h1 := hn_mono.tendsto_atTop.eventually_ge_atTop (max N₀ 1)
  have h2 : ∀ᶠ k in Filter.atTop, 1 / 12 - ε ≤ (#(H k).edges : ℝ) / (n k : ℝ) ^ 2 :=
    ((tendsto_order.mp hlim).1 (1 / 12 - ε) (by linarith)).mono fun _ h ↦ h.le
  obtain ⟨k, hk1, hk2⟩ := (h1.and h2).exists
  have hn_pos : (0 : ℝ) < (n k : ℝ) ^ 2 := by
    have : 1 ≤ n k := (le_max_right N₀ 1).trans hk1; positivity
  exact ⟨n k, (le_max_left N₀ 1).trans hk1, H k, hlin k, hfree k, (le_div_iff₀ hn_pos).mp hk2⟩

/-- **Solymosi's Theorem (Linear Turán Number Form, Theorem 1)**: for every
`ε > 0` and threshold `N₀`, there exists `n ≥ N₀` such that
`ex_3^{lin}(n, G_{3×3}) ≥ (1/12 - ε) * n^2`. -/
theorem solymosi_main_theorem_linearExtremalNumber {ε : ℝ} (hε : 0 < ε) (N₀ : ℕ) :
    ∃ n ≥ N₀, (1 / 12 - ε) * (n : ℝ) ^ 2 ≤
      (UniformHypergraph.linearExtremalNumber (UniformHypergraph.gridHypergraph 3) n : ℝ) := by
  obtain ⟨n, hn, H, hlin, hfree, hcard⟩ := solymosi_main_theorem hε N₀
  have hle : #H.edges ≤
      UniformHypergraph.linearExtremalNumber (UniformHypergraph.gridHypergraph 3) n :=
    UniformHypergraph.le_linearExtremalNumber_of_exists ⟨H, hlin, hfree, le_rfl⟩
  exact ⟨n, hn, hcard.trans (Nat.cast_le.mpr hle)⟩

private lemma zmod_seven_consts :
    (4 : ZMod 7) ≠ 5 ∧ (2 : ZMod 7) ≠ 0 ∧ (4 : ZMod 7) ≠ 0 ∧ (7 : ZMod 7) = 0 ∧
      #({0, 1, 4} : Finset (ZMod 7)) = 3 ∧
      #(((Finset.univ : Finset (ZMod 7)).image (fun y ↦ {y, y + 2})).filter
        fun e ↦ (({0, 1, 4} : Finset (ZMod 7)) ∩ e).Nonempty) = 6 := by
  decide

private lemma zmod_seven_pair_inj :
    Function.Injective (fun y : ZMod 7 ↦ ({y, y + 2} : Finset (ZMod 7))) := by
  intro y₁ y₂ hEq
  dsimp only at hEq
  have hy₁ : y₁ ∈ ({y₂, y₂ + 2} : Finset (ZMod 7)) := by
    rw [← hEq]; exact mem_insert_self y₁ {y₁ + 2}
  rcases mem_insert.mp hy₁ with rfl | hy₁'
  · rfl
  · have h1 : y₁ = y₂ + 2 := mem_singleton.mp hy₁'
    have hy₂ : y₁ + 2 ∈ ({y₂, y₂ + 2} : Finset (ZMod 7)) := by
      rw [← hEq]; exact mem_insert_of_mem (mem_singleton_self (y₁ + 2))
    rcases mem_insert.mp hy₂ with h2 | h2
    · exact absurd (by linear_combination h2 - h1 : (4 : ZMod 7) = 0) zmod_seven_consts.2.2.1
    · exact absurd (by linear_combination mem_singleton.mp h2 - h1 : (2 : ZMod 7) = 0)
        zmod_seven_consts.2.1

private lemma secantPairsOnV2_zmod_seven_eq :
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    secantPairsOnV2 (ZMod 7) =
      (Finset.univ : Finset (ZMod 7)).image (fun y ↦ {y, y + 2}) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hsub : (Finset.univ : Finset (ZMod 7)).image (fun y ↦ {y, y + 2}) ⊆
      secantPairsOnV2 (ZMod 7) := by
    intro q hq
    rcases mem_image.mp hq with ⟨y, _, rfl⟩
    have hne_p : y + 4 ≠ y + 5 := fun h ↦
      zmod_seven_consts.1 (by linear_combination h : (4 : ZMod 7) = 5)
    have hroots : secantRoots {y + 4, y + 5} = {y, y + 2} := by
      ext x; rw [mem_secantRoots_iff, sum_pair hne_p, prod_pair hne_p]
      simp only [id_eq, mem_insert, mem_singleton]
      have h7 : (7 : ZMod 7) = 0 := zmod_seven_consts.2.2.2.1
      rw [show x ^ 2 - (y + 4 + (y + 5)) * x + ((y + 4) * (y + 5) + 1) =
          (x - y) * (x - (y + 2)) by linear_combination (-x + y + 3) * h7,
        mul_eq_zero, sub_eq_zero, sub_eq_zero]
    have hcard2 : #(secantRoots {y + 4, y + 5}) = 2 := by
      rw [hroots, card_pair]; exact fun h ↦
        zmod_seven_consts.2.1 (by linear_combination -h : (2 : ZMod 7) = 0)
    rw [secantPairsOnV2_def]
    exact mem_image.mpr ⟨{y + 4, y + 5},
      mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, card_pair hne_p⟩, hcard2⟩, hroots⟩
  refine (eq_of_subset_of_card_le hsub ?_).symm
  rw [card_image_of_injective _ zmod_seven_pair_inj, card_univ, ZMod.card,
    parabolaHypergraph_zmod_seven.2.2.2.2]

/-- Concrete `10`-vertex witness on `ZMod 7` (`k = 3`): the general covering bound yields a subset
`S` of size `3` with `5 ≤ #edges`, while `{0, 1, 4}` yields a `10`-vertex linear
$G_{3\times 3}$-free `3`-uniform hypergraph with `6` hyperedges (optimal among `3`-subsets). -/
theorem selectedParabolaHypergraph_zmod_seven_witness :
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    (∃ S : Finset (ZMod 7), #S = 3 ∧
      Fintype.card (ZMod 7 ⊕ {y : ZMod 7 // y ∈ S}) = 10 ∧
      (selectedParabolaHypergraph (ZMod 7) S).IsLinear ∧
      ¬ (UniformHypergraph.gridHypergraph 3).Embeds (selectedParabolaHypergraph (ZMod 7) S) ∧
      5 ≤ #(selectedParabolaHypergraph (ZMod 7) S).edges) ∧
    (#({0, 1, 4} : Finset (ZMod 7)) = 3 ∧
      Fintype.card (ZMod 7 ⊕ {y : ZMod 7 // y ∈ ({0, 1, 4} : Finset (ZMod 7))}) = 10 ∧
      (selectedParabolaHypergraph (ZMod 7) {0, 1, 4}).IsLinear ∧
      ¬ (UniformHypergraph.gridHypergraph 3).Embeds
        (selectedParabolaHypergraph (ZMod 7) {0, 1, 4}) ∧
      #(selectedParabolaHypergraph (ZMod 7) {0, 1, 4}).edges = 6 ∧
      ∀ S : Finset (ZMod 7), #S = 3 → coveringCount (secantPairsOnV2 (ZMod 7)) S ≤ 6) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  dsimp only
  have hF : ringChar (ZMod 7) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  have hex : ∃ S : Finset (ZMod 7), #S = 3 ∧
      Fintype.card (ZMod 7 ⊕ {y : ZMod 7 // y ∈ S}) = 10 ∧
      (selectedParabolaHypergraph (ZMod 7) S).IsLinear ∧
      ¬ (UniformHypergraph.gridHypergraph 3).Embeds (selectedParabolaHypergraph (ZMod 7) S) ∧
      5 ≤ #(selectedParabolaHypergraph (ZMod 7) S).edges := by
    obtain ⟨S, hS, hmul⟩ := exists_subset_coveringCount_mul_ge (by rw [ZMod.card]; decide :
        3 ≤ Fintype.card (ZMod 7)) (secantPairsOnV2_subset_powersetCard (F := ZMod 7))
    rw [ZMod.card, parabolaHypergraph_zmod_seven.2.2.2.2] at hmul
    refine ⟨S, hS, by rw [Fintype.card_sum, Fintype.card_coe, ZMod.card, hS],
      isLinear_selectedParabolaHypergraph S,
      not_embeds_gridHypergraph_three_selectedParabolaHypergraph (Ring.two_ne_zero hF) S, ?_⟩
    rw [card_edges_selectedParabolaHypergraph]; omega
  refine ⟨hex, zmod_seven_consts.2.2.2.2.1,
    by rw [Fintype.card_sum, Fintype.card_coe, ZMod.card, zmod_seven_consts.2.2.2.2.1],
    isLinear_selectedParabolaHypergraph _,
    not_embeds_gridHypergraph_three_selectedParabolaHypergraph (Ring.two_ne_zero hF) _, ?_, ?_⟩
  · rw [card_edges_selectedParabolaHypergraph, coveringCount_def, secantPairsOnV2_zmod_seven_eq]
    exact zmod_seven_consts.2.2.2.2.2
  · intro S hS
    rw [coveringCount_def, secantPairsOnV2_zmod_seven_eq]
    have hsub : ((Finset.univ : Finset (ZMod 7)).image (fun y ↦ {y, y + 2})).filter
        (fun e ↦ (S ∩ e).Nonempty) ⊆ S.biUnion (fun z ↦ {{z - 2, z}, {z, z + 2}}) := by
      intro e he
      rcases mem_filter.mp he with ⟨he_im, ⟨z, hz⟩⟩
      rcases mem_inter.mp hz with ⟨hzS, hze⟩
      rcases mem_image.mp he_im with ⟨y, _, rfl⟩
      rcases mem_insert.mp hze with rfl | hzy2
      · exact mem_biUnion.mpr ⟨z, hzS, mem_insert_of_mem (mem_singleton_self _)⟩
      · have hy_eq : y = z - 2 := by rw [mem_singleton.mp hzy2]; ring
        have hsub2 : z - 2 + 2 = z := by ring
        rw [hy_eq, hsub2]; exact mem_biUnion.mpr ⟨z, hzS, mem_insert_self _ _⟩
    calc #(((Finset.univ : Finset (ZMod 7)).image (fun y ↦ {y, y + 2})).filter
            (fun e ↦ (S ∩ e).Nonempty))
        ≤ #(S.biUnion (fun z ↦ ({({z - 2, z} : Finset (ZMod 7)), {z, z + 2}} :
            Finset (Finset (ZMod 7))))) := card_le_card hsub
      _ ≤ ∑ z ∈ S, #({({z - 2, z} : Finset (ZMod 7)), {z, z + 2}} :
            Finset (Finset (ZMod 7))) := card_biUnion_le
      _ ≤ ∑ _z ∈ S, 2 := sum_le_sum fun z _ ↦ card_le_two
      _ = 6 := by rw [sum_const, smul_eq_mul, hS]

end SolymosiMainTheorem

end Papers.arxiv_2504_16973
