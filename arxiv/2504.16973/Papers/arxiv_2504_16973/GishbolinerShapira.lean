module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jozsef Solymosi, "On the Turán number of the $G_{3\times 3}$ in linear hypergraphs",
arXiv:2504.16973v3, https://arxiv.org/abs/2504.16973. Original paper copyright (c) 2025 Jozsef
Solymosi, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.Combinatorics.Hypergraph.LinearTuran
public import Papers.arxiv_2504_16973.ParabolaHypergraphs

import PaperLib.NumberTheory.LegendreSymbol.QuadraticDiffSum
import Mathlib.Data.Nat.Nth

/-!
# Two-Parabola Edge Counts and the Gishboliner--Shapira `(1/16 - o(1)) n^2` Lower Bound

Formalization of the finite-field secant edge counts and the Section 1 / Section 2 reproof of the
Gishboliner--Shapira lower bound from József Solymosi,
*On the Turán number of the $G_{3\times 3}$ in linear hypergraphs* (`arXiv:2504.16973v3`):

1. **Linearity, $G_{3\times 3}$-freeness, and exact edge counts**: `isLinear_parabolaHypergraph`,
   `not_embeds_gridHypergraph_three_parabolaHypergraph`, `two_mul_card_ordered_secant_pairs`
   ($2 |\{(a, b) : a \ne b \land \exists r,\, r^2 = (a - b)^2 - 4\}| = q(q - \chi(-1))$),
   `four_mul_card_edges_parabolaHypergraph` ($4 |E(\mathcal{H})| = q(q - \chi(-1))$),
   `isLinear_parabolaTwoPointHypergraph`,
   `not_embeds_gridHypergraph_three_parabolaTwoPointHypergraph`,
   `four_mul_card_edges_parabolaTwoPointHypergraph`,
   `existsUnique_secantPair_of_mem_secantPairsOnV2`, and `four_mul_card_secantPairsOnV2`
   ($4 |H| = q(q - 4 - \chi(-1))$).
2. **Gishboliner--Shapira Theorem**: asymptotic sequence form (`gishboliner_shapira_tendsto`),
   $\varepsilon$-$N_0$ form (`gishboliner_shapira_exists`), linear Turán number form
   (`gishboliner_shapira_linearExtremalNumber`), and concrete witnesses on `ZMod 5` and `ZMod 7`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2504_16973`:

- `mem_edges_parabolaHypergraph_iff`, `isLinear_parabolaHypergraph`,
  `not_embeds_gridHypergraph_three_parabolaHypergraph`, `two_mul_card_ordered_secant_pairs`,
  `four_mul_card_edges_parabolaHypergraph`,
  `card_mul_pred_le_four_mul_card_edges_parabolaHypergraph`,
  `four_mul_card_edges_parabolaHypergraph_le_card_mul_succ`
- `edges_parabolaTwoPointHypergraph_subset`, `isLinear_parabolaTwoPointHypergraph`,
  `not_embeds_gridHypergraph_three_parabolaTwoPointHypergraph`,
  `four_mul_card_edges_parabolaTwoPointHypergraph`
- `secantPairsOnV2_subset_powersetCard`, `existsUnique_secantPair_of_mem_secantPairsOnV2`,
  `four_mul_card_secantPairsOnV2`
- `gishboliner_shapira_tendsto`, `gishboliner_shapira_exists`,
  `gishboliner_shapira_linearExtremalNumber`, `parabolaHypergraph_zmod_five`,
  `parabolaHypergraph_zmod_seven`

## Source correspondence

- `main.tex` (Sections 1 & 2, lines 92--95 and 111--132):
  - Section 1, Theorem (Gishboliner and Shapira, lines 92--95): `gishboliner_shapira_tendsto`,
    `gishboliner_shapira_exists`, `gishboliner_shapira_linearExtremalNumber`.
  - Section 2, two-parabola hypergraph counts (lines 120--132):
    `two_mul_card_ordered_secant_pairs`, `four_mul_card_edges_parabolaHypergraph`,
    `four_mul_card_edges_parabolaTwoPointHypergraph`, `four_mul_card_secantPairsOnV2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_16973

open Finset TauCeti

section ParabolaHypergraphProps

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Characterization of hyperedges of `parabolaHypergraph F`. -/
theorem mem_edges_parabolaHypergraph_iff {e : Finset (F ⊕ F)} :
    e ∈ (parabolaHypergraph F).edges ↔
      ∃ p ∈ (Finset.univ : Finset F).powersetCard 2,
        (secantRoots p).Nonempty ∧ secantEdge p = e := by
  rw [parabolaHypergraph_def, Finset.mem_image]; simp only [Finset.mem_filter, and_assoc]

private lemma collinear_of_mem_parabolaHypergraph {e : Finset (F ⊕ F)}
    (he : e ∈ (parabolaHypergraph F).edges) :
    Collinear F (twoParabolaPt '' (e : Set (F ⊕ F))) := by
  rcases mem_edges_parabolaHypergraph_iff.mp he with ⟨p, hp2, hne, rfl⟩
  exact collinear_secantEdge (Finset.mem_powersetCard.mp hp2).2 hne

private lemma card_isLeft_of_mem_parabolaHypergraph {e : Finset (F ⊕ F)}
    (he : e ∈ (parabolaHypergraph F).edges) :
    #(e.filter (fun v ↦ v.isLeft = true)) = 2 := by
  rcases mem_edges_parabolaHypergraph_iff.mp he with ⟨p, hp2, hne, rfl⟩
  rw [filter_isLeft_secantEdge hne, Finset.card_image_of_injective _ Sum.inl_injective]
  exact (Finset.mem_powersetCard.mp hp2).2

/-- The two-parabola `3`-uniform hypergraph `parabolaHypergraph F` is linear over every finite
field `F`. -/
theorem isLinear_parabolaHypergraph : (parabolaHypergraph F).IsLinear := by
  refine isLinear_of_two_inl_collinear (fun _ he ↦ collinear_of_mem_parabolaHypergraph he)
    (fun _ he ↦ card_isLeft_of_mem_parabolaHypergraph he) (fun e₁ e₂ he₁ he₂ hL ↦ ?_)
  rcases mem_edges_parabolaHypergraph_iff.mp he₁ with ⟨p₁, _, hne₁, rfl⟩
  rcases mem_edges_parabolaHypergraph_iff.mp he₂ with ⟨p₂, _, hne₂, rfl⟩
  rw [filter_isLeft_secantEdge hne₁, filter_isLeft_secantEdge hne₂] at hL
  exact congrArg secantEdge (Finset.image_injective Sum.inl_injective hL)

/-- Over any finite field `F` of characteristic $\ne 2$, `parabolaHypergraph F` contains no
`3 × 3` grid `gridHypergraph 3`. -/
theorem not_embeds_gridHypergraph_three_parabolaHypergraph (h2 : (2 : F) ≠ 0) :
    ¬ (UniformHypergraph.gridHypergraph 3).Embeds (parabolaHypergraph F) :=
  not_embeds_gridHypergraph_three_of_two_inl h2
    (fun _ he ↦ collinear_of_mem_parabolaHypergraph he)
    (fun _ he ↦ card_isLeft_of_mem_parabolaHypergraph he)

private lemma card_filter_prod_eq_two_mul_powersetCard_two (P : F → Prop) [DecidablePred P]
    (hPsym : ∀ a b : F, P (a - b) ↔ P (b - a)) :
    #((Finset.univ : Finset (F × F)).filter fun ab ↦ ab.1 ≠ ab.2 ∧ P (ab.1 - ab.2)) =
      2 * #(((Finset.univ : Finset F).powersetCard 2).filter fun p ↦
        ∃ a ∈ p, ∃ b ∈ p, a ≠ b ∧ P (a - b)) := by
  set U := ((Finset.univ : Finset F).powersetCard 2).filter fun p ↦
    ∃ a ∈ p, ∃ b ∈ p, a ≠ b ∧ P (a - b)
  set Q := (Finset.univ : Finset (F × F)).filter fun ab ↦ ab.1 ≠ ab.2 ∧ P (ab.1 - ab.2)
  have hmap : ∀ ab ∈ Q, ({ab.1, ab.2} : Finset F) ∈ U := fun ab hab ↦ by
    rcases Finset.mem_filter.mp hab with ⟨_, hne, hP⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, Finset.card_pair hne⟩,
      ab.1, Finset.mem_insert_self _ _, ab.2,
      Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hne, hP⟩
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  have h2 : ∀ p ∈ U, #{ab ∈ Q | ({ab.1, ab.2} : Finset F) = p} = 2 := fun p hp ↦ by
    rcases Finset.mem_filter.mp hp with ⟨hp2, a₀, ha₀, b₀, hb₀, hab₀, hP₀⟩
    rcases Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hp2).2 with ⟨a, b, hab, rfl⟩
    have hPab : P (a - b) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha₀ hb₀
      rcases ha₀ with ha_eq | ha_eq <;> rcases hb₀ with hb_eq | hb_eq
      · rw [ha_eq, hb_eq] at hab₀; exact absurd rfl hab₀
      · rw [ha_eq, hb_eq] at hP₀; exact hP₀
      · rw [ha_eq, hb_eq] at hP₀; exact (hPsym b a).mp hP₀
      · rw [ha_eq, hb_eq] at hab₀; exact absurd rfl hab₀
    have hset : (Q.filter fun ab ↦ ({ab.1, ab.2} : Finset F) = {a, b}) = {(a, b), (b, a)} := by
      ext ⟨u, v⟩
      simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      refine ⟨fun ⟨⟨huv, _⟩, hpair⟩ ↦ ?_, fun h ↦ ?_⟩
      · have hu := hpair ▸ Finset.mem_insert_self u {v}
        have hv := hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu with hu_eq | hu_eq <;> rcases hv with hv_eq | hv_eq
        · exact absurd (hu_eq.trans hv_eq.symm) huv
        · exact Or.inl ⟨hu_eq, hv_eq⟩
        · exact Or.inr ⟨hu_eq, hv_eq⟩
        · exact absurd (hu_eq.trans hv_eq.symm) huv
      · rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · rw [hu, hv]; exact ⟨⟨hab, hPab⟩, rfl⟩
        · rw [hu, hv]; exact ⟨⟨hab.symm, (hPsym a b).mp hPab⟩, Finset.pair_comm b a⟩
    rw [hset, Finset.card_pair (fun h ↦ hab (Prod.mk.injEq .. |>.mp h).1)]
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]

private lemma two_mul_card_filter_powersetCard_two (P : F → Prop) [DecidablePred P]
    (hPsym : ∀ a b : F, P (a - b) ↔ P (b - a)) :
    2 * #(((Finset.univ : Finset F).powersetCard 2).filter fun p ↦
        ∃ a ∈ p, ∃ b ∈ p, a ≠ b ∧ P (a - b)) =
      Fintype.card F * #{d : F | d ≠ 0 ∧ P d} := by
  set Q := (Finset.univ : Finset (F × F)).filter fun ab ↦ ab.1 ≠ ab.2 ∧ P (ab.1 - ab.2)
  have hfiber : #Q = 2 * #(((Finset.univ : Finset F).powersetCard 2).filter fun p ↦
      ∃ a ∈ p, ∃ b ∈ p, a ≠ b ∧ P (a - b)) :=
    card_filter_prod_eq_two_mul_powersetCard_two P hPsym
  have hprod : #Q = Fintype.card F * #{d : F | d ≠ 0 ∧ P d} := by
    have hbij : #Q = #((Finset.univ : Finset F) ×ˢ (Finset.univ.filter fun d : F ↦ d ≠ 0 ∧ P d)) :=
      Finset.card_bij (fun ab _ ↦ (ab.1, ab.2 - ab.1))
        (fun ab hab ↦ by
          rcases Finset.mem_filter.mp hab with ⟨_, hne, hP⟩
          exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, sub_ne_zero.mpr hne.symm, (hPsym ab.1 ab.2).mp hP⟩⟩)
        (fun _ _ _ _ hEq ↦ by
          have h1 : _ = _ := congrArg Prod.fst hEq
          have h2 : _ = _ := congrArg Prod.snd hEq
          dsimp only at h1 h2
          exact Prod.ext h1 (by linear_combination h2 + h1))
        (fun ad had ↦ by
          rcases Finset.mem_product.mp had with ⟨_, hd⟩
          rcases Finset.mem_filter.mp hd with ⟨_, hd0, hPd⟩
          refine ⟨(ad.1, ad.1 + ad.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun h ↦ hd0 (by linear_combination -h), ?_⟩, Prod.ext rfl (by ring)⟩
          rwa [show ad.1 - (ad.1 + ad.2) = 0 - ad.2 by ring, hPsym, sub_zero])
    rw [hbij, Finset.card_product, Finset.card_univ]
  omega

private lemma two_mul_card_image_secantEdge (R : Finset F → Prop) [DecidablePred R]
    (P : F → Prop) [DecidablePred P] (hPsym : ∀ a b : F, P (a - b) ↔ P (b - a))
    (hR_ne : ∀ p ∈ (Finset.univ : Finset F).powersetCard 2, R p → (secantRoots p).Nonempty)
    (hRP : ∀ {a b : F}, a ≠ b → (R {a, b} ↔ P (a - b))) :
    2 * #((((Finset.univ : Finset F).powersetCard 2).filter R).image secantEdge) =
      Fintype.card F * #{d : F | d ≠ 0 ∧ P d} := by
  have hfilter_eq : ((Finset.univ : Finset F).powersetCard 2).filter R =
      ((Finset.univ : Finset F).powersetCard 2).filter
        (fun p ↦ ∃ a ∈ p, ∃ b ∈ p, a ≠ b ∧ P (a - b)) := by
    ext p; simp only [Finset.mem_filter]
    refine and_congr_right fun hp2 ↦ ?_
    rcases Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hp2).2 with ⟨a, b, hab, rfl⟩
    rw [hRP hab]
    refine ⟨fun hP ↦ ⟨a, Finset.mem_insert_self _ _, b,
        Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hab, hP⟩,
      fun ⟨u, hu, v, hv, huv, hP⟩ ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with hu_eq | hu_eq <;> rcases hv with hv_eq | hv_eq
    · rw [hu_eq, hv_eq] at huv; exact absurd rfl huv
    · rw [hu_eq, hv_eq] at hP; exact hP
    · rw [hu_eq, hv_eq] at hP; exact (hPsym b a).mp hP
    · rw [hu_eq, hv_eq] at huv; exact absurd rfl huv
  rw [Finset.card_image_of_injOn (fun p₁ hp₁ p₂ hp₂ hEq ↦ by
    rcases Finset.mem_filter.mp hp₁ with ⟨hp₁2, hR₁⟩
    rcases Finset.mem_filter.mp hp₂ with ⟨hp₂2, hR₂⟩
    have hL : p₁.image (Sum.inl : F → F ⊕ F) = p₂.image Sum.inl := by
      rw [← filter_isLeft_secantEdge (hR_ne p₁ hp₁2 hR₁),
        ← filter_isLeft_secantEdge (hR_ne p₂ hp₂2 hR₂), hEq]
    exact Finset.image_injective Sum.inl_injective hL), hfilter_eq]
  exact two_mul_card_filter_powersetCard_two P hPsym

/-- Exact edge count of `parabolaHypergraph F` (Section 2, line 123):
$4 \cdot |E(\mathcal{H})| = q (q - \chi(-1))$. -/
theorem four_mul_card_edges_parabolaHypergraph (hF : ringChar F ≠ 2) :
    (4 : ℤ) * (#(parabolaHypergraph F).edges : ℤ) =
      (Fintype.card F : ℤ) * ((Fintype.card F : ℤ) - quadraticChar F (-1)) := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 * 2 by ring]; exact mul_ne_zero h2 h2
  have h2card := two_mul_card_image_secantEdge (F := F)
    (fun p ↦ (secantRoots p).Nonempty) (fun d ↦ IsSquare (d ^ 2 - 4))
    (fun a b ↦ by rw [show (a - b) ^ 2 = (b - a) ^ 2 by ring])
    (fun _ _ h ↦ h) (fun hab ↦ nonempty_secantRoots_pair_iff h2 hab)
  have hdiff := FiniteField.two_mul_card_filter_ne_zero_isSquare_sq_sub hF h4 ⟨2, by ring⟩
  rw [show (-4 : F) = (-1 : F) * 2 ^ 2 by ring, map_mul, quadraticChar_sq_one' h2, mul_one] at hdiff
  have hz : (2 : ℤ) * (#(parabolaHypergraph F).edges : ℤ) =
      (Fintype.card F : ℤ) * (#{d : F | d ≠ 0 ∧ IsSquare (d ^ 2 - 4)} : ℤ) := by
    exact_mod_cast (by rw [parabolaHypergraph_def]; exact h2card)
  calc (4 : ℤ) * (#(parabolaHypergraph F).edges : ℤ)
      = 2 * ((2 : ℤ) * (#(parabolaHypergraph F).edges : ℤ)) := by ring
    _ = (Fintype.card F : ℤ) * ((2 : ℤ) * #{d : F | d ≠ 0 ∧ IsSquare (d ^ 2 - 4)}) := by
        rw [hz]; ring
    _ = (Fintype.card F : ℤ) * ((Fintype.card F : ℤ) - quadraticChar F (-1)) := by rw [hdiff]

/-- Ordered pair count (`main.tex`, line 120): the number of ordered pairs `(a, b)` with
`a ≠ b` for which `(a - b)^2 - 4` is a square in `F` satisfies
`2 * #{(a, b) : a ≠ b ∧ IsSquare ((a - b)^2 - 4)} = q * (q - χ(-1))`. -/
theorem two_mul_card_ordered_secant_pairs (hF : ringChar F ≠ 2) :
    (2 : ℤ) * (#((Finset.univ ×ˢ Finset.univ).filter fun ab : F × F ↦
        ab.1 ≠ ab.2 ∧ IsSquare ((ab.1 - ab.2) ^ 2 - 4)) : ℤ) =
      (Fintype.card F : ℤ) * ((Fintype.card F : ℤ) - quadraticChar F (-1)) := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have hPsym : ∀ a b : F, IsSquare ((a - b) ^ 2 - 4) ↔ IsSquare ((b - a) ^ 2 - 4) := fun a b ↦ by
    rw [show (a - b) ^ 2 = (b - a) ^ 2 by ring]
  have hprod_eq : #((Finset.univ ×ˢ Finset.univ).filter fun ab : F × F ↦
      ab.1 ≠ ab.2 ∧ IsSquare ((ab.1 - ab.2) ^ 2 - 4)) =
      2 * #(((Finset.univ : Finset F).powersetCard 2).filter fun p ↦
        ∃ a ∈ p, ∃ b ∈ p, a ≠ b ∧ IsSquare ((a - b) ^ 2 - 4)) := by
    rw [Finset.univ_product_univ]
    exact card_filter_prod_eq_two_mul_powersetCard_two (fun d ↦ IsSquare (d ^ 2 - 4)) hPsym
  have h2card := two_mul_card_image_secantEdge (F := F)
    (fun p ↦ (secantRoots p).Nonempty) (fun d ↦ IsSquare (d ^ 2 - 4))
    hPsym (fun _ _ h ↦ h) (fun hab ↦ nonempty_secantRoots_pair_iff h2 hab)
  have h2pow := two_mul_card_filter_powersetCard_two (fun d ↦ IsSquare (d ^ 2 - 4)) hPsym
  have hcard_eq : #((Finset.univ ×ˢ Finset.univ).filter fun ab : F × F ↦
      ab.1 ≠ ab.2 ∧ IsSquare ((ab.1 - ab.2) ^ 2 - 4)) = 2 * #(parabolaHypergraph F).edges := by
    rw [parabolaHypergraph_def]
    omega
  have hz : (2 : ℤ) * (#((Finset.univ ×ˢ Finset.univ).filter fun ab : F × F ↦
      ab.1 ≠ ab.2 ∧ IsSquare ((ab.1 - ab.2) ^ 2 - 4)) : ℤ) =
      (4 : ℤ) * (#(parabolaHypergraph F).edges : ℤ) := by
    exact_mod_cast (by omega : 2 * #((Finset.univ ×ˢ Finset.univ).filter fun ab : F × F ↦
      ab.1 ≠ ab.2 ∧ IsSquare ((ab.1 - ab.2) ^ 2 - 4)) = 4 * #(parabolaHypergraph F).edges)
  rw [hz, four_mul_card_edges_parabolaHypergraph hF]

/-- Natural-number edge lower bound `q * (q - 1) ≤ 4 * #(parabolaHypergraph F).edges` for any
finite field `F` of characteristic $\ne 2$. -/
theorem card_mul_pred_le_four_mul_card_edges_parabolaHypergraph (hF : ringChar F ≠ 2) :
    Fintype.card F * (Fintype.card F - 1) ≤ 4 * #(parabolaHypergraph F).edges := by
  have hpos : 1 ≤ Fintype.card F := Fintype.card_pos
  have hχ : quadraticChar F (-1 : F) ≤ 1 := by
    rcases quadraticChar_isQuadratic F (-1 : F) with h | h | h <;> omega
  have h4 := four_mul_card_edges_parabolaHypergraph hF
  zify [hpos]; nlinarith

/-- Natural-number edge upper bound `4 * #(parabolaHypergraph F).edges ≤ q * (q + 1)` for any
finite field `F` of characteristic $\ne 2$. -/
theorem four_mul_card_edges_parabolaHypergraph_le_card_mul_succ (hF : ringChar F ≠ 2) :
    4 * #(parabolaHypergraph F).edges ≤ Fintype.card F * (Fintype.card F + 1) := by
  have hχ : -1 ≤ quadraticChar F (-1 : F) := by
    rcases quadraticChar_isQuadratic F (-1 : F) with h | h | h <;> omega
  have h4 := four_mul_card_edges_parabolaHypergraph hF
  zify; nlinarith

/-- `parabolaTwoPointHypergraph F` is a spanning subhypergraph of `parabolaHypergraph F`. -/
theorem edges_parabolaTwoPointHypergraph_subset :
    (parabolaTwoPointHypergraph F).edges ⊆ (parabolaHypergraph F).edges := by
  intro e he
  rw [parabolaTwoPointHypergraph_def, Finset.mem_image] at he
  rcases he with ⟨p, hp, rfl⟩
  rcases Finset.mem_filter.mp hp with ⟨hp2, hcard⟩
  exact mem_edges_parabolaHypergraph_iff.mpr ⟨p, hp2, Finset.card_pos.mp (by omega), rfl⟩

/-- `parabolaTwoPointHypergraph F` is linear. -/
theorem isLinear_parabolaTwoPointHypergraph : (parabolaTwoPointHypergraph F).IsLinear :=
  (isLinear_parabolaHypergraph (F := F)).of_edges_subset edges_parabolaTwoPointHypergraph_subset

/-- In characteristic $\ne 2$, `parabolaTwoPointHypergraph F` contains no `3 × 3` grid. -/
theorem not_embeds_gridHypergraph_three_parabolaTwoPointHypergraph (h2 : (2 : F) ≠ 0) :
    ¬ (UniformHypergraph.gridHypergraph 3).Embeds (parabolaTwoPointHypergraph F) := by
  intro hemb
  rcases UniformHypergraph.embeds_iff.mp hemb with ⟨f, hf⟩
  rcases UniformHypergraph.isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
  exact not_embeds_gridHypergraph_three_parabolaHypergraph h2
    (UniformHypergraph.embeds_iff.mpr ⟨f, UniformHypergraph.isEmbed_iff.mpr ⟨hfinj,
      UniformHypergraph.isHom_iff.mpr fun e he ↦ edges_parabolaTwoPointHypergraph_subset
        ((UniformHypergraph.isHom_iff.mp hfhom) e he)⟩⟩)

/-- Exact edge count of `parabolaTwoPointHypergraph F` (Section 2, line 132):
$4 \cdot |E| = q (q - 4 - \chi(-1))$. -/
theorem four_mul_card_edges_parabolaTwoPointHypergraph (hF : ringChar F ≠ 2) :
    (4 : ℤ) * (#(parabolaTwoPointHypergraph F).edges : ℤ) =
      (Fintype.card F : ℤ) * ((Fintype.card F : ℤ) - 4 - quadraticChar F (-1)) := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 * 2 by ring]; exact mul_ne_zero h2 h2
  have h2card := two_mul_card_image_secantEdge (F := F)
    (fun p ↦ #(secantRoots p) = 2) (fun d ↦ quadraticChar F (d ^ 2 - 4) = 1)
    (fun a b ↦ by rw [show (a - b) ^ 2 = (b - a) ^ 2 by ring])
    (fun _ _ hc ↦ Finset.card_pos.mp (by omega))
    (fun hab ↦ card_secantRoots_pair_eq_two_iff hF hab)
  have hdiff :=
    FiniteField.two_mul_card_filter_ne_zero_quadraticChar_sq_sub_eq_one hF h4 ⟨2, by ring⟩
  rw [show (-4 : F) = (-1 : F) * 2 ^ 2 by ring, map_mul, quadraticChar_sq_one' h2, mul_one] at hdiff
  have hz : (2 : ℤ) * (#(parabolaTwoPointHypergraph F).edges : ℤ) =
      (Fintype.card F : ℤ) * (#{d : F | d ≠ 0 ∧ quadraticChar F (d ^ 2 - 4) = 1} : ℤ) := by
    exact_mod_cast (by rw [parabolaTwoPointHypergraph_def]; exact h2card)
  calc (4 : ℤ) * (#(parabolaTwoPointHypergraph F).edges : ℤ)
      = 2 * ((2 : ℤ) * (#(parabolaTwoPointHypergraph F).edges : ℤ)) := by ring
    _ = (Fintype.card F : ℤ) *
          ((2 : ℤ) * #{d : F | d ≠ 0 ∧ quadraticChar F (d ^ 2 - 4) = 1}) := by rw [hz]; ring
    _ = (Fintype.card F : ℤ) * ((Fintype.card F : ℤ) - 4 - quadraticChar F (-1)) := by rw [hdiff]

/-- Every element of `secantPairsOnV2 F` is a `2`-element subset of `F`. -/
theorem secantPairsOnV2_subset_powersetCard :
    secantPairsOnV2 F ⊆ (Finset.univ : Finset F).powersetCard 2 := fun _ hq ↦ by
  rw [secantPairsOnV2_def] at hq
  rcases Finset.mem_image.mp hq with ⟨_, hp, rfl⟩
  exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hp).2⟩

/-- Each `2`-element intersection pair `q ∈ secantPairsOnV2 F` corresponds to a unique secant
pair `p ∈ univ.powersetCard 2` on $V_1$ with `secantRoots p = q`. -/
theorem existsUnique_secantPair_of_mem_secantPairsOnV2 {q : Finset F}
    (hq : q ∈ secantPairsOnV2 F) :
    ∃! p : Finset F, #p = 2 ∧ secantRoots p = q := by
  rw [secantPairsOnV2_def] at hq
  rcases Finset.mem_image.mp hq with ⟨p₀, hp₀, rfl⟩
  rcases Finset.mem_filter.mp hp₀ with ⟨hp₀2, hcard⟩
  exact ⟨p₀, ⟨(Finset.mem_powersetCard.mp hp₀2).2, rfl⟩, fun p ⟨hp2, hpeq⟩ ↦
    (eq_of_secantRoots_eq (Finset.mem_powersetCard.mp hp₀2).2 hp2 hcard.ge hpeq.symm).symm⟩

/-- Exact size of `secantPairsOnV2 F`: $4 \cdot |H| = q (q - 4 - \chi(-1))$. -/
theorem four_mul_card_secantPairsOnV2 (hF : ringChar F ≠ 2) :
    (4 : ℤ) * (#(secantPairsOnV2 F) : ℤ) =
      (Fintype.card F : ℤ) * ((Fintype.card F : ℤ) - 4 - quadraticChar F (-1)) := by
  have hcard_eq : #(secantPairsOnV2 F) = #(parabolaTwoPointHypergraph F).edges := by
    rw [secantPairsOnV2_def, parabolaTwoPointHypergraph_def,
      Finset.card_image_of_injOn (fun p₁ hp₁ p₂ hp₂ hEq ↦
        eq_of_secantRoots_eq (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hp₁).1).2
          (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hp₂).1).2
          (Finset.mem_filter.mp hp₁).2.ge hEq),
      Finset.card_image_of_injOn (fun p₁ hp₁ p₂ hp₂ hEq ↦ by
        have hc₁ := (Finset.mem_filter.mp hp₁).2
        have hc₂ := (Finset.mem_filter.mp hp₂).2
        have hL : p₁.image (Sum.inl : F → F ⊕ F) = p₂.image Sum.inl := by
          rw [← filter_isLeft_secantEdge (Finset.card_pos.mp (by omega)),
            ← filter_isLeft_secantEdge (Finset.card_pos.mp (by omega)), hEq]
        exact Finset.image_injective Sum.inl_injective hL)]
  rw [hcard_eq]; exact four_mul_card_edges_parabolaTwoPointHypergraph hF

end ParabolaHypergraphProps

/-! ### Gishboliner--Shapira lower bound (`(1/16 - o(1)) n^2`) and finite witnesses -/

section GishbolinerShapira

private lemma odd_prime_nth_succ (k : ℕ) :
    Nat.Prime (Nat.nth Nat.Prime (k + 1)) ∧ Nat.nth Nat.Prime (k + 1) ≠ 2 := by
  have hinf : (Set.ofPred Nat.Prime).Infinite := Nat.infinite_setOfPred_prime
  have hp : Nat.Prime (Nat.nth Nat.Prime (k + 1)) := Nat.nth_mem_of_infinite hinf (k + 1)
  have h0 : Nat.nth Nat.Prime 0 < Nat.nth Nat.Prime (k + 1) :=
    Nat.nth_strictMono hinf (Nat.succ_pos k)
  have h2 : 2 ≤ Nat.nth Nat.Prime 0 := (Nat.nth_mem_of_infinite hinf 0).two_le
  exact ⟨hp, by omega⟩

private noncomputable def oddPrimeEquivFin (k : ℕ)
    [Fact (Nat.Prime (Nat.nth Nat.Prime (k + 1)))] :
    ZMod (Nat.nth Nat.Prime (k + 1)) ⊕ ZMod (Nat.nth Nat.Prime (k + 1)) ≃
      Fin (2 * Nat.nth Nat.Prime (k + 1)) :=
  Fintype.equivFinOfCardEq (by simp [ZMod.card, two_mul])

private noncomputable def oddPrimeParabolaHypergraph (k : ℕ) :
    UniformHypergraph 3 (Fin (2 * Nat.nth Nat.Prime (k + 1))) :=
  have : Fact (Nat.Prime (Nat.nth Nat.Prime (k + 1))) := ⟨(odd_prime_nth_succ k).1⟩
  (parabolaHypergraph (ZMod (Nat.nth Nat.Prime (k + 1)))).mapEquiv (oddPrimeEquivFin k)

/-- **Gishboliner--Shapira Theorem (asymptotic sequence form, Section 1)**: there exists a
strictly increasing sequence `n k = 2 p_{k+1}` and linear $G_{3\times 3}$-free `3`-uniform
hypergraphs `H k` on `Fin (n k)` whose edge density relative to `(n k)^2` converges to `1/16`. -/
theorem gishboliner_shapira_tendsto :
    ∃ n : ℕ → ℕ, ∃ H : ∀ k, UniformHypergraph 3 (Fin (n k)),
      StrictMono n ∧ (∀ k, (H k).IsLinear) ∧
      (∀ k, ¬ (UniformHypergraph.gridHypergraph 3).Embeds (H k)) ∧
      Filter.Tendsto (fun k ↦ (#(H k).edges : ℝ) / (n k : ℝ) ^ 2)
        Filter.atTop (nhds (1 / 16)) := by
  let p : ℕ → ℕ := fun k ↦ Nat.nth Nat.Prime (k + 1)
  have hp_mono : StrictMono p := fun a b hab ↦
    Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.add_lt_add_right hab 1)
  refine ⟨fun k ↦ 2 * p k, oddPrimeParabolaHypergraph,
    fun a b hab ↦ Nat.mul_lt_mul_of_pos_left (hp_mono hab) (by decide),
    fun k ↦ ?_, fun k ↦ ?_, ?_⟩
  · have : Fact (Nat.Prime (p k)) := ⟨(odd_prime_nth_succ k).1⟩
    exact (isLinear_parabolaHypergraph (F := ZMod (p k))).mapEquiv (oddPrimeEquivFin k)
  · have : Fact (Nat.Prime (p k)) := ⟨(odd_prime_nth_succ k).1⟩
    have hF : ringChar (ZMod (p k)) ≠ 2 := by
      rw [ZMod.ringChar_zmod_n]; exact (odd_prime_nth_succ k).2
    change ¬ (UniformHypergraph.gridHypergraph 3).Embeds
      ((parabolaHypergraph (ZMod (p k))).mapEquiv (oddPrimeEquivFin k))
    rw [embeds_mapEquiv_iff]
    exact not_embeds_gridHypergraph_three_parabolaHypergraph (Ring.two_ne_zero hF)
  · have hbound : ∀ k : ℕ,
        1 / 16 - 1 / (16 * (p k : ℝ)) ≤
            (#(oddPrimeParabolaHypergraph k).edges : ℝ) / ((2 * p k : ℕ) : ℝ) ^ 2 ∧
          (#(oddPrimeParabolaHypergraph k).edges : ℝ) / ((2 * p k : ℕ) : ℝ) ^ 2 ≤
            1 / 16 + 1 / (16 * (p k : ℝ)) := fun k ↦ by
      have : Fact (Nat.Prime (p k)) := ⟨(odd_prime_nth_succ k).1⟩
      have hp_ge : 3 ≤ p k := by
        have h2 := (odd_prime_nth_succ k).1.two_le
        have hne := (odd_prime_nth_succ k).2
        dsimp only [p] at h2 hne ⊢
        omega
      have hF : ringChar (ZMod (p k)) ≠ 2 := by
        rw [ZMod.ringChar_zmod_n]; exact (odd_prime_nth_succ k).2
      have hcard :
          #(oddPrimeParabolaHypergraph k).edges = #(parabolaHypergraph (ZMod (p k))).edges :=
        UniformHypergraph.card_edges_mapEquiv _ _
      have hlo : (p k : ℝ) * ((p k : ℝ) - 1) ≤ 4 * (#(oddPrimeParabolaHypergraph k).edges : ℝ) := by
        have hnat := card_mul_pred_le_four_mul_card_edges_parabolaHypergraph (F := ZMod (p k)) hF
        rw [ZMod.card, ← hcard] at hnat
        have hnatR : ((p k * (p k - 1) : ℕ) : ℝ) ≤
            ((4 * #(oddPrimeParabolaHypergraph k).edges : ℕ) : ℝ) := Nat.cast_le.mpr hnat
        rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ p k), Nat.cast_one] at hnatR
        simpa [Nat.cast_mul] using hnatR
      have hhi : 4 * (#(oddPrimeParabolaHypergraph k).edges : ℝ) ≤ (p k : ℝ) * ((p k : ℝ) + 1) := by
        have hnat := four_mul_card_edges_parabolaHypergraph_le_card_mul_succ (F := ZMod (p k)) hF
        rw [ZMod.card, ← hcard] at hnat
        have hnatR : ((4 * #(oddPrimeParabolaHypergraph k).edges : ℕ) : ℝ) ≤
            ((p k * (p k + 1) : ℕ) : ℝ) := Nat.cast_le.mpr hnat
        simpa [Nat.cast_mul, Nat.cast_add] using hnatR
      have hp_pos : (0 : ℝ) < (p k : ℝ) := by positivity
      rw [Nat.cast_mul, Nat.cast_ofNat]
      refine ⟨(le_div_iff₀ (by positivity)).mpr (by field_simp; linarith),
        (div_le_iff₀ (by positivity)).mpr (by field_simp; linarith)⟩
    have hp_top : Filter.Tendsto (fun k ↦ (p k : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.comp hp_mono.tendsto_atTop
    have hinv : Filter.Tendsto (fun k ↦ 1 / (16 * (p k : ℝ))) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (hp_top.const_mul_atTop (by norm_num))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using tendsto_const_nhds.sub hinv)
      (by simpa using tendsto_const_nhds.add hinv)
      (fun k ↦ (hbound k).1) (fun k ↦ (hbound k).2)

/-- **Gishboliner--Shapira Theorem ($\varepsilon$-$N_0$ form, Section 1, lines 92--95)**: for every
`ε > 0` and threshold `N₀`, there exists `n ≥ N₀` and a linear $G_{3\times 3}$-free `3`-uniform
hypergraph `H` on `Fin n` with at least `(1/16 - ε) * n^2` edges. -/
theorem gishboliner_shapira_exists {ε : ℝ} (hε : 0 < ε) (N₀ : ℕ) :
    ∃ n ≥ N₀, ∃ H : UniformHypergraph 3 (Fin n),
      H.IsLinear ∧ ¬ (UniformHypergraph.gridHypergraph 3).Embeds H ∧
      (1 / 16 - ε) * (n : ℝ) ^ 2 ≤ (#H.edges : ℝ) := by
  obtain ⟨n, H, hn_mono, hlin, hfree, hlim⟩ := gishboliner_shapira_tendsto
  have h1 : ∀ᶠ k in Filter.atTop, max N₀ 1 ≤ n k :=
    hn_mono.tendsto_atTop.eventually_ge_atTop (max N₀ 1)
  have h2 : ∀ᶠ k in Filter.atTop, 1 / 16 - ε ≤ (#(H k).edges : ℝ) / (n k : ℝ) ^ 2 :=
    ((tendsto_order.mp hlim).1 (1 / 16 - ε) (by linarith)).mono fun _ h ↦ h.le
  obtain ⟨k, hk1, hk2⟩ := (h1.and h2).exists
  have hn_pos : (0 : ℝ) < (n k : ℝ) ^ 2 := by
    have : 1 ≤ n k := (le_max_right N₀ 1).trans hk1; positivity
  exact ⟨n k, (le_max_left N₀ 1).trans hk1, H k, hlin k, hfree k, (le_div_iff₀ hn_pos).mp hk2⟩

/-- **Gishboliner--Shapira Linear Turán Bound**: for every `ε > 0` and `N₀`, there exists
`n ≥ N₀` such that `ex_3^{lin}(n, G_{3×3}) ≥ (1/16 - ε) * n^2`. -/
theorem gishboliner_shapira_linearExtremalNumber {ε : ℝ} (hε : 0 < ε) (N₀ : ℕ) :
    ∃ n ≥ N₀, (1 / 16 - ε) * (n : ℝ) ^ 2 ≤
      (UniformHypergraph.linearExtremalNumber (UniformHypergraph.gridHypergraph 3) n : ℝ) := by
  obtain ⟨n, hn, H, hlin, hfree, hcard⟩ := gishboliner_shapira_exists hε N₀
  have hle : #H.edges ≤
      UniformHypergraph.linearExtremalNumber (UniformHypergraph.gridHypergraph 3) n :=
    UniformHypergraph.le_linearExtremalNumber_of_exists ⟨H, hlin, hfree, le_rfl⟩
  exact ⟨n, hn, hcard.trans (Nat.cast_le.mpr hle)⟩

/-- Concrete witness on `ZMod 5`: `parabolaHypergraph (ZMod 5)` is linear, avoids
`gridHypergraph 3`, has `5` hyperedges, and has `0` two-point secant hyperedges. -/
theorem parabolaHypergraph_zmod_five :
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    (parabolaHypergraph (ZMod 5)).IsLinear ∧
      ¬ (UniformHypergraph.gridHypergraph 3).Embeds (parabolaHypergraph (ZMod 5)) ∧
      #(parabolaHypergraph (ZMod 5)).edges = 5 ∧
      #(parabolaTwoPointHypergraph (ZMod 5)).edges = 0 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  dsimp only
  have hF : ringChar (ZMod 5) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  have hneg1 : quadraticChar (ZMod 5) (-1) = 1 := by
    rw [quadraticChar_neg_one hF, ZMod.card, ZMod.χ₄_nat_eq_if_mod_four]; decide
  have h4 := four_mul_card_edges_parabolaHypergraph (F := ZMod 5) hF
  have h4' := four_mul_card_edges_parabolaTwoPointHypergraph (F := ZMod 5) hF
  rw [ZMod.card, hneg1] at h4 h4'
  refine ⟨isLinear_parabolaHypergraph,
    not_embeds_gridHypergraph_three_parabolaHypergraph (Ring.two_ne_zero hF), by omega, by omega⟩

/-- Concrete witness on `ZMod 7`: `parabolaHypergraph (ZMod 7)` is linear, avoids
`gridHypergraph 3`, has `14` hyperedges, and `parabolaTwoPointHypergraph (ZMod 7)` has `7`
hyperedges (matching `secantPairsOnV2 (ZMod 7)`). -/
theorem parabolaHypergraph_zmod_seven :
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    (parabolaHypergraph (ZMod 7)).IsLinear ∧
      ¬ (UniformHypergraph.gridHypergraph 3).Embeds (parabolaHypergraph (ZMod 7)) ∧
      #(parabolaHypergraph (ZMod 7)).edges = 14 ∧
      #(parabolaTwoPointHypergraph (ZMod 7)).edges = 7 ∧
      #(secantPairsOnV2 (ZMod 7)) = 7 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  dsimp only
  have hF : ringChar (ZMod 7) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  have hneg1 : quadraticChar (ZMod 7) (-1) = -1 := by
    rw [quadraticChar_neg_one hF, ZMod.card, ZMod.χ₄_nat_eq_if_mod_four]; decide
  have h4 := four_mul_card_edges_parabolaHypergraph (F := ZMod 7) hF
  have h4' := four_mul_card_edges_parabolaTwoPointHypergraph (F := ZMod 7) hF
  have h4'' := four_mul_card_secantPairsOnV2 (F := ZMod 7) hF
  rw [ZMod.card, hneg1] at h4 h4' h4''
  refine ⟨isLinear_parabolaHypergraph,
    not_embeds_gridHypergraph_three_parabolaHypergraph (Ring.two_ne_zero hF),
    by omega, by omega, by omega⟩

end GishbolinerShapira

end Papers.arxiv_2504_16973
