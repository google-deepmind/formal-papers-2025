module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingyang Guo, Klas Markström, "Density
   Conditions for k Vertex‐Disjoint Triangles in Tripartite Graphs", arXiv:2503.05218v1,
   https://arxiv.org/abs/2503.05218, DOI: https://doi.org/10.1002/jgt.70079. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2503_05218.BSTT06
public import Papers.arxiv_2503_05218.Defs
public import Papers.arxiv_2503_05218.DeletionLemmas
public import Papers.arxiv_2503_05218.Preliminaries
public import Papers.arxiv_2503_05218.Section3Claim3
public import Papers.arxiv_2503_05218.Section3Claims12

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Density Theorem and Sharpness Construction

This module formalizes `Theorem 1.3` and the sharpness `Remark` from Section 1
and Section 3 of Mingyang Guo and Klas Markström, *Density conditions for $k$ vertex-disjoint
triangles in tripartite graphs* (`arXiv:2503.05218v1`, DOI `10.1002/jgt.70079`), proved strictly
under standard Lean axioms.

## Main declarations

- `main_theorem`: `Theorem 1.3` (`arxiv.tex:119-124`).
- `sharpnessPart`, `sharpnessGraph`, `cyclic_condition_sharpness`,
  `cyclic_condition_sharpness_strict_other`: `Remark` (`arxiv.tex:126-127`).
-/

public section

namespace Papers.arxiv_2503_05218

open Finset

section MainTheoremAndRemark

private lemma exists_triangle_of_isKNCyclic_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B C : Finset V} (hG : G.IsTripartiteWith A B C)
    {n : ℕ} (hA : A.card = n) (hB : B.card = n) (hC : C.card = n)
    (hcyc : IsKNCyclic 1 n (G.edgeDensity A B : ℝ) (G.edgeDensity A C : ℝ)
      (G.edgeDensity B C : ℝ)) : HasDisjointTriangles G 1 := by
  have hcyc' := (isKNCyclic_iff 1 n _ _ _).mp hcyc
  have hn : 1 < n := hcyc'.2.2.2.2.1
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
  have hCne : C.Nonempty := Finset.card_pos.mp (by omega)
  let w := uniformTripartiteWeight A B C
  have hw := isTripartiteWeight_uniform hG.1 hG.2.1 hG.2.2.1 hAne hBne hCne
  have hAB : weightedEdgeDensity G A B w = (G.edgeDensity A B : ℝ) :=
    weightedEdgeDensity_uniform_eq G w (fun _ h ↦ uniformTripartiteWeight_mem_left h)
      (fun _ h ↦ uniformTripartiteWeight_mem_mid hG.1 h)
  have hAC : weightedEdgeDensity G A C w = (G.edgeDensity A C : ℝ) :=
    weightedEdgeDensity_uniform_eq G w (fun _ h ↦ uniformTripartiteWeight_mem_left h)
      (fun _ h ↦ uniformTripartiteWeight_mem_right hG.2.1 hG.2.2.1 h)
  have hBC : weightedEdgeDensity G B C w = (G.edgeDensity B C : ℝ) :=
    weightedEdgeDensity_uniform_eq G w (fun _ h ↦ uniformTripartiteWeight_mem_mid hG.1 h)
      (fun _ h ↦ uniformTripartiteWeight_mem_right hG.2.1 hG.2.2.1 h)
  have hwcyc : IsWeightedCyclic G A B C w := by
    rw [isWeightedCyclic_iff, isCyclicTriple_iff, hAB, hAC, hBC]
    rcases hcyc' with ⟨_, _, _, _, _, h1, h2, h3, h4, h5, h6⟩
    simp only [Nat.sub_self, Nat.cast_zero, zero_div, sub_zero] at h1 h3 h5
    exact ⟨by linarith, by linarith, by linarith⟩
  exact hasDisjointTriangles_one_of_isWeightedCyclic G hG hw hwcyc

private lemma isCyclicTriple_of_ordered_ineqs {α β γ : ℝ} (hα1 : α ≤ 1) (hβ1 : β ≤ 1)
    (hγα : γ ≤ α) (hγβ : γ ≤ β) (h1 : β * α + γ > 1) (h2 : α * β + γ > 1) :
    IsCyclicTriple α β γ := by
  rw [isCyclicTriple_iff]
  have h3 : (β - γ) * (1 - α) ≥ 0 := mul_nonneg (sub_nonneg.mpr hγβ) (sub_nonneg.mpr hα1)
  have h4 : (α - γ) * (1 - β) ≥ 0 := mul_nonneg (sub_nonneg.mpr hγα) (sub_nonneg.mpr hβ1)
  exact ⟨h2, by nlinarith, by nlinarith⟩

private lemma filter_sym2_pair_symm {V : Type*} [DecidableEq V]
    {Q : Finset (Sym2 V)} (X Y : Finset V) :
    Q.filter (fun e ↦ ∃ u ∈ Y, ∃ v ∈ X, e = s(u, v)) =
      Q.filter (fun e ↦ ∃ u ∈ X, ∃ v ∈ Y, e = s(u, v)) := by
  ext e
  simp only [Finset.mem_filter]
  exact and_congr_right fun _ ↦
    ⟨fun ⟨u, hu, v, hv, he⟩ ↦ ⟨v, hv, u, hu, he.trans Sym2.eq_swap⟩,
      fun ⟨u, hu, v, hv, he⟩ ↦ ⟨v, hv, u, hu, he.trans Sym2.eq_swap⟩⟩

private lemma filter_sym2_pair_perm_le {V : Type*} [DecidableEq V]
    {Q : Finset (Sym2 V)} {A B C U V' : Finset V} {M : ℕ}
    (hUV' : U ≠ V') (hU : U ∈ ({A, B, C} : Finset (Finset V)))
    (hV' : V' ∈ ({A, B, C} : Finset (Finset V)))
    (hAB : (Q.filter (fun e ↦ ∃ u ∈ A, ∃ v ∈ B, e = s(u, v))).card ≤ M)
    (hBC : (Q.filter (fun e ↦ ∃ u ∈ B, ∃ v ∈ C, e = s(u, v))).card ≤ M)
    (hAC : (Q.filter (fun e ↦ ∃ u ∈ A, ∃ v ∈ C, e = s(u, v))).card ≤ M) :
    (Q.filter (fun e ↦ ∃ u ∈ U, ∃ v ∈ V', e = s(u, v))).card ≤ M := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hU hV'
  rcases hU with rfl | rfl | rfl <;> rcases hV' with rfl | rfl | rfl
  any_goals exact False.elim (hUV' rfl)
  · exact hAB
  · exact hAC
  · rwa [filter_sym2_pair_symm]
  · exact hBC
  · rwa [filter_sym2_pair_symm]
  · rwa [filter_sym2_pair_symm]

private lemma isCyclicTriple_after_edge_deletion
    {k n r t α' β' γ' α'' β'' γ'' : ℝ}
    (hk2 : 2 ≤ k) (hn : 5 * k + 2 ≤ n) (_ht0 : 0 ≤ t) (ht : t ≤ k - 2)
    (hr0 : 0 ≤ r) (hr : r ≤ k - 1)
    (hα'0 : 0 ≤ α') (hα'1 : α' ≤ 1) (hβ'0 : 0 ≤ β') (hβ'1 : β' ≤ 1)
    (hγβ : γ' ≤ β') (hβα : β' ≤ α')
    (hdel1 : β' * (α' - r / n) + γ' > 1) (hdel2 : α' * (β' - r / n) + γ' > 1)
    (hα''0 : 0 ≤ α'') (_hβ''0 : 0 ≤ β'') (hγ''0 : 0 ≤ γ'')
    (hα''_ge : α' - r * (k + 1) / (n * (n - t)) ≤ α'')
    (hβ''_ge : β' - r * (k + 1) / (n * (n - t)) ≤ β'')
    (hγ''_ge : γ' - r * (k + 1) / (n * (n - t)) ≤ γ'') :
    IsCyclicTriple α'' β'' γ'' := by
  have hn_pos : 0 < n := by linarith
  have hnt_4k : 4 * (k + 1) ≤ n - t := by linarith
  have hnt_pos : 0 < n - t := by linarith
  have hden_pos : 0 < n * (n - t) := mul_pos hn_pos hnt_pos
  set δ : ℝ := r * (k + 1) / (n * (n - t))
  have hδ0 : 0 ≤ δ := div_nonneg (mul_nonneg hr0 (by linarith)) hden_pos.le
  have hα'_gt_half : (1 / 2 : ℝ) < α' := by
    by_contra! hle
    have h1 : α' * β' + γ' > 1 := by
      have : 0 ≤ α' * (r / n) := mul_nonneg hα'0 (div_nonneg hr0 hn_pos.le)
      linarith
    have h2 : α' * β' + γ' ≤ α' * α' + α' := by nlinarith
    have h3 : α' * α' + α' ≤ 3 / 4 := by nlinarith
    linarith
  have hβ'_gt_half : (1 / 2 : ℝ) < β' := by
    by_contra! hle
    have h1 : β' * α' + γ' > 1 := by
      have : 0 ≤ β' * (r / n) := mul_nonneg hβ'0 (div_nonneg hr0 hn_pos.le)
      linarith
    have h2 : β' * α' + γ' ≤ β' * 1 + β' := by nlinarith
    linarith
  have hδ_lt_half : δ < 1 / 2 := by
    have h1 : r * (k + 1) < (n / 2) * (4 * (k + 1)) := by nlinarith
    have h2 : (n / 2) * (4 * (k + 1)) ≤ n * (n - t) / 2 := by nlinarith
    exact (div_lt_div_iff₀ hden_pos (by norm_num)).mpr (by linarith)
  have ha_pos : 0 ≤ α' - δ := by linarith
  have hb_pos : 0 ≤ β' - δ := by linarith
  have hdiff_ge : 0 ≤ (α' - δ) * (β' - δ) + (γ' - δ) - (α' * (β' - r / n) + γ') := by
    have hid : (α' - δ) * (β' - δ) + (γ' - δ) - (α' * (β' - r / n) + γ') =
        (r * (α' * (n - t) - (α' + β' + 1) * (k + 1))) / (n * (n - t)) + δ ^ 2 := by
      dsimp only [δ]
      field_simp [hn_pos.ne', hnt_pos.ne']
      ring
    have hnum : 0 ≤ r * (α' * (n - t) - (α' + β' + 1) * (k + 1)) := by
      refine mul_nonneg hr0 ?_
      have h1 : (α' + β' + 1) * (k + 1) ≤ (2 * α' + 1) * (k + 1) := by nlinarith
      have h2 : (2 * α' + 1) * (k + 1) ≤ α' * (4 * (k + 1)) := by nlinarith
      have h3 : α' * (4 * (k + 1)) ≤ α' * (n - t) := by nlinarith
      linarith
    linarith [div_nonneg hnum hden_pos.le, sq_nonneg δ]
  have hmain_strict : (α' - δ) * (β' - δ) + (γ' - δ) > 1 := by linarith
  rw [isCyclicTriple_iff]
  have hc1 : α'' * β'' + γ'' ≥ (α' - δ) * (β' - δ) + (γ' - δ) := by nlinarith
  have hc2_a : β'' * γ'' ≥ (β' - δ) * (γ' - δ) :=
    (mul_le_mul_of_nonneg_left hγ''_ge hb_pos).trans
      (mul_le_mul_of_nonneg_right hβ''_ge hγ''0)
  have hc2_b : (β' - δ) * (γ' - δ) + (α' - δ) - ((α' - δ) * (β' - δ) + (γ' - δ)) =
      (α' - γ') * (1 - (β' - δ)) := by ring
  have hc2_c : 0 ≤ (α' - γ') * (1 - (β' - δ)) :=
    mul_nonneg (sub_nonneg.mpr (hγβ.trans hβα)) (by linarith)
  have hc3_a : γ'' * α'' ≥ (γ' - δ) * (α' - δ) :=
    (mul_le_mul_of_nonneg_right hγ''_ge ha_pos).trans
      (mul_le_mul_of_nonneg_left hα''_ge hγ''0)
  have hc3_b : (γ' - δ) * (α' - δ) + (β' - δ) - ((α' - δ) * (β' - δ) + (γ' - δ)) =
      (β' - γ') * (1 - (α' - δ)) := by ring
  have hc3_c : 0 ≤ (β' - γ') * (1 - (α' - δ)) :=
    mul_nonneg (sub_nonneg.mpr hγβ) (by linarith)
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma main_theorem_strong {V : Type*} [Fintype V] [DecidableEq V] :
    ∀ k : ℕ, ∀ {n : ℕ}, 1 ≤ k → 5 * k + 2 ≤ n →
      ∀ (G : SimpleGraph V) [DecidableRel G.Adj] {A B C : Finset V},
      G.IsTripartiteWith A B C → A.card = n → B.card = n → C.card = n →
      IsKNCyclic k n (G.edgeDensity A B : ℝ) (G.edgeDensity A C : ℝ)
        (G.edgeDensity B C : ℝ) →
      HasDisjointTriangles G k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro n hk1 hn G _ A B C hG hA hB hC hcyc
    rcases eq_or_lt_of_le hk1 with rfl | hk2
    · exact exists_triangle_of_isKNCyclic_one G hG hA hB hC hcyc
    · by_contra hno
      classical
      obtain ⟨v₀, _⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
      have hkm1 : HasDisjointTriangles G (k - 1) :=
        ih (k - 1) (by omega) (by omega) (by omega) G hG hA hB hC (isKNCyclic_pred hk2 hcyc)
      rcases (hasDisjointTriangles_def _ _).mp hkm1 with ⟨𝓣, h𝓣card, h𝓣cl, h𝓣disj⟩
      let V𝓣 := 𝓣.biUnion id
      let 𝓣₁ := 𝓣.filter (fun T ↦ ∃ v ∈ T, SeenByThreeDisjointEdges G V𝓣 v)
      let 𝓣₂ := 𝓣 \ 𝓣₁
      have h𝓣₁ : 𝓣₁ ⊆ 𝓣 := Finset.filter_subset _ _
      have h𝓣₂ : 𝓣₂ = 𝓣 \ 𝓣₁ := rfl
      let vGood : Finset V → V := fun T ↦
        if h : ∃ v ∈ T, SeenByThreeDisjointEdges G V𝓣 v then h.choose else v₀
      have hvGood : ∀ T ∈ 𝓣₁, vGood T ∈ T ∧ SeenByThreeDisjointEdges G V𝓣 (vGood T) := by
        intro T hT
        have hex := (Finset.mem_filter.mp hT).2
        simp only [vGood, hex, dite_true]
        exact hex.choose_spec
      have h𝓣₂_not : ∀ T ∈ 𝓣₂, ∀ v ∈ T, ¬ SeenByThreeDisjointEdges G V𝓣 v := by
        intro T hT v hv hseen
        exact (Finset.mem_sdiff.mp hT).2 (Finset.mem_filter.mpr
          ⟨(Finset.mem_sdiff.mp hT).1, v, hv, hseen⟩)
      let V₁ := 𝓣₁.image vGood
      have hvGood_inj : Set.InjOn vGood (𝓣₁ : Set (Finset V)) := fun T₁ h₁ T₂ h₂ heq ↦ by
        by_contra hne
        exact Finset.disjoint_left.mp (h𝓣disj (h𝓣₁ h₁) (h𝓣₁ h₂) hne)
          (hvGood T₁ h₁).1 (heq ▸ (hvGood T₂ h₂).1)
      have ht_card : V₁.card = 𝓣₁.card := Finset.card_image_of_injOn hvGood_inj
      have ht_le : V₁.card ≤ k - 1 := by
        rw [ht_card, ← h𝓣card]
        exact Finset.card_le_card h𝓣₁
      have h𝓣₂_card : 𝓣₂.card = k - 1 - V₁.card := by
        rw [ht_card, ← h𝓣card]
        exact Finset.card_sdiff_of_subset h𝓣₁
      obtain ⟨U, V', W, hperm, hγα, hγβ, hβα⟩ := exists_perm_ordered_sdiff_densities G A B C V₁
      have hdel := edgeDensity_delete_balanced_of_perm hG hA hB hC hcyc hperm ht_le hγα hγβ
      obtain ⟨hG', hU, hV', hW⟩ := tripartite_card_of_perm (by omega : 0 < n) hG hA hB hC hperm
      let s : Set V := {x | x ∉ V₁}
      have hs_eq : ∀ {X : Finset V}, X.subtype (· ∈ s) = (X \ V₁).subtype (· ∈ s) := fun {X} ↦ by
        ext ⟨x, hx⟩
        simp only [Finset.mem_subtype, Finset.mem_sdiff]
        exact ⟨fun h ↦ ⟨h, hx⟩, fun h ↦ h.1⟩
      have hsub_s : ∀ {X : Finset V}, ∀ x ∈ X \ V₁, x ∈ s := fun _ hx ↦
        (Finset.mem_sdiff.mp hx).2
      have hcard_sub : ∀ {X : Finset V}, (X.subtype (· ∈ s)).card = (X \ V₁).card := fun {X} ↦ by
        rw [hs_eq]
        exact Finset.card_bij (fun x _ ↦ x.1) (fun _ hx ↦ Finset.mem_subtype.mp hx)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun x hx ↦ ⟨⟨x, hsub_s x hx⟩, Finset.mem_subtype.mpr hx, rfl⟩)
      have hdiff_ne : ∀ {X : Finset V}, X.card = n → (X \ V₁).Nonempty := fun {X} hX ↦
        Finset.card_pos.mp (by
          have := Finset.card_sdiff_add_card_inter X V₁
          have := Finset.card_le_card (Finset.inter_subset_right : X ∩ V₁ ⊆ V₁)
          omega)
      have hU_ne : (U \ V₁).Nonempty := hdiff_ne hU
      have hV'_ne : (V' \ V₁).Nonempty := hdiff_ne hV'
      have hW_ne : (W \ V₁).Nonempty := hdiff_ne hW
      let G' := G.induce s
      have hG'_tri := isTripartiteWith_induce G hG' s
      have hG'_dens : ∀ {X Y : Finset V},
          (G'.edgeDensity (X.subtype (· ∈ s)) (Y.subtype (· ∈ s)) : ℝ) =
            (G.edgeDensity (X \ V₁) (Y \ V₁) : ℝ) := fun {X Y} ↦ by
        rw [hs_eq (X := X), hs_eq (X := Y)]
        exact_mod_cast edgeDensity_induce_subtype G s hsub_s hsub_s
      have hsU_ne : (U.subtype (· ∈ s)).Nonempty :=
        Finset.card_pos.mp (hcard_sub ▸ hU_ne.card_pos)
      have hsV'_ne : (V'.subtype (· ∈ s)).Nonempty :=
        Finset.card_pos.mp (hcard_sub ▸ hV'_ne.card_pos)
      have hsW_ne : (W.subtype (· ∈ s)).Nonempty :=
        Finset.card_pos.mp (hcard_sub ▸ hW_ne.card_pos)
      by_cases ht_top : V₁.card = k - 1
      · have h𝓣₂_empty : 𝓣₂ = ∅ := Finset.card_eq_zero.mp (by omega)
        have h10 : (G.edgeDensity (U \ V₁) (W \ V₁) : ℝ) *
            (G.edgeDensity (U \ V₁) (V' \ V₁) : ℝ) +
            (G.edgeDensity (V' \ V₁) (W \ V₁) : ℝ) > 1 := by
          simpa only [ht_top, Nat.sub_self, Nat.cast_zero, zero_div, sub_zero] using hdel.1
        have h20 : (G.edgeDensity (U \ V₁) (V' \ V₁) : ℝ) *
            (G.edgeDensity (U \ V₁) (W \ V₁) : ℝ) +
            (G.edgeDensity (V' \ V₁) (W \ V₁) : ℝ) > 1 := by
          simpa only [ht_top, Nat.sub_self, Nat.cast_zero, zero_div, sub_zero] using hdel.2
        have hcyc' := isCyclicTriple_of_ordered_ineqs
          (by exact_mod_cast G.edgeDensity_le_one (U \ V₁) (V' \ V₁))
          (by exact_mod_cast G.edgeDensity_le_one (U \ V₁) (W \ V₁)) hγα hγβ h10 h20
        let w' := uniformTripartiteWeight (U.subtype (· ∈ s)) (V'.subtype (· ∈ s))
          (W.subtype (· ∈ s))
        have hw' := isTripartiteWeight_uniform hG'_tri.1 hG'_tri.2.1 hG'_tri.2.2.1
          hsU_ne hsV'_ne hsW_ne
        have hwcyc' : IsWeightedCyclic G' (U.subtype (· ∈ s)) (V'.subtype (· ∈ s))
            (W.subtype (· ∈ s)) w' := by
          rw [isWeightedCyclic_iff]
          rw [weightedEdgeDensity_uniform_eq G' w' (fun _ h ↦ uniformTripartiteWeight_mem_left h)
            (fun _ h ↦ uniformTripartiteWeight_mem_mid hG'_tri.1 h),
            weightedEdgeDensity_uniform_eq G' w' (fun _ h ↦ uniformTripartiteWeight_mem_left h)
            (fun _ h ↦ uniformTripartiteWeight_mem_right hG'_tri.2.1 hG'_tri.2.2.1 h),
            weightedEdgeDensity_uniform_eq G' w'
            (fun _ h ↦ uniformTripartiteWeight_mem_mid hG'_tri.1 h)
            (fun _ h ↦ uniformTripartiteWeight_mem_right hG'_tri.2.1 hG'_tri.2.2.1 h),
            hG'_dens, hG'_dens, hG'_dens]
          exact hcyc'
        have hntf := weighted_exists_triangle_of_isWeightedCyclic G' hG'_tri hw' hwcyc'
        simp only [SimpleGraph.CliqueFree, not_forall, not_not] at hntf
        obtain ⟨T', hT'⟩ := hntf
        let T : Finset V := T'.map (Function.Embedding.subtype _)
        have hTcl : G.IsNClique 3 T := ⟨fun x hx y hy hne ↦ by
          rcases Finset.mem_map.mp hx with ⟨x', hx', rfl⟩
          rcases Finset.mem_map.mp hy with ⟨y', hy', rfl⟩
          exact hT'.1 hx' hy' (fun h ↦ hne (h ▸ rfl)), by rw [Finset.card_map, hT'.card_eq]⟩
        have hTV₁ : Disjoint T V₁ := Finset.disjoint_left.mpr fun x hx hxV₁ ↦ by
          rcases Finset.mem_map.mp hx with ⟨x', _, rfl⟩
          exact x'.2 hxV₁
        exact claim_s2_empty hG hno h𝓣card h𝓣cl h𝓣disj h𝓣₁ h𝓣₂ hvGood hTcl hTV₁
          (by rw [h𝓣₂_empty, Finset.biUnion_empty]; exact disjoint_bot_right)
      · have : Nonempty V := ⟨v₀⟩
        have ht_le2 : V₁.card ≤ k - 2 := by omega
        obtain ⟨Q₁, hQ₁sub, hQ₁cov, hQ₁AB, hQ₁BC, hQ₁AC⟩ :=
          claim_s1_cover G hG hno h𝓣card h𝓣cl h𝓣disj h𝓣₂ h𝓣₂_not vGood
        obtain ⟨Q₂, hQ₂sub, hQ₂cov, hQ₂AB, hQ₂BC, hQ₂AC⟩ :=
          claim_s3_cover G hG hno h𝓣card h𝓣cl h𝓣disj h𝓣₁ h𝓣₂ hvGood
        let Q := Q₁ ∪ Q₂
        have hQ_cov_G' : ∀ T : Finset V, G.IsNClique 3 T → Disjoint T V₁ →
            ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ s(x, y) ∈ Q := fun T hTcl hTV₁ ↦ by
          by_cases hcase : Disjoint T (𝓣₁.biUnion id \ V₁) ∨ 2 ≤ (T ∩ 𝓣₂.biUnion id).card
          · obtain ⟨x, hx, y, hy, hxy, hmem⟩ := hQ₁cov T hTcl hTV₁ hcase
            exact ⟨x, hx, y, hy, hxy, Finset.mem_union_left _ hmem⟩
          · push Not at hcase
            have hTV₂_nd : ¬ Disjoint T (𝓣₂.biUnion id) := fun hd ↦
              claim_s2_empty hG hno h𝓣card h𝓣cl h𝓣disj h𝓣₁ h𝓣₂ hvGood hTcl hTV₁ hd
            have hT₂_pos : 0 < (T ∩ 𝓣₂.biUnion id).card := by
              obtain ⟨z, hz1, hz2⟩ := Finset.not_disjoint_iff.mp hTV₂_nd
              exact Finset.card_pos.mpr ⟨z, Finset.mem_inter.mpr ⟨hz1, hz2⟩⟩
            have hT₂_one : (T ∩ 𝓣₂.biUnion id).card = 1 := by omega
            obtain ⟨x, hx, y, hy, hxy, hmem⟩ :=
              hQ₂cov T ((isS3Triangle_iff _ _ _ _ _).mpr ⟨hTcl, hTV₁, hT₂_one, hcase.1⟩)
            exact ⟨x, hx, y, hy, hxy, Finset.mem_union_right _ hmem⟩
        let Q' : Finset (Sym2 s) := Finset.univ.filter (fun e ↦ Sym2.map Subtype.val e ∈ Q)
        let G'' := G'.deleteEdges (Q' : Set (Sym2 s))
        have hG''_tri : G''.IsTripartiteWith (U.subtype (· ∈ s)) (V'.subtype (· ∈ s))
            (W.subtype (· ∈ s)) := by
          rw [SimpleGraph.isTripartiteWith_iff] at hG'_tri ⊢
          rcases hG'_tri with ⟨h1, h2, h3, h4, h5, h6, h7⟩
          exact ⟨h1, h2, h3, h4,
            fun u hu v hv hadj ↦ h5 u hu v hv (SimpleGraph.deleteEdges_le _ hadj),
            fun u hu v hv hadj ↦ h6 u hu v hv (SimpleGraph.deleteEdges_le _ hadj),
            fun u hu v hv hadj ↦ h7 u hu v hv (SimpleGraph.deleteEdges_le _ hadj)⟩
        have hG''_cf : G''.CliqueFree 3 := fun T' hT' ↦ by
          let T : Finset V := T'.map (Function.Embedding.subtype _)
          have hTcl : G.IsNClique 3 T := ⟨fun x hx y hy hne ↦ by
            rcases Finset.mem_map.mp hx with ⟨x', hx', rfl⟩
            rcases Finset.mem_map.mp hy with ⟨y', hy', rfl⟩
            exact (SimpleGraph.deleteEdges_adj.mp (hT'.1 hx' hy' (fun h ↦ hne (h ▸ rfl)))).1,
            by rw [Finset.card_map, hT'.card_eq]⟩
          have hTV₁ : Disjoint T V₁ := Finset.disjoint_left.mpr fun x hx hxV₁ ↦ by
            rcases Finset.mem_map.mp hx with ⟨x', _, rfl⟩
            exact x'.2 hxV₁
          obtain ⟨x, hx, y, hy, hxy, hQmem⟩ := hQ_cov_G' T hTcl hTV₁
          rcases Finset.mem_map.mp hx with ⟨x', hx', rfl⟩
          rcases Finset.mem_map.mp hy with ⟨y', hy', rfl⟩
          have hne' : x' ≠ y' := fun h ↦ hxy (h ▸ rfl)
          have hmemQ' : s(x', y') ∈ Q' :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hQmem⟩
          exact (SimpleGraph.deleteEdges_adj.mp (hT'.1 hx' hy' hne')).2 hmemQ'
        have hQ_pair_le : ∀ {X Y : Finset V}, Disjoint X Y →
            X ∈ ({A, B, C} : Finset (Finset V)) → Y ∈ ({A, B, C} : Finset (Finset V)) →
            (Q'.filter (fun e ↦ ∃ u ∈ X.subtype (· ∈ s),
              ∃ v ∈ Y.subtype (· ∈ s), e = s(u, v))).card ≤ (k - 1 - V₁.card) * (k + 1) := by
          intro X Y hXYdisj hXm hYm
          have hXY_ne : X ≠ Y := fun heq ↦ by
            have hXne : X.Nonempty := Finset.card_pos.mp (by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hXm
              rcases hXm with rfl | rfl | rfl <;> omega)
            rcases hXne with ⟨z, hz⟩
            exact Finset.disjoint_left.mp hXYdisj hz (heq ▸ hz)
          let inj : Sym2 s → Sym2 V := Sym2.map Subtype.val
          have hinj : Function.Injective inj := Sym2.map.injective Subtype.val_injective
          have hsubQ : (Q'.filter (fun e ↦ ∃ u ∈ X.subtype (· ∈ s),
              ∃ v ∈ Y.subtype (· ∈ s), e = s(u, v))).image inj ⊆
              Q.filter (fun e ↦ ∃ u ∈ X, ∃ v ∈ Y, e = s(u, v)) := fun e he ↦ by
            rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
            rcases Finset.mem_filter.mp he' with ⟨heQ', u, hu, v, hv, rfl⟩
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp heQ').2,
              u.1, Finset.mem_subtype.mp hu, v.1, Finset.mem_subtype.mp hv, rfl⟩
          have hc1 := (Finset.card_image_of_injective _ hinj).symm.trans_le
            (Finset.card_le_card hsubQ)
          refine hc1.trans ?_
          rw [Finset.filter_union]
          refine (Finset.card_union_le _ _).trans ?_
          have h1 := filter_sym2_pair_perm_le hXY_ne hXm hYm hQ₁AB hQ₁BC hQ₁AC
          have h2 := filter_sym2_pair_perm_le hXY_ne hXm hYm hQ₂AB hQ₂BC hQ₂AC
          rw [h𝓣₂_card] at h1 h2
          rw [← ht_card] at h2
          calc
            (Q₁.filter (fun e ↦ ∃ u ∈ X, ∃ v ∈ Y, e = s(u, v))).card +
                (Q₂.filter (fun e ↦ ∃ u ∈ X, ∃ v ∈ Y, e = s(u, v))).card
              ≤ ((k - 1 - V₁.card) * (k - 1 - V₁.card) + 2 * (k - 1 - V₁.card)) +
                  (k - 1 - V₁.card) * V₁.card := Nat.add_le_add h1 h2
            _ = (k - 1 - V₁.card) * ((k - 1 - V₁.card) + V₁.card + 2) := by ring
            _ = (k - 1 - V₁.card) * (k + 1) := by congr 1; omega
        have hU_mem : U ∈ ({A, B, C} : Finset (Finset V)) := by rw [← hperm]; simp
        have hV'_mem : V' ∈ ({A, B, C} : Finset (Finset V)) := by rw [← hperm]; simp
        have hW_mem : W ∈ ({A, B, C} : Finset (Finset V)) := by rw [← hperm]; simp
        have hQ'_UV' := hQ_pair_le hG'.1 hU_mem hV'_mem
        have hQ'_UW := hQ_pair_le hG'.2.1 hU_mem hW_mem
        have hQ'_V'W := hQ_pair_le hG'.2.2.1 hV'_mem hW_mem
        let rN : ℕ := k - 1 - V₁.card
        have hnt_pos : 0 < (n : ℝ) - (V₁.card : ℝ) := by
          have : (V₁.card : ℝ) < (n : ℝ) := Nat.cast_lt.mpr (by omega)
          linarith
        have hnR_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        have hprod_ge : ∀ {X Y : Finset V}, Disjoint X Y → X.card = n → Y.card = n →
            (n : ℝ) * ((n : ℝ) - (V₁.card : ℝ)) ≤
              ((X.subtype (· ∈ s)).card : ℝ) * ((Y.subtype (· ∈ s)).card : ℝ) := by
          intro X Y hXYd hXc hYc
          rw [hcard_sub, hcard_sub]
          have hXi : (X \ V₁).card + (X ∩ V₁).card = n :=
            hXc ▸ Finset.card_sdiff_add_card_inter X V₁
          have hYi : (Y \ V₁).card + (Y ∩ V₁).card = n :=
            hYc ▸ Finset.card_sdiff_add_card_inter Y V₁
          have hsum_le : (X ∩ V₁).card + (Y ∩ V₁).card ≤ V₁.card := by
            rw [← Finset.card_union_of_disjoint (hXYd.mono Finset.inter_subset_left
              Finset.inter_subset_left)]
            exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_right
              Finset.inter_subset_right)
          have hxR : ((X \ V₁).card : ℝ) = (n : ℝ) - ((X ∩ V₁).card : ℝ) := by
            have : ((X \ V₁).card : ℝ) + ((X ∩ V₁).card : ℝ) = (n : ℝ) := by exact_mod_cast hXi
            linarith
          have hyR : ((Y \ V₁).card : ℝ) = (n : ℝ) - ((Y ∩ V₁).card : ℝ) := by
            have : ((Y \ V₁).card : ℝ) + ((Y ∩ V₁).card : ℝ) = (n : ℝ) := by exact_mod_cast hYi
            linarith
          have hsR : ((X ∩ V₁).card : ℝ) + ((Y ∩ V₁).card : ℝ) ≤ (V₁.card : ℝ) := by
            exact_mod_cast hsum_le
          have h0x : (0 : ℝ) ≤ (X ∩ V₁).card := Nat.cast_nonneg _
          have h0y : (0 : ℝ) ≤ (Y ∩ V₁).card := Nat.cast_nonneg _
          rw [hxR, hyR]
          nlinarith
        have hdel_pair : ∀ {X Y : Finset V}, Disjoint X Y → X.card = n → Y.card = n →
            (X.subtype (· ∈ s)).Nonempty → (Y.subtype (· ∈ s)).Nonempty →
            (Q'.filter (fun e ↦ ∃ u ∈ X.subtype (· ∈ s),
              ∃ v ∈ Y.subtype (· ∈ s), e = s(u, v))).card ≤ rN * (k + 1) →
            (G.edgeDensity (X \ V₁) (Y \ V₁) : ℝ) -
                (rN : ℝ) * ((k : ℝ) + 1) / ((n : ℝ) * ((n : ℝ) - (V₁.card : ℝ))) ≤
              (G''.edgeDensity (X.subtype (· ∈ s)) (Y.subtype (· ∈ s)) : ℝ) := by
          intro X Y hXYd hXc hYc hXs hYs hQle
          have hXY_s : Disjoint (X.subtype (· ∈ s)) (Y.subtype (· ∈ s)) :=
            Finset.disjoint_left.mpr fun x hx1 hx2 ↦ Finset.disjoint_left.mp hXYd
              (Finset.mem_subtype.mp hx1) (Finset.mem_subtype.mp hx2)
          have hge := edgeDensity_deleteEdges_ge G' Q' hXY_s hXs hYs
          rw [hG'_dens] at hge
          have hQcast : ((Q'.filter (fun e ↦ ∃ u ∈ X.subtype (· ∈ s),
              ∃ v ∈ Y.subtype (· ∈ s), e = s(u, v))).card : ℝ) ≤ (rN : ℝ) * ((k : ℝ) + 1) := by
            exact_mod_cast hQle
          have hcard_nn : (0 : ℝ) ≤ ((X.subtype (· ∈ s)).card : ℝ) *
              ((Y.subtype (· ∈ s)).card : ℝ) :=
            mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          have hdiv1 := div_le_div_of_nonneg_right hQcast hcard_nn
          have hdiv2 := div_le_div_of_nonneg_left
            (mul_nonneg (Nat.cast_nonneg rN) (add_nonneg (Nat.cast_nonneg k) zero_le_one))
            (mul_pos hnR_pos hnt_pos) (hprod_ge hXYd hXc hYc)
          linarith
        have hV'_le : ((V' \ V₁).card : ℝ) ≤ (n : ℝ) :=
          Nat.cast_le.mpr (hV' ▸ Finset.card_le_card Finset.sdiff_subset)
        have hW_le : ((W \ V₁).card : ℝ) ≤ (n : ℝ) :=
          Nat.cast_le.mpr (hW ▸ Finset.card_le_card Finset.sdiff_subset)
        have hV'_pos : (0 : ℝ) < (V' \ V₁).card := Nat.cast_pos.mpr hV'_ne.card_pos
        have hW_pos : (0 : ℝ) < (W \ V₁).card := Nat.cast_pos.mpr hW_ne.card_pos
        have hdel1_n : (G.edgeDensity (U \ V₁) (W \ V₁) : ℝ) *
            ((G.edgeDensity (U \ V₁) (V' \ V₁) : ℝ) - (rN : ℝ) / (n : ℝ)) +
            (G.edgeDensity (V' \ V₁) (W \ V₁) : ℝ) > 1 := by
          have hdiv : (rN : ℝ) / (n : ℝ) ≤ (rN : ℝ) / ((V' \ V₁).card : ℝ) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) hV'_pos hV'_le
          have hβ0 : (0 : ℝ) ≤ (G.edgeDensity (U \ V₁) (W \ V₁) : ℝ) := by
            exact_mod_cast G.edgeDensity_nonneg (U \ V₁) (W \ V₁)
          have := hdel.1
          nlinarith
        have hdel2_n : (G.edgeDensity (U \ V₁) (V' \ V₁) : ℝ) *
            ((G.edgeDensity (U \ V₁) (W \ V₁) : ℝ) - (rN : ℝ) / (n : ℝ)) +
            (G.edgeDensity (V' \ V₁) (W \ V₁) : ℝ) > 1 := by
          have hdiv : (rN : ℝ) / (n : ℝ) ≤ (rN : ℝ) / ((W \ V₁).card : ℝ) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) hW_pos hW_le
          have hα0 : (0 : ℝ) ≤ (G.edgeDensity (U \ V₁) (V' \ V₁) : ℝ) := by
            exact_mod_cast G.edgeDensity_nonneg (U \ V₁) (V' \ V₁)
          have := hdel.2
          nlinarith
        have hk2R : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
        have hnR_5k : 5 * (k : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hn
        have htR_le : (V₁.card : ℝ) ≤ (k : ℝ) - 2 := by
          have : (V₁.card + 2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : V₁.card + 2 ≤ k)
          linarith
        have hrR_le : (rN : ℝ) ≤ (k : ℝ) - 1 := by
          have h1 : (rN : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
          rwa [Nat.cast_sub hk1, Nat.cast_one] at h1
        have hcyc'' := isCyclicTriple_after_edge_deletion hk2R hnR_5k (Nat.cast_nonneg _) htR_le
          (Nat.cast_nonneg _) hrR_le
          (by exact_mod_cast G.edgeDensity_nonneg (U \ V₁) (V' \ V₁))
          (by exact_mod_cast G.edgeDensity_le_one (U \ V₁) (V' \ V₁))
          (by exact_mod_cast G.edgeDensity_nonneg (U \ V₁) (W \ V₁))
          (by exact_mod_cast G.edgeDensity_le_one (U \ V₁) (W \ V₁))
          hγβ hβα hdel1_n hdel2_n
          (by exact_mod_cast G''.edgeDensity_nonneg (U.subtype (· ∈ s)) (V'.subtype (· ∈ s)))
          (by exact_mod_cast G''.edgeDensity_nonneg (U.subtype (· ∈ s)) (W.subtype (· ∈ s)))
          (by exact_mod_cast G''.edgeDensity_nonneg (V'.subtype (· ∈ s)) (W.subtype (· ∈ s)))
          (hdel_pair hG'.1 hU hV' hsU_ne hsV'_ne hQ'_UV')
          (hdel_pair hG'.2.1 hU hW hsU_ne hsW_ne hQ'_UW)
          (hdel_pair hG'.2.2.1 hV' hW hsV'_ne hsW_ne hQ'_V'W)
        let w'' := uniformTripartiteWeight (U.subtype (· ∈ s)) (V'.subtype (· ∈ s))
          (W.subtype (· ∈ s))
        have hw'' := isTripartiteWeight_uniform hG''_tri.1 hG''_tri.2.1 hG''_tri.2.2.1
          hsU_ne hsV'_ne hsW_ne
        have hwcyc'' : IsWeightedCyclic G'' (U.subtype (· ∈ s)) (V'.subtype (· ∈ s))
            (W.subtype (· ∈ s)) w'' := by
          rw [isWeightedCyclic_iff]
          rw [weightedEdgeDensity_uniform_eq G'' w'' (fun _ h ↦ uniformTripartiteWeight_mem_left h)
            (fun _ h ↦ uniformTripartiteWeight_mem_mid hG''_tri.1 h),
            weightedEdgeDensity_uniform_eq G'' w'' (fun _ h ↦ uniformTripartiteWeight_mem_left h)
            (fun _ h ↦ uniformTripartiteWeight_mem_right hG''_tri.2.1 hG''_tri.2.2.1 h),
            weightedEdgeDensity_uniform_eq G'' w''
            (fun _ h ↦ uniformTripartiteWeight_mem_mid hG''_tri.1 h)
            (fun _ h ↦ uniformTripartiteWeight_mem_right hG''_tri.2.1 hG''_tri.2.2.1 h)]
          exact hcyc''
        exact weighted_exists_triangle_of_isWeightedCyclic G'' hG''_tri hw'' hwcyc'' hG''_cf

/-- **Main Theorem** (`Theorem 1.3`, `arxiv.tex:119-124`): if `2 ≤ k`,
`5 * k + 2 ≤ n`, and `G` is a balanced tripartite graph on parts `A, B, C` of size `n` whose
bipartite edge densities form a `(k, n)`-cyclic triple, then `G` contains `k` vertex-disjoint
triangles. -/
theorem main_theorem
    {V : Type*} [Fintype V] [DecidableEq V]
    {k n : ℕ} (hk : 2 ≤ k) (hn : 5 * k + 2 ≤ n)
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B C : Finset V} (hG : G.IsTripartiteWith A B C)
    (hA : A.card = n) (hB : B.card = n) (hC : C.card = n)
    (hcyc : IsKNCyclic k n (G.edgeDensity A B : ℝ) (G.edgeDensity A C : ℝ)
      (G.edgeDensity B C : ℝ)) :
    HasDisjointTriangles G k :=
  main_theorem_strong k (by omega) hn G hG hA hB hC hcyc

/-- Part `i` (`0, 1, 2`) of the sharpness construction on `Fin (3 * n)`. -/
def sharpnessPart (n i : ℕ) : Finset (Fin (3 * n)) :=
  Finset.univ.filter (fun v ↦ v.1 / n = i)

/-- Unfolding lemma for `sharpnessPart`. -/
lemma sharpnessPart_def (n i : ℕ) :
    sharpnessPart n i = Finset.univ.filter (fun v ↦ v.1 / n = i) := by rfl

/-- Membership in `sharpnessPart n i`. -/
@[simp]
lemma mem_sharpnessPart_iff (n i : ℕ) (v : Fin (3 * n)) :
    v ∈ sharpnessPart n i ↔ v.1 / n = i := by
  simp [sharpnessPart_def]

/-- Explicit tripartite graph on `Fin (3 * n)` witnessing sharpness of `Eq. (2)`
(`Remark`, `arxiv.tex:126-127`). -/
def sharpnessGraph (n b₁ b₂ c₁ : ℕ) : SimpleGraph (Fin (3 * n)) where
  Adj u v :=
    (u.1 / n = 0 ∧ v.1 / n = 1 ∧ v.1 % n < b₁ + b₂) ∨
    (v.1 / n = 0 ∧ u.1 / n = 1 ∧ u.1 % n < b₁ + b₂) ∨
    (u.1 / n = 0 ∧ v.1 / n = 2 ∧ v.1 % n < c₁) ∨
    (v.1 / n = 0 ∧ u.1 / n = 2 ∧ u.1 % n < c₁) ∨
    (u.1 / n = 1 ∧ v.1 / n = 2 ∧ ¬ (u.1 % n < b₁ ∧ v.1 % n < c₁)) ∨
    (v.1 / n = 1 ∧ u.1 / n = 2 ∧ ¬ (v.1 % n < b₁ ∧ u.1 % n < c₁))
  symm := ⟨fun _ _ h ↦ by tauto⟩
  loopless := ⟨fun _ h ↦ by rcases h with h | h | h | h | h | h <;> omega⟩

/-- Adjacency characterization for `sharpnessGraph`. -/
@[simp]
lemma sharpnessGraph_adj (n b₁ b₂ c₁ : ℕ) (u v : Fin (3 * n)) :
    (sharpnessGraph n b₁ b₂ c₁).Adj u v ↔
      (u.1 / n = 0 ∧ v.1 / n = 1 ∧ v.1 % n < b₁ + b₂) ∨
      (v.1 / n = 0 ∧ u.1 / n = 1 ∧ u.1 % n < b₁ + b₂) ∨
      (u.1 / n = 0 ∧ v.1 / n = 2 ∧ v.1 % n < c₁) ∨
      (v.1 / n = 0 ∧ u.1 / n = 2 ∧ u.1 % n < c₁) ∨
      (u.1 / n = 1 ∧ v.1 / n = 2 ∧ ¬ (u.1 % n < b₁ ∧ v.1 % n < c₁)) ∨
      (v.1 / n = 1 ∧ u.1 / n = 2 ∧ ¬ (v.1 % n < b₁ ∧ u.1 % n < c₁)) := by rfl

/-- `DecidableRel` instance for `(sharpnessGraph n b₁ b₂ c₁).Adj`. -/
instance instDecidableRelSharpnessGraph (n b₁ b₂ c₁ : ℕ) :
    DecidableRel (sharpnessGraph n b₁ b₂ c₁).Adj :=
  fun u v ↦ decidable_of_iff _ (sharpnessGraph_adj n b₁ b₂ c₁ u v).symm

private def sharpnessPartEquiv {n : ℕ} (hn : 0 < n) (i : ℕ) (hi : i < 3) :
    Fin n ≃ sharpnessPart n i where
  toFun a := ⟨⟨i * n + a.1, by nlinarith [a.2]⟩, by
    rw [mem_sharpnessPart_iff]
    dsimp
    rw [mul_comm i n, Nat.mul_add_div hn, Nat.div_eq_of_lt a.2, add_zero]⟩
  invFun v := ⟨v.1.1 % n, Nat.mod_lt _ hn⟩
  left_inv a := Fin.ext (by
    dsimp
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.2])
  right_inv v := Subtype.ext (Fin.ext (by
    have hv : v.1.1 / n = i := (mem_sharpnessPart_iff n i v.1).mp v.2
    dsimp
    calc
      i * n + v.1.1 % n = n * (v.1.1 / n) + v.1.1 % n := by rw [hv, mul_comm]
      _ = v.1.1 := Nat.div_add_mod _ _))

/-- `(sharpnessPart n 0, sharpnessPart n 1, sharpnessPart n 2)` is a balanced tripartition of
`sharpnessGraph n b₁ b₂ c₁` when `0 < n`. -/
theorem sharpnessGraph_isTripartiteWith {n : ℕ} (hn : 0 < n) (b₁ b₂ c₁ : ℕ) :
    (sharpnessGraph n b₁ b₂ c₁).IsTripartiteWith
      (sharpnessPart n 0) (sharpnessPart n 1) (sharpnessPart n 2) ∧
    (sharpnessPart n 0).card = n ∧ (sharpnessPart n 1).card = n ∧
      (sharpnessPart n 2).card = n := by
  have hpart : (sharpnessGraph n b₁ b₂ c₁).IsTripartiteWith
      (sharpnessPart n 0) (sharpnessPart n 1) (sharpnessPart n 2) := by
    rw [SimpleGraph.isTripartiteWith_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact Finset.disjoint_left.mpr fun v h1 h2 ↦ by
        simp only [mem_sharpnessPart_iff] at h1 h2; omega
    · exact Finset.disjoint_left.mpr fun v h1 h2 ↦ by
        simp only [mem_sharpnessPart_iff] at h1 h2; omega
    · exact Finset.disjoint_left.mpr fun v h1 h2 ↦ by
        simp only [mem_sharpnessPart_iff] at h1 h2; omega
    · ext v
      simp only [Finset.mem_union, mem_sharpnessPart_iff, Finset.mem_univ, iff_true]
      have hlt : v.1 / n < 3 := Nat.div_lt_of_lt_mul (mul_comm 3 n ▸ v.2)
      generalize v.1 / n = q at hlt ⊢
      omega
    · intro u hu v hv hadj
      simp only [mem_sharpnessPart_iff] at hu hv
      simp only [sharpnessGraph_adj] at hadj
      rcases hadj with h | h | h | h | h | h <;> omega
    · intro u hu v hv hadj
      simp only [mem_sharpnessPart_iff] at hu hv
      simp only [sharpnessGraph_adj] at hadj
      rcases hadj with h | h | h | h | h | h <;> omega
    · intro u hu v hv hadj
      simp only [mem_sharpnessPart_iff] at hu hv
      simp only [sharpnessGraph_adj] at hadj
      rcases hadj with h | h | h | h | h | h <;> omega
  have hcard : ∀ i < 3, (sharpnessPart n i).card = n := fun i hi ↦ by
    simpa only [Fintype.card_coe, Fintype.card_fin] using
      (Fintype.card_congr (sharpnessPartEquiv hn i hi)).symm
  exact ⟨hpart, hcard 0 (by decide), hcard 1 (by decide), hcard 2 (by decide)⟩

/-- Exact bipartite edge densities of `sharpnessGraph n b₁ b₂ c₁` when `b₁ + b₂ ≤ n` and
`c₁ ≤ n`. -/
theorem sharpnessGraph_edgeDensities {n : ℕ} (hn : 0 < n) (b₁ b₂ c₁ : ℕ) (hb : b₁ + b₂ ≤ n)
    (hc : c₁ ≤ n) :
    ((sharpnessGraph n b₁ b₂ c₁).edgeDensity (sharpnessPart n 0) (sharpnessPart n 1) : ℝ) =
      ((b₁ + b₂ : ℕ) : ℝ) / (n : ℝ) ∧
    ((sharpnessGraph n b₁ b₂ c₁).edgeDensity (sharpnessPart n 0) (sharpnessPart n 2) : ℝ) =
      (c₁ : ℝ) / (n : ℝ) ∧
    ((sharpnessGraph n b₁ b₂ c₁).edgeDensity (sharpnessPart n 1) (sharpnessPart n 2) : ℝ) =
      1 - ((b₁ : ℝ) * (c₁ : ℝ)) / ((n : ℝ) ^ 2) := by
  let G := sharpnessGraph n b₁ b₂ c₁
  let A := sharpnessPart n 0
  let B := sharpnessPart n 1
  let C := sharpnessPart n 2
  obtain ⟨_, hA, hB, hC⟩ := sharpnessGraph_isTripartiteWith hn b₁ b₂ c₁
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hfilter_lt : ∀ m ≤ n, ((Finset.univ : Finset (Fin n)).filter (·.1 < m)).card = m := by
    intro m hm
    let S := (Finset.univ : Finset (Fin n)).filter (·.1 < m)
    have hcard : Fintype.card S = Fintype.card (Fin m) :=
      Fintype.card_congr
        { toFun := fun x ↦ ⟨x.1.1, (Finset.mem_filter.mp x.2).2⟩
          invFun := fun y ↦ ⟨⟨y.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [← Fintype.card_coe]
    simpa [S] using hcard
  have hinter_card : ∀ {i j : ℕ} (hi : i < 3) (hj : j < 3) (P : Fin n → Fin n → Prop)
      [DecidableRel P],
      (∀ u ∈ sharpnessPart n i, ∀ v ∈ sharpnessPart n j,
        G.Adj u v ↔ P ⟨u.1 % n, Nat.mod_lt _ hn⟩ ⟨v.1 % n, Nat.mod_lt _ hn⟩) →
      (G.interedges (sharpnessPart n i) (sharpnessPart n j)).card =
        ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ P p.1 p.2)).card := by
    intro i j hi hj P _ hP
    let ei := sharpnessPartEquiv hn i hi
    let ej := sharpnessPartEquiv hn j hj
    refine Finset.card_bij
      (fun p hp ↦ (ei.symm ⟨p.1, ((SimpleGraph.mem_interedges_iff G).mp hp).1⟩,
        ej.symm ⟨p.2, ((SimpleGraph.mem_interedges_iff G).mp hp).2.1⟩))
      (fun p hp ↦ ?_) (fun p₁ _ p₂ _ heq ↦ ?_) (fun q hq ↦ ?_)
    · have hm := (SimpleGraph.mem_interedges_iff G).mp hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simpa [ei, ej, sharpnessPartEquiv] using (hP p.1 hm.1 p.2 hm.2.1).mp hm.2.2
    · have h1 := Prod.ext_iff.mp heq
      exact Prod.ext (congrArg Subtype.val (ei.symm.injective h1.1))
        (congrArg Subtype.val (ej.symm.injective h1.2))
    · let u := (ei q.1).1
      let v := (ej q.2).1
      have hu : u ∈ sharpnessPart n i := (ei q.1).2
      have hv : v ∈ sharpnessPart n j := (ej q.2).2
      have hu_mod : u.1 % n = q.1.1 := by
        dsimp [u, ei, sharpnessPartEquiv]
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt q.1.2]
      have hv_mod : v.1 % n = q.2.1 := by
        dsimp [v, ej, sharpnessPartEquiv]
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt q.2.2]
      have hPq : P q.1 q.2 := (Finset.mem_filter.mp hq).2
      have hadj : G.Adj u v := (hP u hu v hv).mpr (by
        have hfu : (⟨u.1 % n, Nat.mod_lt _ hn⟩ : Fin n) = q.1 := Fin.ext hu_mod
        have hfv : (⟨v.1 % n, Nat.mod_lt _ hn⟩ : Fin n) = q.2 := Fin.ext hv_mod
        rw [hfu, hfv]
        exact hPq)
      refine ⟨(u, v), (SimpleGraph.mem_interedges_iff G).mpr ⟨hu, hv, hadj⟩, ?_⟩
      ext <;> simp [u, v]
  have hAB_card : (G.interedges A B).card = n * (b₁ + b₂) := by
    rw [hinter_card (by decide) (by decide) (fun _ y ↦ y.1 < b₁ + b₂) fun u hu v hv ↦ by
      have h1 : u.1 / n = 0 := (mem_sharpnessPart_iff n 0 u).mp hu
      have h2 : v.1 / n = 1 := (mem_sharpnessPart_iff n 1 v).mp hv
      simp only [G, sharpnessGraph_adj, h1, h2]
      constructor
      · intro hadj; rcases hadj with h | h | h | h | h | h <;> omega
      · intro hlt; exact Or.inl ⟨trivial, trivial, hlt⟩]
    have hfeq : (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.2.1 < b₁ + b₂) =
        (Finset.univ : Finset (Fin n)) ×ˢ
          ((Finset.univ : Finset (Fin n)).filter (·.1 < b₁ + b₂)) := by
      ext ⟨x, y⟩; simp
    rw [hfeq, Finset.card_product, Finset.card_univ, Fintype.card_fin, hfilter_lt _ hb]
  have hAC_card : (G.interedges A C).card = n * c₁ := by
    rw [hinter_card (by decide) (by decide) (fun _ y ↦ y.1 < c₁) fun u hu v hv ↦ by
      have h1 : u.1 / n = 0 := (mem_sharpnessPart_iff n 0 u).mp hu
      have h2 : v.1 / n = 2 := (mem_sharpnessPart_iff n 2 v).mp hv
      simp only [G, sharpnessGraph_adj, h1, h2]
      constructor
      · intro hadj; rcases hadj with h | h | h | h | h | h <;> omega
      · intro hlt; exact Or.inr (Or.inr (Or.inl ⟨trivial, trivial, hlt⟩))]
    have hfeq : (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.2.1 < c₁) =
        (Finset.univ : Finset (Fin n)) ×ˢ
          ((Finset.univ : Finset (Fin n)).filter (·.1 < c₁)) := by
      ext ⟨x, y⟩; simp
    rw [hfeq, Finset.card_product, Finset.card_univ, Fintype.card_fin, hfilter_lt _ hc]
  have hBC_card : (G.interedges B C).card = n * n - b₁ * c₁ := by
    rw [hinter_card (by decide) (by decide) (fun x y ↦ ¬ (x.1 < b₁ ∧ y.1 < c₁)) fun u hu v hv ↦ by
      have h1 : u.1 / n = 1 := (mem_sharpnessPart_iff n 1 u).mp hu
      have h2 : v.1 / n = 2 := (mem_sharpnessPart_iff n 2 v).mp hv
      simp only [G, sharpnessGraph_adj, h1, h2]
      constructor
      · intro hadj; rcases hadj with h | h | h | h | h | h <;> omega
      · intro hnot; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨trivial, trivial, hnot⟩))))]
    have hcomp := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n × Fin n))) (fun p ↦ p.1.1 < b₁ ∧ p.2.1 < c₁)
    have hneg_eq : ((Finset.univ : Finset (Fin n × Fin n)).filter
        (fun p ↦ p.1.1 < b₁ ∧ p.2.1 < c₁)) =
        ((Finset.univ : Finset (Fin n)).filter (·.1 < b₁)) ×ˢ
        ((Finset.univ : Finset (Fin n)).filter (·.1 < c₁)) := by
      ext ⟨x, y⟩; simp
    rw [hneg_eq, Finset.card_product, hfilter_lt b₁ (by omega), hfilter_lt c₁ hc,
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hcomp
    omega
  refine ⟨?_, ?_, ?_⟩
  · rw [SimpleGraph.edgeDensity_def, hA, hB, hAB_card]
    push_cast
    field_simp [hnR.ne']
  · rw [SimpleGraph.edgeDensity_def, hA, hC, hAC_card]
    push_cast
    field_simp [hnR.ne']
  · rw [SimpleGraph.edgeDensity_def, hB, hC, hBC_card]
    have hle : b₁ * c₁ ≤ n * n := Nat.mul_le_mul (by omega) hc
    rw [Nat.cast_sub hle]
    push_cast
    field_simp [hnR.ne']

/-- Every triangle in `sharpnessGraph n b₁ b₂ c₁` uses a vertex in `B₂` (with `b₁ ≤ v.1 % n` and
`v.1 % n < b₁ + b₂`), so `sharpnessGraph n b₁ b₂ c₁` has no `k` vertex-disjoint triangles
whenever `b₂ < k`. -/
theorem sharpnessGraph_not_hasDisjointTriangles {n b₁ b₂ c₁ k : ℕ} (hn : 0 < n) (hk : b₂ < k) :
    ¬ HasDisjointTriangles (sharpnessGraph n b₁ b₂ c₁) k := by
  intro hhas
  rcases (hasDisjointTriangles_def _ _).mp hhas with ⟨𝓣, hcard, hcl, hdisj⟩
  have hG := (sharpnessGraph_isTripartiteWith hn b₁ b₂ c₁).1
  have hex : ∀ T : 𝓣, ∃ b : Fin (3 * n), b ∈ T.1 ∧ b.1 / n = 1 ∧
      b₁ ≤ b.1 % n ∧ b.1 % n < b₁ + b₂ := by
    intro ⟨T, hT⟩
    obtain ⟨⟨a, b, c⟩, ⟨ht, hTeq⟩, _⟩ :=
      hG.existsUnique_mem_tripartiteTriangleFinset (SimpleGraph.mem_cliqueFinset_iff.mpr (hcl T hT))
    rw [SimpleGraph.mem_tripartiteTriangleFinset_iff] at ht
    rcases ht with ⟨ha, hb, hc, hab, hbc, hca⟩
    dsimp only at ha hb hc hTeq
    have ha0 : a.1 / n = 0 := (mem_sharpnessPart_iff n 0 a).mp ha
    have hb1 : b.1 / n = 1 := (mem_sharpnessPart_iff n 1 b).mp hb
    have hc2 : c.1 / n = 2 := (mem_sharpnessPart_iff n 2 c).mp hc
    simp only [sharpnessGraph_adj, ha0, hb1, hc2] at hab hbc hca
    have hlt_b : b.1 % n < b₁ + b₂ := by rcases hab with h | h | h | h | h | h <;> omega
    have hlt_c : c.1 % n < c₁ := by rcases hca with h | h | h | h | h | h <;> omega
    have hnot_bc : ¬ (b.1 % n < b₁ ∧ c.1 % n < c₁) := by
      rcases hbc with h | h | h | h | h | h <;> omega
    have hge_b : b₁ ≤ b.1 % n := by omega
    have hbT : b ∈ T := by rw [hTeq]; simp
    exact ⟨b, hbT, hb1, hge_b, hlt_b⟩
  choose vb hvbT hvb_div hvb_ge hvb_lt using hex
  let f : 𝓣 → Fin b₂ := fun T ↦ ⟨(vb T).1 % n - b₁, by have := hvb_ge T; have := hvb_lt T; omega⟩
  have hfinj : Function.Injective f := fun T₁ T₂ heq ↦ by
    by_contra hne
    have hmod : (vb T₁).1 % n = (vb T₂).1 % n := by
      have := congrArg Fin.val heq
      dsimp [f] at this
      have h1 := hvb_ge T₁
      have h2 := hvb_ge T₂
      omega
    have hval : vb T₁ = vb T₂ := Fin.ext (by
      rw [← Nat.div_add_mod (vb T₁).1 n, ← Nat.div_add_mod (vb T₂).1 n,
        hvb_div T₁, hvb_div T₂, hmod])
    exact Finset.disjoint_left.mp (hdisj T₁.2 T₂.2 (Subtype.coe_ne_coe.mpr hne))
      (hvbT T₁) (hval ▸ hvbT T₂)
  have hle := Fintype.card_le_of_injective f hfinj
  simp only [Fintype.card_coe, Fintype.card_fin, hcard] at hle
  omega

/-- Sharpness of `Theorem 1.3` (`Remark`, `arxiv.tex:126-127`): for all `2 ≤ k ≤ n`,
there is a balanced `n`-tripartite graph satisfying `β * (α - (k - 1) / n) + γ = 1` without `k`
vertex-disjoint triangles. -/
theorem cyclic_condition_sharpness {k n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    ∃ (G : SimpleGraph (Fin (3 * n))) (_ : DecidableRel G.Adj) (A B C : Finset (Fin (3 * n))),
      G.IsTripartiteWith A B C ∧ A.card = n ∧ B.card = n ∧ C.card = n ∧
      (G.edgeDensity A C : ℝ) *
        ((G.edgeDensity A B : ℝ) - ((k - 1 : ℕ) : ℝ) / n) + (G.edgeDensity B C : ℝ) = 1 ∧
      ¬ HasDisjointTriangles G k := by
  have hn : 0 < n := by omega
  let G := sharpnessGraph n 1 (k - 1) 1
  let A := sharpnessPart n 0
  let B := sharpnessPart n 1
  let C := sharpnessPart n 2
  obtain ⟨hG, hA, hB, hC⟩ := sharpnessGraph_isTripartiteWith hn 1 (k - 1) 1
  obtain ⟨hdAB, hdAC, hdBC⟩ := sharpnessGraph_edgeDensities hn 1 (k - 1) 1 (by omega) (by omega)
  refine ⟨G, inferInstance, A, B, C, hG, hA, hB, hC, ?_,
    sharpnessGraph_not_hasDisjointTriangles hn (by omega)⟩
  rw [hdAB, hdAC, hdBC]
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hk_eq : ((1 + (k - 1) : ℕ) : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by
    push_cast; ring
  rw [hk_eq]
  field_simp [hnR]
  ring

/-- Strong sharpness of `Theorem 1.3` (`Remark`, `arxiv.tex:126-127`): for all
`2 ≤ k` and `5 * k + 2 ≤ n`, `sharpnessGraph n (n - k - 1) (k - 1) (n - 1)` satisfies
`β * (α - (k - 1) / n) + γ = 1` and all five remaining `(k, n)`-cyclicity inequalities strictly,
yet has no `k` vertex-disjoint triangles. -/
theorem cyclic_condition_sharpness_strict_other {k n : ℕ} (hk : 2 ≤ k) (hn : 5 * k + 2 ≤ n) :
    let G := sharpnessGraph n (n - k - 1) (k - 1) (n - 1)
    let A := sharpnessPart n 0
    let B := sharpnessPart n 1
    let C := sharpnessPart n 2
    let α := (G.edgeDensity A B : ℝ)
    let β := (G.edgeDensity A C : ℝ)
    let γ := (G.edgeDensity B C : ℝ)
    G.IsTripartiteWith A B C ∧ A.card = n ∧ B.card = n ∧ C.card = n ∧
    β * (α - ((k - 1 : ℕ) : ℝ) / n) + γ = 1 ∧
    α * (β - ((k - 1 : ℕ) : ℝ) / n) + γ > 1 ∧
    γ * (α - ((k - 1 : ℕ) : ℝ) / n) + β > 1 ∧
    α * (γ - ((k - 1 : ℕ) : ℝ) / n) + β > 1 ∧
    γ * (β - ((k - 1 : ℕ) : ℝ) / n) + α > 1 ∧
    β * (γ - ((k - 1 : ℕ) : ℝ) / n) + α > 1 ∧
    ¬ HasDisjointTriangles G k := by
  intro G A B C α β γ
  have hn0 : 0 < n := by omega
  obtain ⟨hG, hA, hB, hC⟩ := sharpnessGraph_isTripartiteWith hn0 (n - k - 1) (k - 1) (n - 1)
  obtain ⟨hdAB, hdAC, hdBC⟩ :=
    sharpnessGraph_edgeDensities hn0 (n - k - 1) (k - 1) (n - 1) (by omega) (by omega)
  have hb_eq : n - k - 1 + (k - 1) = n - 2 := by omega
  have hα : α = ((n - 2 : ℕ) : ℝ) / n := by
    change (G.edgeDensity A B : ℝ) = _
    rw [hdAB, hb_eq]
  have hβ : β = ((n - 1 : ℕ) : ℝ) / n := hdAC
  have hγ : γ = 1 - (((n - k - 1 : ℕ) : ℝ) * ((n - 1 : ℕ) : ℝ)) / ((n : ℝ) ^ 2) := hdBC
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  have hn3 : (0 : ℝ) < (n : ℝ) ^ 3 := pow_pos hnR 3
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hn_k : 5 * (k : ℝ) + 2 ≤ n := by exact_mod_cast hn
  have hc1 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hc2 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hc3 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hc4 : ((n - k - 1 : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; norm_num
  rw [hα, hβ, hγ, hc1, hc2, hc3, hc4]
  refine ⟨hG, hA, hB, hC, ?_, ?_, ?_, ?_, ?_, ?_,
    sharpnessGraph_not_hasDisjointTriangles hn0 (by omega)⟩
  · field_simp [hnR.ne']; ring
  · rw [gt_iff_lt, ← sub_pos]
    have heq : ((n : ℝ) - 2) / n * (((n : ℝ) - 1) / n - ((k : ℝ) - 1) / n) +
        (1 - ((n : ℝ) - k - 1) * ((n : ℝ) - 1) / (n : ℝ) ^ 2) - 1 =
        ((k : ℝ) - 1) / (n : ℝ) ^ 2 := by
      field_simp [hnR.ne']; ring
    rw [heq]
    exact div_pos (by linarith) (sq_pos_of_pos hnR)
  · rw [gt_iff_lt, ← sub_pos]
    have heq : (1 - ((n : ℝ) - k - 1) * ((n : ℝ) - 1) / (n : ℝ) ^ 2) *
        (((n : ℝ) - 2) / n - ((k : ℝ) - 1) / n) + ((n : ℝ) - 1) / n - 1 =
        (((k : ℝ) + 1) * ((n : ℝ) ^ 2 - (k + 3) * n + (k + 1))) / (n : ℝ) ^ 3 := by
      field_simp [hnR.ne']; ring
    rw [heq]
    refine div_pos (mul_pos (by linarith) ?_) hn3
    nlinarith
  · rw [gt_iff_lt, ← sub_pos]
    have heq : ((n : ℝ) - 2) / n *
        ((1 - ((n : ℝ) - k - 1) * ((n : ℝ) - 1) / (n : ℝ) ^ 2) - ((k : ℝ) - 1) / n) +
        ((n : ℝ) - 1) / n - 1 =
        (2 * (n : ℝ) ^ 2 - ((k : ℝ) + 7) * n + 2 * k + 2) / (n : ℝ) ^ 3 := by
      field_simp [hnR.ne']; ring
    rw [heq]
    refine div_pos ?_ hn3
    nlinarith
  · rw [gt_iff_lt, ← sub_pos]
    have heq : (1 - ((n : ℝ) - k - 1) * ((n : ℝ) - 1) / (n : ℝ) ^ 2) *
        (((n : ℝ) - 1) / n - ((k : ℝ) - 1) / n) + ((n : ℝ) - 2) / n - 1 =
        ((k : ℝ) * (n : ℝ) ^ 2 - ((k : ℝ) ^ 2 + 3 * k + 1) * n + k * (k + 1)) / (n : ℝ) ^ 3 := by
      field_simp [hnR.ne']; ring
    rw [heq]
    have hkn1 : 0 < (k : ℝ) * n - ((k : ℝ) ^ 2 + 3 * k + 1) := by nlinarith
    refine div_pos ?_ hn3
    nlinarith
  · rw [gt_iff_lt, ← sub_pos]
    have heq : ((n : ℝ) - 1) / n *
        ((1 - ((n : ℝ) - k - 1) * ((n : ℝ) - 1) / (n : ℝ) ^ 2) - ((k : ℝ) - 1) / n) +
        ((n : ℝ) - 2) / n - 1 =
        ((n : ℝ) ^ 2 - ((k : ℝ) + 4) * n + k + 1) / (n : ℝ) ^ 3 := by
      field_simp [hnR.ne']; ring
    rw [heq]
    refine div_pos ?_ hn3
    nlinarith

/-- Joint non-vacuity witness for `main_theorem` on `Fin (3 * 12)` (`k = 2`, `n = 12`). -/
theorem exists_nonvacuous_main_theorem :
    ∃ (G : SimpleGraph (Fin (3 * 12))) (_ : DecidableRel G.Adj) (A B C : Finset (Fin (3 * 12))),
      2 ≤ 2 ∧ 5 * 2 + 2 ≤ 12 ∧ G.IsTripartiteWith A B C ∧
      A.card = 12 ∧ B.card = 12 ∧ C.card = 12 ∧
      IsKNCyclic 2 12 (G.edgeDensity A B : ℝ) (G.edgeDensity A C : ℝ)
        (G.edgeDensity B C : ℝ) ∧
      HasDisjointTriangles G 2 := by
  let G := sharpnessGraph 12 0 12 12
  let A := sharpnessPart 12 0
  let B := sharpnessPart 12 1
  let C := sharpnessPart 12 2
  obtain ⟨hG, hA, hB, hC⟩ := sharpnessGraph_isTripartiteWith (by omega : 0 < 12) 0 12 12
  obtain ⟨hdAB, hdAC, hdBC⟩ :=
    sharpnessGraph_edgeDensities (by omega : 0 < 12) 0 12 12 (by omega) (by omega)
  have hcyc : IsKNCyclic 2 12 (G.edgeDensity A B : ℝ) (G.edgeDensity A C : ℝ)
      (G.edgeDensity B C : ℝ) := by
    rw [hdAB, hdAC, hdBC, isKNCyclic_iff]
    norm_num
  exact ⟨G, inferInstance, A, B, C, by omega, by omega, hG, hA, hB, hC, hcyc,
    main_theorem (by omega) (by omega) G hG hA hB hC hcyc⟩

end MainTheoremAndRemark

end Papers.arxiv_2503_05218
