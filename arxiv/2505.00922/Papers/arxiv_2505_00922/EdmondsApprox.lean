module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nicola Galesi, Tony Huynh, Arnaud Patey,
Fariba Ranjbar, "Cluster deletion in cographs, permutation graphs, and graphs with bounded
clique number" ("Cluster deletion and clique partitioning in graphs with bounded clique
number"), arXiv:2505.00922 (v2), https://arxiv.org/abs/2505.00922.
Original paper copyright (c) 2025 the author(s) (\Copyright{Unknown}), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_00922.GreedyEdmonds
public import PaperLib.Combinatorics.SimpleGraph.BiconvexBipartite.Permutation
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Approximation Ratio of the `Greedy Edmonds` Algorithm

Formalization of the `2 ω'(G) / (ω'(G) + 1)` approximation ratio for Algorithm 3
(`Greedy Edmonds`) from Galesi, Huynh, Patey, and Ranjbar (`arXiv:2505.00922v2`, Section 1
lines 228–252 and Section 6 lines 546–619). All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2505_00922.edmondsPolyG`,
  `Papers.arxiv_2505_00922.edmondsPolyG_def`,
  `Papers.arxiv_2505_00922.edmondsPolyG_nonneg`:
  the auxiliary quadratic polynomial `g(i, k, ℓ)` and its nonnegativity on `3 ≤ ℓ`,
  `1 ≤ k ≤ ℓ - 1`, `k ≤ i ≤ ℓ`.
* `maxCliqueEdges_add_one_mul_optCliquePartitionEdges_le_of_isGreedyEdmondsPartition`,
  `optCliquePartitionEdges_le_edmonds_ratio_of_isGreedyEdmondsPartition`,
  `exists_isGreedyEdmondsPartition_optCliquePartitionEdges_le`:
  Theorem 1.2 / Theorem 6.2 for all finite simple graphs.
* `exists_perm_iso_and_isGreedyEdmondsPartition_of_isPermutationGraph`,
  `optCliquePartitionEdges_le_edmonds_ratio_of_isPermutationGraph`:
  universe-polymorphic Corollary 1.3 for finite permutation graphs
  (`SimpleGraph.IsPermutationGraph`).

## Source correspondence

* Section 6 (lines 605–618): `edmondsPolyG`, `edmondsPolyG_def`, `edmondsPolyG_nonneg`.
* Section 1 (lines 228–230, Theorem 1.2) & Section 6 (lines 546–619, Theorem 6.2):
  `maxCliqueEdges_add_one_mul_optCliquePartitionEdges_le_of_isGreedyEdmondsPartition`,
  `optCliquePartitionEdges_le_edmonds_ratio_of_isGreedyEdmondsPartition`,
  `exists_isGreedyEdmondsPartition_optCliquePartitionEdges_le`.
* Section 1 (lines 245–252, Corollary 1.3):
  `exists_perm_iso_and_isGreedyEdmondsPartition_of_isPermutationGraph`,
  `optCliquePartitionEdges_le_edmonds_ratio_of_isPermutationGraph`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_00922

open Finset Function SimpleGraph

universe u

/-! ### Auxiliary polynomial `g(i, k, ℓ)` (Section 6, lines 605–618) -/

section EdmondsPoly

/-- Auxiliary polynomial `g(i, k, ℓ)` from the approximation ratio analysis of `Greedy Edmonds`
(Section 6, line 605). -/
def edmondsPolyG (i k ℓ : ℤ) : ℤ :=
  (-ℓ ^ 3 + 3 * ℓ ^ 2 - 4 * ℓ + 4) * i ^ 2 +
    (2 * ℓ ^ 4 - 7 * ℓ ^ 3 + 7 * ℓ ^ 2 - 4) * i +
    ℓ * k * (-2 * ℓ ^ 3 + ℓ ^ 2 * k + 7 * ℓ ^ 2 - 3 * ℓ * k - 7 * ℓ + 4 * k)

/-- Definitional expansion of `edmondsPolyG`. -/
lemma edmondsPolyG_def (i k ℓ : ℤ) :
    edmondsPolyG i k ℓ =
      (-ℓ ^ 3 + 3 * ℓ ^ 2 - 4 * ℓ + 4) * i ^ 2 +
        (2 * ℓ ^ 4 - 7 * ℓ ^ 3 + 7 * ℓ ^ 2 - 4) * i +
        ℓ * k * (-2 * ℓ ^ 3 + ℓ ^ 2 * k + 7 * ℓ ^ 2 - 3 * ℓ * k - 7 * ℓ + 4 * k) := by
  rfl

private lemma sub_mul_edmondsPolyG (i k ℓ : ℤ) :
    (ℓ - k) * edmondsPolyG i k ℓ =
      (ℓ - k) * ((ℓ - 3) * ℓ ^ 2 + 4 * (ℓ - 1)) * (i - k) * (ℓ - i) +
        (ℓ - i) * (4 * k * (k - 1)) +
        (i - k) * (ℓ * (ℓ - 1 - k) *
          ((ℓ ^ 2 - 3 * ℓ + 4) * (ℓ - 2 - k) + 2 * (ℓ - 2) * (ℓ - 3))) := by
  rw [edmondsPolyG_def]
  ring

/-- Nonnegativity of `edmondsPolyG i k ℓ` on the integer domain `3 ≤ ℓ`, `1 ≤ k ≤ ℓ - 1`, and
`k ≤ i ≤ ℓ` (Section 6, lines 605–618). -/
theorem edmondsPolyG_nonneg {i k ℓ : ℤ} (hℓ : 3 ≤ ℓ) (hk1 : 1 ≤ k) (hk2 : k ≤ ℓ - 1)
    (hki : k ≤ i) (hiℓ : i ≤ ℓ) :
    0 ≤ edmondsPolyG i k ℓ := by
  have hℓk_pos : 0 < ℓ - k := by omega
  have hℓk : 0 ≤ ℓ - k := by omega
  have hℓ0 : 0 ≤ ℓ := by omega
  have hℓ3 : 0 ≤ ℓ - 3 := by omega
  have hℓ2 : 0 ≤ ℓ - 2 := by omega
  have hℓ1 : 0 ≤ ℓ - 1 := by omega
  have hik : 0 ≤ i - k := by omega
  have hiℓ' : 0 ≤ ℓ - i := by omega
  have hk0 : 0 ≤ k := by omega
  have hk1' : 0 ≤ k - 1 := by omega
  have hquad : 0 ≤ ℓ ^ 2 - 3 * ℓ + 4 := by
    rw [show ℓ ^ 2 - 3 * ℓ + 4 = (ℓ - 2) ^ 2 + (ℓ - 1) + 1 by ring]
    positivity
  have hterm3 : 0 ≤ ℓ * (ℓ - 1 - k) *
      ((ℓ ^ 2 - 3 * ℓ + 4) * (ℓ - 2 - k) + 2 * (ℓ - 2) * (ℓ - 3)) := by
    rcases eq_or_lt_of_le hk2 with rfl | hklt
    · ring_nf
      exact le_refl 0
    · have : 0 ≤ ℓ - 2 - k := by omega
      have : 0 ≤ ℓ - 1 - k := by omega
      positivity
  have hprod : 0 ≤ (ℓ - k) * edmondsPolyG i k ℓ := by
    rw [sub_mul_edmondsPolyG]
    positivity
  exact nonneg_of_mul_nonneg_right hprod hℓk_pos

private lemma edmondsPolyG_decomp (i k ℓ : ℤ) :
    edmondsPolyG i k ℓ =
      2 * ℓ * ((ℓ - k) * (ℓ - 1) * (ℓ - 2) - 2 * (k - 1)) * (i - k) +
        ℓ * ((ℓ - 1) * (ℓ - 2) + 2) * (2 * i - k) * (k - 1) -
        (ℓ - 2) * (ℓ * (ℓ - 1) + 2) * (i * (i - 1)) := by
  rw [edmondsPolyG_def]
  ring

end EdmondsPoly

/-! ### Theorem 1.2 / 6.2: `2 ω'(G) / (ω'(G) + 1)` approximation ratio -/

section ApproximationTheorem

private lemma two_mul_choose_two_int (n : ℕ) :
    2 * (n.choose 2 : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
  have h : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
  rcases n with _ | n
  · simp
  · have h' : (2 * (n + 1).choose 2 : ℤ) = ((n + 1) * n : ℕ) := by exact_mod_cast h
    push_cast at h' ⊢
    linarith

private lemma restrictedEdgeCount_induceCompl {W : Type u} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} (Y : CliquePartition G) (X : Finset W)
    (A' : Finset {v : W | v ∉ X}) :
    (Y.induceCompl X).restrictedEdgeCount A' =
      Y.restrictedEdgeCount (X ∪ A'.map (Embedding.subtype _)) := by
  rw [CliquePartition.restrictedEdgeCount_def, CliquePartition.restrictedEdgeCount_def]
  let f : Finset W → Finset {v : W | v ∉ X} := fun B ↦ (B \ X).subtype (· ∉ X)
  let S := Y.parts.filter (fun B ↦ (B \ X).Nonempty)
  have hparts : (Y.induceCompl X).parts = S.image f := by
    ext Z
    rw [Y.mem_induceCompl_parts_iff, Finset.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨⟨v, _⟩, hv⟩, B, hBY, rfl⟩
      exact ⟨B, Finset.mem_filter.mpr ⟨hBY, ⟨v, Finset.mem_subtype.mp hv⟩⟩, rfl⟩
    · rintro ⟨B, hBS, rfl⟩
      obtain ⟨hBY, v, hv⟩ := Finset.mem_filter.mp hBS
      exact ⟨⟨⟨v, (Finset.mem_sdiff.mp hv).2⟩, Finset.mem_subtype.mpr hv⟩, B, hBY, rfl⟩
  have hinj : Set.InjOn f S := fun B₁ h₁ B₂ h₂ hEq ↦ by
    obtain ⟨hB₁, v, hv⟩ := Finset.mem_filter.mp h₁
    have hv' : (⟨v, (Finset.mem_sdiff.mp hv).2⟩ : {v : W | v ∉ X}) ∈ f B₁ :=
      Finset.mem_subtype.mpr hv
    rw [hEq] at hv'
    by_contra hne
    exact Finset.disjoint_left.mp (Y.pairwiseDisjoint hB₁ (Finset.mem_filter.mp h₂).1 hne)
      (Finset.mem_sdiff.mp hv).1 (Finset.mem_sdiff.mp (Finset.mem_subtype.mp hv')).1
  rw [hparts, Finset.sum_image hinj]
  have hcard_eq : ∀ B ∈ Y.parts,
      ((f B) \ A').card = (B \ (X ∪ A'.map (Embedding.subtype _))).card := fun B _ ↦ by
    have hmap : ((f B) \ A').map (Embedding.subtype _) =
        B \ (X ∪ A'.map (Embedding.subtype _)) := by
      ext v
      simp only [f, Finset.mem_map, Embedding.subtype_apply, Finset.mem_sdiff,
        Finset.mem_subtype, Finset.mem_union]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨u, huX⟩, ⟨⟨huB, _⟩, huA'⟩, rfl⟩
        exact ⟨huB, fun h ↦ h.elim huX fun ⟨w, hwA', hwEq⟩ ↦ huA' ((Subtype.ext hwEq) ▸ hwA')⟩
      · rintro ⟨hvB, hnot⟩
        have hvX : v ∉ X := fun h ↦ hnot (Or.inl h)
        exact ⟨⟨v, hvX⟩, ⟨⟨hvB, hvX⟩, fun hvA' ↦ hnot (Or.inr ⟨⟨v, hvX⟩, hvA', rfl⟩)⟩, rfl⟩
    rw [← hmap, Finset.card_map]
  rw [Finset.sum_congr rfl (fun B hBS ↦ by rw [hcard_eq B (Finset.mem_filter.mp hBS).1])]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun B hBY hnot ↦ ?_
  have hcard0 : (B \ (X ∪ A'.map (Embedding.subtype _))).card = 0 := by
    by_contra hne0
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne0)
    rw [Finset.mem_sdiff, Finset.mem_union, not_or] at hv
    exact hnot (Finset.mem_filter.mpr ⟨hBY, ⟨v, Finset.mem_sdiff.mpr ⟨hv.1, hv.2.1⟩⟩⟩)
  rw [hcard0]
  rfl

private def HasPeelingBound {W : Type u} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) (P : CliquePartition G) (ℓ : ℕ) : Prop :=
  ∃ (x : ℕ) (A : Finset W),
    A.card = ℓ * x ∧
    (∀ B : Finset W, G.IsClique (B : Set W) → B.card = ℓ → ¬ Disjoint B A) ∧
    (∀ Y : CliquePartition G,
      2 * (ℓ - 1).choose 2 * ℓ.choose 2 * x +
        ((ℓ - 1).choose 2 + 1) * Y.restrictedEdgeCount A ≤
        2 * (ℓ - 1).choose 2 * P.edgeCount)

private lemma hasPeelingBound_of_cliqueNum_lt {W : Type u} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} {P : CliquePartition G} {ℓ : ℕ} (hlt : G.cliqueNum < ℓ)
    (hbound : ((ℓ - 1).choose 2 + 1) * optCliquePartitionEdges G ≤
      2 * (ℓ - 1).choose 2 * P.edgeCount) :
    HasPeelingBound G P ℓ := by
  refine ⟨0, ∅, by simp, fun B hB hBcard ↦ ?_, fun Y ↦ ?_⟩
  · have := hB.card_le_cliqueNum
    omega
  · have hY : Y.restrictedEdgeCount ∅ = Y.edgeCount := by
      simp [CliquePartition.restrictedEdgeCount_def, CliquePartition.edgeCount_def]
    rw [Nat.mul_zero, zero_add, hY]
    exact (Nat.mul_le_mul_left _ Y.edgeCount_le_optCliquePartitionEdges).trans hbound

private lemma hasPeelingBound_cons {W : Type u} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} {X : Finset W} (hX : G.IsClique (X : Set W)) (hXne : X.Nonempty)
    {ℓ : ℕ} (hXcard : X.card = ℓ)
    {P' : CliquePartition (G.induce {v : W | v ∉ X})}
    (hP' : HasPeelingBound (G.induce {v : W | v ∉ X}) P' ℓ) :
    ∃ x : ℕ, 1 ≤ x ∧ ∃ A : Finset W,
      A.card = ℓ * x ∧
      (∀ B : Finset W, G.IsClique (B : Set W) → B.card = ℓ → ¬ Disjoint B A) ∧
      (∀ Y : CliquePartition G,
        2 * (ℓ - 1).choose 2 * ℓ.choose 2 * x +
          ((ℓ - 1).choose 2 + 1) * Y.restrictedEdgeCount A ≤
          2 * (ℓ - 1).choose 2 * (CliquePartition.cons hX hXne P').edgeCount) := by
  obtain ⟨x', A', hA'card, hA'hit, hA'bound⟩ := hP'
  let A : Finset W := X ∪ A'.map (Embedding.subtype _)
  have hdisj : Disjoint X (A'.map (Embedding.subtype _)) :=
    Finset.disjoint_left.mpr fun v hvX hvA' ↦ Finset.property_of_mem_map_subtype A' hvA' hvX
  have hAcard : A.card = ℓ * (x' + 1) := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, hXcard, hA'card]
    ring
  refine ⟨x' + 1, by omega, A, hAcard, fun B hB hBcard hdisjBA ↦ ?_, fun Y ↦ ?_⟩
  · have hdisjBX : Disjoint B X := hdisjBA.mono_right Finset.subset_union_left
    have hdisjBA' : Disjoint B (A'.map (Embedding.subtype _)) :=
      hdisjBA.mono_right Finset.subset_union_right
    let B' : Finset {v : W | v ∉ X} := B.subtype (· ∉ X)
    have hB'map : B'.map (Embedding.subtype _) = B :=
      Finset.subtype_map_of_mem fun v hvB ↦ Finset.disjoint_left.mp hdisjBX hvB
    have hB'card : B'.card = ℓ := by
      rw [← Finset.card_map (Embedding.subtype _), hB'map, hBcard]
    have hB'cl : (G.induce {v : W | v ∉ X}).IsClique (B' : Set {v : W | v ∉ X}) :=
      fun _ hu _ hv hne ↦ hB (Finset.mem_subtype.mp hu) (Finset.mem_subtype.mp hv)
        (fun hEq ↦ hne (Subtype.ext hEq))
    have hdisjB'A' : Disjoint B' A' := Finset.disjoint_left.mpr fun u huB' huA' ↦
      Finset.disjoint_left.mp hdisjBA' (Finset.mem_subtype.mp huB')
        (Finset.mem_map.mpr ⟨u, huA', rfl⟩)
    exact hA'hit B' hB'cl hB'card hdisjB'A'
  · have hY1 := hA'bound (Y.induceCompl X)
    rw [restrictedEdgeCount_induceCompl Y X A'] at hY1
    rw [CliquePartition.edgeCount_cons, hXcard]
    linarith

private lemma edmonds_bound_of_peeling {W : Type u} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} {P : CliquePartition G} {ℓ : ℕ}
    (hℓ_eq : G.cliqueNum = ℓ) (hℓ : 3 ≤ ℓ)
    {x : ℕ} (hx : 1 ≤ x) {A : Finset W} (hAcard : A.card = ℓ * x)
    (hAhit : ∀ B : Finset W, G.IsClique (B : Set W) → B.card = ℓ → ¬ Disjoint B A)
    (hAbound : ∀ Y : CliquePartition G,
      2 * (ℓ - 1).choose 2 * ℓ.choose 2 * x +
        ((ℓ - 1).choose 2 + 1) * Y.restrictedEdgeCount A ≤
        2 * (ℓ - 1).choose 2 * P.edgeCount) :
    (maxCliqueEdges G + 1) * optCliquePartitionEdges G ≤ 2 * maxCliqueEdges G * P.edgeCount := by
  obtain ⟨Y, hYopt⟩ := exists_isOptimal_cliquePartition G
  rw [CliquePartition.isOptimal_iff] at hYopt
  rw [← hYopt, maxCliqueEdges_def, hℓ_eq]
  let a : ℕ := ℓ * x
  let S_sets : Finset (Finset W) := Finset.univ.filter (fun X : Finset W ↦ X.card = a)
  have hA_mem : A ∈ S_sets := Finset.mem_filter.mpr ⟨Finset.mem_univ A, hAcard⟩
  have hSne : (S_sets.image Y.restrictedEdgeCount).Nonempty :=
    ⟨Y.restrictedEdgeCount A, Finset.mem_image_of_mem _ hA_mem⟩
  obtain ⟨C, hCS, hCmin_eq⟩ :=
    Finset.mem_image.mp (Finset.min'_mem (S_sets.image Y.restrictedEdgeCount) hSne)
  have hCcard : C.card = a := (Finset.mem_filter.mp hCS).2
  have hCmin : ∀ X : Finset W, X.card = C.card →
      Y.restrictedEdgeCount C ≤ Y.restrictedEdgeCount X := fun X hX ↦ by
    rw [hCmin_eq]
    exact Finset.min'_le _ _
      (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ X, hX.trans hCcard⟩))
  have hCA_le : Y.restrictedEdgeCount C ≤ Y.restrictedEdgeCount A :=
    hCmin A (hAcard.trans hCcard.symm)
  have hω1_pos : 1 ≤ (ℓ - 1).choose 2 := Nat.choose_le_choose 2 (by omega : 2 ≤ ℓ - 1)
  have hω_pos : 1 ≤ ℓ.choose 2 := Nat.choose_le_choose 2 (by omega : 2 ≤ ℓ)
  have hP_ge : 2 * (ℓ - 1).choose 2 * ℓ.choose 2 * x +
      ((ℓ - 1).choose 2 + 1) * Y.restrictedEdgeCount C ≤
      2 * (ℓ - 1).choose 2 * P.edgeCount :=
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ hCA_le) _).trans (hAbound Y)
  let k : ℕ := Y.maxRestrictedPartSize C
  by_cases hk0 : k = 0
  · have hB_le : ∀ B ∈ Y.parts, B.card * (B.card - 1) ≤ B.card * (ℓ - 1) := fun B hB ↦ by
      have hBcl : B.card ≤ ℓ := hℓ_eq ▸ (Y.isClique hB).card_le_cliqueNum
      exact Nat.mul_le_mul_left B.card (by omega)
    have hBC_empty : ∀ B ∈ Y.parts, (B ∩ C).card = B.card := fun B hB ↦ by
      have := Y.card_sdiff_le_maxRestrictedPartSize C hB
      have := Finset.card_inter_add_card_sdiff B C
      omega
    have hsum_card : ∑ B ∈ Y.parts, B.card = a := by
      rw [← hCcard, ← Y.sum_card_inter C]
      exact Finset.sum_congr rfl fun B hB ↦ (hBC_empty B hB).symm
    have h2Y : 2 * Y.edgeCount ≤ 2 * (ℓ.choose 2 * x) := by
      rw [Y.two_mul_edgeCount]
      calc ∑ B ∈ Y.parts, B.card * (B.card - 1)
          ≤ ∑ B ∈ Y.parts, B.card * (ℓ - 1) := Finset.sum_le_sum hB_le
        _ = (∑ B ∈ Y.parts, B.card) * (ℓ - 1) := (Finset.sum_mul _ _ _).symm
        _ = ℓ * (ℓ - 1) * x := by
            rw [hsum_card]
            dsimp [a]
            ring
        _ = 2 * (ℓ.choose 2 * x) := by
            rw [Nat.choose_two_right, ← mul_assoc,
              Nat.mul_div_cancel' (Nat.even_mul_pred_self ℓ).two_dvd]
    have hx_le_P : ℓ.choose 2 * x ≤ P.edgeCount := by
      have h1 : 2 * (ℓ - 1).choose 2 * (ℓ.choose 2 * x) ≤
          2 * (ℓ - 1).choose 2 * P.edgeCount := by
        rw [← mul_assoc]
        exact le_trans (Nat.le_add_right _ _) hP_ge
      exact Nat.le_of_mul_le_mul_left h1 (by omega)
    have hY_le_P : Y.edgeCount ≤ P.edgeCount :=
      (by omega : Y.edgeCount ≤ ℓ.choose 2 * x).trans hx_le_P
    calc (ℓ.choose 2 + 1) * Y.edgeCount
        ≤ 2 * ℓ.choose 2 * Y.edgeCount := Nat.mul_le_mul_right _ (by omega)
      _ ≤ 2 * ℓ.choose 2 * P.edgeCount := Nat.mul_le_mul_left _ hY_le_P
  · have hk1 : 1 ≤ k := by omega
    have : Nonempty W := by
      obtain ⟨v, _⟩ := Finset.card_pos.mp (by rw [hAcard]; positivity : 0 < A.card)
      exact ⟨v⟩
    obtain ⟨Ystar, hYstar, hYstar_eq⟩ :=
      Y.exists_mem_parts_card_sdiff_eq_maxRestrictedPartSize C
    change (Ystar \ C).card = k at hYstar_eq
    have hswap_k : ∀ B ∈ Y.parts, (B ∩ C).Nonempty → k ≤ (B \ C).card + 1 :=
      fun B hB ⟨u, huBC⟩ ↦ hYstar_eq ▸
        Y.card_sdiff_le_card_sdiff_add_one_of_restrictedEdgeCount_le hCmin hB hYstar
          (Finset.mem_inter.mp huBC).1 (Finset.mem_inter.mp huBC).2
    have hk2 : k ≤ ℓ - 1 := by
      by_contra! hge
      have hYstar_le : Ystar.card ≤ ℓ := hℓ_eq ▸ (Y.isClique hYstar).card_le_cliqueNum
      have hYstar_sdiff_le : (Ystar \ C).card ≤ Ystar.card :=
        Finset.card_le_card Finset.sdiff_subset
      have hYstar_card : Ystar.card = ℓ := by omega
      have hYstar_inter : (Ystar ∩ C).card = 0 := by
        have := Finset.card_inter_add_card_sdiff Ystar C
        omega
      let Mℓ := Y.parts.filter (fun B ↦ B.card = ℓ)
      have hYstar_mem : Ystar ∈ Mℓ := Finset.mem_filter.mpr ⟨hYstar, hYstar_card⟩
      have hinter_eq_zero : ∀ B ∈ Y.parts, B ∉ Mℓ → (B ∩ C).card = 0 := fun B hB hnot ↦ by
        have hBcl : B.card ≤ ℓ := hℓ_eq ▸ (Y.isClique hB).card_le_cliqueNum
        have hBlt : B.card < ℓ := by
          by_contra! hBeq
          exact hnot (Finset.mem_filter.mpr ⟨hB, by omega⟩)
        by_contra hne0
        have hne : (B ∩ C).Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hne0)
        have := hswap_k B hB hne
        have := Finset.card_inter_add_card_sdiff B C
        have : 1 ≤ (B ∩ C).card := Finset.card_pos.mpr hne
        omega
      have hinter_le_one : ∀ B ∈ Mℓ.erase Ystar, (B ∩ C).card ≤ 1 := fun B hB ↦ by
        obtain ⟨hBP, hBcard⟩ := Finset.mem_filter.mp (Finset.mem_erase.mp hB).2
        by_cases hne : (B ∩ C).Nonempty
        · have := hswap_k B hBP hne
          have := Finset.card_inter_add_card_sdiff B C
          omega
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
          omega
      have ha_le : a ≤ Mℓ.card - 1 := by
        rw [← hCcard, ← Y.sum_card_inter C,
          ← Finset.sum_subset (Finset.filter_subset _ _)
            (fun B hB hnot ↦ hinter_eq_zero B hB hnot),
          ← Finset.add_sum_erase _ _ hYstar_mem, hYstar_inter, zero_add]
        calc ∑ B ∈ Mℓ.erase Ystar, (B ∩ C).card
            ≤ ∑ _B ∈ Mℓ.erase Ystar, 1 := Finset.sum_le_sum hinter_le_one
          _ = (Mℓ.erase Ystar).card := by simp
          _ = Mℓ.card - 1 := Finset.card_erase_of_mem hYstar_mem
      have hM_le_a : Mℓ.card ≤ a := by
        have hhit_one : ∀ B ∈ Mℓ, 1 ≤ (B ∩ A).card := fun B hB ↦ by
          obtain ⟨hBP, hBcard⟩ := Finset.mem_filter.mp hB
          obtain ⟨v, hvB, hvA⟩ := Finset.not_disjoint_iff.mp (hAhit B (Y.isClique hBP) hBcard)
          exact Finset.card_pos.mpr ⟨v, Finset.mem_inter.mpr ⟨hvB, hvA⟩⟩
        calc Mℓ.card = ∑ _B ∈ Mℓ, 1 := by simp
          _ ≤ ∑ B ∈ Mℓ, (B ∩ A).card := Finset.sum_le_sum hhit_one
          _ ≤ ∑ B ∈ Y.parts, (B ∩ A).card := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
          _ = a := (Y.sum_card_inter A).trans hAcard
      have : 1 ≤ Mℓ.card := Finset.card_pos.mpr ⟨Ystar, hYstar_mem⟩
      omega
    let Sge := Y.parts.filter (fun B ↦ k ≤ B.card)
    let Slt := Y.parts.filter (fun B ↦ ¬ k ≤ B.card)
    have hlt_disj : ∀ B ∈ Slt, (B ∩ C).card = 0 ∧ (B \ C).card = B.card := fun B hB ↦ by
      obtain ⟨hBP, hBnot⟩ := Finset.mem_filter.mp hB
      have hBC0 : (B ∩ C).card = 0 := by
        by_contra hne0
        have hne : (B ∩ C).Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hne0)
        have := hswap_k B hBP hne
        have := Finset.card_inter_add_card_sdiff B C
        have : 1 ≤ (B ∩ C).card := Finset.card_pos.mpr hne
        omega
      have := Finset.card_inter_add_card_sdiff B C
      exact ⟨hBC0, by omega⟩
    have hge_bounds : ∀ B ∈ Sge,
        k - 1 ≤ (B \ C).card ∧ (B \ C).card ≤ k ∧ B.card ≤ ℓ := fun B hB ↦ by
      obtain ⟨hBP, _⟩ := Finset.mem_filter.mp hB
      have hle_k : (B \ C).card ≤ k := Y.card_sdiff_le_maxRestrictedPartSize C hBP
      have hle_ℓ : B.card ≤ ℓ := hℓ_eq ▸ (Y.isClique hBP).card_le_cliqueNum
      by_cases hne : (B ∩ C).Nonempty
      · have := hswap_k B hBP hne
        exact ⟨by omega, hle_k, hle_ℓ⟩
      · have hBC0 : (B ∩ C).card = 0 := by
          rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
        have := Finset.card_inter_add_card_sdiff B C
        exact ⟨by omega, hle_k, hle_ℓ⟩
    have hsum_inter_ge : ∑ B ∈ Sge, (B ∩ C).card = a := by
      have hsplit := Finset.sum_filter_add_sum_filter_not Y.parts (fun B ↦ k ≤ B.card)
        (fun B ↦ (B ∩ C).card)
      have h0 : ∑ B ∈ Slt, (B ∩ C).card = 0 := Finset.sum_eq_zero fun B hB ↦ (hlt_disj B hB).1
      have htot : ∑ B ∈ Y.parts, (B ∩ C).card = a := (Y.sum_card_inter C).trans hCcard
      change (∑ B ∈ Sge, (B ∩ C).card) + (∑ B ∈ Slt, (B ∩ C).card) =
        ∑ B ∈ Y.parts, (B ∩ C).card at hsplit
      omega
    have hsum_sub_le_a : (∑ B ∈ Sge, ((B.card : ℤ) - (k : ℤ))) ≤ (a : ℤ) := by
      rw [← hsum_inter_ge, Nat.cast_sum]
      refine Finset.sum_le_sum fun B hB ↦ ?_
      have := hge_bounds B hB
      have := Finset.card_inter_add_card_sdiff B C
      omega
    have hge_choose_eq : ∀ B ∈ Sge,
        2 * ((B \ C).card.choose 2 : ℤ) =
          (2 * (B.card : ℤ) - (k : ℤ)) * ((k : ℤ) - 1) -
            2 * ((k : ℤ) - 1) * ((B ∩ C).card : ℤ) := fun B hB ↦ by
      rw [two_mul_choose_two_int]
      obtain ⟨hge1, hle1, _⟩ := hge_bounds B hB
      have hsplit := Finset.card_inter_add_card_sdiff B C
      have hcast : ((B ∩ C).card : ℤ) = (B.card : ℤ) - ((B \ C).card : ℤ) := by omega
      have hzero : (((B \ C).card : ℤ) - (k : ℤ)) *
          (((B \ C).card : ℤ) - (k : ℤ) + 1) = 0 := by
        rcases (by omega : (B \ C).card = k ∨ (B \ C).card + 1 = k) with h1 | h2
        · rw [show ((B \ C).card : ℤ) - (k : ℤ) = 0 by omega, zero_mul]
        · rw [show ((B \ C).card : ℤ) - (k : ℤ) + 1 = 0 by omega, mul_zero]
      rw [hcast]
      have hid : ((B \ C).card : ℤ) * (((B \ C).card : ℤ) - 1) -
          ((2 * (B.card : ℤ) - (k : ℤ)) * ((k : ℤ) - 1) -
            2 * ((k : ℤ) - 1) * ((B.card : ℤ) - ((B \ C).card : ℤ))) =
          (((B \ C).card : ℤ) - (k : ℤ)) * (((B \ C).card : ℤ) - (k : ℤ) + 1) := by ring
      linarith
    have h2restr : 2 * (Y.restrictedEdgeCount C : ℤ) =
        (∑ B ∈ Sge, (2 * (B.card : ℤ) - (k : ℤ)) * ((k : ℤ) - 1)) -
          2 * ((k : ℤ) - 1) * (a : ℤ) + ∑ B ∈ Slt, 2 * (B.card.choose 2 : ℤ) := by
      have hsplit := Finset.sum_filter_add_sum_filter_not Y.parts (fun B ↦ k ≤ B.card)
        (fun B ↦ 2 * ((B \ C).card.choose 2 : ℤ))
      change (∑ B ∈ Sge, 2 * ((B \ C).card.choose 2 : ℤ)) +
        (∑ B ∈ Slt, 2 * ((B \ C).card.choose 2 : ℤ)) =
        ∑ B ∈ Y.parts, 2 * ((B \ C).card.choose 2 : ℤ) at hsplit
      rw [CliquePartition.restrictedEdgeCount_def, Nat.cast_sum, Finset.mul_sum, ← hsplit,
        Finset.sum_congr rfl hge_choose_eq, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Nat.cast_sum, hsum_inter_ge]
      rw [show ∑ B ∈ Slt, 2 * ((B \ C).card.choose 2 : ℤ) =
        ∑ B ∈ Slt, 2 * (B.card.choose 2 : ℤ) from
        Finset.sum_congr rfl fun B hB ↦ by rw [(hlt_disj B hB).2]]
    have h2edge : 2 * (Y.edgeCount : ℤ) =
        (∑ B ∈ Sge, (B.card : ℤ) * ((B.card : ℤ) - 1)) +
          ∑ B ∈ Slt, 2 * (B.card.choose 2 : ℤ) := by
      have hsplit := Finset.sum_filter_add_sum_filter_not Y.parts (fun B ↦ k ≤ B.card)
        (fun B ↦ 2 * (B.card.choose 2 : ℤ))
      change (∑ B ∈ Sge, 2 * (B.card.choose 2 : ℤ)) +
        (∑ B ∈ Slt, 2 * (B.card.choose 2 : ℤ)) =
        ∑ B ∈ Y.parts, 2 * (B.card.choose 2 : ℤ) at hsplit
      rw [CliquePartition.edgeCount_def, Nat.cast_sum, Finset.mul_sum, ← hsplit,
        Finset.sum_congr rfl (fun B _ ↦ two_mul_choose_two_int B.card)]
    let L : ℤ := (ℓ : ℤ)
    let K : ℤ := (k : ℤ)
    have hpoly_sum :
        (L - 2) * (L * (L - 1) + 2) * (∑ B ∈ Sge, (B.card : ℤ) * ((B.card : ℤ) - 1)) ≤
          2 * L * ((L - K) * (L - 1) * (L - 2) - 2 * (K - 1)) * (∑ B ∈ Sge, ((B.card : ℤ) - K)) +
          L * ((L - 1) * (L - 2) + 2) * (∑ B ∈ Sge, (2 * (B.card : ℤ) - K) * (K - 1)) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun B hB ↦ ?_
      obtain ⟨_, _, hBle⟩ := hge_bounds B hB
      have hBge : k ≤ B.card := (Finset.mem_filter.mp hB).2
      have hnn := edmondsPolyG_nonneg (i := (B.card : ℤ)) (k := K) (ℓ := L)
        (by dsimp [L]; omega) (by dsimp [K]; omega) (by dsimp [K, L]; omega)
        (by dsimp [K]; omega) (by dsimp [L]; omega)
      rw [edmondsPolyG_decomp] at hnn
      linarith
    have hcoeff_nonneg : 0 ≤ 2 * L * ((L - K) * (L - 1) * (L - 2) - 2 * (K - 1)) := by
      have : 1 ≤ L - K := by dsimp [K, L]; omega
      have : 0 ≤ L - 1 := by dsimp [L]; omega
      have : 0 ≤ L - 2 := by dsimp [L]; omega
      have : 0 ≤ (L - 1) * (L - 2) := by positivity
      have : (L - 1) * (L - 2) ≤ (L - K) * (L - 1) * (L - 2) := by nlinarith
      have : K - 1 ≤ L - 2 := by dsimp [K, L]; omega
      have : 2 ≤ L - 1 := by dsimp [L]; omega
      have : 2 * (K - 1) ≤ (L - 1) * (L - 2) := by nlinarith
      exact mul_nonneg (by dsimp [L]; omega) (by linarith)
    have hstep_a := mul_le_mul_of_nonneg_left hsum_sub_le_a hcoeff_nonneg
    have hlt_coeff := mul_le_mul_of_nonneg_right
      (by linarith : (L - 2) * (L * (L - 1) + 2) ≤ L * ((L - 1) * (L - 2) + 2))
      (Finset.sum_nonneg fun B (_ : B ∈ Slt) ↦ (by positivity : 0 ≤ 2 * (B.card.choose 2 : ℤ)))
    have ha_cast : (a : ℤ) = L * (x : ℤ) := Nat.cast_mul ℓ x
    have h2W0 : 2 * (ℓ.choose 2 : ℤ) = L * (L - 1) := two_mul_choose_two_int ℓ
    have h2W1 : 2 * ((ℓ - 1).choose 2 : ℤ) = (L - 1) * (L - 2) := by
      have h := two_mul_choose_two_int (ℓ - 1)
      rw [show ((ℓ - 1 : ℕ) : ℤ) = L - 1 by dsimp [L]; omega] at h
      linarith
    have hP_ge_int :
        (2 * ((ℓ - 1).choose 2 : ℤ)) * (2 * (ℓ.choose 2 : ℤ)) * (x : ℤ) +
          (2 * ((ℓ - 1).choose 2 : ℤ) + 2) * (Y.restrictedEdgeCount C : ℤ) ≤
          2 * (2 * ((ℓ - 1).choose 2 : ℤ)) * (P.edgeCount : ℤ) := by
      have h1 : (2 * (ℓ - 1).choose 2 * ℓ.choose 2 * x +
          ((ℓ - 1).choose 2 + 1) * Y.restrictedEdgeCount C : ℤ) ≤
          (2 * (ℓ - 1).choose 2 * P.edgeCount : ℤ) := by exact_mod_cast hP_ge
      linarith
    rw [h2W0, h2W1] at hP_ge_int
    have hP_scaled := mul_le_mul_of_nonneg_left hP_ge_int (by dsimp [L]; omega : 0 ≤ 2 * L)
    have hid_alg :
        2 * L * ((L - K) * (L - 1) * (L - 2) - 2 * (K - 1)) * (L * (x : ℤ)) +
          L * ((L - 1) * (L - 2) + 2) * (∑ B ∈ Sge, (2 * (B.card : ℤ) - K) * (K - 1)) +
          L * ((L - 1) * (L - 2) + 2) * (∑ B ∈ Slt, 2 * (B.card.choose 2 : ℤ)) =
        2 * L * ((L - 1) * (L - 2) * (L * (L - 1)) * (x : ℤ)) +
          L * ((L - 1) * (L - 2) + 2) *
            ((∑ B ∈ Sge, (2 * (B.card : ℤ) - K) * (K - 1)) -
              2 * (K - 1) * (L * (x : ℤ)) + ∑ B ∈ Slt, 2 * (B.card.choose 2 : ℤ)) := by ring
    rw [← ha_cast, ← h2restr] at hid_alg
    have hid_p :
        2 * L * ((L - 1) * (L - 2) * (L * (L - 1)) * (x : ℤ)) +
          L * ((L - 1) * (L - 2) + 2) * (2 * (Y.restrictedEdgeCount C : ℤ)) =
        2 * L * ((L - 1) * (L - 2) * (L * (L - 1)) * (x : ℤ) +
          ((L - 1) * (L - 2) + 2) * (Y.restrictedEdgeCount C : ℤ)) := by ring
    have hcomb :
        (L - 2) * (L * (L - 1) + 2) * (2 * (Y.edgeCount : ℤ)) ≤
          4 * (L - 2) * (L * (L - 1)) * (P.edgeCount : ℤ) := by
      have hlhs : (L - 2) * (L * (L - 1) + 2) * (2 * (Y.edgeCount : ℤ)) =
          (L - 2) * (L * (L - 1) + 2) * (∑ B ∈ Sge, (B.card : ℤ) * ((B.card : ℤ) - 1)) +
          (L - 2) * (L * (L - 1) + 2) * (∑ B ∈ Slt, 2 * (B.card.choose 2 : ℤ)) := by
        rw [h2edge, mul_add]
      have hrhs : 2 * L * (2 * ((L - 1) * (L - 2)) * (P.edgeCount : ℤ)) =
          4 * (L - 2) * (L * (L - 1)) * (P.edgeCount : ℤ) := by ring
      linarith
    have hmain_scaled :
        4 * (L - 2) * (((ℓ.choose 2 : ℤ) + 1) * (Y.edgeCount : ℤ)) ≤
          4 * (L - 2) * (2 * (ℓ.choose 2 : ℤ) * (P.edgeCount : ℤ)) := by
      have h1 : 4 * (L - 2) * (((ℓ.choose 2 : ℤ) + 1) * (Y.edgeCount : ℤ)) =
          (L - 2) * (2 * (ℓ.choose 2 : ℤ) + 2) * (2 * (Y.edgeCount : ℤ)) := by ring
      have h2 : 4 * (L - 2) * (2 * (ℓ.choose 2 : ℤ) * (P.edgeCount : ℤ)) =
          4 * (L - 2) * (2 * (ℓ.choose 2 : ℤ)) * (P.edgeCount : ℤ) := by ring
      rw [h1, h2, h2W0]
      exact hcomb
    exact_mod_cast le_of_mul_le_mul_left hmain_scaled (by dsimp [L]; omega : 0 < 4 * (L - 2))

private lemma ratio_mono_bound {a b opt e : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    (h : (a + 1) * opt ≤ 2 * a * e) : (b + 1) * opt ≤ 2 * b * e := by
  zify at ha hab h ⊢
  exact le_of_mul_le_mul_left
    (by nlinarith :
      (a : ℤ) * (((b : ℤ) + 1) * (opt : ℤ)) ≤ (a : ℤ) * (2 * (b : ℤ) * (e : ℤ)))
    (by omega)

private lemma isGreedyEdmondsPartition_combined {W : Type u} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} {P : CliquePartition G} (hP : IsGreedyEdmondsPartition G P) :
    ((maxCliqueEdges G + 1) * optCliquePartitionEdges G ≤ 2 * maxCliqueEdges G * P.edgeCount) ∧
      ∀ ℓ : ℕ, 3 ≤ ℓ → G.cliqueNum ≤ ℓ → HasPeelingBound G P ℓ := by
  induction hP with
  | @base W _ _ G hω P hPopt =>
    have hopt_eq : P.edgeCount = optCliquePartitionEdges G :=
      (CliquePartition.isOptimal_iff P).mp hPopt
    have hmain : (maxCliqueEdges G + 1) * optCliquePartitionEdges G ≤
        2 * maxCliqueEdges G * P.edgeCount := by
      by_cases hω1 : G.cliqueNum ≤ 1
      · have h0 : P.edgeCount = 0 := by
          rw [CliquePartition.edgeCount_def]
          refine Finset.sum_eq_zero fun X hX ↦ Nat.choose_eq_zero_of_lt ?_
          have := (P.isClique hX).card_le_cliqueNum.trans hω1
          omega
        rw [← hopt_eq, h0, Nat.mul_zero, Nat.mul_zero]
      · have hmce : maxCliqueEdges G = 1 := by
          rw [maxCliqueEdges_def, show G.cliqueNum = 2 by omega]
          rfl
        rw [← hopt_eq, hmce]
    refine ⟨hmain, fun ℓ hℓ _ ↦ hasPeelingBound_of_cliqueNum_lt (by omega) ?_⟩
    have : 1 ≤ (ℓ - 1).choose 2 := Nat.choose_le_choose 2 (by omega : 2 ≤ ℓ - 1)
    rw [← hopt_eq]
    exact Nat.mul_le_mul_right P.edgeCount (by omega)
  | @step W _ _ G _ hω X hX P' _ ih =>
    obtain ⟨_, ih_peel⟩ := ih
    obtain ⟨x, hx, A, hAcard, hAhit, hAbound⟩ :=
      hasPeelingBound_cons hX.isClique (nonempty_of_isMaximumClique hX)
        (G.maximumClique_card_eq_cliqueNum X hX)
        (ih_peel G.cliqueNum hω (cliqueNum_induce_le _))
    have hmain := edmonds_bound_of_peeling rfl hω hx hAcard hAhit hAbound
    refine ⟨hmain, fun ℓ hℓ hle ↦ ?_⟩
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact ⟨x, A, hAcard, hAhit, hAbound⟩
    · have hmce_pos : 1 ≤ maxCliqueEdges G := by
        rw [maxCliqueEdges_def]
        exact Nat.choose_le_choose 2 (by omega : 2 ≤ G.cliqueNum)
      have hmce_le : maxCliqueEdges G ≤ (ℓ - 1).choose 2 := by
        rw [maxCliqueEdges_def]
        exact Nat.choose_le_choose 2 (by omega : G.cliqueNum ≤ ℓ - 1)
      exact hasPeelingBound_of_cliqueNum_lt hlt (ratio_mono_bound hmce_pos hmce_le hmain)

/-- Cross-multiplied approximation bound for `Greedy Edmonds` (Section 1 lines 228–230 and
Section 6 lines 546–619): for every finite simple graph `G` and every clique partition `P` output
by `Greedy Edmonds` on `G`,
`(maxCliqueEdges G + 1) * optCliquePartitionEdges G ≤ 2 * maxCliqueEdges G * P.edgeCount`. -/
theorem maxCliqueEdges_add_one_mul_optCliquePartitionEdges_le_of_isGreedyEdmondsPartition
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {P : CliquePartition G}
    (hP : IsGreedyEdmondsPartition G P) :
    (maxCliqueEdges G + 1) * optCliquePartitionEdges G ≤ 2 * maxCliqueEdges G * P.edgeCount :=
  (isGreedyEdmondsPartition_combined hP).1

/-- Real-valued approximation ratio for `Greedy Edmonds` (Section 1 lines 228–230 and Section 6
lines 546–619): for every finite simple graph `G` and every clique partition `P` output by
`Greedy Edmonds` on `G`,
`(optCliquePartitionEdges G : ℝ) ≤
  (2 * (maxCliqueEdges G : ℝ) / ((maxCliqueEdges G : ℝ) + 1)) * (P.edgeCount : ℝ)`. -/
theorem optCliquePartitionEdges_le_edmonds_ratio_of_isGreedyEdmondsPartition
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {P : CliquePartition G}
    (hP : IsGreedyEdmondsPartition G P) :
    (optCliquePartitionEdges G : ℝ) ≤
      (2 * (maxCliqueEdges G : ℝ) / ((maxCliqueEdges G : ℝ) + 1)) * (P.edgeCount : ℝ) := by
  have hreal : ((maxCliqueEdges G : ℝ) + 1) * (optCliquePartitionEdges G : ℝ) ≤
      2 * (maxCliqueEdges G : ℝ) * (P.edgeCount : ℝ) := by
    exact_mod_cast
      maxCliqueEdges_add_one_mul_optCliquePartitionEdges_le_of_isGreedyEdmondsPartition hP
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0 : ℝ) < (maxCliqueEdges G : ℝ) + 1)]
  linarith

/-- For every finite simple graph `G`, `Greedy Edmonds` produces a clique partition `P` achieving
the `2 ω'(G) / (ω'(G) + 1)` approximation ratio (Section 1 lines 228–230 and Section 6
lines 546–619). -/
theorem exists_isGreedyEdmondsPartition_optCliquePartitionEdges_le
    {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    ∃ P : CliquePartition G, IsGreedyEdmondsPartition G P ∧
      (optCliquePartitionEdges G : ℝ) ≤
        (2 * (maxCliqueEdges G : ℝ) / ((maxCliqueEdges G : ℝ) + 1)) * (P.edgeCount : ℝ) := by
  obtain ⟨P, hP⟩ := exists_isGreedyEdmondsPartition G
  exact ⟨P, hP, optCliquePartitionEdges_le_edmonds_ratio_of_isGreedyEdmondsPartition hP⟩

/-! ### Corollary 1.3: Approximation ratio for permutation graphs (lines 245–252) -/

/-- Every finite permutation graph `G` admits a permutation representation
`e : G ≃g permutationGraph π` and a `Greedy Edmonds` clique partition `P` satisfying the
`2 ω'(G) / (ω'(G) + 1)` approximation ratio (Section 1, lines 245–252). -/
theorem exists_perm_iso_and_isGreedyEdmondsPartition_of_isPermutationGraph
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hG : G.IsPermutationGraph) :
    ∃ (π : Equiv.Perm (Fin (Fintype.card V))) (_ : G ≃g permutationGraph π)
      (P : CliquePartition G), IsGreedyEdmondsPartition G P ∧
      (optCliquePartitionEdges G : ℝ) ≤
        (2 * (maxCliqueEdges G : ℝ) / ((maxCliqueEdges G : ℝ) + 1)) * (P.edgeCount : ℝ) := by
  obtain ⟨π, ⟨e⟩⟩ := SimpleGraph.isPermutationGraph_iff_exists_fin_perm.mp hG
  obtain ⟨P₀, hP₀, hbound⟩ :=
    exists_isGreedyEdmondsPartition_optCliquePartitionEdges_le (permutationGraph π)
  refine ⟨π, e, P₀.mapIso e.symm, hP₀.mapIso e.symm, ?_⟩
  simpa [optCliquePartitionEdges_eq_of_iso e.symm, maxCliqueEdges_def,
    Iso.cliqueNum_eq e.symm, P₀.edgeCount_mapIso e.symm] using hbound

/-- For every finite permutation graph `G`, `G` admits a permutation representation
`G ≃g permutationGraph π` and every `Greedy Edmonds` clique partition `P` of `G` achieves the
`2 ω'(G) / (ω'(G) + 1)` approximation ratio (Section 1, lines 245–252). -/
theorem optCliquePartitionEdges_le_edmonds_ratio_of_isPermutationGraph
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hG : G.IsPermutationGraph) :
    ∃ (π : Equiv.Perm (Fin (Fintype.card V))),
      Nonempty (G ≃g permutationGraph π) ∧
      ∀ P : CliquePartition G, IsGreedyEdmondsPartition G P →
        (optCliquePartitionEdges G : ℝ) ≤
          (2 * (maxCliqueEdges G : ℝ) / ((maxCliqueEdges G : ℝ) + 1)) * (P.edgeCount : ℝ) := by
  obtain ⟨π, he⟩ := SimpleGraph.isPermutationGraph_iff_exists_fin_perm.mp hG
  exact ⟨π, he, fun _ hP ↦
    optCliquePartitionEdges_le_edmonds_ratio_of_isGreedyEdmondsPartition hP⟩

end ApproximationTheorem

end Papers.arxiv_2505_00922
