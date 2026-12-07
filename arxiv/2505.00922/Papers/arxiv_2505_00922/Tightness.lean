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

public import Papers.arxiv_2505_00922.TightnessGraph
public import Papers.arxiv_2505_00922.GreedyEdmonds
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field

/-!
# Asymptotic Tightness of the `Greedy Edmonds` Approximation Ratio

Formalization of the `Greedy Edmonds` clique partition `X_ℓ` on `tightnessGraph ℓ` and its
asymptotic approximation ratio from Galesi, Huynh, Patey, and Ranjbar (`arXiv:2505.00922v2`,
Section 1 Theorem 1.4 and Section 6 Theorem 6.3).

## Main declarations & source correspondence

* `Papers.arxiv_2505_00922.tightnessRemRowClique`,
  `Papers.arxiv_2505_00922.tightnessEdmondsPartition`,
  `Papers.arxiv_2505_00922.edgeCount_tightnessEdmondsPartition`:
  the `Greedy Edmonds` partition `X_ℓ` of `G_ℓ` with edge count `|E(X_ℓ)| = f(ℓ)` (Section 6).
* `Papers.arxiv_2505_00922.tightnessRemVertices`,
  `Papers.arxiv_2505_00922.cliqueNum_induce_tightnessRemVertices`,
  `Papers.arxiv_2505_00922.isMaximumClique_tightnessColorClique_induce`,
  `Papers.arxiv_2505_00922.cliqueNum_induce_tightnessRemVertices_steps_le_two`,
  `Papers.arxiv_2505_00922.tightnessRemRowPartition`,
  `Papers.arxiv_2505_00922.isOptimal_tightnessRemRowPartition`,
  `Papers.arxiv_2505_00922.isGreedyEdmondsPartition_tightnessEdmondsPartition`:
  maximum-clique property of `C_i` on `G_ℓ[V_i]`, `ω(G_ℓ[V_t]) ≤ 2` with optimality of the
  remaining row partition, and `IsGreedyEdmondsPartition` certificate for `X_ℓ` (Section 6).
* `Papers.arxiv_2505_00922.cube_le_four_mul_tightnessEdmondsEdgeCount_add`,
  `Papers.arxiv_2505_00922.four_mul_tightnessEdmondsEdgeCount_le_cube_add`,
  `Papers.arxiv_2505_00922.tendsto_tightnessEdmondsEdgeCount_ratio`,
  `Papers.arxiv_2505_00922.tendsto_tightnessGraph_approx_ratio`,
  `Papers.arxiv_2505_00922.exists_tightness_family`:
  two-sided polynomial bounds and asymptotic tightness limit `1` (Theorem 1.4 / Theorem 6.3).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_00922

open Filter Finset Function SimpleGraph
/-! ### The greedy-Edmonds clique partition `X_ℓ` and step-by-step maximum cliques -/

section EdmondsPartition

/-- The remaining vertices in row `r : Fin ℓ` after removing the `t = tightnessSteps ℓ` color
cliques of sizes `k_1, ..., k_t ≥ 3`. -/
def tightnessRemRowClique (ℓ : ℕ) (r : Fin ℓ) : Finset (Fin ℓ × Fin ℓ) :=
  Finset.univ.filter fun v ↦
    v.1 = r ∧ tightnessPrefixSum ℓ (tightnessSteps ℓ) ≤ tightnessColMajor v

/-- Membership characterization for `tightnessRemRowClique`. -/
@[simp]
theorem mem_tightnessRemRowClique_iff {ℓ : ℕ} {r : Fin ℓ} {v : Fin ℓ × Fin ℓ} :
    v ∈ tightnessRemRowClique ℓ r ↔
      v.1 = r ∧ tightnessPrefixSum ℓ (tightnessSteps ℓ) ≤ tightnessColMajor v := by
  simp [tightnessRemRowClique]

private lemma tightnessRemRowClique_subset_row (ℓ : ℕ) (r : Fin ℓ) :
    tightnessRemRowClique ℓ r ⊆ tightnessRowClique ℓ r :=
  fun _ hv ↦ mem_tightnessRowClique_iff.mpr (mem_tightnessRemRowClique_iff.mp hv).1

private lemma isClique_tightnessRemRowClique (ℓ : ℕ) (r : Fin ℓ) :
    (tightnessGraph ℓ).IsClique (tightnessRemRowClique ℓ r : Set (Fin ℓ × Fin ℓ)) :=
  fun _ hu _ hv hne ↦ isClique_tightnessRowClique ℓ r
    (tightnessRemRowClique_subset_row ℓ r hu) (tightnessRemRowClique_subset_row ℓ r hv) hne

private lemma last_mem_tightnessRemRowClique {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (r : Fin ℓ) :
    (r, ⟨ℓ - 1, by omega⟩) ∈ tightnessRemRowClique ℓ r := by
  rw [mem_tightnessRemRowClique_iff]; refine ⟨rfl, ?_⟩
  have hlt := tightnessPrefixSum_tightnessSteps_lt_mul_sub_one hℓ
  rw [tightnessColMajor_def]; dsimp; nlinarith

private lemma nonempty_tightnessRemRowClique {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (r : Fin ℓ) :
    (tightnessRemRowClique ℓ r).Nonempty :=
  ⟨(r, ⟨ℓ - 1, by omega⟩), last_mem_tightnessRemRowClique hℓ r⟩

private lemma tightnessRemRowClique_injective {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    Function.Injective (tightnessRemRowClique ℓ) := fun r₁ _ hEq ↦ by
  have hmem := last_mem_tightnessRemRowClique hℓ r₁
  rw [hEq, mem_tightnessRemRowClique_iff] at hmem; exact hmem.1

private lemma disjoint_colorClique_remRowClique {ℓ i : ℕ}
    (hi : i < tightnessSteps ℓ) (r : Fin ℓ) :
    Disjoint (tightnessColorClique ℓ i) (tightnessRemRowClique ℓ r) :=
  Finset.disjoint_left.mpr fun v hvc hvr ↦ by
    rw [mem_tightnessColorClique_iff] at hvc; rw [mem_tightnessRemRowClique_iff] at hvr
    have hle := tightnessPrefixSum_mono ℓ (by omega : i + 1 ≤ tightnessSteps ℓ); omega

private lemma tightnessRemRowClique_eq_ite {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (r : Fin ℓ) :
    tightnessRemRowClique ℓ r =
      if tightnessPrefixSum ℓ (tightnessSteps ℓ) - ℓ * (ℓ - 2) ≤ r.val then
        {(r, ⟨ℓ - 2, by omega⟩), (r, ⟨ℓ - 1, by omega⟩)}
      else {(r, ⟨ℓ - 1, by omega⟩)} := by
  have hlow := mul_sub_two_le_tightnessPrefixSum_tightnessSteps hℓ
  have hhigh := tightnessPrefixSum_tightnessSteps_lt_mul_sub_one hℓ
  ext ⟨r', c⟩; rw [mem_tightnessRemRowClique_iff]
  split_ifs with hr
  · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, tightnessColMajor_def]
    refine ⟨fun ⟨h1, hge⟩ ↦ ?_, ?_⟩
    · subst h1
      have hc : ℓ - 2 ≤ c.val := by
        by_contra hlt
        have h1 : c.val * ℓ + r'.val < (c.val + 1) * ℓ := by have := r'.isLt; linarith
        have h2 : (c.val + 1) * ℓ ≤ ℓ * (ℓ - 2) := by
          rw [mul_comm ℓ]; exact Nat.mul_le_mul_right ℓ (by omega)
        omega
      have hc_lt : c.val < ℓ := c.isLt
      rcases (by omega : c.val = ℓ - 2 ∨ c.val = ℓ - 1) with h1 | h2
      · exact Or.inl ⟨rfl, Fin.ext h1⟩
      · exact Or.inr ⟨rfl, Fin.ext h2⟩
    · rintro (⟨rfl, hc⟩ | ⟨rfl, hc⟩) <;> refine ⟨rfl, ?_⟩ <;> simp only [hc, mul_comm _ ℓ] <;> omega
  · simp only [Finset.mem_singleton, Prod.mk.injEq, tightnessColMajor_def]
    refine ⟨fun ⟨h1, hge⟩ ↦ ?_, fun ⟨h1, hc⟩ ↦ ?_⟩
    · subst h1
      have hc : ℓ - 1 ≤ c.val := by
        by_contra hlt
        have h1 : c.val * ℓ ≤ (ℓ - 2) * ℓ := Nat.mul_le_mul_right ℓ (by omega)
        have h2 : (ℓ - 2) * ℓ = ℓ * (ℓ - 2) := mul_comm _ _; omega
      have hc_lt : c.val < ℓ := c.isLt; have hc_eq : c.val = ℓ - 1 := by omega
      exact ⟨rfl, Fin.ext hc_eq⟩
    · subst h1; refine ⟨rfl, ?_⟩; simp only [hc, mul_comm (ℓ - 1) ℓ]; omega

private lemma sum_card_tightnessRemRowClique_choose_two {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    ∑ r : Fin ℓ, (tightnessRemRowClique ℓ r).card.choose 2 =
      ℓ * (ℓ - 1) - tightnessPrefixSum ℓ (tightnessSteps ℓ) := by
  have hcard : ∀ r : Fin ℓ, (tightnessRemRowClique ℓ r).card.choose 2 =
      if tightnessPrefixSum ℓ (tightnessSteps ℓ) - ℓ * (ℓ - 2) ≤ r.val then 1 else 0 := fun r ↦ by
    rw [tightnessRemRowClique_eq_ite hℓ r]; split_ifs
    · have hne : ((r, (⟨ℓ - 2, by omega⟩ : Fin ℓ)) : Fin ℓ × Fin ℓ) ≠
          (r, ⟨ℓ - 1, by omega⟩) := fun h ↦ by
        have h1 : ℓ - 2 = ℓ - 1 := congrArg (fun p : Fin ℓ × Fin ℓ ↦ p.2.val) h; omega
      rw [Finset.card_pair hne]; rfl
    · rw [Finset.card_singleton]; rfl
  simp_rw [hcard]
  rw [Fin.sum_univ_eq_sum_range
    (fun n ↦ if tightnessPrefixSum ℓ (tightnessSteps ℓ) - ℓ * (ℓ - 2) ≤ n then 1 else 0),
    ← Finset.card_filter,
    show (Finset.range ℓ).filter
      (fun n ↦ tightnessPrefixSum ℓ (tightnessSteps ℓ) - ℓ * (ℓ - 2) ≤ n) =
      Finset.Ico (tightnessPrefixSum ℓ (tightnessSteps ℓ) - ℓ * (ℓ - 2)) ℓ by
        ext n; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, and_comm],
    Nat.card_Ico]
  have hlow := mul_sub_two_le_tightnessPrefixSum_tightnessSteps hℓ
  have hhigh := tightnessPrefixSum_tightnessSteps_lt_mul_sub_one hℓ
  have hmul : ℓ * (ℓ - 2) + ℓ = ℓ * (ℓ - 1) := by
    have h1 : ℓ * (ℓ - 1) = ℓ * (ℓ - 2 + 1) := by congr 1; omega
    rw [h1, mul_add, mul_one]
  omega

private lemma exists_lt_mem_tightnessColorClique {ℓ n : ℕ} {v : Fin ℓ × Fin ℓ}
    (hv : tightnessColMajor v < tightnessPrefixSum ℓ n) :
    ∃ i < n, v ∈ tightnessColorClique ℓ i := by
  induction n with
  | zero => simp at hv
  | succ m ih =>
    rw [tightnessPrefixSum_succ] at hv
    by_cases hlt : tightnessColMajor v < tightnessPrefixSum ℓ m
    · obtain ⟨i, him, hvi⟩ := ih hlt; exact ⟨i, Nat.lt_succ_of_lt him, hvi⟩
    · refine ⟨m, Nat.lt_succ_self m, mem_tightnessColorClique_iff.mpr ⟨by omega, ?_⟩⟩
      rwa [tightnessPrefixSum_succ]

/-- The greedy-Edmonds clique partition `X_ℓ` of `tightnessGraph ℓ` (for `3 ≤ ℓ`), consisting
of the `t = tightnessSteps ℓ` color cliques `C_0, ..., C_{t-1}` together with the `ℓ` remaining
horizontal row slices `tightnessRemRowClique ℓ r`. -/
def tightnessEdmondsPartition (ℓ : ℕ) (hℓ : 3 ≤ ℓ) : CliquePartition (tightnessGraph ℓ) where
  parts := ((Finset.range (tightnessSteps ℓ)).image (tightnessColorClique ℓ)) ∪
    (Finset.univ.image (tightnessRemRowClique ℓ))
  nonempty X hX := by
    rcases Finset.mem_union.mp hX with hC | hR
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hC
      rw [← Finset.card_pos, card_tightnessColorClique]
      have h3 : 3 ≤ tightnessK ℓ i := lt_tightnessSteps_iff.mp (Finset.mem_range.mp hi); omega
    · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hR; exact nonempty_tightnessRemRowClique hℓ r
  pairwiseDisjoint X₁ h₁ X₂ h₂ hne := by
    rcases Finset.mem_union.mp h₁ with hC₁ | hR₁ <;>
      rcases Finset.mem_union.mp h₂ with hC₂ | hR₂
    · obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp hC₁
      obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp hC₂
      exact disjoint_tightnessColorClique fun hEq ↦ hne (by rw [hEq])
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hC₁; obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hR₂
      exact disjoint_colorClique_remRowClique (Finset.mem_range.mp hi) r
    · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hR₁; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hC₂
      exact (disjoint_colorClique_remRowClique (Finset.mem_range.mp hi) r).symm
    · obtain ⟨r₁, _, rfl⟩ := Finset.mem_image.mp hR₁
      obtain ⟨r₂, _, rfl⟩ := Finset.mem_image.mp hR₂
      exact (disjoint_tightnessRowClique fun hEq ↦ hne (by rw [hEq])).mono
        (tightnessRemRowClique_subset_row ℓ r₁) (tightnessRemRowClique_subset_row ℓ r₂)
  biUnion_eq_univ := by
    ext v; simp only [Finset.mem_univ, iff_true]
    by_cases hv : tightnessColMajor v < tightnessPrefixSum ℓ (tightnessSteps ℓ)
    · obtain ⟨i, hi, hvi⟩ := exists_lt_mem_tightnessColorClique hv
      exact Finset.mem_biUnion.mpr ⟨tightnessColorClique ℓ i,
        Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi)), hvi⟩
    · exact Finset.mem_biUnion.mpr ⟨tightnessRemRowClique ℓ v.1,
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ v.1)),
        mem_tightnessRemRowClique_iff.mpr ⟨rfl, by omega⟩⟩
  isClique X hX := by
    rcases Finset.mem_union.mp hX with hC | hR
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hC
      exact isClique_tightnessColorClique (Finset.mem_range.mp hi)
    · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hR; exact isClique_tightnessRemRowClique ℓ r

/-- For `3 ≤ ℓ`, `(tightnessEdmondsPartition ℓ hℓ).edgeCount = tightnessEdmondsEdgeCount ℓ`. -/
@[simp]
theorem edgeCount_tightnessEdmondsPartition {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    (tightnessEdmondsPartition ℓ hℓ).edgeCount = tightnessEdmondsEdgeCount ℓ := by
  rw [CliquePartition.edgeCount_def]; dsimp [tightnessEdmondsPartition]
  have hdisj : Disjoint ((Finset.range (tightnessSteps ℓ)).image (tightnessColorClique ℓ))
      (Finset.univ.image (tightnessRemRowClique ℓ)) :=
    Finset.disjoint_left.mpr fun _ hC hR ↦ by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hC; obtain ⟨r, _, hEq⟩ := Finset.mem_image.mp hR
      obtain ⟨v, hv⟩ := nonempty_tightnessRemRowClique hℓ r
      exact Finset.disjoint_left.mp
        (disjoint_colorClique_remRowClique (Finset.mem_range.mp hi) r) (hEq ▸ hv) hv
  have hinjC : Set.InjOn (tightnessColorClique ℓ) (Finset.range (tightnessSteps ℓ)) :=
    fun i₁ h₁ _ _ hEq ↦ by_contra fun hne ↦ by
      have hcard := card_tightnessColorClique ℓ i₁
      have h3 : 3 ≤ tightnessK ℓ i₁ := lt_tightnessSteps_iff.mp (Finset.mem_range.mp h₁)
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < (tightnessColorClique ℓ i₁).card)
      exact Finset.disjoint_left.mp (disjoint_tightnessColorClique hne) hv (hEq ▸ hv)
  rw [Finset.sum_union hdisj, Finset.sum_image hinjC,
    Finset.sum_image fun _ _ _ _ h ↦ tightnessRemRowClique_injective hℓ h]
  simp_rw [card_tightnessColorClique]
  rw [sum_card_tightnessRemRowClique_choose_two hℓ, tightnessEdmondsEdgeCount_def]

/-- The remaining vertex set `V_i = {v | tightnessPrefixSum ℓ i ≤ tightnessColMajor v}` after the
first `i` color cliques have been removed from `tightnessGraph ℓ`. -/
def tightnessRemVertices (ℓ i : ℕ) : Set (Fin ℓ × Fin ℓ) :=
  {v : Fin ℓ × Fin ℓ | tightnessPrefixSum ℓ i ≤ tightnessColMajor v}

/-- Membership characterization for `tightnessRemVertices`. -/
@[simp]
theorem mem_tightnessRemVertices_iff {ℓ i : ℕ} {v : Fin ℓ × Fin ℓ} :
    v ∈ tightnessRemVertices ℓ i ↔ tightnessPrefixSum ℓ i ≤ tightnessColMajor v := Iff.rfl

/-- Decidability of membership in `tightnessRemVertices ℓ i`. -/
instance instDecidablePredMemTightnessRemVertices (ℓ i : ℕ) :
    DecidablePred (· ∈ tightnessRemVertices ℓ i) :=
  fun v ↦ inferInstanceAs (Decidable (tightnessPrefixSum ℓ i ≤ tightnessColMajor v))

private lemma cliqueNum_induce_tightnessRemVertices_le (ℓ i : ℕ) :
    ((tightnessGraph ℓ).induce (tightnessRemVertices ℓ i)).cliqueNum ≤ tightnessK ℓ i := by
  let H := (tightnessGraph ℓ).induce (tightnessRemVertices ℓ i)
  obtain ⟨Y, hY⟩ := exists_isMaximumClique H
  rw [← H.maximumClique_card_eq_cliqueNum Y hY, ← Finset.card_map (Embedding.subtype _)]
  set X : Finset (Fin ℓ × Fin ℓ) := Y.map (Embedding.subtype _)
  have hXcl : (tightnessGraph ℓ).IsClique (X : Set (Fin ℓ × Fin ℓ)) := by
    dsimp [X]; rw [Finset.coe_map]; exact isClique_induce_iff.mp hY.isClique
  have hXrem : ∀ v ∈ X, v ∈ tightnessRemVertices ℓ i :=
    fun _ hv ↦ Finset.property_of_mem_map_subtype Y hv
  by_cases hXne : X.Nonempty
  · rcases subset_tightnessRowClique_or_tightnessColorClique_of_isClique hXcl hXne with
      ⟨r, hr⟩ | ⟨j, _, hj⟩
    · have hℓ : 1 ≤ ℓ := Nat.zero_lt_of_lt r.isLt
      have hsum := tightnessPrefixSum_add_tightnessRem ℓ i
      have hR : tightnessRem ℓ i ≤ ℓ * tightnessK ℓ i := le_mul_tightnessK hℓ i
      have hkle : tightnessK ℓ i ≤ ℓ := tightnessK_le ℓ i
      have hS : ℓ * (ℓ - tightnessK ℓ i) ≤ tightnessPrefixSum ℓ i := by
        rw [Nat.mul_sub_left_distrib]; omega
      have hinj : Set.InjOn (fun v : Fin ℓ × Fin ℓ ↦ v.2.val) X := fun u hu v hv hcol ↦
        Prod.ext ((mem_tightnessRowClique_iff.mp (hr hu)).trans
          (mem_tightnessRowClique_iff.mp (hr hv)).symm) (Fin.ext hcol)
      have hsub : X.image (fun v : Fin ℓ × Fin ℓ ↦ v.2.val) ⊆
          Finset.Ico (ℓ - tightnessK ℓ i) ℓ := fun c hc ↦ by
        obtain ⟨v, hvX, rfl⟩ := Finset.mem_image.mp hc
        rw [Finset.mem_Ico]; refine ⟨?_, v.2.isLt⟩
        have hvrem : tightnessPrefixSum ℓ i ≤ tightnessColMajor v := hXrem v hvX
        rw [tightnessColMajor_def] at hvrem
        have hlt : v.2.val * ℓ + v.1.val < (v.2.val + 1) * ℓ := by have := v.1.isLt; linarith
        have hmul_lt : (ℓ - tightnessK ℓ i) * ℓ < (v.2.val + 1) * ℓ := by
          rw [mul_comm (ℓ - tightnessK ℓ i) ℓ]; omega
        have := Nat.lt_of_mul_lt_mul_right hmul_lt; omega
      exact (Finset.card_image_of_injOn hinj).symm.trans_le
        ((Finset.card_le_card hsub).trans ((Nat.card_Ico _ _).trans (Nat.sub_sub_self hkle)).le)
    · obtain ⟨v, hvX⟩ := hXne
      have hvrem : tightnessPrefixSum ℓ i ≤ tightnessColMajor v := hXrem v hvX
      have hvC := (mem_tightnessColorClique_iff.mp (hj hvX)).2
      have hij : i ≤ j := by
        by_contra hlt; have := tightnessPrefixSum_mono ℓ (by omega : j + 1 ≤ i); omega
      exact (Finset.card_le_card hj).trans
        ((card_tightnessColorClique ℓ j).trans_le (tightnessK_antitone ℓ hij))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hXne, Finset.card_empty]; exact Nat.zero_le _

private lemma card_colorClique_subtype (ℓ i : ℕ) :
    ((tightnessColorClique ℓ i).subtype (· ∈ tightnessRemVertices ℓ i)).card = tightnessK ℓ i :=
  (Finset.card_map _).symm.trans ((congrArg Finset.card
    (Finset.subtype_map_of_mem fun _ hv ↦ (mem_tightnessColorClique_iff.mp hv).1)).trans
      (card_tightnessColorClique ℓ i))

private lemma isClique_colorClique_subtype {ℓ i : ℕ} (hi : i < tightnessSteps ℓ) :
    ((tightnessGraph ℓ).induce (tightnessRemVertices ℓ i)).IsClique
      (((tightnessColorClique ℓ i).subtype (· ∈ tightnessRemVertices ℓ i) :
        Finset (tightnessRemVertices ℓ i)) : Set (tightnessRemVertices ℓ i)) := by
  intro u hu v hv hne; rw [Finset.mem_coe, Finset.mem_subtype] at hu hv
  exact isClique_tightnessColorClique hi hu hv (fun h ↦ hne (Subtype.ext h))

/-- At each greedy step `i < tightnessSteps ℓ`,
`((tightnessGraph ℓ).induce (tightnessRemVertices ℓ i)).cliqueNum = tightnessK ℓ i`. -/
theorem cliqueNum_induce_tightnessRemVertices {ℓ i : ℕ} (hi : i < tightnessSteps ℓ) :
    ((tightnessGraph ℓ).induce (tightnessRemVertices ℓ i)).cliqueNum = tightnessK ℓ i :=
  le_antisymm (cliqueNum_induce_tightnessRemVertices_le ℓ i)
    ((card_colorClique_subtype ℓ i).symm.trans_le
      (isClique_colorClique_subtype hi).card_le_cliqueNum)

/-- At each greedy step `i < tightnessSteps ℓ`, `tightnessColorClique ℓ i` restricted to
`tightnessRemVertices ℓ i` is a maximum clique (`SimpleGraph.IsMaximumClique`). -/
theorem isMaximumClique_tightnessColorClique_induce {ℓ i : ℕ} (hi : i < tightnessSteps ℓ) :
    ((tightnessGraph ℓ).induce (tightnessRemVertices ℓ i)).IsMaximumClique
      ((tightnessColorClique ℓ i).subtype (· ∈ tightnessRemVertices ℓ i)) :=
  isMaximumClique_iff_isClique_and_card_eq.mpr
    ⟨isClique_colorClique_subtype hi,
      (card_colorClique_subtype ℓ i).trans (cliqueNum_induce_tightnessRemVertices hi).symm⟩

/-- After `t = tightnessSteps ℓ` steps, the remaining induced subgraph has clique number `≤ 2`. -/
theorem cliqueNum_induce_tightnessRemVertices_steps_le_two (ℓ : ℕ) :
    ((tightnessGraph ℓ).induce (tightnessRemVertices ℓ (tightnessSteps ℓ))).cliqueNum ≤ 2 :=
  (cliqueNum_induce_tightnessRemVertices_le ℓ (tightnessSteps ℓ)).trans
    (tightnessSteps_le_iff.mp le_rfl)

/-- The clique partition of the remaining induced subgraph at step `t = tightnessSteps ℓ` into
the `ℓ` remaining horizontal row slices `tightnessRemRowClique ℓ r`. -/
def tightnessRemRowPartition (ℓ : ℕ) (hℓ : 3 ≤ ℓ) :
    CliquePartition ((tightnessGraph ℓ).induce (tightnessRemVertices ℓ (tightnessSteps ℓ))) where
  parts := Finset.univ.image (fun r : Fin ℓ ↦
    (tightnessRemRowClique ℓ r).subtype (· ∈ tightnessRemVertices ℓ (tightnessSteps ℓ)))
  nonempty Y hY := by
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hY
    obtain ⟨v, hv⟩ := nonempty_tightnessRemRowClique hℓ r
    exact ⟨⟨v, (mem_tightnessRemRowClique_iff.mp hv).2⟩, Finset.mem_subtype.mpr hv⟩
  pairwiseDisjoint Y₁ h₁ Y₂ h₂ hne := by
    obtain ⟨r₁, _, rfl⟩ := Finset.mem_image.mp h₁; obtain ⟨r₂, _, rfl⟩ := Finset.mem_image.mp h₂
    refine Finset.disjoint_left.mpr fun v hv1 hv2 ↦ hne ?_
    dsimp only [id_eq] at hv1 hv2; rw [Finset.mem_subtype, mem_tightnessRemRowClique_iff] at hv1 hv2
    rw [hv1.1.symm.trans hv2.1]
  biUnion_eq_univ := by
    ext ⟨v, hv⟩; simp only [Finset.mem_univ, iff_true]
    exact Finset.mem_biUnion.mpr ⟨(tightnessRemRowClique ℓ v.1).subtype
      (· ∈ tightnessRemVertices ℓ (tightnessSteps ℓ)),
      Finset.mem_image_of_mem _ (Finset.mem_univ v.1),
      Finset.mem_subtype.mpr (mem_tightnessRemRowClique_iff.mpr ⟨rfl, hv⟩)⟩
  isClique Y hY := by
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hY
    intro u hu v hv hne; rw [Finset.mem_coe, Finset.mem_subtype] at hu hv
    exact isClique_tightnessRemRowClique ℓ r hu hv (fun h ↦ hne (Subtype.ext h))

/-- `tightnessRemRowPartition ℓ hℓ` is an optimal clique partition of the remaining subgraph
at step `t = tightnessSteps ℓ`. -/
theorem isOptimal_tightnessRemRowPartition {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    (tightnessRemRowPartition ℓ hℓ).IsOptimal := by
  let G_t := (tightnessGraph ℓ).induce (tightnessRemVertices ℓ (tightnessSteps ℓ))
  let P_t := tightnessRemRowPartition ℓ hℓ
  rw [CliquePartition.isOptimal_iff]
  refine le_antisymm P_t.edgeCount_le_optCliquePartitionEdges
    ((optCliquePartitionEdges_le_card_edgeFinset G_t).trans (P_t.card_internalEdges ▸ ?_))
  refine Finset.card_le_card fun e he ↦ ?_
  induction e using Sym2.ind with | _ u v =>
  rw [mem_edgeFinset, mem_edgeSet] at he; change (tightnessGraph ℓ).Adj u.val v.val at he
  rw [tightnessGraph_adj, Subtype.val_injective.ne_iff] at he
  have hrow : u.val.1 = v.val.1 := by
    rcases he.2 with h | ⟨i, hi, hui, _⟩
    · exact h
    · have hlt := (mem_tightnessColorClique_iff.mp hui).2
      have hge : tightnessPrefixSum ℓ (tightnessSteps ℓ) ≤ tightnessColMajor u.val := u.2
      have hle := tightnessPrefixSum_mono ℓ (by omega : i + 1 ≤ tightnessSteps ℓ); omega
  rw [P_t.mem_internalEdges_iff]
  exact ⟨he.1, (tightnessRemRowClique ℓ u.val.1).subtype
    (· ∈ tightnessRemVertices ℓ (tightnessSteps ℓ)),
    Finset.mem_image_of_mem _ (Finset.mem_univ u.val.1),
    Finset.mem_subtype.mpr (mem_tightnessRemRowClique_iff.mpr ⟨rfl, u.2⟩),
    Finset.mem_subtype.mpr (mem_tightnessRemRowClique_iff.mpr ⟨hrow.symm, v.2⟩)⟩

private def tightnessStepIso (ℓ i : ℕ) :
    (tightnessGraph ℓ).induce (tightnessRemVertices ℓ (i + 1)) ≃g
      ((tightnessGraph ℓ).induce (tightnessRemVertices ℓ i)).induce
        {u : tightnessRemVertices ℓ i |
          u ∉ (tightnessColorClique ℓ i).subtype (· ∈ tightnessRemVertices ℓ i)} where
  toFun v := ⟨⟨v.1, (tightnessPrefixSum_mono ℓ (Nat.le_succ i)).trans v.2⟩, fun h ↦ by
    have hlt := (mem_tightnessColorClique_iff.mp (Finset.mem_subtype.mp h)).2
    dsimp at hlt; have hge : tightnessPrefixSum ℓ (i + 1) ≤ tightnessColMajor v.1 := v.2; omega⟩
  invFun u := ⟨u.1.1, by
    rw [mem_tightnessRemVertices_iff]
    have hge : tightnessPrefixSum ℓ i ≤ tightnessColMajor u.1.1 := u.1.2
    have hnot : u.1.1 ∉ tightnessColorClique ℓ i := fun h ↦ u.2 (Finset.mem_subtype.mpr h)
    rw [mem_tightnessColorClique_iff] at hnot; omega⟩
  left_inv _ := rfl; right_inv _ := rfl; map_rel_iff' := Iff.rfl

private lemma exists_isGreedyEdmondsPartition_induce {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    ∀ (k i : ℕ), i + k = tightnessSteps ℓ →
      ∃ P : CliquePartition ((tightnessGraph ℓ).induce (tightnessRemVertices ℓ i)),
        IsGreedyEdmondsPartition ((tightnessGraph ℓ).induce (tightnessRemVertices ℓ i)) P ∧
        P.parts.image (Finset.map (Embedding.subtype _)) =
          ((Finset.Ico i (tightnessSteps ℓ)).image (tightnessColorClique ℓ)) ∪
            (Finset.univ.image (tightnessRemRowClique ℓ)) := by
  intro k; induction k with
  | zero =>
    intro i hik; rw [add_zero] at hik; subst hik
    refine ⟨tightnessRemRowPartition ℓ hℓ,
      .base (cliqueNum_induce_tightnessRemVertices_steps_le_two ℓ)
        (isOptimal_tightnessRemRowPartition hℓ), ?_⟩
    dsimp [tightnessRemRowPartition]
    simp only [Finset.Ico_self, Finset.image_empty, Finset.empty_union, Finset.image_image]
    exact Finset.image_congr fun r _ ↦
      Finset.subtype_map_of_mem fun _ hv ↦ (mem_tightnessRemRowClique_iff.mp hv).2
  | succ k ih =>
    intro i hik; have hi : i < tightnessSteps ℓ := by omega
    obtain ⟨P', hP', hP'parts⟩ := ih (i + 1) (by omega)
    have hmax := isMaximumClique_tightnessColorClique_induce hi
    have hω : 3 ≤ ((tightnessGraph ℓ).induce (tightnessRemVertices ℓ i)).cliqueNum := by
      rw [cliqueNum_induce_tightnessRemVertices hi]; exact lt_tightnessSteps_iff.mp hi
    have hne : ((tightnessColorClique ℓ i).subtype (· ∈ tightnessRemVertices ℓ i)).Nonempty := by
      rw [← Finset.card_pos, card_colorClique_subtype]; have := lt_tightnessSteps_iff.mp hi; omega
    have : Nonempty (tightnessRemVertices ℓ i) := ⟨hne.choose⟩
    refine ⟨CliquePartition.cons hmax.isClique (nonempty_of_isMaximumClique hmax)
        (P'.mapIso (tightnessStepIso ℓ i)),
      .step hω hmax (hP'.mapIso (tightnessStepIso ℓ i)), ?_⟩
    change (insert ((tightnessColorClique ℓ i).subtype (· ∈ tightnessRemVertices ℓ i))
      ((P'.parts.image (Finset.map (tightnessStepIso ℓ i).toEmbedding.toEmbedding)).image
        (Finset.map (Embedding.subtype _)))).image (Finset.map (Embedding.subtype _)) = _
    have hCmap : ((tightnessColorClique ℓ i).subtype (· ∈ tightnessRemVertices ℓ i)).map
        (Embedding.subtype _) = tightnessColorClique ℓ i :=
      Finset.subtype_map_of_mem fun _ hv ↦
        mem_tightnessRemVertices_iff.mpr (mem_tightnessColorClique_iff.mp hv).1
    have himg : ((P'.parts.image (Finset.map (tightnessStepIso ℓ i).toEmbedding.toEmbedding)).image
        (Finset.map (Embedding.subtype _))).image (Finset.map (Embedding.subtype _)) =
        P'.parts.image (Finset.map (Embedding.subtype _)) := by
      simp only [Finset.image_image]
      refine Finset.image_congr fun Z _ ↦ ?_; dsimp; rw [Finset.map_map, Finset.map_map]; rfl
    rw [Finset.image_insert, hCmap, himg, hP'parts, ← Finset.insert_union, ← Finset.image_insert,
      show insert i (Finset.Ico (i + 1) (tightnessSteps ℓ)) = Finset.Ico i (tightnessSteps ℓ) by
        ext j; simp only [Finset.mem_insert, Finset.mem_Ico]; omega]

/-- For `3 ≤ ℓ`, `tightnessEdmondsPartition ℓ hℓ` is a valid output of Algorithm 3
(`Greedy Edmonds`, `IsGreedyEdmondsPartition`). -/
theorem isGreedyEdmondsPartition_tightnessEdmondsPartition {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    IsGreedyEdmondsPartition (tightnessGraph ℓ) (tightnessEdmondsPartition ℓ hℓ) := by
  obtain ⟨P₀, hP₀, hP₀parts⟩ :=
    exists_isGreedyEdmondsPartition_induce hℓ (tightnessSteps ℓ) 0 (zero_add _)
  rw [Nat.Ico_zero_eq_range] at hP₀parts
  let e₀ : (tightnessGraph ℓ).induce (tightnessRemVertices ℓ 0) ≃g tightnessGraph ℓ :=
    { toFun := Subtype.val, invFun := fun v ↦ ⟨v, mem_tightnessRemVertices_iff.mpr (by simp)⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
  have heq : P₀.mapIso e₀ = tightnessEdmondsPartition ℓ hℓ := CliquePartition.ext hP₀parts
  exact heq ▸ hP₀.mapIso e₀

end EdmondsPartition

/-! ### Two-sided telescoping polynomial bounds and asymptotic tightness limit -/
section Asymptotics

private lemma two_mul_sum_choose_two_add_prefixSum (ℓ m : ℕ) :
    2 * (∑ i ∈ Finset.range m, (tightnessK ℓ i).choose 2) + tightnessPrefixSum ℓ m =
      ∑ i ∈ Finset.range m, (tightnessK ℓ i) ^ 2 := by
  rw [tightnessPrefixSum_def, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd]
  rcases tightnessK ℓ i with _ | n; · rfl
  · simp [sq]; ring

private lemma tightnessRem_zero_sq_add_sum_tightnessK_sq (ℓ m : ℕ) :
    (tightnessRem ℓ 0) ^ 2 + ∑ i ∈ Finset.range m, (tightnessK ℓ i) ^ 2 =
      (tightnessRem ℓ m) ^ 2 + ∑ i ∈ Finset.range m, 2 * tightnessK ℓ i * tightnessRem ℓ i := by
  induction m with | zero => simp | succ m ih =>
  rw [Finset.sum_range_succ, ← add_assoc, ih, Finset.sum_range_succ]
  have h := (tightnessRem_add_tightnessK ℓ m).symm
  have hstep : (tightnessRem ℓ m) ^ 2 + (tightnessK ℓ m) ^ 2 =
      (tightnessRem ℓ (m + 1)) ^ 2 + 2 * tightnessK ℓ m * tightnessRem ℓ m := by rw [h]; ring
  omega

private lemma sum_tightnessK_sq_le_cube (ℓ m : ℕ) :
    ∑ i ∈ Finset.range m, (tightnessK ℓ i) ^ 2 ≤ ℓ ^ 3 := by
  have h1 : ∑ i ∈ Finset.range m, (tightnessK ℓ i) ^ 2 ≤ ℓ * tightnessPrefixSum ℓ m := by
    rw [tightnessPrefixSum_def, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ by rw [sq]; exact Nat.mul_le_mul_right _ (tightnessK_le ℓ i)
  have h2 := Nat.mul_le_mul_left ℓ (tightnessPrefixSum_le_mul_self ℓ m)
  have h3 : ℓ * (ℓ * ℓ) = ℓ ^ 3 := by ring
  omega

private lemma pow_four_le_four_mul_tightnessEdmondsEdgeCount_add (ℓ : ℕ) :
    ℓ ^ 4 ≤ 4 * ℓ * tightnessEdmondsEdgeCount ℓ + 6 * ℓ ^ 3 := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ; · simp
  let t := tightnessSteps ℓ
  have htele := tightnessRem_zero_sq_add_sum_tightnessK_sq ℓ t
  have hsum_le : ∑ i ∈ Finset.range t, 2 * tightnessK ℓ i * tightnessRem ℓ i ≤
      2 * ℓ * ∑ i ∈ Finset.range t, (tightnessK ℓ i) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1 := Nat.mul_le_mul_left (2 * tightnessK ℓ i) (le_mul_tightnessK hℓ i)
    have h2 : 2 * tightnessK ℓ i * (ℓ * tightnessK ℓ i) = 2 * ℓ * (tightnessK ℓ i) ^ 2 := by ring
    omega
  have hR0 : (tightnessRem ℓ 0) ^ 2 = ℓ ^ 4 := by rw [tightnessRem_zero]; ring
  have hRt1 := Nat.pow_le_pow_left (tightnessRem_tightnessSteps_le ℓ) 2
  have hRt : (tightnessRem ℓ t) ^ 2 ≤ 4 * ℓ ^ 3 := by nlinarith
  have hsq_eq := two_mul_sum_choose_two_add_prefixSum ℓ t
  have hSt1 := Nat.mul_le_mul_left (2 * ℓ) (tightnessPrefixSum_le_mul_self ℓ t)
  have hSt2 : 2 * ℓ * (ℓ * ℓ) = 2 * ℓ ^ 3 := by ring
  have hsq1 : 2 * ℓ * ∑ i ∈ Finset.range t, (tightnessK ℓ i) ^ 2 =
      4 * ℓ * (∑ i ∈ Finset.range t, (tightnessK ℓ i).choose 2) +
        2 * ℓ * tightnessPrefixSum ℓ t := by rw [← hsq_eq]; ring
  have hsq2 : 4 * ℓ * (∑ i ∈ Finset.range t, (tightnessK ℓ i).choose 2) ≤
      4 * ℓ * tightnessEdmondsEdgeCount ℓ :=
    tightnessEdmondsEdgeCount_def ℓ ▸ Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  omega

private lemma four_mul_tightnessEdmondsEdgeCount_le_pow_four_add (ℓ : ℕ) :
    4 * ℓ * tightnessEdmondsEdgeCount ℓ ≤ ℓ ^ 4 + 7 * ℓ ^ 3 := by
  let t := tightnessSteps ℓ
  have htele := tightnessRem_zero_sq_add_sum_tightnessK_sq ℓ t
  have hsum_ge : 2 * ℓ * ∑ i ∈ Finset.range t, (tightnessK ℓ i) ^ 2 ≤
      (∑ i ∈ Finset.range t, 2 * tightnessK ℓ i * tightnessRem ℓ i) +
        2 * ℓ * tightnessPrefixSum ℓ t := by
    rw [tightnessPrefixSum_def, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hKi : ℓ * tightnessK ℓ i ≤ tightnessRem ℓ i + ℓ := by
      have h1 := mul_tightnessNextK_le ℓ (tightnessRem ℓ i); rw [← tightnessK_def] at h1; omega
    have h1 := Nat.mul_le_mul_left (2 * tightnessK ℓ i) hKi
    have h2 : 2 * ℓ * (tightnessK ℓ i) ^ 2 = 2 * tightnessK ℓ i * (ℓ * tightnessK ℓ i) := by ring
    have h3 : 2 * tightnessK ℓ i * (tightnessRem ℓ i + ℓ) =
        2 * tightnessK ℓ i * tightnessRem ℓ i + 2 * ℓ * tightnessK ℓ i := by ring
    omega
  have hR0 : (tightnessRem ℓ 0) ^ 2 = ℓ ^ 4 := by rw [tightnessRem_zero]; ring
  have hsq_cube := sum_tightnessK_sq_le_cube ℓ t
  have hSt1 := Nat.mul_le_mul_left (2 * ℓ) (tightnessPrefixSum_le_mul_self ℓ t)
  have hSt2 : 2 * ℓ * (ℓ * ℓ) = 2 * ℓ ^ 3 := by ring
  have hsq_eq := two_mul_sum_choose_two_add_prefixSum ℓ t
  have hrem_le : ℓ * (ℓ - 1) - tightnessPrefixSum ℓ t ≤ ℓ * ℓ :=
    (Nat.sub_le _ _).trans (Nat.mul_le_mul_left ℓ (Nat.sub_le ℓ 1))
  have h2f : 2 * tightnessEdmondsEdgeCount ℓ ≤
      (∑ i ∈ Finset.range t, (tightnessK ℓ i) ^ 2) + 2 * (ℓ * ℓ) := by
    rw [tightnessEdmondsEdgeCount_def, mul_add]
    exact Nat.add_le_add (hsq_eq ▸ Nat.le_add_right _ _) (Nat.mul_le_mul_left 2 hrem_le)
  have h4f1 := Nat.mul_le_mul_left (2 * ℓ) h2f
  have h4f2 : 4 * ℓ * tightnessEdmondsEdgeCount ℓ =
      2 * ℓ * (2 * tightnessEdmondsEdgeCount ℓ) := by ring
  have h4f3 : 2 * ℓ * ((∑ i ∈ Finset.range t, (tightnessK ℓ i) ^ 2) + 2 * (ℓ * ℓ)) =
      2 * ℓ * (∑ i ∈ Finset.range t, (tightnessK ℓ i) ^ 2) + 4 * ℓ ^ 3 := by ring
  omega

/-- For `1 ≤ ℓ`, `ℓ ^ 3 ≤ 4 * tightnessEdmondsEdgeCount ℓ + 6 * ℓ ^ 2`. -/
theorem cube_le_four_mul_tightnessEdmondsEdgeCount_add {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ℓ ^ 3 ≤ 4 * tightnessEdmondsEdgeCount ℓ + 6 * ℓ ^ 2 := by
  have h1 := pow_four_le_four_mul_tightnessEdmondsEdgeCount_add ℓ
  have h2 : ℓ * ℓ ^ 3 = ℓ ^ 4 := by ring
  have h3 : 4 * ℓ * tightnessEdmondsEdgeCount ℓ + 6 * ℓ ^ 3 =
      ℓ * (4 * tightnessEdmondsEdgeCount ℓ + 6 * ℓ ^ 2) := by ring
  exact Nat.le_of_mul_le_mul_left (by omega) hℓ

/-- For `1 ≤ ℓ`, `4 * tightnessEdmondsEdgeCount ℓ ≤ ℓ ^ 3 + 7 * ℓ ^ 2`. -/
theorem four_mul_tightnessEdmondsEdgeCount_le_cube_add {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    4 * tightnessEdmondsEdgeCount ℓ ≤ ℓ ^ 3 + 7 * ℓ ^ 2 := by
  have h1 := four_mul_tightnessEdmondsEdgeCount_le_pow_four_add ℓ
  have h2 : ℓ * (4 * tightnessEdmondsEdgeCount ℓ) = 4 * ℓ * tightnessEdmondsEdgeCount ℓ := by ring
  have h3 : ℓ ^ 4 + 7 * ℓ ^ 3 = ℓ * (ℓ ^ 3 + 7 * ℓ ^ 2) := by ring
  exact Nat.le_of_mul_le_mul_left (by omega) hℓ

private lemma approx_ratio_bounds_of_twelve_le {ℓ : ℕ} (hℓ : 12 ≤ ℓ) :
    1 - 16 * (ℓ : ℝ)⁻¹ ≤
      (((ℓ.choose 2 : ℝ) + 1) / (2 * (ℓ.choose 2 : ℝ))) *
        (((ℓ * ℓ.choose 2 : ℕ) : ℝ) / (tightnessEdmondsEdgeCount ℓ : ℝ)) ∧
    (((ℓ.choose 2 : ℝ) + 1) / (2 * (ℓ.choose 2 : ℝ))) *
        (((ℓ * ℓ.choose 2 : ℕ) : ℝ) / (tightnessEdmondsEdgeCount ℓ : ℝ)) ≤
      1 + 16 * (ℓ : ℝ)⁻¹ := by
  have hform : (((ℓ.choose 2 : ℝ) + 1) / (2 * (ℓ.choose 2 : ℝ))) *
      (((ℓ * ℓ.choose 2 : ℕ) : ℝ) / (tightnessEdmondsEdgeCount ℓ : ℝ)) =
      ((ℓ : ℝ) * ((ℓ : ℝ) * ((ℓ : ℝ) - 1) + 2)) / (4 * (tightnessEdmondsEdgeCount ℓ : ℝ)) := by
    have hc_ne : (ℓ.choose 2 : ℝ) ≠ 0 :=
      ne_of_gt (Nat.cast_pos.mpr (Nat.choose_pos (by omega : 2 ≤ ℓ)))
    have hnat : 2 * ℓ.choose 2 = ℓ * (ℓ - 1) := by
      rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self ℓ).two_dvd
    have h2c : 2 * (ℓ.choose 2 : ℝ) = (ℓ : ℝ) * ((ℓ : ℝ) - 1) := by
      have hcast : ((2 * ℓ.choose 2 : ℕ) : ℝ) = ((ℓ * (ℓ - 1) : ℕ) : ℝ) := congrArg Nat.cast hnat
      push_cast [Nat.cast_sub (by omega : 1 ≤ ℓ)] at hcast; exact hcast
    push_cast
    calc (((ℓ.choose 2 : ℝ) + 1) / (2 * (ℓ.choose 2 : ℝ))) *
          (((ℓ : ℝ) * (ℓ.choose 2 : ℝ)) / (tightnessEdmondsEdgeCount ℓ : ℝ))
        = ((ℓ : ℝ) * (2 * (ℓ.choose 2 : ℝ) + 2) * (ℓ.choose 2 : ℝ)) /
            ((4 * (tightnessEdmondsEdgeCount ℓ : ℝ)) * (ℓ.choose 2 : ℝ)) := by ring
      _ = ((ℓ : ℝ) * (2 * (ℓ.choose 2 : ℝ) + 2)) / (4 * (tightnessEdmondsEdgeCount ℓ : ℝ)) :=
          mul_div_mul_right _ _ hc_ne
      _ = _ := by rw [h2c]
  rw [hform]
  have hx' : (12 : ℝ) ≤ (ℓ : ℝ) := by simpa using (Nat.cast_le (α := ℝ)).mpr hℓ
  have h1' : (ℓ : ℝ) ^ 3 ≤ 4 * (tightnessEdmondsEdgeCount ℓ : ℝ) + 6 * (ℓ : ℝ) ^ 2 := by
    exact_mod_cast cube_le_four_mul_tightnessEdmondsEdgeCount_add (by omega : 1 ≤ ℓ)
  have h2' : 4 * (tightnessEdmondsEdgeCount ℓ : ℝ) ≤ (ℓ : ℝ) ^ 3 + 7 * (ℓ : ℝ) ^ 2 := by
    exact_mod_cast four_mul_tightnessEdmondsEdgeCount_le_cube_add (by omega : 1 ≤ ℓ)
  set x : ℝ := (ℓ : ℝ); set y : ℝ := (tightnessEdmondsEdgeCount ℓ : ℝ)
  have hx_pos : 0 < x := by linarith
  have hx_ne : x ≠ 0 := ne_of_gt hx_pos
  have h8y : x ^ 3 ≤ 8 * y := by
    have hnonneg : 0 ≤ x ^ 2 * (x - 12) := mul_nonneg (sq_nonneg x) (by linarith); linarith
  have h4y_pos : 0 < 4 * y := by have hx3_pos : 0 < x ^ 3 := pow_pos hx_pos 3; linarith
  have hlow_poly : (x - 16) * (4 * y) ≤ x * (x * (x * (x - 1) + 2)) := by
    have hx2 : 0 ≤ x ^ 2 := sq_nonneg x; nlinarith
  have hhigh_poly : x * (x * (x * (x - 1) + 2)) ≤ (x + 16) * (4 * y) := by
    have hx2 : 0 ≤ x ^ 2 := sq_nonneg x; nlinarith
  have hinv_mul : ∀ c : ℝ, x * ((1 + c * x⁻¹) * (4 * y)) = (x + c) * (4 * y) := fun c ↦ by
    calc x * ((1 + c * x⁻¹) * (4 * y)) = (x + c * (x * x⁻¹)) * (4 * y) := by ring
      _ = (x + c) * (4 * y) := by rw [mul_inv_cancel₀ hx_ne, mul_one]
  have hinv_sub : x * ((1 - 16 * x⁻¹) * (4 * y)) = (x - 16) * (4 * y) := by
    simpa [sub_eq_add_neg] using hinv_mul (-16)
  have hinv_add : x * ((1 + 16 * x⁻¹) * (4 * y)) = (x + 16) * (4 * y) := hinv_mul 16
  exact ⟨(le_div_iff₀ h4y_pos).mpr (le_of_mul_le_mul_left (hinv_sub.symm ▸ hlow_poly) hx_pos),
    (div_le_iff₀ h4y_pos).mpr (le_of_mul_le_mul_left (hinv_add.symm ▸ hhigh_poly) hx_pos)⟩

/-- Asymptotic limit of the greedy-Edmonds edge count formula `f(ℓ)`:
`lim_{ℓ → ∞} ((ℓ.choose 2 + 1) / (2 * ℓ.choose 2)) * ((ℓ * ℓ.choose 2) / f(ℓ)) = 1`. -/
theorem tendsto_tightnessEdmondsEdgeCount_ratio :
    Tendsto (fun ℓ : ℕ ↦ (((ℓ.choose 2 : ℝ) + 1) / (2 * (ℓ.choose 2 : ℝ))) *
      (((ℓ * ℓ.choose 2 : ℕ) : ℝ) / (tightnessEdmondsEdgeCount ℓ : ℝ))) atTop (nhds 1) := by
  have hinv0 : Tendsto (fun ℓ : ℕ ↦ (ℓ : ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun ℓ : ℕ ↦ 16 * (ℓ : ℝ)⁻¹) atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul hinv0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using tendsto_const_nhds.sub hinv) (by simpa using tendsto_const_nhds.add hinv)
    ((eventually_ge_atTop 12).mono fun ℓ hℓ ↦ (approx_ratio_bounds_of_twelve_le hℓ).1)
    ((eventually_ge_atTop 12).mono fun ℓ hℓ ↦ (approx_ratio_bounds_of_twelve_le hℓ).2)

/-- **Asymptotic tightness of the greedy-Edmonds clique partition approximation ratio**:
as `ℓ → ∞`, `(2 - 1 / (ω'(G_ℓ) + 1))⁻¹ * (OPT_CP(G_ℓ) / |E(X_ℓ)|)` converges to `1`. -/
theorem tendsto_tightnessGraph_approx_ratio :
    Tendsto (fun ℓ : ℕ ↦ if hℓ : 3 ≤ ℓ then
      (((ℓ.choose 2 : ℝ) + 1) / (2 * (ℓ.choose 2 : ℝ))) *
        ((optCliquePartitionEdges (tightnessGraph ℓ) : ℝ) /
          ((tightnessEdmondsPartition ℓ hℓ).edgeCount : ℝ))
      else 1) atTop (nhds 1) := by
  refine tendsto_tightnessEdmondsEdgeCount_ratio.congr' ((eventually_ge_atTop 3).mono fun ℓ hℓ ↦ ?_)
  simp only [hℓ, ↓reduceDIte, optCliquePartitionEdges_tightnessGraph hℓ,
    edgeCount_tightnessEdmondsPartition hℓ]

/-- **Existence of the asymptotic tightness graph family** (Theorem 1.4 and Theorem 6.3): for
every `ℓ ≥ 3`, there exist a finite simple graph `G_ℓ` with `ω(G_ℓ) = ℓ` and a `Greedy Edmonds`
clique partition `X_ℓ` such that the normalized approximation ratio converges to `1`. -/
theorem exists_tightness_family :
    ∃ (V : ℕ → Type) (_ : ∀ ℓ, Fintype (V ℓ)) (_ : ∀ ℓ, DecidableEq (V ℓ))
      (G : ∀ ℓ, SimpleGraph (V ℓ)) (X : ∀ ℓ, CliquePartition (G ℓ)),
      (∀ ℓ, 3 ≤ ℓ → (G ℓ).cliqueNum = ℓ ∧ IsGreedyEdmondsPartition (G ℓ) (X ℓ)) ∧
      Tendsto (fun ℓ : ℕ ↦
        (((ℓ.choose 2 : ℝ) + 1) / (2 * (ℓ.choose 2 : ℝ))) *
          ((optCliquePartitionEdges (G ℓ) : ℝ) / ((X ℓ).edgeCount : ℝ)))
        atTop (nhds 1) := by
  refine ⟨fun ℓ ↦ Fin ℓ × Fin ℓ, fun _ ↦ inferInstance, fun _ ↦ inferInstance, tightnessGraph,
    fun ℓ ↦ if hℓ : 3 ≤ ℓ then tightnessEdmondsPartition ℓ hℓ
      else CliquePartition.singletons (tightnessGraph ℓ),
    fun ℓ hℓ ↦ ⟨cliqueNum_tightnessGraph hℓ, by
      simp only [hℓ, ↓reduceDIte]; exact isGreedyEdmondsPartition_tightnessEdmondsPartition hℓ⟩,
    tendsto_tightnessGraph_approx_ratio.congr' ((eventually_ge_atTop 3).mono fun ℓ hℓ ↦ by
      simp only [hℓ, ↓reduceDIte])⟩

end Asymptotics
end Papers.arxiv_2505_00922
