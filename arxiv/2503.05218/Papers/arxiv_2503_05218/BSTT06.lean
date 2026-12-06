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

public import Papers.arxiv_2503_05218.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted Tripartite Triangles (Bondy--Shen--Thomassé--Thomassen 2006)

This module formalizes `Theorem 1.2` (`arxiv.tex:78-80`) and its golden-ratio
bipartite density corollary (`arxiv.tex:82`) from Bondy, Shen, Thomassé, and Thomassen (2006),
as quoted in Mingyang Guo and Klas Markström, *Density conditions for $k$ vertex-disjoint
triangles in tripartite graphs* (`arXiv:2503.05218v1`, DOI `10.1002/jgt.70079`).

## Main results

- `weighted_exists_triangle_of_isWeightedCyclic`: every cyclic weighted tripartite graph contains
  a triangle (`¬ G.CliqueFree 3`).
- `hasDisjointTriangles_one_of_isWeightedCyclic`: equivalent `HasDisjointTriangles G 1` form.
- `exists_triangle_of_bipartiteDensity_gt_golden`: every tripartite graph with nonempty parts and
  `bipartiteDensity G A B C > (√5 - 1) / 2` contains a triangle.
- `tripartite_six_density_three_quarters_has_triangle`: non-vacuity sanity example on a 6-vertex
  3-partite graph.

## Proof overview

Assuming `G.CliqueFree 3`, we iteratively reduce the support of `w` on each part to size at most
`2` by solving a 3-point linear shifting system in `ℝ²` (`exists_shift_coeffs`) that preserves
part-sum `1` and weakly increases both incident weighted densities. For the resulting
`(≤ 2)`-point per-part configuration, vertex-level complementarity (`α(a) * β(a) + γ ≤ 1`) forces
strict anti-monotonicity across both vertices in each part, reducing the configuration to one of
`7` maximal triangle-free `2 × 2 × 2` templates, each of which is shown algebraically to violate
`IsCyclicTriple`.
-/

public section

namespace Papers.arxiv_2503_05218

open Finset

section CyclicAndWeightRotation

private lemma weightedEdgeDensity_nonneg {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (X Y : Finset V) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) :
    0 ≤ weightedEdgeDensity G X Y w := by
  rw [weightedEdgeDensity_def]
  refine Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦ ?_
  split_ifs
  · exact mul_nonneg (hw x) (hw y)
  · exact le_rfl

private lemma isCyclicTriple_rotate_left {α β γ : ℝ} (h : IsCyclicTriple α β γ) :
    IsCyclicTriple γ α β := by
  rw [isCyclicTriple_iff] at h ⊢
  exact ⟨h.2.2, h.1, h.2.1⟩

private lemma isTripartiteWeight_rotate_left {V : Type*} {A B C : Finset V} {w : V → ℝ}
    (hw : IsTripartiteWeight A B C w) :
    IsTripartiteWeight B C A w := by
  rw [isTripartiteWeight_iff] at hw ⊢
  exact ⟨hw.1, hw.2.2.1, hw.2.2.2, hw.2.1⟩

private lemma isWeightedCyclic_rotate_left {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B C : Finset V} {w : V → ℝ} (hcyc : IsWeightedCyclic G A B C w) :
    IsWeightedCyclic G B C A w := by
  rw [isWeightedCyclic_iff] at hcyc ⊢
  rw [weightedEdgeDensity_comm G B A w, weightedEdgeDensity_comm G C A w]
  exact isCyclicTriple_rotate_left hcyc

end CyclicAndWeightRotation

section SupportReduction

private lemma exists_shift_coeffs (x₀ x₁ x₂ y₀ y₁ y₂ : ℝ) :
    ∃ c₀ c₁ c₂ : ℝ,
      c₀ + c₁ + c₂ = 0 ∧
      (c₀ ≠ 0 ∨ c₁ ≠ 0 ∨ c₂ ≠ 0) ∧
      0 ≤ c₀ * x₀ + c₁ * x₁ + c₂ * x₂ ∧
      0 ≤ c₀ * y₀ + c₁ * y₁ + c₂ * y₂ := by
  set dx₁ := x₀ - x₂
  set dy₁ := y₀ - y₂
  set dx₂ := x₁ - x₂
  set dy₂ := y₁ - y₂
  set D := dx₁ * dy₂ - dx₂ * dy₁
  by_cases hDpos : 0 < D
  · refine ⟨dy₂ - dx₂, dx₁ - dy₁, -(dy₂ - dx₂ + (dx₁ - dy₁)), by ring, ?_, ?_, ?_⟩
    · by_contra hzero
      push Not at hzero
      have h1 : dy₂ - dx₂ = 0 := hzero.1
      have h2 : dx₁ - dy₁ = 0 := hzero.2.1
      have hD0 : D = (dy₂ - dx₂) * dx₁ + (dx₁ - dy₁) * dx₂ := by
        dsimp [D, dx₁, dy₁, dx₂, dy₂]; ring
      rw [h1, h2] at hD0
      linarith
    · have hsum : (dy₂ - dx₂) * x₀ + (dx₁ - dy₁) * x₁ +
          (-(dy₂ - dx₂ + (dx₁ - dy₁))) * x₂ = D := by
        dsimp [D, dx₁, dy₁, dx₂, dy₂]; ring
      linarith
    · have hsum : (dy₂ - dx₂) * y₀ + (dx₁ - dy₁) * y₁ +
          (-(dy₂ - dx₂ + (dx₁ - dy₁))) * y₂ = D := by
        dsimp [D, dx₁, dy₁, dx₂, dy₂]; ring
      linarith
  · by_cases hDneg : D < 0
    · refine ⟨-(dy₂ - dx₂), -(dx₁ - dy₁), (dy₂ - dx₂) + (dx₁ - dy₁), by ring, ?_, ?_, ?_⟩
      · by_contra hzero
        push Not at hzero
        have h1 : dy₂ - dx₂ = 0 := by linarith [hzero.1]
        have h2 : dx₁ - dy₁ = 0 := by linarith [hzero.2.1]
        have hD0 : D = (dy₂ - dx₂) * dx₁ + (dx₁ - dy₁) * dx₂ := by
          dsimp [D, dx₁, dy₁, dx₂, dy₂]; ring
        rw [h1, h2] at hD0
        linarith
      · have hsum : -(dy₂ - dx₂) * x₀ + -(dx₁ - dy₁) * x₁ +
            ((dy₂ - dx₂) + (dx₁ - dy₁)) * x₂ = -D := by
          dsimp [D, dx₁, dy₁, dx₂, dy₂]; ring
        linarith
      · have hsum : -(dy₂ - dx₂) * y₀ + -(dx₁ - dy₁) * y₁ +
            ((dy₂ - dx₂) + (dx₁ - dy₁)) * y₂ = -D := by
          dsimp [D, dx₁, dy₁, dx₂, dy₂]; ring
        linarith
    · have hD0 : D = 0 := le_antisymm (not_lt.mp hDpos) (not_lt.mp hDneg)
      by_cases hdx₁ : dx₁ ≠ 0
      · refine ⟨dx₂, -dx₁, dx₁ - dx₂, by ring, Or.inr (Or.inl (neg_ne_zero.mpr hdx₁)), ?_, ?_⟩
        · have : dx₂ * x₀ + -dx₁ * x₁ + (dx₁ - dx₂) * x₂ = 0 := by
            dsimp [dx₁, dx₂]; ring
          linarith
        · have : dx₂ * y₀ + -dx₁ * y₁ + (dx₁ - dx₂) * y₂ = -D := by
            dsimp [D, dx₁, dy₁, dx₂, dy₂]; ring
          linarith
      · have hdx₁0 : dx₁ = 0 := not_ne_iff.mp hdx₁
        by_cases hdy₁ : dy₁ ≠ 0
        · refine ⟨dy₂, -dy₁, dy₁ - dy₂, by ring,
            Or.inr (Or.inl (neg_ne_zero.mpr hdy₁)), ?_, ?_⟩
          · have hmul : dy₂ * x₀ + -dy₁ * x₁ + (dy₁ - dy₂) * x₂ = D := by
              dsimp [D, dx₁, dy₁, dx₂, dy₂]; ring
            linarith
          · have hmul : dy₂ * y₀ + -dy₁ * y₁ + (dy₁ - dy₂) * y₂ = 0 := by
              dsimp [dy₁, dy₂]; ring
            linarith
        · have hdy₁0 : dy₁ = 0 := not_ne_iff.mp hdy₁
          refine ⟨1, 0, -1, by ring, Or.inl one_ne_zero, ?_, ?_⟩
          · have : 1 * x₀ + 0 * x₁ + -1 * x₂ = dx₁ := by dsimp [dx₁]; ring
            linarith
          · have : 1 * y₀ + 0 * y₁ + -1 * y₂ = dy₁ := by dsimp [dy₁]; ring
            linarith

private lemma exists_step_of_shift (w₀ w₁ w₂ c₀ c₁ c₂ : ℝ)
    (hw₀ : 0 < w₀) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (hc_sum : c₀ + c₁ + c₂ = 0) (hc_ne : c₀ ≠ 0 ∨ c₁ ≠ 0 ∨ c₂ ≠ 0) :
    ∃ t : ℝ, 0 < t ∧
      0 ≤ w₀ + t * c₀ ∧ 0 ≤ w₁ + t * c₁ ∧ 0 ≤ w₂ + t * c₂ ∧
      (w₀ + t * c₀ = 0 ∨ w₁ + t * c₁ = 0 ∨ w₂ + t * c₂ = 0) := by
  let wf : Fin 3 → ℝ := ![w₀, w₁, w₂]
  let cf : Fin 3 → ℝ := ![c₀, c₁, c₂]
  let negIdx : Finset (Fin 3) := Finset.univ.filter (fun i ↦ cf i < 0)
  have hneg : negIdx.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hge : ∀ i : Fin 3, 0 ≤ cf i := fun i ↦ by
      by_contra hlt
      have hi : i ∈ negIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ i, not_le.mp hlt⟩
      rw [hempty] at hi
      exact Finset.notMem_empty i hi
    have h0 : 0 ≤ c₀ := hge 0
    have h1 : 0 ≤ c₁ := hge 1
    have h2 : 0 ≤ c₂ := hge 2
    rcases hc_ne with hc | hc | hc
    · exact hc (by linarith)
    · exact hc (by linarith)
    · exact hc (by linarith)
  let ratios : Finset ℝ := negIdx.image (fun i ↦ wf i / (-cf i))
  have hrat : ratios.Nonempty := Finset.image_nonempty.mpr hneg
  let t : ℝ := ratios.min' hrat
  have ht_mem : t ∈ ratios := Finset.min'_mem ratios hrat
  have hwf_pos : ∀ i : Fin 3, 0 < wf i := fun i ↦ by fin_cases i <;> assumption
  have ht_pos : 0 < t := by
    rcases Finset.mem_image.mp ht_mem with ⟨i, hi, hit⟩
    have hci : cf i < 0 := (Finset.mem_filter.mp hi).2
    rw [← hit]
    exact div_pos (hwf_pos i) (neg_pos.mpr hci)
  have hnonneg : ∀ i : Fin 3, 0 ≤ wf i + t * cf i := fun i ↦ by
    by_cases hci : cf i < 0
    · have hi : i ∈ negIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hci⟩
      have hle : t ≤ wf i / (-cf i) :=
        Finset.min'_le ratios _ (Finset.mem_image_of_mem _ hi)
      have hneg_ci : 0 < -cf i := neg_pos.mpr hci
      have hmul : t * (-cf i) ≤ wf i := (le_div_iff₀ hneg_ci).mp hle
      linarith
    · have hge : 0 ≤ cf i := not_lt.mp hci
      nlinarith only [hwf_pos i, hge, ht_pos]
  have hzero : ∃ i : Fin 3, wf i + t * cf i = 0 := by
    rcases Finset.mem_image.mp ht_mem with ⟨i, hi, hit⟩
    have hci : cf i < 0 := (Finset.mem_filter.mp hi).2
    refine ⟨i, ?_⟩
    rw [← hit]
    have hne : cf i ≠ 0 := hci.ne
    field_simp [hne]
    ring
  refine ⟨t, ht_pos, hnonneg 0, hnonneg 1, hnonneg 2, ?_⟩
  rcases hzero with ⟨i, hi⟩
  fin_cases i
  · exact Or.inl hi
  · exact Or.inr (Or.inl hi)
  · exact Or.inr (Or.inr hi)

private lemma three_distinct_of_three_le_card {V : Type*} {S : Finset V}
    (hS : 3 ≤ S.card) :
    ∃ a₀ a₁ a₂ : V, a₀ ∈ S ∧ a₁ ∈ S ∧ a₂ ∈ S ∧ a₀ ≠ a₁ ∧ a₀ ≠ a₂ ∧ a₁ ≠ a₂ := by
  classical
  obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have hc1 : 0 < (S.erase a₀).card := by rw [Finset.card_erase_of_mem ha₀]; omega
  obtain ⟨a₁, ha₁⟩ := Finset.card_pos.mp hc1
  have hc2 : 0 < ((S.erase a₀).erase a₁).card := by
    rw [Finset.card_erase_of_mem ha₁, Finset.card_erase_of_mem ha₀]; omega
  obtain ⟨a₂, ha₂⟩ := Finset.card_pos.mp hc2
  have ha₁S : a₁ ∈ S := (Finset.mem_erase.mp ha₁).2
  have h01 : a₀ ≠ a₁ := (Finset.mem_erase.mp ha₁).1.symm
  have ha₂1 : a₂ ∈ S.erase a₀ := (Finset.mem_erase.mp ha₂).2
  have h12 : a₁ ≠ a₂ := (Finset.mem_erase.mp ha₂).1.symm
  have ha₂S : a₂ ∈ S := (Finset.mem_erase.mp ha₂1).2
  have h02 : a₀ ≠ a₂ := (Finset.mem_erase.mp ha₂1).1.symm
  exact ⟨a₀, a₁, a₂, ha₀, ha₁S, ha₂S, h01, h02, h12⟩

private lemma weightedEdgeDensity_eq_sum_left {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) (w : V → ℝ) :
    weightedEdgeDensity G A B w =
      ∑ a ∈ A, w a * (∑ b ∈ B, if G.Adj a b then w b else 0) := by
  rw [weightedEdgeDensity_def]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  split_ifs <;> ring

private lemma exists_weight_card_le_two_left_aux {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B C : Finset V} (hG : G.IsTripartiteWith A B C) :
    ∀ n : ℕ, ∀ w : V → ℝ, (A.filter (fun a ↦ w a ≠ 0)).card ≤ n →
      IsTripartiteWeight A B C w → IsWeightedCyclic G A B C w →
      ∃ w' : V → ℝ, IsTripartiteWeight A B C w' ∧ IsWeightedCyclic G A B C w' ∧
        (A.filter (fun a ↦ w' a ≠ 0)).card ≤ 2 ∧ (∀ v ∉ A, w' v = w v) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w hn hw hcyc
    by_cases hle2 : (A.filter (fun a ↦ w a ≠ 0)).card ≤ 2
    · exact ⟨w, hw, hcyc, hle2, fun _ _ ↦ rfl⟩
    · have hge3 : 3 ≤ (A.filter (fun a ↦ w a ≠ 0)).card := by omega
      let S := A.filter (fun a ↦ w a ≠ 0)
      obtain ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, h01, h02, h12⟩ :=
        three_distinct_of_three_le_card hge3
      have ha₀A : a₀ ∈ A := (Finset.mem_filter.mp ha₀).1
      have ha₁A : a₁ ∈ A := (Finset.mem_filter.mp ha₁).1
      have ha₂A : a₂ ∈ A := (Finset.mem_filter.mp ha₂).1
      have hw' := (isTripartiteWeight_iff A B C w).mp hw
      have hpos₀ : 0 < w a₀ :=
        lt_of_le_of_ne (hw'.1 a₀).1 (Finset.mem_filter.mp ha₀).2.symm
      have hpos₁ : 0 < w a₁ :=
        lt_of_le_of_ne (hw'.1 a₁).1 (Finset.mem_filter.mp ha₁).2.symm
      have hpos₂ : 0 < w a₂ :=
        lt_of_le_of_ne (hw'.1 a₂).1 (Finset.mem_filter.mp ha₂).2.symm
      let αPt : V → ℝ := fun a ↦ ∑ b ∈ B, if G.Adj a b then w b else 0
      let βPt : V → ℝ := fun a ↦ ∑ c ∈ C, if G.Adj a c then w c else 0
      obtain ⟨c₀, c₁, c₂, hcsum, hcne, hcα, hcβ⟩ :=
        exists_shift_coeffs (αPt a₀) (αPt a₁) (αPt a₂) (βPt a₀) (βPt a₁) (βPt a₂)
      obtain ⟨t, ht, hnw₀, hnw₁, hnw₂, hzero⟩ :=
        exists_step_of_shift (w a₀) (w a₁) (w a₂) c₀ c₁ c₂ hpos₀ hpos₁ hpos₂ hcsum hcne
      let w₁ : V → ℝ := fun v ↦
        if v = a₀ then w a₀ + t * c₀
        else if v = a₁ then w a₁ + t * c₁
        else if v = a₂ then w a₂ + t * c₂
        else w v
      have hw₁_eq_outside : ∀ v ∉ A, w₁ v = w v := fun v hvA ↦ by
        dsimp [w₁]
        have hv0 : v ≠ a₀ := fun heq ↦ hvA (heq ▸ ha₀A)
        have hv1 : v ≠ a₁ := fun heq ↦ hvA (heq ▸ ha₁A)
        have hv2 : v ≠ a₂ := fun heq ↦ hvA (heq ▸ ha₂A)
        simp [hv0, hv1, hv2]
      have hw₁_a₀ : w₁ a₀ = w a₀ + t * c₀ := by simp [w₁]
      have hw₁_a₁ : w₁ a₁ = w a₁ + t * c₁ := by simp [w₁, h01.symm]
      have hw₁_a₂ : w₁ a₂ = w a₂ + t * c₂ := by simp [w₁, h02.symm, h12.symm]
      have hw₁_nonneg : ∀ v, 0 ≤ w₁ v := fun v ↦ by
        dsimp [w₁]
        split_ifs
        · exact hnw₀
        · exact hnw₁
        · exact hnw₂
        · exact (hw'.1 v).1
      have hw₁_sumA : ∑ a ∈ A, w₁ a = 1 := by
        have hdiff : ∑ a ∈ A, (w₁ a - w a) = t * (c₀ + c₁ + c₂) := by
          have hsub : ∀ a ∈ A, w₁ a - w a =
              (if a = a₀ then t * c₀ else 0) +
              (if a = a₁ then t * c₁ else 0) +
              (if a = a₂ then t * c₂ else 0) := fun a _ ↦ by
            dsimp [w₁]
            by_cases e0 : a = a₀
            · subst e0; simp [h01, h02]
            · by_cases e1 : a = a₁
              · subst e1; simp [e0, h12]
              · by_cases e2 : a = a₂
                · subst e2; simp [e0, e1]
                · simp [e0, e1, e2]
          rw [Finset.sum_congr rfl hsub, Finset.sum_add_distrib, Finset.sum_add_distrib]
          simp only [Finset.sum_ite_eq', ha₀A, ha₁A, ha₂A, ↓reduceIte]
          ring
        rw [Finset.sum_sub_distrib, hcsum, mul_zero, sub_eq_zero] at hdiff
        linarith [hw'.2.1]
      have hpart := (SimpleGraph.isTripartiteWith_iff G A B C).mp hG
      have hAB : Disjoint A B := hpart.1
      have hAC : Disjoint A C := hpart.2.1
      have hw₁_sumB : ∑ b ∈ B, w₁ b = 1 := by
        have hcongr : ∑ b ∈ B, w₁ b = ∑ b ∈ B, w b :=
          Finset.sum_congr rfl fun b hb ↦ hw₁_eq_outside b (Finset.disjoint_right.mp hAB hb)
        linarith [hw'.2.2.1]
      have hw₁_sumC : ∑ c ∈ C, w₁ c = 1 := by
        have hcongr : ∑ c ∈ C, w₁ c = ∑ c ∈ C, w c :=
          Finset.sum_congr rfl fun c hc ↦ hw₁_eq_outside c (Finset.disjoint_right.mp hAC hc)
        linarith [hw'.2.2.2]
      have hw₁_le_one : ∀ v, w₁ v ≤ 1 := fun v ↦ by
        by_cases hvA : v ∈ A
        · rw [← hw₁_sumA]
          exact Finset.single_le_sum (fun a _ ↦ hw₁_nonneg a) hvA
        · rw [hw₁_eq_outside v hvA]
          exact (hw'.1 v).2
      have hw₁_valid : IsTripartiteWeight A B C w₁ := by
        rw [isTripartiteWeight_iff]
        exact ⟨fun v ↦ ⟨hw₁_nonneg v, hw₁_le_one v⟩, hw₁_sumA, hw₁_sumB, hw₁_sumC⟩
      have hdAB : weightedEdgeDensity G A B w ≤ weightedEdgeDensity G A B w₁ := by
        rw [weightedEdgeDensity_eq_sum_left, weightedEdgeDensity_eq_sum_left]
        have hptB : ∀ a ∈ A, (∑ b ∈ B, if G.Adj a b then w₁ b else 0) = αPt a := fun a _ ↦
          Finset.sum_congr rfl fun b hb ↦ by
            rw [hw₁_eq_outside b (Finset.disjoint_right.mp hAB hb)]
        have hw1_eq : (∑ a ∈ A, w₁ a * (∑ b ∈ B, if G.Adj a b then w₁ b else 0)) =
            ∑ a ∈ A, w₁ a * αPt a :=
          Finset.sum_congr rfl fun a ha ↦ by rw [hptB a ha]
        rw [hw1_eq]
        have hdiff : ∑ a ∈ A, (w₁ a * αPt a - w a * αPt a) =
            t * (c₀ * αPt a₀ + c₁ * αPt a₁ + c₂ * αPt a₂) := by
          have hsub : ∀ a ∈ A, w₁ a * αPt a - w a * αPt a =
              (if a = a₀ then t * c₀ * αPt a₀ else 0) +
              (if a = a₁ then t * c₁ * αPt a₁ else 0) +
              (if a = a₂ then t * c₂ * αPt a₂ else 0) := fun a _ ↦ by
            dsimp [w₁]
            by_cases e0 : a = a₀
            · subst e0; simp [h01, h02]; ring
            · by_cases e1 : a = a₁
              · subst e1; simp [e0, h12]; ring
              · by_cases e2 : a = a₂
                · subst e2; simp [e0, e1]; ring
                · simp [e0, e1, e2]
          rw [Finset.sum_congr rfl hsub, Finset.sum_add_distrib, Finset.sum_add_distrib]
          simp only [Finset.sum_ite_eq', ha₀A, ha₁A, ha₂A, ↓reduceIte]
          ring
        rw [Finset.sum_sub_distrib] at hdiff
        have hnonneg_t : 0 ≤ t * (c₀ * αPt a₀ + c₁ * αPt a₁ + c₂ * αPt a₂) :=
          mul_nonneg ht.le hcα
        linarith
      have hdAC : weightedEdgeDensity G A C w ≤ weightedEdgeDensity G A C w₁ := by
        rw [weightedEdgeDensity_eq_sum_left, weightedEdgeDensity_eq_sum_left]
        have hptC : ∀ a ∈ A, (∑ c ∈ C, if G.Adj a c then w₁ c else 0) = βPt a := fun a _ ↦
          Finset.sum_congr rfl fun c hc ↦ by
            rw [hw₁_eq_outside c (Finset.disjoint_right.mp hAC hc)]
        have hw1_eq : (∑ a ∈ A, w₁ a * (∑ c ∈ C, if G.Adj a c then w₁ c else 0)) =
            ∑ a ∈ A, w₁ a * βPt a :=
          Finset.sum_congr rfl fun a ha ↦ by rw [hptC a ha]
        rw [hw1_eq]
        have hdiff : ∑ a ∈ A, (w₁ a * βPt a - w a * βPt a) =
            t * (c₀ * βPt a₀ + c₁ * βPt a₁ + c₂ * βPt a₂) := by
          have hsub : ∀ a ∈ A, w₁ a * βPt a - w a * βPt a =
              (if a = a₀ then t * c₀ * βPt a₀ else 0) +
              (if a = a₁ then t * c₁ * βPt a₁ else 0) +
              (if a = a₂ then t * c₂ * βPt a₂ else 0) := fun a _ ↦ by
            dsimp [w₁]
            by_cases e0 : a = a₀
            · subst e0; simp [h01, h02]; ring
            · by_cases e1 : a = a₁
              · subst e1; simp [e0, h12]; ring
              · by_cases e2 : a = a₂
                · subst e2; simp [e0, e1]; ring
                · simp [e0, e1, e2]
          rw [Finset.sum_congr rfl hsub, Finset.sum_add_distrib, Finset.sum_add_distrib]
          simp only [Finset.sum_ite_eq', ha₀A, ha₁A, ha₂A, ↓reduceIte]
          ring
        rw [Finset.sum_sub_distrib] at hdiff
        have hnonneg_t : 0 ≤ t * (c₀ * βPt a₀ + c₁ * βPt a₁ + c₂ * βPt a₂) :=
          mul_nonneg ht.le hcβ
        linarith
      have hdBC : weightedEdgeDensity G B C w = weightedEdgeDensity G B C w₁ := by
        rw [weightedEdgeDensity_def, weightedEdgeDensity_def]
        refine Finset.sum_congr rfl fun b hb ↦ Finset.sum_congr rfl fun c hc ↦ ?_
        rw [hw₁_eq_outside b (Finset.disjoint_right.mp hAB hb),
          hw₁_eq_outside c (Finset.disjoint_right.mp hAC hc)]
      have hcyc₁ : IsWeightedCyclic G A B C w₁ := by
        rw [isWeightedCyclic_iff] at hcyc ⊢
        exact hcyc.mono (weightedEdgeDensity_nonneg G A B fun v ↦ (hw'.1 v).1)
          (weightedEdgeDensity_nonneg G A C fun v ↦ (hw'.1 v).1)
          (weightedEdgeDensity_nonneg G B C fun v ↦ (hw'.1 v).1)
          hdAB hdAC hdBC.le
      have hssub : A.filter (fun a ↦ w₁ a ≠ 0) ⊂ A.filter (fun a ↦ w a ≠ 0) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun a ha ↦ ?_, ?_⟩
        · rcases Finset.mem_filter.mp ha with ⟨haA, hwa⟩
          refine Finset.mem_filter.mpr ⟨haA, ?_⟩
          by_contra hwz
          by_cases e0 : a = a₀
          · exact hpos₀.ne' (e0 ▸ hwz)
          · by_cases e1 : a = a₁
            · exact hpos₁.ne' (e1 ▸ hwz)
            · by_cases e2 : a = a₂
              · exact hpos₂.ne' (e2 ▸ hwz)
              · apply hwa
                dsimp [w₁]
                simp [e0, e1, e2, hwz]
        · intro heq
          rcases hzero with hzi | hzi | hzi
          · have hmem : a₀ ∈ A.filter (fun a ↦ w₁ a ≠ 0) := heq.symm ▸ ha₀
            exact (Finset.mem_filter.mp hmem).2 (hw₁_a₀.trans hzi)
          · have hmem : a₁ ∈ A.filter (fun a ↦ w₁ a ≠ 0) := heq.symm ▸ ha₁
            exact (Finset.mem_filter.mp hmem).2 (hw₁_a₁.trans hzi)
          · have hmem : a₂ ∈ A.filter (fun a ↦ w₁ a ≠ 0) := heq.symm ▸ ha₂
            exact (Finset.mem_filter.mp hmem).2 (hw₁_a₂.trans hzi)
      have hlt : (A.filter (fun a ↦ w₁ a ≠ 0)).card < S.card :=
        Finset.card_lt_card hssub
      obtain ⟨w₂, hw₂_valid, hw₂_cyc, hw₂_card, hw₂_out⟩ :=
        ih (A.filter (fun a ↦ w₁ a ≠ 0)).card (lt_of_lt_of_le hlt hn) w₁ le_rfl hw₁_valid hcyc₁
      exact ⟨w₂, hw₂_valid, hw₂_cyc, hw₂_card,
        fun v hv ↦ (hw₂_out v hv).trans (hw₁_eq_outside v hv)⟩

private lemma exists_weight_card_le_two_all {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B C : Finset V} (hG : G.IsTripartiteWith A B C)
    {w : V → ℝ} (hw : IsTripartiteWeight A B C w) (hcyc : IsWeightedCyclic G A B C w) :
    ∃ w' : V → ℝ, IsTripartiteWeight A B C w' ∧ IsWeightedCyclic G A B C w' ∧
      (A.filter (fun a ↦ w' a ≠ 0)).card ≤ 2 ∧
      (B.filter (fun b ↦ w' b ≠ 0)).card ≤ 2 ∧
      (C.filter (fun c ↦ w' c ≠ 0)).card ≤ 2 := by
  have hpart := (SimpleGraph.isTripartiteWith_iff G A B C).mp hG
  have hAB : Disjoint A B := hpart.1
  have hAC : Disjoint A C := hpart.2.1
  have hBC : Disjoint B C := hpart.2.2.1
  obtain ⟨w₁, hw₁, hcyc₁, hcA₁, _⟩ :=
    exists_weight_card_le_two_left_aux G hG _ w le_rfl hw hcyc
  obtain ⟨w₂, hw₂_rot, hcyc₂_rot, hcB₂, houtB⟩ :=
    exists_weight_card_le_two_left_aux G hG.rotate_left _ w₁ le_rfl
      (isTripartiteWeight_rotate_left hw₁) (isWeightedCyclic_rotate_left G hcyc₁)
  have hw₂ := isTripartiteWeight_rotate_left (isTripartiteWeight_rotate_left hw₂_rot)
  have hcyc₂ := isWeightedCyclic_rotate_left G (isWeightedCyclic_rotate_left G hcyc₂_rot)
  have hcA₂ : (A.filter (fun a ↦ w₂ a ≠ 0)).card ≤ 2 := by
    have hfilt : A.filter (fun a ↦ w₂ a ≠ 0) = A.filter (fun a ↦ w₁ a ≠ 0) :=
      Finset.filter_congr fun a ha ↦ by
        rw [houtB a (Finset.disjoint_left.mp hAB ha)]
    rwa [hfilt]
  obtain ⟨w₃, hw₃_rot, hcyc₃_rot, hcC₃, houtC⟩ :=
    exists_weight_card_le_two_left_aux G hG.rotate_right _ w₂ le_rfl
      (isTripartiteWeight_rotate_left (isTripartiteWeight_rotate_left hw₂))
      (isWeightedCyclic_rotate_left G (isWeightedCyclic_rotate_left G hcyc₂))
  have hw₃ := isTripartiteWeight_rotate_left hw₃_rot
  have hcyc₃ := isWeightedCyclic_rotate_left G hcyc₃_rot
  have hcA₃ : (A.filter (fun a ↦ w₃ a ≠ 0)).card ≤ 2 := by
    have hfilt : A.filter (fun a ↦ w₃ a ≠ 0) = A.filter (fun a ↦ w₂ a ≠ 0) :=
      Finset.filter_congr fun a ha ↦ by
        rw [houtC a (Finset.disjoint_left.mp hAC ha)]
    rwa [hfilt]
  have hcB₃ : (B.filter (fun b ↦ w₃ b ≠ 0)).card ≤ 2 := by
    have hfilt : B.filter (fun b ↦ w₃ b ≠ 0) = B.filter (fun b ↦ w₂ b ≠ 0) :=
      Finset.filter_congr fun b hb ↦ by
        rw [houtC b (Finset.disjoint_left.mp hBC hb)]
    rwa [hfilt]
  exact ⟨w₃, hw₃, hcyc₃, hcA₃, hcB₃, hcC₃⟩

end SupportReduction

section TwoByTwoByTwo

private lemma exists_two_rep_of_card_le_two {V : Type*} {X : Finset V}
    {w : V → ℝ} (hw0 : ∀ v, 0 ≤ w v) (hwsum : ∑ x ∈ X, w x = 1)
    (hcard : (X.filter (fun x ↦ w x ≠ 0)).card ≤ 2) :
    ∃ (x : Fin 2 → V) (p : ℝ),
      (∀ i, x i ∈ X) ∧ (0 ≤ p ∧ p ≤ 1) ∧
      (∀ f : V → ℝ, ∑ v ∈ X, w v * f v = p * f (x 0) + (1 - p) * f (x 1)) := by
  classical
  let S := X.filter (fun v ↦ w v ≠ 0)
  have hSsum : ∀ g : V → ℝ, ∑ v ∈ X, w v * g v = ∑ v ∈ S, w v * g v := fun g ↦ by
    rw [← Finset.sum_filter_add_sum_filter_not X (fun v ↦ w v ≠ 0)]
    have hzero : ∑ v ∈ X.filter (fun v ↦ ¬ w v ≠ 0), w v * g v = 0 :=
      Finset.sum_eq_zero fun v hv ↦ by
        have hv0 : w v = 0 := not_ne_iff.mp (Finset.mem_filter.mp hv).2
        rw [hv0, zero_mul]
    rw [hzero, add_zero]
  have hS_ne : S.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have h1 := hSsum (fun _ ↦ 1)
    simp only [mul_one, hwsum, hempty, Finset.sum_empty] at h1
    linarith
  have hpos : 0 < S.card := hS_ne.card_pos
  have hcardS : S.card ≤ 2 := hcard
  rcases Nat.lt_or_eq_of_le hcardS with hlt2 | heq2
  · have heq1 : S.card = 1 := by omega
    obtain ⟨x₀, hS1⟩ := Finset.card_eq_one.mp heq1
    have hx₀ : x₀ ∈ X := (Finset.mem_filter.mp (hS1 ▸ Finset.mem_singleton_self x₀)).1
    have hw_x₀ : w x₀ = 1 := by
      have h1 := hSsum (fun _ ↦ 1)
      simp only [mul_one] at h1
      rw [hwsum, hS1, Finset.sum_singleton] at h1
      exact h1.symm
    refine ⟨fun _ ↦ x₀, 1, fun _ ↦ hx₀, ⟨zero_le_one, le_rfl⟩, fun f ↦ ?_⟩
    rw [hSsum f, hS1, Finset.sum_singleton, hw_x₀]
    ring
  · obtain ⟨x₀, x₁, hne, hS2⟩ := Finset.card_eq_two.mp heq2
    have hx₀ : x₀ ∈ X := (Finset.mem_filter.mp (hS2 ▸ Finset.mem_insert_self x₀ {x₁})).1
    have hx₁ : x₁ ∈ X :=
      (Finset.mem_filter.mp (hS2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self x₁))).1
    have hw_pair : w x₀ + w x₁ = 1 := by
      have h1 := hSsum (fun _ ↦ 1)
      simp only [mul_one] at h1
      rw [hwsum, hS2, Finset.sum_pair hne] at h1
      exact h1.symm
    refine ⟨fun i ↦ if i = 0 then x₀ else x₁, w x₀, fun i ↦ by fin_cases i <;> assumption,
      ⟨hw0 x₀, by linarith [hw0 x₁]⟩, fun f ↦ ?_⟩
    rw [hSsum f, hS2, Finset.sum_pair hne]
    simp only [↓reduceIte, Fin.isValue, one_ne_zero]
    have h1p : 1 - w x₀ = w x₁ := by linarith
    rw [h1p]

private def matDens (M : Fin 2 → Fin 2 → Bool) (x y : ℝ) : ℝ :=
  x * (y * (if M 0 0 then 1 else 0) + (1 - y) * (if M 0 1 then 1 else 0)) +
    (1 - x) * (y * (if M 1 0 then 1 else 0) + (1 - y) * (if M 1 1 then 1 else 0))

private lemma matDens_mono {M₁ M₂ : Fin 2 → Fin 2 → Bool}
    (hle : ∀ i j, M₁ i j = true → M₂ i j = true) {x y : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    matDens M₁ x y ≤ matDens M₂ x y := by
  have hcell : ∀ i j : Fin 2,
      (if M₁ i j then (1 : ℝ) else 0) ≤ (if M₂ i j then 1 else 0) := fun i j ↦ by
    cases h1 : M₁ i j
    · cases M₂ i j <;> norm_num
    · have h2 := hle i j h1; simp [h2]
  have h00 := hcell 0 0
  have h01 := hcell 0 1
  have h10 := hcell 1 0
  have h11 := hcell 1 1
  have h1x : 0 ≤ 1 - x := by linarith
  have h1y : 0 ≤ 1 - y := by linarith
  have hxy : 0 ≤ x * y := mul_nonneg hx0 hy0
  have hx1y : 0 ≤ x * (1 - y) := mul_nonneg hx0 h1y
  have h1xy : 0 ≤ (1 - x) * y := mul_nonneg h1x hy0
  have h1x1y : 0 ≤ (1 - x) * (1 - y) := mul_nonneg h1x h1y
  have hid : matDens M₂ x y - matDens M₁ x y =
      x * y * ((if M₂ 0 0 then 1 else 0) - (if M₁ 0 0 then 1 else 0)) +
      x * (1 - y) * ((if M₂ 0 1 then 1 else 0) - (if M₁ 0 1 then 1 else 0)) +
      (1 - x) * y * ((if M₂ 1 0 then 1 else 0) - (if M₁ 1 0 then 1 else 0)) +
      (1 - x) * (1 - y) * ((if M₂ 1 1 then 1 else 0) - (if M₁ 1 1 then 1 else 0)) := by
    dsimp [matDens]; ring
  nlinarith only [hid, h00, h01, h10, h11, hxy, hx1y, h1xy, h1x1y]

private lemma matDens_transpose (M : Fin 2 → Fin 2 → Bool) (x y : ℝ) :
    matDens (fun j i ↦ M i j) y x = matDens M x y := by
  dsimp [matDens]
  ring

private lemma matDens_flipRow (M : Fin 2 → Fin 2 → Bool) (x y : ℝ) :
    matDens (fun i j ↦ M (1 - i) j) (1 - x) y = matDens M x y := by
  dsimp [matDens]
  ring

private lemma matDens_flipCol (M : Fin 2 → Fin 2 → Bool) (x y : ℝ) :
    matDens (fun i j ↦ M i (1 - j)) x (1 - y) = matDens M x y := by
  dsimp [matDens]
  ring

private def rowWeight (M : Fin 2 → Fin 2 → Bool) (y : ℝ) (i : Fin 2) : ℝ :=
  y * (if M i 0 then 1 else 0) + (1 - y) * (if M i 1 then 1 else 0)

private lemma rowWeight_flipRow (M : Fin 2 → Fin 2 → Bool) (y : ℝ) (i : Fin 2) :
    rowWeight (fun a b ↦ M (1 - a) b) y i = rowWeight M y (1 - i) := rfl

private lemma rowWeight_flipCol (M : Fin 2 → Fin 2 → Bool) (y : ℝ) (i : Fin 2) :
    rowWeight (fun a b ↦ M a (1 - b)) (1 - y) i = rowWeight M y i := by
  dsimp [rowWeight]
  ring

private lemma row_prod_add_matDens_le_one (Mab Mac Mbc : Fin 2 → Fin 2 → Bool)
    (htf : ∀ i j k : Fin 2, ¬ (Mab i j = true ∧ Mac i k = true ∧ Mbc j k = true))
    {q r : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (i : Fin 2) :
    rowWeight Mab q i * rowWeight Mac r i + matDens Mbc q r ≤ 1 := by
  have hcell : ∀ j k : Fin 2,
      (if Mab i j then (1 : ℝ) else 0) * (if Mac i k then 1 else 0) +
        (if Mbc j k then 1 else 0) ≤ 1 := fun j k ↦ by
    by_cases hij : Mab i j <;> by_cases hik : Mac i k <;> by_cases hjk : Mbc j k
    · exact absurd ⟨hij, hik, hjk⟩ (htf i j k)
    all_goals simp [hij, hik, hjk]
  have hid : 1 - (rowWeight Mab q i * rowWeight Mac r i + matDens Mbc q r) =
      q * r * (1 - (if Mab i 0 then 1 else 0) * (if Mac i 0 then 1 else 0) -
        (if Mbc 0 0 then 1 else 0)) +
      q * (1 - r) * (1 - (if Mab i 0 then 1 else 0) * (if Mac i 1 then 1 else 0) -
        (if Mbc 0 1 then 1 else 0)) +
      (1 - q) * r * (1 - (if Mab i 1 then 1 else 0) * (if Mac i 0 then 1 else 0) -
        (if Mbc 1 0 then 1 else 0)) +
      (1 - q) * (1 - r) * (1 - (if Mab i 1 then 1 else 0) * (if Mac i 1 then 1 else 0) -
        (if Mbc 1 1 then 1 else 0)) := by
    dsimp [rowWeight, matDens]
    ring
  have h00 : 0 ≤ 1 - (if Mab i 0 then (1 : ℝ) else 0) * (if Mac i 0 then 1 else 0) -
      (if Mbc 0 0 then 1 else 0) := by linarith [hcell 0 0]
  have h01 : 0 ≤ 1 - (if Mab i 0 then (1 : ℝ) else 0) * (if Mac i 1 then 1 else 0) -
      (if Mbc 0 1 then 1 else 0) := by linarith [hcell 0 1]
  have h10 : 0 ≤ 1 - (if Mab i 1 then (1 : ℝ) else 0) * (if Mac i 0 then 1 else 0) -
      (if Mbc 1 0 then 1 else 0) := by linarith [hcell 1 0]
  have h11 : 0 ≤ 1 - (if Mab i 1 then (1 : ℝ) else 0) * (if Mac i 1 then 1 else 0) -
      (if Mbc 1 1 then 1 else 0) := by linarith [hcell 1 1]
  have h1q : 0 ≤ 1 - q := by linarith
  have h1r : 0 ≤ 1 - r := by linarith
  have hqr : 0 ≤ q * r := mul_nonneg hq0 hr0
  have hq1r : 0 ≤ q * (1 - r) := mul_nonneg hq0 h1r
  have h1qr : 0 ≤ (1 - q) * r := mul_nonneg h1q hr0
  have h1q1r : 0 ≤ (1 - q) * (1 - r) := mul_nonneg h1q h1r
  nlinarith only [hid, h00, h01, h10, h11, hqr, hq1r, h1qr, h1q1r]

private lemma strict_antimono_of_cyclic (Mab Mac Mbc : Fin 2 → Fin 2 → Bool)
    (htf : ∀ i j k : Fin 2, ¬ (Mab i j = true ∧ Mac i k = true ∧ Mbc j k = true))
    {p q r : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hgt : 1 < matDens Mab p q * matDens Mac p r + matDens Mbc q r) :
    (rowWeight Mab q 0 - rowWeight Mab q 1) * (rowWeight Mac r 0 - rowWeight Mac r 1) < 0 := by
  have hb0 := row_prod_add_matDens_le_one Mab Mac Mbc htf hq0 hq1 hr0 hr1 0
  have hb1 := row_prod_add_matDens_le_one Mab Mac Mbc htf hq0 hq1 hr0 hr1 1
  have hid : matDens Mab p q * matDens Mac p r + matDens Mbc q r =
      p * (rowWeight Mab q 0 * rowWeight Mac r 0 + matDens Mbc q r) +
      (1 - p) * (rowWeight Mab q 1 * rowWeight Mac r 1 + matDens Mbc q r) -
      p * (1 - p) * (rowWeight Mab q 0 - rowWeight Mab q 1) *
        (rowWeight Mac r 0 - rowWeight Mac r 1) := by
    dsimp [matDens, rowWeight]
    ring
  have h1p : 0 ≤ 1 - p := by linarith
  have hle : p * (rowWeight Mab q 0 * rowWeight Mac r 0 + matDens Mbc q r) +
      (1 - p) * (rowWeight Mab q 1 * rowWeight Mac r 1 + matDens Mbc q r) ≤ 1 := by
    nlinarith only [hb0, hb1, hp0, h1p]
  have hprod : 0 < p * (1 - p) * (-(rowWeight Mab q 0 - rowWeight Mab q 1) *
      (rowWeight Mac r 0 - rowWeight Mac r 1)) := by linarith
  by_contra hle0
  push Not at hle0
  have hnonneg : p * (1 - p) * (-(rowWeight Mab q 0 - rowWeight Mab q 1) *
      (rowWeight Mac r 0 - rowWeight Mac r 1)) ≤ 0 := by
    nlinarith only [mul_nonneg hp0 h1p, hle0]
  linarith

private lemma orbit2_not_cyclic {p q r : ℝ}
    (_hp0 : 0 ≤ p) (_hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ¬ IsCyclicTriple (1 - p * q) (1 - (1 - p) * r) (q * r) := by
  rw [isCyclicTriple_iff]
  rintro ⟨_, hbc, hca⟩
  have hf1 : q * (1 - r) * (p * (1 + r) - r) =
      1 - ((1 - (1 - p) * r) * (q * r) + (1 - p * q)) := by ring
  have hf2 : r * (1 - q) * ((1 - p) * (1 + q) - q) =
      1 - (q * r * (1 - p * q) + (1 - (1 - p) * r)) := by ring
  have hneg1 : q * (1 - r) * (p * (1 + r) - r) < 0 := by linarith
  have hneg2 : r * (1 - q) * ((1 - p) * (1 + q) - q) < 0 := by linarith
  have h1q : 0 ≤ 1 - q := by linarith
  have h1r : 0 ≤ 1 - r := by linarith
  have hlt1 : p * (1 + r) < r := by
    by_contra hge
    have : 0 ≤ q * (1 - r) * (p * (1 + r) - r) :=
      mul_nonneg (mul_nonneg hq0 h1r) (sub_nonneg.mpr (not_lt.mp hge))
    linarith
  have hlt2 : (1 - p) * (1 + q) < q := by
    by_contra hge
    have : 0 ≤ r * (1 - q) * ((1 - p) * (1 + q) - q) :=
      mul_nonneg (mul_nonneg hr0 h1q) (sub_nonneg.mpr (not_lt.mp hge))
    linarith
  have hp_lt : 2 * p * (1 + r) < 1 + r := by linarith
  have h1p_lt : 2 * (1 - p) * (1 + q) < 1 + q := by linarith
  have h1r_pos : 0 < 1 + r := by linarith
  have h1q_pos : 0 < 1 + q := by linarith
  have h2p : 2 * p < 1 := (mul_lt_mul_iff_left₀ h1r_pos).mp (by linarith)
  have h21p : 2 * (1 - p) < 1 := (mul_lt_mul_iff_left₀ h1q_pos).mp (by linarith)
  linarith

private lemma orbit5_not_cyclic {p q r : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ¬ IsCyclicTriple (p * (1 - q) + (1 - p) * q) (p * (1 - r) + (1 - p) * r)
      (q * (1 - r) + (1 - q) * r) := by
  rw [isCyclicTriple_iff]
  rintro ⟨hab, hbc, hca⟩
  let x := 2 * p - 1
  let y := 2 * q - 1
  let z := 2 * r - 1
  have hx0 : -1 ≤ x := by dsimp [x]; linarith
  have hx1 : x ≤ 1 := by dsimp [x]; linarith
  have hy0 : -1 ≤ y := by dsimp [y]; linarith
  have hy1 : y ≤ 1 := by dsimp [y]; linarith
  have hz0 : -1 ≤ z := by dsimp [z]; linarith
  have hz1 : z ≤ 1 := by dsimp [z]; linarith
  have h1xy : 0 ≤ 1 + x * y := by nlinarith only [hx0, hx1, hy0, hy1]
  have h1xz : 0 ≤ 1 + x * z := by nlinarith only [hx0, hx1, hz0, hz1]
  have h1yz : 0 ≤ 1 + y * z := by nlinarith only [hy0, hy1, hz0, hz1]
  have h1xx : 0 ≤ 1 - x * x := by nlinarith only [hx0, hx1]
  have h1yy : 0 ≤ 1 - y * y := by nlinarith only [hy0, hy1]
  have h1zz : 0 ≤ 1 - z * z := by nlinarith only [hz0, hz1]
  have hsign : 0 ≤ y * z ∨ 0 ≤ x * z ∨ 0 ≤ x * y := by
    rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy <;>
      rcases le_total 0 z with hz | hz
    · exact Or.inl (mul_nonneg hy hz)
    · exact Or.inr (Or.inr (mul_nonneg hx hy))
    · exact Or.inr (Or.inl (mul_nonneg hx hz))
    · exact Or.inl (mul_nonneg_of_nonpos_of_nonpos hy hz)
    · exact Or.inl (mul_nonneg hy hz)
    · exact Or.inr (Or.inl (mul_nonneg_of_nonpos_of_nonpos hx hz))
    · exact Or.inr (Or.inr (mul_nonneg_of_nonpos_of_nonpos hx hy))
    · exact Or.inl (mul_nonneg_of_nonpos_of_nonpos hy hz)
  rcases hsign with hyz | hxz | hxy
  · have hid : 4 * (1 - ((p * (1 - q) + (1 - p) * q) * (p * (1 - r) + (1 - p) * r) +
        (q * (1 - r) + (1 - q) * r))) =
        (1 + x * y) * (1 + x * z) + 2 * (y * z) * (1 - x * x) := by
      dsimp [x, y, z]; ring
    nlinarith only [hab, h1xy, h1xz, hyz, h1xx, hid]
  · have hid : 4 * (1 - ((q * (1 - r) + (1 - q) * r) * (p * (1 - q) + (1 - p) * q) +
        (p * (1 - r) + (1 - p) * r))) =
        (1 + x * y) * (1 + y * z) + 2 * (x * z) * (1 - y * y) := by
      dsimp [x, y, z]; ring
    nlinarith only [hca, h1xy, h1yz, hxz, h1yy, hid]
  · have hid : 4 * (1 - ((p * (1 - r) + (1 - p) * r) * (q * (1 - r) + (1 - q) * r) +
        (p * (1 - q) + (1 - p) * q))) =
        (1 + x * z) * (1 + y * z) + 2 * (x * y) * (1 - z * z) := by
      dsimp [x, y, z]; ring
    nlinarith only [hbc, h1xz, h1yz, hxy, h1zz, hid]

private def matA (s : Fin 4) (i j : Fin 2) : Bool :=
  match s, i, j with
  | 0, 0, 0 => true
  | 0, _, _ => false
  | 1, 1, 1 => false
  | 1, _, _ => true
  | 2, 0, 0 => true
  | 2, 1, 1 => true
  | 2, _, _ => false
  | 3, 0, 1 => true
  | 3, 1, 0 => true
  | 3, _, _ => false

private lemma classify_matA (M : Fin 2 → Fin 2 → Bool)
    (hrow : ¬ (∀ j : Fin 2, M 0 j = true → M 1 j = true))
    (hcol : ¬ (∀ i : Fin 2, M i 0 = true → M i 1 = true)) :
    ∃ s : Fin 4, M = matA s := by
  cases h00 : M 0 0 <;> cases h01 : M 0 1 <;> cases h10 : M 1 0 <;> cases h11 : M 1 1
  all_goals solve
    | (exfalso; apply hrow; intro j hj; fin_cases j <;> simp_all)
    | (exfalso; apply hcol; intro i hi; fin_cases i <;> simp_all)
    | (refine ⟨0, ?_⟩; ext i j; fin_cases i <;> fin_cases j <;> simp [matA, h00, h01, h10, h11])
    | (refine ⟨1, ?_⟩; ext i j; fin_cases i <;> fin_cases j <;> simp [matA, h00, h01, h10, h11])
    | (refine ⟨2, ?_⟩; ext i j; fin_cases i <;> fin_cases j <;> simp [matA, h00, h01, h10, h11])
    | (refine ⟨3, ?_⟩; ext i j; fin_cases i <;> fin_cases j <;> simp [matA, h00, h01, h10, h11])

private def matLeBool (M₁ M₂ : Fin 2 → Fin 2 → Bool) : Bool :=
  (!M₁ 0 0 || M₂ 0 0) && (!M₁ 0 1 || M₂ 0 1) &&
  (!M₁ 1 0 || M₂ 1 0) && (!M₁ 1 1 || M₂ 1 1)

private def isTF64 (s₁ s₂ s₃ : Fin 4) : Bool :=
  decide (∀ i j k : Fin 2, !(matA s₁ i j && matA s₂ (1 - i) k && matA s₃ (1 - j) (1 - k)))

private def lePair (s₁ s₂ s₃ t₁ t₂ t₃ : Fin 4) : Bool :=
  matLeBool (matA s₁) (matA t₁) &&
  matLeBool (fun i k ↦ matA s₂ (1 - i) k) (fun i k ↦ matA t₂ (1 - i) k) &&
  matLeBool (fun j k ↦ matA s₃ (1 - j) (1 - k)) (fun j k ↦ matA t₃ (1 - j) (1 - k))

private lemma tf64_imp_le_seven :
    ∀ s₁ s₂ s₃ : Fin 4, isTF64 s₁ s₂ s₃ = true →
      lePair s₁ s₂ s₃ 0 1 1 = true ∨ lePair s₁ s₂ s₃ 1 0 1 = true ∨
      lePair s₁ s₂ s₃ 1 1 0 = true ∨ lePair s₁ s₂ s₃ 2 2 2 = true ∨
      lePair s₁ s₂ s₃ 2 3 3 = true ∨ lePair s₁ s₂ s₃ 3 2 3 = true ∨
      lePair s₁ s₂ s₃ 3 3 2 = true := by
  decide

private lemma le_of_matLeBool {M₁ M₂ : Fin 2 → Fin 2 → Bool} (h : matLeBool M₁ M₂ = true) :
    ∀ i j : Fin 2, M₁ i j = true → M₂ i j = true := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [matLeBool] at h <;> simp_all

private lemma target_not_cyclic (t₁ t₂ t₃ : Fin 4)
    (ht : (t₁, t₂, t₃) = (0, 1, 1) ∨ (t₁, t₂, t₃) = (1, 0, 1) ∨ (t₁, t₂, t₃) = (1, 1, 0) ∨
      (t₁, t₂, t₃) = (2, 2, 2) ∨ (t₁, t₂, t₃) = (2, 3, 3) ∨ (t₁, t₂, t₃) = (3, 2, 3) ∨
      (t₁, t₂, t₃) = (3, 3, 2))
    {p q r : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ¬ IsCyclicTriple (matDens (matA t₁) p q) (matDens (fun i k ↦ matA t₂ (1 - i) k) p r)
      (matDens (fun j k ↦ matA t₃ (1 - j) (1 - k)) q r) := by
  have h1p0 : 0 ≤ 1 - p := by linarith
  have h1p1 : 1 - p ≤ 1 := by linarith
  have h1q0 : 0 ≤ 1 - q := by linarith
  have h1q1 : 1 - q ≤ 1 := by linarith
  have h1r0 : 0 ≤ 1 - r := by linarith
  have h1r1 : 1 - r ≤ 1 := by linarith
  rcases ht with h | h | h | h | h | h | h <;> rcases h with ⟨rfl, rfl, rfl⟩
  · have hα : matDens (matA 0) p q = p * q := by dsimp [matDens, matA]; ring
    have hβ : matDens (fun i k ↦ matA 1 (1 - i) k) p r = 1 - p * (1 - r) := by
      dsimp [matDens, matA]; ring
    have hγ : matDens (fun j k ↦ matA 1 (1 - j) (1 - k)) q r = 1 - q * r := by
      dsimp [matDens, matA]; ring
    rw [hα, hβ, hγ]
    intro hcyc
    have hrot := isCyclicTriple_rotate_left (isCyclicTriple_rotate_left hcyc)
    have h1 : 1 - p * (1 - r) = 1 - (1 - r) * p := by ring
    have h2 : 1 - q * r = 1 - (1 - (1 - r)) * q := by ring
    rw [h1, h2] at hrot
    exact orbit2_not_cyclic h1r0 h1r1 hp0 hp1 hq0 hq1 hrot
  · have hα : matDens (matA 1) p q = 1 - (1 - p) * (1 - q) := by
      dsimp [matDens, matA]; ring
    have hβ : matDens (fun i k ↦ matA 0 (1 - i) k) p r = (1 - p) * r := by
      dsimp [matDens, matA]; ring
    have hγ : matDens (fun j k ↦ matA 1 (1 - j) (1 - k)) q r = 1 - q * r := by
      dsimp [matDens, matA]; ring
    rw [hα, hβ, hγ]
    intro hcyc
    have hrot := isCyclicTriple_rotate_left hcyc
    have h1 : 1 - (1 - p) * (1 - q) = 1 - (1 - q) * (1 - p) := by ring
    have h2 : (1 - p) * r = r * (1 - p) := by ring
    rw [h1, h2] at hrot
    exact orbit2_not_cyclic hq0 hq1 hr0 hr1 h1p0 h1p1 hrot
  · have hα : matDens (matA 1) p q = 1 - (1 - p) * (1 - q) := by
      dsimp [matDens, matA]; ring
    have hβ : matDens (fun i k ↦ matA 1 (1 - i) k) p r = 1 - p * (1 - r) := by
      dsimp [matDens, matA]; ring
    have hγ : matDens (fun j k ↦ matA 0 (1 - j) (1 - k)) q r = (1 - q) * (1 - r) := by
      dsimp [matDens, matA]; ring
    rw [hα, hβ, hγ]
    have h1 : 1 - p * (1 - r) = 1 - (1 - (1 - p)) * (1 - r) := by ring
    rw [h1]
    exact orbit2_not_cyclic h1p0 h1p1 h1q0 h1q1 h1r0 h1r1
  · have hα : matDens (matA 2) p q = p * (1 - (1 - q)) + (1 - p) * (1 - q) := by
      dsimp [matDens, matA]; ring
    have hβ : matDens (fun i k ↦ matA 2 (1 - i) k) p r = p * (1 - r) + (1 - p) * r := by
      dsimp [matDens, matA]; ring
    have hγ : matDens (fun j k ↦ matA 2 (1 - j) (1 - k)) q r =
        (1 - q) * (1 - r) + (1 - (1 - q)) * r := by
      dsimp [matDens, matA]; ring
    rw [hα, hβ, hγ]
    exact orbit5_not_cyclic hp0 hp1 h1q0 h1q1 hr0 hr1
  · have hα : matDens (matA 2) p q = (1 - p) * (1 - q) + (1 - (1 - p)) * q := by
      dsimp [matDens, matA]; ring
    have hβ : matDens (fun i k ↦ matA 3 (1 - i) k) p r =
        (1 - p) * (1 - r) + (1 - (1 - p)) * r := by
      dsimp [matDens, matA]; ring
    have hγ : matDens (fun j k ↦ matA 3 (1 - j) (1 - k)) q r =
        q * (1 - r) + (1 - q) * r := by
      dsimp [matDens, matA]; ring
    rw [hα, hβ, hγ]
    exact orbit5_not_cyclic h1p0 h1p1 hq0 hq1 hr0 hr1
  · have hα : matDens (matA 3) p q = p * (1 - q) + (1 - p) * q := by
      dsimp [matDens, matA]; ring
    have hβ : matDens (fun i k ↦ matA 2 (1 - i) k) p r = p * (1 - r) + (1 - p) * r := by
      dsimp [matDens, matA]; ring
    have hγ : matDens (fun j k ↦ matA 3 (1 - j) (1 - k)) q r =
        q * (1 - r) + (1 - q) * r := by
      dsimp [matDens, matA]; ring
    rw [hα, hβ, hγ]
    exact orbit5_not_cyclic hp0 hp1 hq0 hq1 hr0 hr1
  · have hα : matDens (matA 3) p q = p * (1 - q) + (1 - p) * q := by
      dsimp [matDens, matA]; ring
    have hβ : matDens (fun i k ↦ matA 3 (1 - i) k) p r =
        p * (1 - (1 - r)) + (1 - p) * (1 - r) := by
      dsimp [matDens, matA]; ring
    have hγ : matDens (fun j k ↦ matA 2 (1 - j) (1 - k)) q r =
        q * (1 - (1 - r)) + (1 - q) * (1 - r) := by
      dsimp [matDens, matA]; ring
    rw [hα, hβ, hγ]
    exact orbit5_not_cyclic hp0 hp1 hq0 hq1 h1r0 h1r1

private lemma two_by_two_oriented_not_cyclic (Mab Mac Mbc : Fin 2 → Fin 2 → Bool)
    (htf : ∀ i j k : Fin 2, ¬ (Mab i j = true ∧ Mac i k = true ∧ Mbc j k = true))
    {p q r : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hAB_row : rowWeight Mab q 1 < rowWeight Mab q 0)
    (hAC_row : rowWeight Mac r 0 < rowWeight Mac r 1)
    (hBA_row : rowWeight (fun j i ↦ Mab i j) p 1 < rowWeight (fun j i ↦ Mab i j) p 0)
    (hBC_row : rowWeight Mbc r 0 < rowWeight Mbc r 1)
    (hCA_row : rowWeight (fun k i ↦ Mac i k) p 1 < rowWeight (fun k i ↦ Mac i k) p 0)
    (hCB_row : rowWeight (fun k j ↦ Mbc j k) q 0 < rowWeight (fun k j ↦ Mbc j k) q 1) :
    ¬ IsCyclicTriple (matDens Mab p q) (matDens Mac p r) (matDens Mbc q r) := by
  have hrow_imp : ∀ (M : Fin 2 → Fin 2 → Bool) (y : ℝ), 0 ≤ y → y ≤ 1 →
      rowWeight M y 1 < rowWeight M y 0 →
      ¬ (∀ j : Fin 2, M 0 j = true → M 1 j = true) := by
    intro M y hy0 hy1 hlt hsub
    have h0 : (if M 0 0 then (1 : ℝ) else 0) ≤ (if M 1 0 then 1 else 0) := by
      cases hM : M 0 0
      · cases M 1 0 <;> norm_num
      · have hM' := hsub 0 hM; simp [hM']
    have h1 : (if M 0 1 then (1 : ℝ) else 0) ≤ (if M 1 1 then 1 else 0) := by
      cases hM : M 0 1
      · cases M 1 1 <;> norm_num
      · have hM' := hsub 1 hM; simp [hM']
    have h1y : 0 ≤ 1 - y := by linarith
    dsimp [rowWeight] at hlt
    nlinarith only [h0, h1, hy0, h1y, hlt]
  have hnot_ab_row : ¬ (∀ j : Fin 2, Mab 0 j = true → Mab 1 j = true) :=
    hrow_imp Mab q hq0 hq1 hAB_row
  have hnot_ab_col : ¬ (∀ i : Fin 2, Mab i 0 = true → Mab i 1 = true) :=
    hrow_imp (fun j i ↦ Mab i j) p hp0 hp1 hBA_row
  obtain ⟨s₁, hs₁⟩ := classify_matA Mab hnot_ab_row hnot_ab_col
  have hnot_ac_row :
      ¬ (∀ k : Fin 2, (fun i j ↦ Mac (1 - i) j) 0 k = true →
        (fun i j ↦ Mac (1 - i) j) 1 k = true) :=
    hrow_imp (fun i k ↦ Mac (1 - i) k) r hr0 hr1 (by simpa [rowWeight_flipRow] using hAC_row)
  have hnot_ac_col :
      ¬ (∀ i : Fin 2, (fun i j ↦ Mac (1 - i) j) i 0 = true →
        (fun i j ↦ Mac (1 - i) j) i 1 = true) := by
    intro hsub
    refine hrow_imp (fun k i ↦ Mac i k) p hp0 hp1 hCA_row fun i hi ↦ ?_
    have hii : (1 - (1 - i) : Fin 2) = i := by fin_cases i <;> rfl
    have hres := hsub (1 - i) (by simpa [hii] using hi)
    simpa [hii] using hres
  obtain ⟨s₂, hs₂_flip⟩ := classify_matA (fun i k ↦ Mac (1 - i) k) hnot_ac_row hnot_ac_col
  have hs₂ : Mac = fun i k ↦ matA s₂ (1 - i) k := by
    ext i k
    have h := congrFun (congrFun hs₂_flip (1 - i)) k
    have hii : (1 - (1 - i) : Fin 2) = i := by fin_cases i <;> rfl
    simpa [hii] using h
  have hnot_bc_row :
      ¬ (∀ k : Fin 2, (fun j l ↦ Mbc (1 - j) (1 - l)) 0 k = true →
        (fun j l ↦ Mbc (1 - j) (1 - l)) 1 k = true) := by
    refine hrow_imp (fun j k ↦ Mbc (1 - j) (1 - k)) (1 - r) (by linarith) (by linarith) ?_
    rw [rowWeight_flipCol (fun j k ↦ Mbc (1 - j) k) r 1,
      rowWeight_flipCol (fun j k ↦ Mbc (1 - j) k) r 0]
    exact hBC_row
  have hnot_bc_col :
      ¬ (∀ j : Fin 2, (fun l k ↦ Mbc (1 - l) (1 - k)) j 0 = true →
        (fun l k ↦ Mbc (1 - l) (1 - k)) j 1 = true) := by
    refine hrow_imp (fun k j ↦ Mbc (1 - j) (1 - k)) (1 - q) (by linarith) (by linarith) ?_
    rw [rowWeight_flipRow (fun k j ↦ Mbc (1 - j) k) (1 - q) 1,
      rowWeight_flipRow (fun k j ↦ Mbc (1 - j) k) (1 - q) 0]
    change rowWeight (fun k j ↦ Mbc (1 - j) k) (1 - q) 0 <
      rowWeight (fun k j ↦ Mbc (1 - j) k) (1 - q) 1
    rw [rowWeight_flipCol (fun k j ↦ Mbc j k) q 0,
      rowWeight_flipCol (fun k j ↦ Mbc j k) q 1]
    exact hCB_row
  obtain ⟨s₃, hs₃_flip⟩ := classify_matA (fun j k ↦ Mbc (1 - j) (1 - k)) hnot_bc_row hnot_bc_col
  have hs₃ : Mbc = fun j k ↦ matA s₃ (1 - j) (1 - k) := by
    ext j k
    have h := congrFun (congrFun hs₃_flip (1 - j)) (1 - k)
    have hjj : (1 - (1 - j) : Fin 2) = j := by fin_cases j <;> rfl
    have hkk : (1 - (1 - k) : Fin 2) = k := by fin_cases k <;> rfl
    simpa [hjj, hkk] using h
  subst hs₁ hs₂ hs₃
  have htf_bool : isTF64 s₁ s₂ s₃ = true := by
    rw [isTF64, decide_eq_true_iff]
    intro i j k
    have htri := htf i j k
    cases h1 : matA s₁ i j <;> cases h2 : matA s₂ (1 - i) k <;>
      cases h3 : matA s₃ (1 - j) (1 - k) <;> simp_all
  have hle_or := tf64_imp_le_seven s₁ s₂ s₃ htf_bool
  have hstep : ∀ t₁ t₂ t₃ : Fin 4, lePair s₁ s₂ s₃ t₁ t₂ t₃ = true →
      ((t₁, t₂, t₃) = (0, 1, 1) ∨ (t₁, t₂, t₃) = (1, 0, 1) ∨ (t₁, t₂, t₃) = (1, 1, 0) ∨
        (t₁, t₂, t₃) = (2, 2, 2) ∨ (t₁, t₂, t₃) = (2, 3, 3) ∨ (t₁, t₂, t₃) = (3, 2, 3) ∨
        (t₁, t₂, t₃) = (3, 3, 2)) →
      ¬ IsCyclicTriple (matDens (matA s₁) p q)
        (matDens (fun i k ↦ matA s₂ (1 - i) k) p r)
        (matDens (fun j k ↦ matA s₃ (1 - j) (1 - k)) q r) := by
    intro t₁ t₂ t₃ hle ht hcyc
    simp only [lePair, Bool.and_eq_true] at hle
    have hd1 := matDens_mono (le_of_matLeBool hle.1.1) hp0 hp1 hq0 hq1
    have hd2 := matDens_mono (le_of_matLeBool hle.1.2) hp0 hp1 hr0 hr1
    have hd3 := matDens_mono (le_of_matLeBool hle.2) hq0 hq1 hr0 hr1
    have hnn : ∀ (M : Fin 2 → Fin 2 → Bool) (x y : ℝ),
        0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → 0 ≤ matDens M x y := by
      intro M x y hx0 hx1 hy0 hy1
      have hb : ∀ b : Bool, (0 : ℝ) ≤ (if b then 1 else 0) := fun b ↦ by cases b <;> norm_num
      have h1x : 0 ≤ 1 - x := by linarith
      have h1y : 0 ≤ 1 - y := by linarith
      have hr0' : 0 ≤ y * (if M 0 0 then (1 : ℝ) else 0) + (1 - y) * (if M 0 1 then 1 else 0) :=
        add_nonneg (mul_nonneg hy0 (hb (M 0 0))) (mul_nonneg h1y (hb (M 0 1)))
      have hr1' : 0 ≤ y * (if M 1 0 then (1 : ℝ) else 0) + (1 - y) * (if M 1 1 then 1 else 0) :=
        add_nonneg (mul_nonneg hy0 (hb (M 1 0))) (mul_nonneg h1y (hb (M 1 1)))
      exact add_nonneg (mul_nonneg hx0 hr0') (mul_nonneg h1x hr1')
    have hcyc_t := hcyc.mono
      (hnn (matA s₁) p q hp0 hp1 hq0 hq1)
      (hnn (fun i k ↦ matA s₂ (1 - i) k) p r hp0 hp1 hr0 hr1)
      (hnn (fun j k ↦ matA s₃ (1 - j) (1 - k)) q r hq0 hq1 hr0 hr1)
      hd1 hd2 hd3
    exact target_not_cyclic t₁ t₂ t₃ ht hp0 hp1 hq0 hq1 hr0 hr1 hcyc_t
  rcases hle_or with h | h | h | h | h | h | h
  · exact hstep 0 1 1 h (Or.inl rfl)
  · exact hstep 1 0 1 h (Or.inr (Or.inl rfl))
  · exact hstep 1 1 0 h (Or.inr (Or.inr (Or.inl rfl)))
  · exact hstep 2 2 2 h (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact hstep 2 3 3 h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  · exact hstep 3 2 3 h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  · exact hstep 3 3 2 h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))

private lemma two_by_two_not_cyclic (Mab Mac Mbc : Fin 2 → Fin 2 → Bool)
    (htf : ∀ i j k : Fin 2, ¬ (Mab i j = true ∧ Mac i k = true ∧ Mbc j k = true))
    {p q r : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hcyc : IsCyclicTriple (matDens Mab p q) (matDens Mac p r) (matDens Mbc q r)) :
    False := by
  have hantiA :
      (rowWeight Mab q 0 - rowWeight Mab q 1) * (rowWeight Mac r 0 - rowWeight Mac r 1) < 0 :=
    strict_antimono_of_cyclic Mab Mac Mbc htf hp0 hp1 hq0 hq1 hr0 hr1
      ((isCyclicTriple_iff _ _ _).mp hcyc).1
  have htfB : ∀ j i k : Fin 2, ¬ (Mab i j = true ∧ Mbc j k = true ∧ Mac i k = true) :=
    fun j i k ⟨h1, h2, h3⟩ ↦ htf i j k ⟨h1, h3, h2⟩
  have hantiB :
      (rowWeight (fun j i ↦ Mab i j) p 0 - rowWeight (fun j i ↦ Mab i j) p 1) *
      (rowWeight Mbc r 0 - rowWeight Mbc r 1) < 0 := by
    refine strict_antimono_of_cyclic (fun j i ↦ Mab i j) Mbc (fun i k ↦ Mac i k) htfB
      hq0 hq1 hp0 hp1 hr0 hr1 ?_
    rw [matDens_transpose Mab p q, mul_comm (matDens Mab p q)]
    exact ((isCyclicTriple_iff _ _ _).mp hcyc).2.2
  have htfC : ∀ k i j : Fin 2, ¬ (Mac i k = true ∧ Mbc j k = true ∧ Mab i j = true) :=
    fun k i j ⟨h1, h2, h3⟩ ↦ htf i j k ⟨h3, h1, h2⟩
  have hantiC :
      (rowWeight (fun k i ↦ Mac i k) p 0 - rowWeight (fun k i ↦ Mac i k) p 1) *
      (rowWeight (fun k j ↦ Mbc j k) q 0 - rowWeight (fun k j ↦ Mbc j k) q 1) < 0 := by
    refine strict_antimono_of_cyclic (fun k i ↦ Mac i k) (fun k j ↦ Mbc j k) Mab htfC
      hr0 hr1 hp0 hp1 hq0 hq1 ?_
    rw [matDens_transpose Mac p r, matDens_transpose Mbc q r]
    exact ((isCyclicTriple_iff _ _ _).mp hcyc).2.1
  have hA_cases :
      (rowWeight Mab q 1 < rowWeight Mab q 0 ∧ rowWeight Mac r 0 < rowWeight Mac r 1) ∨
      (rowWeight Mab q 0 < rowWeight Mab q 1 ∧ rowWeight Mac r 1 < rowWeight Mac r 0) := by
    rcases lt_trichotomy (rowWeight Mab q 0) (rowWeight Mab q 1) with hlt | heq | hgt
    · right
      refine ⟨hlt, ?_⟩
      by_contra hle
      have : 0 ≤ (rowWeight Mab q 0 - rowWeight Mab q 1) *
          (rowWeight Mac r 0 - rowWeight Mac r 1) := by
        nlinarith only [hlt, hle]
      linarith
    · simp [heq] at hantiA
    · left
      refine ⟨hgt, ?_⟩
      by_contra hle
      have : 0 ≤ (rowWeight Mab q 0 - rowWeight Mab q 1) *
          (rowWeight Mac r 0 - rowWeight Mac r 1) := by
        nlinarith only [hgt, hle]
      linarith
  have hB_cases : (rowWeight (fun j i ↦ Mab i j) p 1 < rowWeight (fun j i ↦ Mab i j) p 0 ∧
        rowWeight Mbc r 0 < rowWeight Mbc r 1) ∨
      (rowWeight (fun j i ↦ Mab i j) p 0 < rowWeight (fun j i ↦ Mab i j) p 1 ∧
        rowWeight Mbc r 1 < rowWeight Mbc r 0) := by
    rcases lt_trichotomy (rowWeight (fun j i ↦ Mab i j) p 0)
        (rowWeight (fun j i ↦ Mab i j) p 1) with hlt | heq | hgt
    · right; refine ⟨hlt, ?_⟩; by_contra hle; nlinarith only [hlt, hle, hantiB]
    · simp [heq] at hantiB
    · left; refine ⟨hgt, ?_⟩; by_contra hle; nlinarith only [hgt, hle, hantiB]
  have hC_cases : (rowWeight (fun k i ↦ Mac i k) p 1 < rowWeight (fun k i ↦ Mac i k) p 0 ∧
        rowWeight (fun k j ↦ Mbc j k) q 0 < rowWeight (fun k j ↦ Mbc j k) q 1) ∨
      (rowWeight (fun k i ↦ Mac i k) p 0 < rowWeight (fun k i ↦ Mac i k) p 1 ∧
        rowWeight (fun k j ↦ Mbc j k) q 1 < rowWeight (fun k j ↦ Mbc j k) q 0) := by
    rcases lt_trichotomy (rowWeight (fun k i ↦ Mac i k) p 0)
        (rowWeight (fun k i ↦ Mac i k) p 1) with hlt | heq | hgt
    · right; refine ⟨hlt, ?_⟩; by_contra hle; nlinarith only [hlt, hle, hantiC]
    · simp [heq] at hantiC
    · left; refine ⟨hgt, ?_⟩; by_contra hle; nlinarith only [hgt, hle, hantiC]
  obtain ⟨Mab1, Mac1, p', hp'0, hp'1, htf1, hdAB1, hdAC1, hAB_row1, hAC_row1, hBA_1, hCA_1⟩ :
      ∃ Mab1 Mac1 p', 0 ≤ p' ∧ p' ≤ 1 ∧
        (∀ i j k : Fin 2, ¬ (Mab1 i j = true ∧ Mac1 i k = true ∧ Mbc j k = true)) ∧
        matDens Mab1 p' q = matDens Mab p q ∧
        matDens Mac1 p' r = matDens Mac p r ∧
        rowWeight Mab1 q 1 < rowWeight Mab1 q 0 ∧
        rowWeight Mac1 r 0 < rowWeight Mac1 r 1 ∧
        rowWeight (fun j i ↦ Mab1 i j) p' 0 - rowWeight (fun j i ↦ Mab1 i j) p' 1 =
          rowWeight (fun j i ↦ Mab i j) p 0 - rowWeight (fun j i ↦ Mab i j) p 1 ∧
        rowWeight (fun k i ↦ Mac1 i k) p' 0 - rowWeight (fun k i ↦ Mac1 i k) p' 1 =
          rowWeight (fun k i ↦ Mac i k) p 0 - rowWeight (fun k i ↦ Mac i k) p 1 := by
    rcases hA_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨Mab, Mac, p, hp0, hp1, htf, rfl, rfl, h1, h2, rfl, rfl⟩
    · refine ⟨fun i j ↦ Mab (1 - i) j, fun i k ↦ Mac (1 - i) k, 1 - p, by linarith, by linarith,
        fun i j k ↦ htf (1 - i) j k, matDens_flipRow Mab p q, matDens_flipRow Mac p r,
        by simpa [rowWeight_flipRow] using h1, by simpa [rowWeight_flipRow] using h2, ?_, ?_⟩
      · rw [rowWeight_flipCol (fun j i ↦ Mab i j) p 0, rowWeight_flipCol (fun j i ↦ Mab i j) p 1]
      · rw [rowWeight_flipCol (fun k i ↦ Mac i k) p 0, rowWeight_flipCol (fun k i ↦ Mac i k) p 1]
  obtain ⟨Mab2, Mbc2, q', hq'0, hq'1, htf2, hdAB2, hdBC2, hAB_2, hBA_2, hBC_2, hCB_2⟩ :
      ∃ Mab2 Mbc2 q', 0 ≤ q' ∧ q' ≤ 1 ∧
        (∀ i j k : Fin 2, ¬ (Mab2 i j = true ∧ Mac1 i k = true ∧ Mbc2 j k = true)) ∧
        matDens Mab2 p' q' = matDens Mab1 p' q ∧
        matDens Mbc2 q' r = matDens Mbc q r ∧
        rowWeight Mab2 q' 1 < rowWeight Mab2 q' 0 ∧
        rowWeight (fun j i ↦ Mab2 i j) p' 1 < rowWeight (fun j i ↦ Mab2 i j) p' 0 ∧
        rowWeight Mbc2 r 0 < rowWeight Mbc2 r 1 ∧
        rowWeight (fun k j ↦ Mbc2 j k) q' 0 - rowWeight (fun k j ↦ Mbc2 j k) q' 1 =
          rowWeight (fun k j ↦ Mbc j k) q 0 - rowWeight (fun k j ↦ Mbc j k) q 1 := by
    rcases hB_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨Mab1, Mbc, q, hq0, hq1, htf1, rfl, rfl, hAB_row1, ?_, h2, rfl⟩
      linarith
    · refine ⟨fun i j ↦ Mab1 i (1 - j), fun j k ↦ Mbc (1 - j) k, 1 - q,
        by linarith, by linarith, fun i j k ↦ htf1 i (1 - j) k,
        matDens_flipCol Mab1 p' q, matDens_flipRow Mbc q r, ?_, ?_, ?_, ?_⟩
      · rw [rowWeight_flipCol Mab1 q 1, rowWeight_flipCol Mab1 q 0]; exact hAB_row1
      · rw [rowWeight_flipRow (fun j i ↦ Mab1 i j) p' 1,
          rowWeight_flipRow (fun j i ↦ Mab1 i j) p' 0]
        change rowWeight (fun j i ↦ Mab1 i j) p' 0 < rowWeight (fun j i ↦ Mab1 i j) p' 1
        linarith
      · simpa [rowWeight_flipRow] using h2
      · rw [rowWeight_flipCol (fun k j ↦ Mbc j k) q 0, rowWeight_flipCol (fun k j ↦ Mbc j k) q 1]
  obtain ⟨Mac3, Mbc3, r', hr'0, hr'1, htf3, hdAC3, hdBC3, hAC_3, hBC_3, hCA_3, hCB_3⟩ :
      ∃ Mac3 Mbc3 r', 0 ≤ r' ∧ r' ≤ 1 ∧
        (∀ i j k : Fin 2, ¬ (Mab2 i j = true ∧ Mac3 i k = true ∧ Mbc3 j k = true)) ∧
        matDens Mac3 p' r' = matDens Mac1 p' r ∧
        matDens Mbc3 q' r' = matDens Mbc2 q' r ∧
        rowWeight Mac3 r' 0 < rowWeight Mac3 r' 1 ∧
        rowWeight Mbc3 r' 0 < rowWeight Mbc3 r' 1 ∧
        rowWeight (fun k i ↦ Mac3 i k) p' 1 < rowWeight (fun k i ↦ Mac3 i k) p' 0 ∧
        rowWeight (fun k j ↦ Mbc3 j k) q' 0 < rowWeight (fun k j ↦ Mbc3 j k) q' 1 := by
    rcases hC_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨Mac1, Mbc2, r, hr0, hr1, htf2, rfl, rfl, hAC_row1, hBC_2, ?_, ?_⟩ <;> linarith
    · refine ⟨fun i k ↦ Mac1 i (1 - k), fun j k ↦ Mbc2 j (1 - k), 1 - r,
        by linarith, by linarith, fun i j k ↦ htf2 i j (1 - k),
        matDens_flipCol Mac1 p' r, matDens_flipCol Mbc2 q' r, ?_, ?_, ?_, ?_⟩
      · rw [rowWeight_flipCol Mac1 r 0, rowWeight_flipCol Mac1 r 1]; exact hAC_row1
      · rw [rowWeight_flipCol Mbc2 r 0, rowWeight_flipCol Mbc2 r 1]; exact hBC_2
      · rw [rowWeight_flipRow (fun k i ↦ Mac1 i k) p' 1,
          rowWeight_flipRow (fun k i ↦ Mac1 i k) p' 0]
        change rowWeight (fun k i ↦ Mac1 i k) p' 0 < rowWeight (fun k i ↦ Mac1 i k) p' 1
        linarith
      · rw [rowWeight_flipRow (fun k j ↦ Mbc2 j k) q' 0,
          rowWeight_flipRow (fun k j ↦ Mbc2 j k) q' 1]
        change rowWeight (fun k j ↦ Mbc2 j k) q' 1 < rowWeight (fun k j ↦ Mbc2 j k) q' 0
        linarith
  have hcyc3 : IsCyclicTriple (matDens Mab2 p' q') (matDens Mac3 p' r') (matDens Mbc3 q' r') := by
    rwa [hdAB2, hdAB1, hdAC3, hdAC1, hdBC3, hdBC2]
  exact two_by_two_oriented_not_cyclic Mab2 Mac3 Mbc3 htf3 hp'0 hp'1 hq'0 hq'1 hr'0 hr'1
    hAB_2 hAC_3 hBA_2 hBC_3 hCA_3 hCB_3 hcyc3

end TwoByTwoByTwo

section MainTheorems

private lemma weightedEdgeDensity_eq_matDens_two {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] {X Y : Finset V} {w : V → ℝ} {x y : Fin 2 → V} {p q : ℝ}
    (hx : ∀ f : V → ℝ, ∑ u ∈ X, w u * f u = p * f (x 0) + (1 - p) * f (x 1))
    (hy : ∀ g : V → ℝ, ∑ v ∈ Y, w v * g v = q * g (y 0) + (1 - q) * g (y 1)) :
    weightedEdgeDensity G X Y w = matDens (fun i j ↦ decide (G.Adj (x i) (y j))) p q := by
  rw [weightedEdgeDensity_eq_sum_left]
  have hy_eval : ∀ u : V, (∑ v ∈ Y, if G.Adj u v then w v else 0) =
      q * (if G.Adj u (y 0) then 1 else 0) + (1 - q) * (if G.Adj u (y 1) then 1 else 0) :=
    fun u ↦ by
      have hcongr : (∑ v ∈ Y, if G.Adj u v then w v else 0) =
          ∑ v ∈ Y, w v * (if G.Adj u v then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> ring
      rw [hcongr, hy (fun v ↦ if G.Adj u v then (1 : ℝ) else 0)]
  rw [Finset.sum_congr rfl fun u _ ↦ by rw [hy_eval u]]
  rw [hx (fun u ↦ q * (if G.Adj u (y 0) then 1 else 0) +
    (1 - q) * (if G.Adj u (y 1) then 1 else 0))]
  dsimp [matDens]
  simp only [decide_eq_true_eq]

/-- Bondy--Shen--Thomassé--Thomassen (2006) weighted tripartite triangle theorem
(`Theorem 1.2`, `arxiv.tex:78-80`): every weighted tripartite graph `(G, w)`
whose weighted bipartite edge densities form a cyclic triple contains a triangle. -/
theorem weighted_exists_triangle_of_isWeightedCyclic
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B C : Finset V} (hG : G.IsTripartiteWith A B C)
    {w : V → ℝ} (hw : IsTripartiteWeight A B C w)
    (hcyc : IsWeightedCyclic G A B C w) :
    ¬ G.CliqueFree 3 := by
  intro htf
  obtain ⟨w', hw', hcyc', hcA, hcB, hcC⟩ :=
    exists_weight_card_le_two_all G hG hw hcyc
  have hw'_unp := (isTripartiteWeight_iff A B C w').mp hw'
  obtain ⟨a, p, ha, ⟨hp0, hp1⟩, hsumA⟩ :=
    exists_two_rep_of_card_le_two (fun v ↦ (hw'_unp.1 v).1) hw'_unp.2.1 hcA
  obtain ⟨b, q, hb, ⟨hq0, hq1⟩, hsumB⟩ :=
    exists_two_rep_of_card_le_two (fun v ↦ (hw'_unp.1 v).1) hw'_unp.2.2.1 hcB
  obtain ⟨c, r, hc, ⟨hr0, hr1⟩, hsumC⟩ :=
    exists_two_rep_of_card_le_two (fun v ↦ (hw'_unp.1 v).1) hw'_unp.2.2.2 hcC
  let Mab : Fin 2 → Fin 2 → Bool := fun i j ↦ decide (G.Adj (a i) (b j))
  let Mac : Fin 2 → Fin 2 → Bool := fun i k ↦ decide (G.Adj (a i) (c k))
  let Mbc : Fin 2 → Fin 2 → Bool := fun j k ↦ decide (G.Adj (b j) (c k))
  have htf2 : ∀ i j k : Fin 2, ¬ (Mab i j = true ∧ Mac i k = true ∧ Mbc j k = true) := by
    intro i j k ⟨hab, hac, hbc⟩
    simp only [Mab, Mac, Mbc, decide_eq_true_eq] at hab hac hbc
    have hmem : (a i, b j, c k) ∈ G.tripartiteTriangleFinset A B C :=
      (SimpleGraph.mem_tripartiteTriangleFinset_iff G A B C _).mpr
        ⟨ha i, hb j, hc k, hab, hbc, hac.symm⟩
    have hclq : ({a i, b j, c k} : Finset V) ∈ G.cliqueFinset 3 :=
      SimpleGraph.mem_cliqueFinset_three_of_mem_tripartiteTriangleFinset hmem
    exact htf _ (SimpleGraph.mem_cliqueFinset_iff.mp hclq)
  rw [isWeightedCyclic_iff] at hcyc'
  rw [weightedEdgeDensity_eq_matDens_two G hsumA hsumB,
    weightedEdgeDensity_eq_matDens_two G hsumA hsumC,
    weightedEdgeDensity_eq_matDens_two G hsumB hsumC] at hcyc'
  exact two_by_two_not_cyclic Mab Mac Mbc htf2 hp0 hp1 hq0 hq1 hr0 hr1 hcyc'

/-- `HasDisjointTriangles G 1` form of `weighted_exists_triangle_of_isWeightedCyclic`. -/
theorem hasDisjointTriangles_one_of_isWeightedCyclic
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B C : Finset V} (hG : G.IsTripartiteWith A B C)
    {w : V → ℝ} (hw : IsTripartiteWeight A B C w)
    (hcyc : IsWeightedCyclic G A B C w) :
    HasDisjointTriangles G 1 :=
  (hasDisjointTriangles_one_iff G).mpr
    (weighted_exists_triangle_of_isWeightedCyclic G hG hw hcyc)

/-- Unweighted golden-ratio bipartite density corollary (`arxiv.tex:82`): any tripartite graph
with nonempty parts whose bipartite density exceeds `(√5 - 1) / 2` contains a triangle. -/
theorem exists_triangle_of_bipartiteDensity_gt_golden
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B C : Finset V} (hG : G.IsTripartiteWith A B C)
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty)
    (hd : (√5 - 1) / 2 < bipartiteDensity G A B C) :
    ¬ G.CliqueFree 3 := by
  let τ : ℝ := (√5 - 1) / 2
  have h1_lt_sqrt5 : (1 : ℝ) < √5 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hτ_pos : 0 < τ := by dsimp [τ]; linarith
  have hs5 : (√5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hτ_sq : τ ^ 2 + τ = 1 := by
    dsimp [τ]
    linear_combination hs5 / 4
  have hpart := (SimpleGraph.isTripartiteWith_iff G A B C).mp hG
  have hAB : Disjoint A B := hpart.1
  have hAC : Disjoint A C := hpart.2.1
  have hBC : Disjoint B C := hpart.2.2.1
  let w : V → ℝ := uniformTripartiteWeight A B C
  have hw : IsTripartiteWeight A B C w :=
    isTripartiteWeight_uniform hAB hAC hBC hA hB hC
  have hdAB : τ < weightedEdgeDensity G A B w := by
    rw [weightedEdgeDensity_uniform_eq G w (fun a ha ↦ uniformTripartiteWeight_mem_left ha)
      (fun b hb ↦ uniformTripartiteWeight_mem_mid hAB hb)]
    exact lt_of_lt_of_le hd (bipartiteDensity_le_ab G A B C)
  have hdAC : τ < weightedEdgeDensity G A C w := by
    rw [weightedEdgeDensity_uniform_eq G w (fun a ha ↦ uniformTripartiteWeight_mem_left ha)
      (fun c hc ↦ uniformTripartiteWeight_mem_right hAC hBC hc)]
    exact lt_of_lt_of_le hd (bipartiteDensity_le_ac G A B C)
  have hdBC : τ < weightedEdgeDensity G B C w := by
    rw [weightedEdgeDensity_uniform_eq G w (fun b hb ↦ uniformTripartiteWeight_mem_mid hAB hb)
      (fun c hc ↦ uniformTripartiteWeight_mem_right hAC hBC hc)]
    exact lt_of_lt_of_le hd (bipartiteDensity_le_bc G A B C)
  have hcyc : IsWeightedCyclic G A B C w := by
    rw [isWeightedCyclic_iff, isCyclicTriple_iff]
    refine ⟨?_, ?_, ?_⟩
    · nlinarith only [hτ_pos, hτ_sq, hdAB, hdAC, hdBC]
    · nlinarith only [hτ_pos, hτ_sq, hdAB, hdAC, hdBC]
    · nlinarith only [hτ_pos, hτ_sq, hdAB, hdAC, hdBC]
  exact weighted_exists_triangle_of_isWeightedCyclic G hG hw hcyc

/-- Concrete non-vacuity sanity example: a 6-vertex 3-partite graph on `Fin 6` with edge density
`3 / 4` on each pair of parts satisfies `IsTripartiteWith`, `IsTripartiteWeight`, and
`IsWeightedCyclic`, and contains a triangle. -/
theorem tripartite_six_density_three_quarters_has_triangle :
    let G : SimpleGraph (Fin 6) :=
      { Adj := fun u v ↦ u.val / 2 ≠ v.val / 2 ∧ ¬ (u.val % 2 = 1 ∧ v.val % 2 = 1)
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun h1 ↦ h.2 ⟨h1.2, h1.1⟩⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
    let A : Finset (Fin 6) := {0, 1}
    let B : Finset (Fin 6) := {2, 3}
    let C : Finset (Fin 6) := {4, 5}
    let w : Fin 6 → ℝ := fun _ ↦ (1 : ℝ) / 2
    G.IsTripartiteWith A B C ∧ IsTripartiteWeight A B C w ∧
      IsWeightedCyclic G A B C w ∧ HasDisjointTriangles G 1 := by
  intro G A B C w
  have htri : G.IsTripartiteWith A B C := by
    rw [SimpleGraph.isTripartiteWith_iff]
    decide
  have hw : IsTripartiteWeight A B C w := by
    rw [isTripartiteWeight_iff]
    refine ⟨fun _ ↦ by norm_num [w], ?_, ?_, ?_⟩ <;>
      · dsimp [A, B, C, w]
        norm_num
  have hdens : ∀ X Y : Finset (Fin 6),
      X ∈ ({A, B, C} : Finset (Finset (Fin 6))) →
      Y ∈ ({A, B, C} : Finset (Finset (Fin 6))) → X ≠ Y →
      weightedEdgeDensity G X Y w = (3 : ℝ) / 4 := by
    intro X Y hX hY hXY
    rw [weightedEdgeDensity_def]
    fin_cases hX <;> fin_cases hY <;>
      first
      | exact absurd rfl hXY
      | (dsimp [A, B, C, G, w]; norm_num)
  have hAB_ne : A ≠ B := by decide
  have hAC_ne : A ≠ C := by decide
  have hBC_ne : B ≠ C := by decide
  have hcyc : IsWeightedCyclic G A B C w := by
    rw [isWeightedCyclic_iff, isCyclicTriple_iff,
      hdens A B (by simp) (by simp) hAB_ne,
      hdens A C (by simp) (by simp) hAC_ne,
      hdens B C (by simp) (by simp) hBC_ne]
    norm_num
  exact ⟨htri, hw, hcyc, hasDisjointTriangles_one_of_isWeightedCyclic G htri hw hcyc⟩

end MainTheorems

end Papers.arxiv_2503_05218
