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


public import Mathlib.Analysis.SpecificLimits.Basic
public import Papers.arxiv_2503_05218.Defs
public import Papers.arxiv_2503_05218.MainTheorem
public import Papers.arxiv_2503_05218.Preliminaries

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 1 Corollaries, Asymptotic Limit, and Hypergraph Comparison

This module formalizes `Corollary 1.4`, the asymptotic limit $\tau_k(n) \to \tau_c$,
the triangle hypergraph matching comparison, and Figure 1 convexity separation from Section 1
of Mingyang Guo and Klas Markström, *Density conditions for $k$ vertex-disjoint triangles in
tripartite graphs* (`arXiv:2503.05218v1`, DOI `10.1002/jgt.70079`), strictly under standard Lean
axioms.

## Main declarations

- `exists_disjointTriangles_of_tauKN_lt_bipartiteDensity`: `Corollary 1.4`
  (`arxiv.tex:135-137`).
- `tauKN_eq_tauC_div`, `continuous_tauC`, `tendsto_tauKN_of_tendsto_div`, `tauC_zero`, `tauC_one`:
  asymptotic limit $\tau_k(n) \to \tau_c$ (`arxiv.tex:139`).
- `triangleHypergraph`, `hasDisjointTriangles_iff_matchingNum_triangleHypergraph`,
  `hasDisjointTriangles_of_hypergraph_bound`, `tauC_lt_hypergraph_threshold`,
  `tauKN_lt_hypergraph_threshold`, `tauC_lt_linear_interp_lt_hypergraph`: hypergraph threshold
  comparison and Figure 1 (`arxiv.tex:141-148`).
-/

public section

namespace Papers.arxiv_2503_05218

open Finset

section CorollaryLimitAndHypergraphComparison

/-- **Corollary** (`Corollary 1.4`, `arxiv.tex:135-137`): if `2 ≤ k`, `5 * k + 2 ≤ n`, and
`tauKN k n < bipartiteDensity G A B C`, then `G` contains `k` vertex-disjoint triangles. -/
theorem exists_disjointTriangles_of_tauKN_lt_bipartiteDensity
    {V : Type*} [Fintype V] [DecidableEq V]
    {k n : ℕ} (hk : 2 ≤ k) (hn : 5 * k + 2 ≤ n)
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B C : Finset V} (hG : G.IsTripartiteWith A B C)
    (hA : A.card = n) (hB : B.card = n) (hC : C.card = n)
    (hd : tauKN k n < bipartiteDensity G A B C) :
    HasDisjointTriangles G k := by
  set ρ : ℝ := bipartiteDensity G A B C
  have hτ_pos := tauKN_pos k (by omega : 0 < n)
  have hτ_root := tauKN_root k (by omega : 0 < n)
  have hρ0 : 0 ≤ ρ := bipartiteDensity_nonneg G A B C
  have hρ1 : ρ ≤ 1 := bipartiteDensity_le_one G A B C
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hkn_le : (k : ℝ) ≤ (n : ℝ) + 1 := by
    have : k ≤ n + 1 := by omega
    exact_mod_cast this
  have hpoly_gt : 0 < (n : ℝ) * ρ ^ 2 + ((n : ℝ) + 1 - (k : ℝ)) * ρ - (n : ℝ) := by
    have h1 : (tauKN k n) ^ 2 < ρ ^ 2 := by nlinarith
    have h2 : ((n : ℝ) + 1 - (k : ℝ)) * tauKN k n ≤ ((n : ℝ) + 1 - (k : ℝ)) * ρ :=
      mul_le_mul_of_nonneg_left hd.le (by linarith)
    nlinarith
  have hρ_self : ρ * (ρ - ((k - 1 : ℕ) : ℝ) / n) + ρ > 1 := by
    have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [hcast]
    have heq : ρ * (ρ - ((k : ℝ) - 1) / n) + ρ - 1 =
        ((n : ℝ) * ρ ^ 2 + ((n : ℝ) + 1 - (k : ℝ)) * ρ - (n : ℝ)) / n := by
      field_simp [hn0.ne']; ring
    linarith [div_pos hpoly_gt hn0]
  have hsub_pos : 0 < ρ - ((k - 1 : ℕ) : ℝ) / n := by
    have : ρ * (ρ - ((k - 1 : ℕ) : ℝ) / n) > 0 := by linarith
    exact (mul_pos_iff_of_pos_left (hτ_pos.trans hd)).mp this
  have hα0 : 0 ≤ (G.edgeDensity A B : ℝ) := by exact_mod_cast G.edgeDensity_nonneg A B
  have hα1 : (G.edgeDensity A B : ℝ) ≤ 1 := by exact_mod_cast G.edgeDensity_le_one A B
  have hβ0 : 0 ≤ (G.edgeDensity A C : ℝ) := by exact_mod_cast G.edgeDensity_nonneg A C
  have hβ1 : (G.edgeDensity A C : ℝ) ≤ 1 := by exact_mod_cast G.edgeDensity_le_one A C
  have hγ0 : 0 ≤ (G.edgeDensity B C : ℝ) := by exact_mod_cast G.edgeDensity_nonneg B C
  have hγ1 : (G.edgeDensity B C : ℝ) ≤ 1 := by exact_mod_cast G.edgeDensity_le_one B C
  have hρα : ρ ≤ (G.edgeDensity A B : ℝ) := bipartiteDensity_le_ab G A B C
  have hρβ : ρ ≤ (G.edgeDensity A C : ℝ) := bipartiteDensity_le_ac G A B C
  have hργ : ρ ≤ (G.edgeDensity B C : ℝ) := bipartiteDensity_le_bc G A B C
  refine main_theorem hk hn G hG hA hB hC ?_
  rw [isKNCyclic_iff]
  refine ⟨⟨hα0, hα1⟩, ⟨hβ0, hβ1⟩, ⟨hγ0, hγ1⟩, by omega, by omega,
    ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- Exact formula `tauKN k n = tauC (((k : ℝ) - 1) / n)` for `0 < n` (`arxiv.tex:139`). -/
theorem tauKN_eq_tauC_div (k : ℕ) {n : ℕ} (hn : 0 < n) :
    tauKN k n = tauC (((k : ℝ) - 1) / (n : ℝ)) := by
  rw [tauKN_def, tauC_def]
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsq : √(((n : ℝ) + 1 - (k : ℝ)) ^ 2 + 4 * (n : ℝ) ^ 2) =
      (n : ℝ) * √((1 - ((k : ℝ) - 1) / (n : ℝ)) ^ 2 + 4) := by
    have hin : ((n : ℝ) + 1 - (k : ℝ)) ^ 2 + 4 * (n : ℝ) ^ 2 =
        (n : ℝ) ^ 2 * ((1 - ((k : ℝ) - 1) / (n : ℝ)) ^ 2 + 4) := by
      field_simp [hnR.ne']; ring
    rw [hin, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hnR.le]
  rw [hsq]
  field_simp [hnR.ne']
  ring

/-- Continuity of `tauC : ℝ → ℝ`. -/
theorem continuous_tauC : Continuous tauC := by
  have h : tauC = fun c ↦ (1 / 2 : ℝ) * (c + √((1 - c) ^ 2 + 4) - 1) := funext tauC_def
  rw [h]
  fun_prop

/-- Asymptotic limit `tauKN (k n) n → tauC c` when `(k n : ℝ) / n → c` (`arxiv.tex:139`). -/
theorem tendsto_tauKN_of_tendsto_div {k : ℕ → ℕ} {c : ℝ}
    (hk : Filter.Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ)) Filter.atTop (nhds c)) :
    Filter.Tendsto (fun n ↦ tauKN (k n) n) Filter.atTop (nhds (tauC c)) := by
  have h1div : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hshift : Filter.Tendsto (fun n : ℕ ↦ ((k n : ℝ) - 1) / (n : ℝ)) Filter.atTop (nhds c) := by
    have hsub := hk.sub h1div
    rw [sub_zero] at hsub
    refine hsub.congr (fun n ↦ ?_)
    ring
  have hcomp := (continuous_tauC.tendsto c).comp hshift
  refine hcomp.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  exact (tauKN_eq_tauC_div (k n) hn).symm

/-- Endpoint value `tauC 0 = (√5 - 1) / 2` (`arxiv.tex:139`). -/
@[simp]
theorem tauC_zero : tauC 0 = (√5 - 1) / 2 := by
  rw [tauC_def]
  norm_num
  ring

/-- Endpoint value `tauC 1 = 1` (`arxiv.tex:139`). -/
@[simp]
theorem tauC_one : tauC 1 = 1 := by
  rw [tauC_def]
  have h4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [h4]

/-- The `3`-uniform triangle hypergraph on `(A, B, C)` whose hyperedges are the triangles of `G`
contained in `A ∪ B ∪ C` (`arxiv.tex:141`). -/
def triangleHypergraph {V : Type*} (G : SimpleGraph V) (A B C : Finset V) : Hypergraph V where
  vertexSet := (A : Set V) ∪ (B : Set V) ∪ (C : Set V)
  edgeSet := {e : Set V | ∃ T : Finset V, G.IsNClique 3 T ∧
    (T : Set V) ⊆ (A : Set V) ∪ (B : Set V) ∪ (C : Set V) ∧ (T : Set V) = e}
  subset_vertexSet_of_mem_edgeSet' _ he := he.choose_spec.2.2 ▸ he.choose_spec.2.1

/-- Definitional unfolding of `triangleHypergraph`. -/
lemma triangleHypergraph_def {V : Type*} (G : SimpleGraph V) (A B C : Finset V) :
    triangleHypergraph G A B C =
      { vertexSet := (A : Set V) ∪ (B : Set V) ∪ (C : Set V)
        edgeSet := {e : Set V | ∃ T : Finset V, G.IsNClique 3 T ∧
          (T : Set V) ⊆ (A : Set V) ∪ (B : Set V) ∪ (C : Set V) ∧ (T : Set V) = e}
        subset_vertexSet_of_mem_edgeSet' := fun _ he ↦
          he.choose_spec.2.2 ▸ he.choose_spec.2.1 } := by rfl

/-- Vertex set of `triangleHypergraph`. -/
@[simp]
lemma triangleHypergraph_vertexSet {V : Type*} (G : SimpleGraph V) (A B C : Finset V) :
    (triangleHypergraph G A B C).vertexSet = (A : Set V) ∪ (B : Set V) ∪ (C : Set V) := by rfl

/-- Hyperedge membership characterization for `triangleHypergraph`. -/
@[simp]
lemma mem_triangleHypergraph_edgeSet_iff {V : Type*} (G : SimpleGraph V) (A B C : Finset V)
    (e : Set V) :
    e ∈ (triangleHypergraph G A B C).edgeSet ↔
      ∃ T : Finset V, G.IsNClique 3 T ∧
        (T : Set V) ⊆ (A : Set V) ∪ (B : Set V) ∪ (C : Set V) ∧ (T : Set V) = e := Iff.rfl

/-- For a balanced tripartite graph `(G, A, B, C)` with parts of size `n`, `triangleHypergraph`
is `n`-balanced `3`-partite. -/
theorem triangleHypergraph_isBalancedPartite {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {A B C : Finset V} (hG : G.IsTripartiteWith A B C)
    {n : ℕ} (hA : A.card = n) (hB : B.card = n) (hC : C.card = n) :
    IsBalancedPartite (triangleHypergraph G A B C) 3 n := by
  classical
  rw [isBalancedPartite_def]
  let P : Fin 3 → Finset V := ![A, B, C]
  refine ⟨P, fun i j hij ↦ ?_, ?_, fun i ↦ by fin_cases i <;> assumption, fun e he i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> dsimp [Function.onFun, P] <;>
      first | exact absurd rfl hij | exact hG.1 | exact hG.2.1 | exact hG.1.symm |
        exact hG.2.2.1 | exact hG.2.1.symm | exact hG.2.2.1.symm
  · ext v
    simp only [Set.mem_iUnion, Finset.mem_coe, triangleHypergraph_vertexSet, Set.mem_union]
    refine ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> tauto, fun hv ↦ ?_⟩
    rcases hv with (h | h) | h
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]
  · rcases (mem_triangleHypergraph_edgeSet_iff G A B C e).mp he with ⟨T, hTcl, _, rfl⟩
    obtain ⟨⟨a, b, c⟩, ⟨ht, hTeq⟩, _⟩ :=
      hG.existsUnique_mem_tripartiteTriangleFinset (SimpleGraph.mem_cliqueFinset_iff.mpr hTcl)
    rw [SimpleGraph.mem_tripartiteTriangleFinset_iff] at ht
    rcases ht with ⟨ha, hb, hc, -, -, -⟩
    dsimp only at ha hb hc hTeq
    have hdisj := hG
    fin_cases i
    · refine ⟨a, ⟨by rw [hTeq]; simp, ha⟩, fun v ⟨hvT, hvA⟩ ↦ ?_⟩
      rw [hTeq, Finset.mem_coe, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hvT
      rcases hvT with rfl | rfl | rfl
      · rfl
      · exact False.elim (Finset.disjoint_left.mp hdisj.1 hvA hb)
      · exact False.elim (Finset.disjoint_left.mp hdisj.2.1 hvA hc)
    · refine ⟨b, ⟨by rw [hTeq]; simp, hb⟩, fun v ⟨hvT, hvB⟩ ↦ ?_⟩
      rw [hTeq, Finset.mem_coe, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hvT
      rcases hvT with rfl | rfl | rfl
      · exact False.elim (Finset.disjoint_left.mp hdisj.1 ha hvB)
      · rfl
      · exact False.elim (Finset.disjoint_left.mp hdisj.2.2.1 hvB hc)
    · refine ⟨c, ⟨by rw [hTeq]; simp, hc⟩, fun v ⟨hvT, hvC⟩ ↦ ?_⟩
      rw [hTeq, Finset.mem_coe, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hvT
      rcases hvT with rfl | rfl | rfl
      · exact False.elim (Finset.disjoint_left.mp hdisj.2.1 ha hvC)
      · exact False.elim (Finset.disjoint_left.mp hdisj.2.2.1 hb hvC)
      · rfl

/-- Matching-number equivalence (`arxiv.tex:141`): `G` has `k` vertex-disjoint triangles iff
`triangleHypergraph G A B C` has matching number at least `k`. -/
theorem hasDisjointTriangles_iff_matchingNum_triangleHypergraph
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {A B C : Finset V} (hG : G.IsTripartiteWith A B C) (k : ℕ) :
    HasDisjointTriangles G k ↔ (k : ℕ∞) ≤ (triangleHypergraph G A B C).matchingNum := by
  classical
  let H := triangleHypergraph G A B C
  have huniv : (A : Set V) ∪ (B : Set V) ∪ (C : Set V) = Set.univ := by
    have := hG.2.2.2.1
    rw [← Finset.coe_union, ← Finset.coe_union, this, Finset.coe_univ]
  constructor
  · intro hhas
    rcases (hasDisjointTriangles_def _ _).mp hhas with ⟨𝓣, hcard, hcl, hdisj⟩
    let M : Finset (Set V) := 𝓣.image (fun T : Finset V ↦ (T : Set V))
    have hM_card : M.card = k := by
      rw [Finset.card_image_of_injective _ Finset.coe_injective, hcard]
    have hM_match : H.IsMatching (M : Set (Set V)) := by
      rw [Hypergraph.isMatching_iff]
      refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩
      · rcases Finset.mem_image.mp he with ⟨T, hT, rfl⟩
        exact ⟨T, hcl T hT, huniv ▸ Set.subset_univ _, rfl⟩
      · rcases Finset.mem_image.mp (Finset.mem_coe.mp he₁) with ⟨T₁, hT₁, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_coe.mp he₂) with ⟨T₂, hT₂, rfl⟩
        exact Finset.disjoint_coe.mpr (hdisj hT₁ hT₂ fun h ↦ hne (h ▸ rfl))
    calc
      (k : ℕ∞) = (M.card : ℕ∞) := by rw [hM_card]
      _ = (M : Set (Set V)).encard := (Set.encard_coe_eq_coe_finsetCard M).symm
      _ ≤ H.matchingNum := hM_match.encard_le_matchingNum
  · intro hk
    have hVfin : H.vertexSet.Finite := Set.toFinite _
    obtain ⟨M, hM, hMcard⟩ :=
      Hypergraph.exists_finset_matching_encard_eq_matchingNum (Hypergraph.matchingNum_lt_top hVfin)
    have hkM : k ≤ M.card := by
      have : (k : ℕ∞) ≤ (M.card : ℕ∞) := hMcard.symm ▸ hk
      exact Nat.cast_le.mp this
    have hex : ∀ e ∈ M, ∃ T : Finset V, G.IsNClique 3 T ∧ (T : Set V) = e := fun e he ↦ by
      rcases (mem_triangleHypergraph_edgeSet_iff G A B C e).mp (hM.1 he) with ⟨T, hTcl, _, rfl⟩
      exact ⟨T, hTcl, rfl⟩
    let toFin (e : Set V) : Finset V := if h : e ∈ M then (hex e h).choose else ∅
    have htoFin_coe : ∀ e ∈ M, (toFin e : Set V) = e := fun e he ↦ by
      simp only [toFin, he, dite_true]; exact (hex e he).choose_spec.2
    have htoFin_cl : ∀ e ∈ M, G.IsNClique 3 (toFin e) := fun e he ↦ by
      simp only [toFin, he, dite_true]; exact (hex e he).choose_spec.1
    have htoFin_inj : Set.InjOn toFin (M : Set (Set V)) := fun e₁ he₁ e₂ he₂ heq ↦ by
      rw [← htoFin_coe e₁ he₁, ← htoFin_coe e₂ he₂, heq]
    let 𝓣 := M.image toFin
    have h𝓣_card : 𝓣.card = M.card := Finset.card_image_of_injOn htoFin_inj
    have hhas : HasDisjointTriangles G M.card := (hasDisjointTriangles_def _ _).mpr
      ⟨𝓣, h𝓣_card, fun T hT ↦ by
        rcases Finset.mem_image.mp hT with ⟨e, he, rfl⟩; exact htoFin_cl e he,
      fun T₁ hT₁ T₂ hT₂ hne ↦ by
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hT₁) with ⟨e₁, he₁, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hT₂) with ⟨e₂, he₂, rfl⟩
        have he12 : e₁ ≠ e₂ := fun h ↦ hne (h ▸ rfl)
        have hd := hM.2 he₁ he₂ he12
        rw [← htoFin_coe e₁ he₁, ← htoFin_coe e₂ he₂] at hd
        exact Finset.disjoint_coe.mp hd⟩
    exact hhas.mono hkM

private lemma ncard_edgeSet_triangleHypergraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B C : Finset V} (hG : G.IsTripartiteWith A B C) :
    (triangleHypergraph G A B C).edgeSet.ncard = (G.cliqueFinset 3).card := by
  have huniv : (A : Set V) ∪ (B : Set V) ∪ (C : Set V) = Set.univ := by
    have := hG.2.2.2.1
    rw [← Finset.coe_union, ← Finset.coe_union, this, Finset.coe_univ]
  have himg : (triangleHypergraph G A B C).edgeSet =
      (fun T : Finset V ↦ (T : Set V)) '' (G.cliqueFinset 3 : Set (Finset V)) := by
    ext e
    simp only [mem_triangleHypergraph_edgeSet_iff, Set.mem_image, Finset.mem_coe,
      SimpleGraph.mem_cliqueFinset_iff]
    exact ⟨fun ⟨T, hT, _, hTe⟩ ↦ ⟨T, hT, hTe⟩,
      fun ⟨T, hT, hTe⟩ ↦ ⟨T, hT, huniv ▸ Set.subset_univ _, hTe⟩⟩
  rw [himg, Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset]

/-- Elementary union-bound triangle count lower bound: in any balanced `n`-tripartite graph on
`(A, B, C)`, `(G.cliqueFinset 3).card ≥ n^3 * (α + β + γ - 2)`. -/
theorem card_cliqueFinset_three_ge_of_edgeDensity {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B C : Finset V} (hG : G.IsTripartiteWith A B C)
    {n : ℕ} (hn : 0 < n) (hA : A.card = n) (hB : B.card = n) (hC : C.card = n) :
    (n : ℝ) ^ 3 * ((G.edgeDensity A B : ℝ) + (G.edgeDensity A C : ℝ) +
      (G.edgeDensity B C : ℝ) - 2) ≤ ((G.cliqueFinset 3).card : ℝ) := by
  rw [hG.card_cliqueFinset_three_eq]
  let miss := (A ×ˢ (B ×ˢ C)) \ G.tripartiteTriangleFinset A B C
  let M_AB := ((A ×ˢ B).filter (fun p ↦ ¬ G.Adj p.1 p.2)) ×ˢ C
  let M_AC := ((A ×ˢ C).filter (fun p ↦ ¬ G.Adj p.1 p.2)) ×ˢ B
  let M_BC := A ×ˢ ((B ×ˢ C).filter (fun p ↦ ¬ G.Adj p.1 p.2))
  have hsub : miss ⊆ M_AB.map ⟨fun p ↦ (p.1.1, p.1.2, p.2),
      fun x y h ↦ by simp only [Prod.mk.injEq] at h; exact Prod.ext (Prod.ext h.1 h.2.1) h.2.2⟩ ∪
      M_AC.map ⟨fun p ↦ (p.1.1, p.2, p.1.2),
      fun x y h ↦ by simp only [Prod.mk.injEq] at h; exact Prod.ext (Prod.ext h.1 h.2.2) h.2.1⟩ ∪
      M_BC := fun t ht ↦ by
    rcases Finset.mem_sdiff.mp ht with ⟨htprod, hntri⟩
    rcases Finset.mem_product.mp htprod with ⟨ht1, ht23⟩
    rcases Finset.mem_product.mp ht23 with ⟨ht2, ht3⟩
    rw [SimpleGraph.mem_tripartiteTriangleFinset_iff] at hntri
    by_cases h12 : G.Adj t.1 t.2.1
    · by_cases h23 : G.Adj t.2.1 t.2.2
      · have h13 : ¬ G.Adj t.1 t.2.2 := fun h ↦ hntri ⟨ht1, ht2, ht3, h12, h23, h.symm⟩
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_map.mpr
          ⟨((t.1, t.2.2), t.2.1), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨ht1, ht3⟩, h13⟩, ht2⟩, rfl⟩))
      · exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨ht1, Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨ht2, ht3⟩, h23⟩⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_map.mpr
        ⟨((t.1, t.2.1), t.2.2), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨ht1, ht2⟩, h12⟩, ht3⟩, rfl⟩))
  have hmiss_le : miss.card ≤ M_AB.card + M_AC.card + M_BC.card := by
    have hc := Finset.card_le_card hsub
    have hu1 := Finset.card_union_le
      (M_AB.map ⟨fun p ↦ (p.1.1, p.1.2, p.2),
        fun x y h ↦ by simp only [Prod.mk.injEq] at h; exact Prod.ext (Prod.ext h.1 h.2.1) h.2.2⟩ ∪
        M_AC.map ⟨fun p ↦ (p.1.1, p.2, p.1.2),
        fun x y h ↦ by simp only [Prod.mk.injEq] at h; exact Prod.ext (Prod.ext h.1 h.2.2) h.2.1⟩)
      M_BC
    have hu2 := Finset.card_union_le
      (M_AB.map ⟨fun p ↦ (p.1.1, p.1.2, p.2),
        fun x y h ↦ by simp only [Prod.mk.injEq] at h; exact Prod.ext (Prod.ext h.1 h.2.1) h.2.2⟩)
      (M_AC.map ⟨fun p ↦ (p.1.1, p.2, p.1.2),
        fun x y h ↦ by simp only [Prod.mk.injEq] at h; exact Prod.ext (Prod.ext h.1 h.2.2) h.2.1⟩)
    rw [Finset.card_map, Finset.card_map] at hu2
    omega
  have htri_sub : G.tripartiteTriangleFinset A B C ⊆ A ×ˢ (B ×ˢ C) := Finset.filter_subset _ _
  have hprod_card : (A ×ˢ (B ×ˢ C)).card = n ^ 3 := by
    rw [Finset.card_product, Finset.card_product, hA, hB, hC]; ring
  have hsum_tri : (G.tripartiteTriangleFinset A B C).card + miss.card = n ^ 3 := by
    have hs := Finset.card_sdiff_add_card_inter (A ×ˢ (B ×ˢ C)) (G.tripartiteTriangleFinset A B C)
    rw [Finset.inter_eq_right.mpr htri_sub, hprod_card] at hs
    dsimp [miss]; omega
  have hpair_comp : ∀ X Y : Finset V, X.card = n → Y.card = n →
      ((X ×ˢ Y).filter (fun p ↦ ¬ G.Adj p.1 p.2)).card + (G.interedges X Y).card = n * n := by
    intro X Y hX hY
    have hcomp := Finset.card_filter_add_card_filter_not (s := X ×ˢ Y)
      (fun p : V × V ↦ G.Adj p.1 p.2)
    rw [← SimpleGraph.interedges_def, Finset.card_product, hX, hY] at hcomp
    omega
  have hcAB := hpair_comp A B hA hB
  have hcAC := hpair_comp A C hA hC
  have hcBC := hpair_comp B C hB hC
  have hMAB : M_AB.card = ((A ×ˢ B).filter (fun p ↦ ¬ G.Adj p.1 p.2)).card * n := by
    rw [Finset.card_product, hC]
  have hMAC : M_AC.card = ((A ×ˢ C).filter (fun p ↦ ¬ G.Adj p.1 p.2)).card * n := by
    rw [Finset.card_product, hB]
  have hMBC : M_BC.card = n * ((B ×ˢ C).filter (fun p ↦ ¬ G.Adj p.1 p.2)).card := by
    rw [Finset.card_product, hA]
  have hnat_bound : 2 * n ^ 3 + (G.tripartiteTriangleFinset A B C).card ≥
      ((G.interedges A B).card + (G.interedges A C).card + (G.interedges B C).card) * n := by
    nlinarith only [hmiss_le, hsum_tri, hcAB, hcAC, hcBC, hMAB, hMAC, hMBC]
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hboundR : ((G.interedges A B).card : ℝ) * n + ((G.interedges A C).card : ℝ) * n +
      ((G.interedges B C).card : ℝ) * n - 2 * (n : ℝ) ^ 3 ≤
      ((G.tripartiteTriangleFinset A B C).card : ℝ) := by
    have : 2 * (n : ℝ) ^ 3 + ((G.tripartiteTriangleFinset A B C).card : ℝ) ≥
        (((G.interedges A B).card : ℝ) + ((G.interedges A C).card : ℝ) +
          ((G.interedges B C).card : ℝ)) * (n : ℝ) := by exact_mod_cast hnat_bound
    linarith
  rw [SimpleGraph.edgeDensity_def, SimpleGraph.edgeDensity_def, SimpleGraph.edgeDensity_def,
    hA, hB, hC]
  push_cast
  have hid : (n : ℝ) ^ 3 * (((G.interedges A B).card : ℝ) / (n * n) +
      ((G.interedges A C).card : ℝ) / (n * n) +
      ((G.interedges B C).card : ℝ) / (n * n) - 2) =
      ((G.interedges A B).card : ℝ) * n + ((G.interedges A C).card : ℝ) * n +
        ((G.interedges B C).card : ℝ) * n - 2 * (n : ℝ) ^ 3 := by
    field_simp [hnR.ne']
  linarith

/-- Unconditional hypergraph bound (`arxiv.tex:141`): combining Aharoni--Howard matching
and `card_cliqueFinset_three_ge_of_edgeDensity` gives `HasDisjointTriangles G k` whenever
`((k - 1 : ℕ) : ℝ) / n < α + β + γ - 2`. -/
theorem hasDisjointTriangles_of_hypergraph_bound
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B C : Finset V} (hG : G.IsTripartiteWith A B C)
    {n k : ℕ} (hn : 0 < n) (hA : A.card = n) (hB : B.card = n) (hC : C.card = n)
    (hd : ((k - 1 : ℕ) : ℝ) / n < (G.edgeDensity A B : ℝ) + (G.edgeDensity A C : ℝ) +
      (G.edgeDensity B C : ℝ) - 2) :
    HasDisjointTriangles G k := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hcl_ge := card_cliqueFinset_three_ge_of_edgeDensity G hG hn hA hB hC
  have hmul : ((k - 1 : ℕ) : ℝ) * (n : ℝ) ^ 2 < ((G.cliqueFinset 3).card : ℝ) := by
    have heq : ((k - 1 : ℕ) : ℝ) / n * (n : ℝ) ^ 3 = ((k - 1 : ℕ) : ℝ) * (n : ℝ) ^ 2 := by
      field_simp [hnR.ne']
    have hlt := mul_lt_mul_of_pos_right hd (pow_pos hnR 3)
    linarith
  have hnat : (k - 1) * n ^ (3 - 1) < (triangleHypergraph G A B C).edgeSet.ncard := by
    rw [ncard_edgeSet_triangleHypergraph G hG]
    exact_mod_cast hmul
  have hbal := triangleHypergraph_isBalancedPartite G hG hA hB hC
  exact (hasDisjointTriangles_iff_matchingNum_triangleHypergraph G hG k).mpr
    (aharoni_howard_balanced_partite_matching (by decide : 1 ≤ 3) hn hbal hnat)

/-- Uniform bipartite density form of `hasDisjointTriangles_of_hypergraph_bound`:
`(2 + ((k - 1 : ℕ) : ℝ) / n) / 3 < bipartiteDensity G A B C → HasDisjointTriangles G k`. -/
theorem hasDisjointTriangles_of_hypergraph_uniform_bound
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B C : Finset V} (hG : G.IsTripartiteWith A B C)
    {n k : ℕ} (hn : 0 < n) (hA : A.card = n) (hB : B.card = n) (hC : C.card = n)
    (hd : (2 + ((k - 1 : ℕ) : ℝ) / n) / 3 < bipartiteDensity G A B C) :
    HasDisjointTriangles G k := by
  have h1 := lt_of_lt_of_le hd (bipartiteDensity_le_ab G A B C)
  have h2 := lt_of_lt_of_le hd (bipartiteDensity_le_ac G A B C)
  have h3 := lt_of_lt_of_le hd (bipartiteDensity_le_bc G A B C)
  exact hasDisjointTriangles_of_hypergraph_bound G hG hn hA hB hC (by linarith)

/-- Strict improvement of the asymptotic exact threshold `tauC c` over the unconditional hypergraph
threshold `(2 + c) / 3` for all `0 ≤ c < 1` (`arxiv.tex:141`). -/
theorem tauC_lt_hypergraph_threshold {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    tauC c < (2 + c) / 3 := by
  rw [tauC_def]
  have hpos : 0 ≤ 7 - c := by linarith
  have hsq_lt : (3 * √((1 - c) ^ 2 + 4)) ^ 2 < (7 - c) ^ 2 := by
    have hs : (√((1 - c) ^ 2 + 4)) ^ 2 = (1 - c) ^ 2 + 4 := Real.sq_sqrt (by positivity)
    have hdiff : (7 - c) ^ 2 - 9 * ((1 - c) ^ 2 + 4) = 4 * (1 - c) * (1 + 2 * c) := by ring
    have h4 : 0 < 4 * (1 - c) * (1 + 2 * c) := by nlinarith
    nlinarith
  have hrt : 3 * √((1 - c) ^ 2 + 4) < 7 - c := by
    by_contra! hle
    have : (7 - c) ^ 2 ≤ (3 * √((1 - c) ^ 2 + 4)) ^ 2 := by nlinarith
    linarith
  linarith

/-- Finite-order strict improvement `tauKN k n < (2 + ((k - 1 : ℕ) : ℝ) / n) / 3` for
`1 ≤ k ≤ n`. -/
theorem tauKN_lt_hypergraph_threshold {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    tauKN k n < (2 + ((k - 1 : ℕ) : ℝ) / n) / 3 := by
  have hn : 0 < n := by omega
  have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk, Nat.cast_one]
  rw [tauKN_eq_tauC_div k hn, hcast]
  have hk1R : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hc0 : 0 ≤ ((k : ℝ) - 1) / n := div_nonneg (by linarith) (Nat.cast_nonneg n)
  have hc1 : ((k : ℝ) - 1) / n < 1 := by
    have : (k : ℝ) - 1 < n := by
      have : (k : ℝ) ≤ n := by exact_mod_cast hkn
      linarith
    exact (div_lt_one (Nat.cast_pos.mpr hn)).mpr this
  exact tauC_lt_hypergraph_threshold hc0 hc1

/-- Strict convexity separation (`Figure 1` in `arxiv.tex:143-148`): for `0 < c < 1`, `tauC c` lies
strictly below the linear interpolation `(1 - c) * ((√5 - 1) / 2) + c` between its endpoints, which
in turn lies strictly below `(2 + c) / 3`. -/
theorem tauC_lt_linear_interp_lt_hypergraph {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    tauC c < (1 - c) * ((√5 - 1) / 2) + c ∧
      (1 - c) * ((√5 - 1) / 2) + c < (2 + c) / 3 := by
  have hs5_2 : (2 : ℝ) < √5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs5_73 : √5 < 7 / 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  constructor
  · rw [tauC_def]
    have hs5sq : (√5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hsq : (√((1 - c) ^ 2 + 4)) ^ 2 = (1 - c) ^ 2 + 4 := Real.sq_sqrt (by positivity)
    have hpos : 0 < (1 - c) * √5 + 2 * c := by positivity
    have hdiff : ((1 - c) * √5 + 2 * c) ^ 2 - ((1 - c) ^ 2 + 4) =
        4 * c * (1 - c) * (√5 - 2) := by
      linear_combination (1 - c) ^ 2 * hs5sq
    have h4 : 0 < 4 * c * (1 - c) * (√5 - 2) :=
      mul_pos (mul_pos (mul_pos (by norm_num) hc0) (by linarith)) (by linarith)
    have hrt : √((1 - c) ^ 2 + 4) < (1 - c) * √5 + 2 * c := by
      by_contra! hle
      have : ((1 - c) * √5 + 2 * c) ^ 2 ≤ (√((1 - c) ^ 2 + 4)) ^ 2 := by nlinarith
      linarith
    linarith
  · have hτ : (√5 - 1) / 2 < 2 / 3 := by linarith
    nlinarith

end CorollaryLimitAndHypergraphComparison

end Papers.arxiv_2503_05218
