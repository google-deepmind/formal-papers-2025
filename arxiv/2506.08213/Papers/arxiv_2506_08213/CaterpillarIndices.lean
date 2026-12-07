module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasem Hamoud, Artem Kornosov, "Degree
   Sequence of Albertson and σ-Indices on Trees of Order n ≥ 3", arXiv:2506.08213,
   https://arxiv.org/abs/2506.08213. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Caterpillar.Parameterized
public import Papers.arxiv_2506_08213.Indices

import PaperLib.Combinatorics.Caterpillar.Classification
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Albertson and Sigma Indices of Balanced and General Caterpillar Trees

Formalization of Sections 3 and 4 of Hamoud and Kornosov (`arXiv:2506.08213v3`), evaluating the
Albertson irregularity index $\mathrm{irr}$ and the $\sigma$-irregularity index $\sigma$
on balanced caterpillars $C(n, m)$ (`SimpleGraph.caterpillarGraph (fun _ : Fin n ↦ m)`) and
general caterpillars with prescribed spine degree sequence $(d_1, \dots, d_n)$.

## Main declarations

- **General parameterized caterpillar formulas**:
  `Papers.arxiv_2506_08213.albertsonIndex_caterpillarGraph`,
  `Papers.arxiv_2506_08213.albertsonIrregularity_caterpillarGraph`,
  `Papers.arxiv_2506_08213.sigmaIndex_caterpillarGraph`,
  `Papers.arxiv_2506_08213.sigmaIrregularity_caterpillarGraph`,
  `Papers.arxiv_2506_08213.IsCaterpillar.exists_albertsonIndex_caterpillarGraph`,
  `Papers.arxiv_2506_08213.IsCaterpillar.exists_sigmaIndex_caterpillarGraph`.
- **Balanced caterpillars $C(n, m)$**:
  `Papers.arxiv_2506_08213.balancedCaterpillar`,
  `Papers.arxiv_2506_08213.albertsonIndex_balancedCaterpillar_one`,
  `Papers.arxiv_2506_08213.albertsonIrregularity_balancedCaterpillar_one`,
  `Papers.arxiv_2506_08213.albertsonIndex_balancedCaterpillar_one_formula`,
  `Papers.arxiv_2506_08213.albertsonIndex_balancedCaterpillar_two`,
  `Papers.arxiv_2506_08213.albertsonIrregularity_balancedCaterpillar_two`,
  `Papers.arxiv_2506_08213.albertsonIndex_balancedCaterpillar_two_formula`,
  `Papers.arxiv_2506_08213.albertsonIndex_balancedCaterpillar_of_three_le`,
  `Papers.arxiv_2506_08213.albertsonIrregularity_balancedCaterpillar_of_three_le`,
  `Papers.arxiv_2506_08213.albertsonIndex_balancedCaterpillar_three`,
  `Papers.arxiv_2506_08213.albertsonIrregularity_balancedCaterpillar_three`,
  `Papers.arxiv_2506_08213.albertsonIndex_balancedCaterpillar_unique`,
  `Papers.arxiv_2506_08213.albertsonIndex_balancedCaterpillar_perm_eq`,
  `Papers.arxiv_2506_08213.albertsonIrregularity_balancedCaterpillar_perm_eq`,
  `Papers.arxiv_2506_08213.sigmaIndex_balancedCaterpillar_one`,
  `Papers.arxiv_2506_08213.sigmaIrregularity_balancedCaterpillar_one`,
  `Papers.arxiv_2506_08213.sigmaIndex_balancedCaterpillar_two`,
  `Papers.arxiv_2506_08213.sigmaIrregularity_balancedCaterpillar_two`,
  `Papers.arxiv_2506_08213.sigmaIndex_balancedCaterpillar_of_three_le`,
  `Papers.arxiv_2506_08213.sigmaIrregularity_balancedCaterpillar_of_three_le`.
- **General spine-degree caterpillars**:
  `Papers.arxiv_2506_08213.IsSpineDegreeSeq`,
  `Papers.arxiv_2506_08213.spineLeafCount`,
  `Papers.arxiv_2506_08213.spineDegreeCaterpillar`,
  `Papers.arxiv_2506_08213.degree_spineDegreeCaterpillar_inl`,
  `Papers.arxiv_2506_08213.albertsonIndex_spineDegreeCaterpillar`,
  `Papers.arxiv_2506_08213.albertsonIrregularity_spineDegreeCaterpillar`,
  `Papers.arxiv_2506_08213.sigmaIndex_spineDegreeCaterpillar`,
  `Papers.arxiv_2506_08213.sigmaIrregularity_spineDegreeCaterpillar`.
- **Section 4 corollaries, comparisons, and worked examples**:
  `Papers.arxiv_2506_08213.albertsonIndex_balancedCaterpillar_diag`,
  `Papers.arxiv_2506_08213.albertsonIrregularity_balancedCaterpillar_diag`,
  `Papers.arxiv_2506_08213.albertsonIndex_lt_sigmaIndex_balancedCaterpillar`,
  `Papers.arxiv_2506_08213.albertsonIrregularity_lt_sigmaIrregularity_balancedCaterpillar`,
  `Papers.arxiv_2506_08213.paperSigmaExpr`,
  `Papers.arxiv_2506_08213.paperSigmaExpr_comparison_Icc`,
  `Papers.arxiv_2506_08213.sigmaIndex_spineDegreeCaterpillar_three`,
  `Papers.arxiv_2506_08213.sigmaIrregularity_spineDegreeCaterpillar_three`,
  `Papers.arxiv_2506_08213.albertsonIndex_spineDegreeCaterpillar_four`,
  `Papers.arxiv_2506_08213.albertsonIrregularity_spineDegreeCaterpillar_four`,
  `Papers.arxiv_2506_08213.sigmaIndex_spineDegreeCaterpillar_four`,
  `Papers.arxiv_2506_08213.sigmaIrregularity_spineDegreeCaterpillar_four`,
  `Papers.arxiv_2506_08213.example1_albertsonIndex_cases`,
  `Papers.arxiv_2506_08213.example1_sigmaIndex_cases`,
  `Papers.arxiv_2506_08213.example1_case2_albertsonIndex_and_sigmaIndex`,
  `Papers.arxiv_2506_08213.example2_albertsonIndex_cases`.

## Source correspondence

Corresponds to Sections 3 and 4 of `main.tex`
(`arXiv:2506.08213v3`):
- Proposition 3.1: `albertsonIndex_balancedCaterpillar_one`,
  `albertsonIrregularity_balancedCaterpillar_one`,
  `albertsonIndex_balancedCaterpillar_one_formula`, `albertsonIndex_balancedCaterpillar_two`,
  `albertsonIrregularity_balancedCaterpillar_two`,
  `albertsonIndex_balancedCaterpillar_two_formula`,
  `albertsonIndex_balancedCaterpillar_of_three_le`,
  `albertsonIrregularity_balancedCaterpillar_of_three_le`.
- Proposition 3.2: `albertsonIndex_balancedCaterpillar_three`,
  `albertsonIrregularity_balancedCaterpillar_three`,
  `albertsonIndex_balancedCaterpillar_unique`,
  `albertsonIndex_balancedCaterpillar_perm_eq`,
  `albertsonIrregularity_balancedCaterpillar_perm_eq`.
- Proposition 3.3 (repaired formula): `sigmaIndex_balancedCaterpillar_one`,
  `sigmaIrregularity_balancedCaterpillar_one`,
  `sigmaIndex_balancedCaterpillar_two`, `sigmaIrregularity_balancedCaterpillar_two`,
  `sigmaIndex_balancedCaterpillar_of_three_le`,
  `sigmaIrregularity_balancedCaterpillar_of_three_le`.
- Proposition 3.4: `albertsonIndex_spineDegreeCaterpillar`,
  `albertsonIrregularity_spineDegreeCaterpillar`.
- Repaired Hypothesize 2, Hypothesize 3, Hypothesize 4:
  `sigmaIndex_spineDegreeCaterpillar_three`, `sigmaIrregularity_spineDegreeCaterpillar_three`,
  `albertsonIndex_spineDegreeCaterpillar_four`,
  `albertsonIrregularity_spineDegreeCaterpillar_four`,
  `sigmaIndex_spineDegreeCaterpillar_four`, `sigmaIrregularity_spineDegreeCaterpillar_four`.
- Corollary 4.1: `albertsonIndex_balancedCaterpillar_diag`,
  `albertsonIrregularity_balancedCaterpillar_diag`.
- Corollary 4.2 & Table 1: `albertsonIndex_lt_sigmaIndex_balancedCaterpillar`,
  `albertsonIrregularity_lt_sigmaIrregularity_balancedCaterpillar`,
  `paperSigmaExpr_comparison_Icc`.
- Examples 1 & 2: `example1_albertsonIndex_cases`, `example1_sigmaIndex_cases`,
  `example1_case2_albertsonIndex_and_sigmaIndex`, `example2_albertsonIndex_cases`.

## Formalization notes

Proposition 3.3 states $\sigma(C(n, m)) = 2m^3 + m - 2$ for all $n \ge 2$, omitting the
$(n - 2)$ interior spine blocks $m(m + 1)^2$ and the $2$ spine-edge contributions for $n \ge 3$;
Hypothesize 2, 3, and 4 similarly omit or miswrite the interior pendant and spine-edge terms;
Corollary 4.2 includes $(n, m) = (7, 5)$ where $202 < 253$; and Example 1 misstates
$\mathrm{irr}$ and $\sigma$ on permutations of $(10, 8, 3, 2)$.
See `Papers/arxiv_2506_08213/Errata.lean` and `Papers/arxiv_2506_08213/README.md`
(`## Refuted Key Results` and `## Formalization Notes`).
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2506_08213

/-! ### 1. General Parameterized Caterpillar Index Formulas -/

section ParameterizedCaterpillar

private lemma sum_fin_eq_endpoints_add_interior {n : ℕ} (hn : 2 ≤ n) (g : Fin n → ℕ) :
    ∑ i : Fin n, g i =
      g ⟨0, by omega⟩ + g ⟨n - 1, by omega⟩ +
        ∑ k : Fin (n - 2), g ⟨k.val + 1, by omega⟩ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have hlast : (Fin.last m).succ = ⟨m + 2 - 1, by omega⟩ := Fin.ext rfl
  rw [hlast, ← add_assoc, add_right_comm (g 0)]
  congr 1

private lemma one_le_degree_caterpillarGraph_inl {n : ℕ} (hn : 2 ≤ n) (p : Fin n → ℕ)
    (i : Fin n) : 1 ≤ (caterpillarGraph p).degree (.inl i) := by
  by_cases hend : i.val = 0 ∨ i.val + 1 = n
  · rw [degree_caterpillarGraph_inl_of_endpoint p hn hend]
    omega
  · have hi0 : 0 < i.val := by omega
    have hir : i.val + 1 < n := by have := i.isLt; omega
    rw [degree_caterpillarGraph_inl_of_interior p hi0 hir]
    omega

private lemma neighborFinset_caterpillarGraph_inr {n : ℕ} (p : Fin n → ℕ)
    (i : Fin n) (k : Fin (p i)) :
    (caterpillarGraph p).neighborFinset (.inr ⟨i, k⟩) = {.inl i} := by
  ext w
  simp only [mem_neighborFinset, Finset.mem_singleton]
  rcases w with j | y
  · simp [eq_comm]
  · simp

private lemma neighborFinset_caterpillarGraph_inl {n : ℕ} (p : Fin n → ℕ) (i : Fin n) :
    (caterpillarGraph p).neighborFinset (.inl i) =
      ((pathGraph n).neighborFinset i).image Sum.inl ∪
        Finset.univ.image (fun k : Fin (p i) ↦
          (Sum.inr ⟨i, k⟩ : Fin n ⊕ (Σ j : Fin n, Fin (p j)))) := by
  ext w
  rcases w with j | ⟨j, k⟩
  · simp
  · simp only [mem_neighborFinset, caterpillarGraph_adj_inl_inr, Finset.mem_union,
      Finset.mem_image, Finset.mem_univ, true_and, reduceCtorEq, and_false, exists_false,
      Sum.inr.injEq, false_or]
    exact ⟨fun h ↦ by cases h; exact ⟨k, rfl⟩,
      fun ⟨k', hk'⟩ ↦ (Sigma.mk.inj_iff.mp hk').1⟩

private lemma disjoint_spine_pendant_neighbors {n : ℕ} (p : Fin n → ℕ) (i : Fin n) :
    Disjoint (((pathGraph n).neighborFinset i).image Sum.inl)
      (Finset.univ.image (fun k : Fin (p i) ↦
        (Sum.inr ⟨i, k⟩ : Fin n ⊕ (Σ j : Fin n, Fin (p j))))) := by
  rw [Finset.disjoint_left]
  intro _ h1 h2
  rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
  rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
  exact Sum.inl_ne_inr h.symm

private lemma sum_path_neighbor_symm {n : ℕ} (hn : 2 ≤ n) (f : Fin n → Fin n → ℕ)
    (hf : ∀ i j, f i j = f j i) :
    ∑ i : Fin n, ∑ j ∈ (pathGraph n).neighborFinset i, f i j =
      2 * ∑ k : Fin (n - 1), f ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩ := by
  have hnode : ∀ i : Fin n, ∑ j ∈ (pathGraph n).neighborFinset i, f i j =
      (if h : 0 < i.val then f i ⟨i.val - 1, by have := i.2; omega⟩ else 0) +
        (if h : i.val + 1 < n then f i ⟨i.val + 1, h⟩ else 0) := by
    intro i
    have hilt : i.1 < n := i.2
    by_cases h0 : 0 < i.val <;> by_cases h1 : i.val + 1 < n
    · have hnb : (pathGraph n).neighborFinset i =
          {⟨i.val - 1, by omega⟩, ⟨i.val + 1, h1⟩} := by
        ext j
        simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_insert, Finset.mem_singleton,
          Fin.ext_iff]
        omega
      rw [hnb, Finset.sum_pair (by simp [Fin.ext_iff])]
      simp [h0, h1]
    · have hnb : (pathGraph n).neighborFinset i = {⟨i.val - 1, by omega⟩} := by
        ext j
        simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_singleton, Fin.ext_iff]
        omega
      rw [hnb, Finset.sum_singleton]
      simp [h0, h1]
    · have hnb : (pathGraph n).neighborFinset i = {⟨i.val + 1, h1⟩} := by
        ext j
        simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_singleton, Fin.ext_iff]
        omega
      rw [hnb, Finset.sum_singleton]
      simp [h0, h1]
    · omega
  simp_rw [hnode, Finset.sum_add_distrib]
  have hprev : ∑ i : Fin n, (if h : 0 < i.val then f i ⟨i.val - 1, by have := i.2; omega⟩ else 0) =
      ∑ k : Fin (n - 1), f ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩ := by
    rw [Finset.sum_dite]
    simp only [Finset.sum_const_zero, add_zero]
    refine Finset.sum_bij
      (fun i _ ↦ (⟨i.1.val - 1, by have := i.1.2; omega⟩ : Fin (n - 1)))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ b _ h ↦ by
        have ha := (Finset.mem_filter.mp a.2).2
        have hb := (Finset.mem_filter.mp b.2).2
        have hval := congrArg Fin.val h
        simp only at hval
        exact Subtype.ext (Fin.ext (by omega)))
      (fun k _ ↦ ⟨⟨⟨k.val + 1, by have := k.2; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_lt_succ k.val⟩⟩,
        Finset.mem_univ _,
        Fin.ext rfl⟩)
      (fun i _ ↦ by
        have hi := (Finset.mem_filter.mp i.2).2
        have hilt := i.1.2
        rw [hf i.1 ⟨i.1.val - 1, by omega⟩]
        congr 1
        exact Fin.ext (by dsimp; omega))
  have hnext : ∑ i : Fin n, (if h : i.val + 1 < n then f i ⟨i.val + 1, h⟩ else 0) =
      ∑ k : Fin (n - 1), f ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩ := by
    rw [Finset.sum_dite]
    simp only [Finset.sum_const_zero, add_zero]
    refine Finset.sum_bij
      (fun i _ ↦ (⟨i.1.val, by have := (Finset.mem_filter.mp i.2).2; omega⟩ : Fin (n - 1)))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ b _ h ↦ Subtype.ext (Fin.ext (by have hval := congrArg Fin.val h; exact hval)))
      (fun k _ ↦ ⟨⟨⟨k.val, by have := k.2; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩,
        Finset.mem_univ _,
        Fin.ext rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hprev, hnext, ← two_mul]

private lemma sum_caterpillarGraph_neighbor_symm {n : ℕ} (hn : 2 ≤ n) (p : Fin n → ℕ)
    (w : Fin n ⊕ (Σ i : Fin n, Fin (p i)) → Fin n ⊕ (Σ i : Fin n, Fin (p i)) → ℕ)
    (hw : ∀ u v, w u v = w v u) :
    (∑ u, ∑ v ∈ (caterpillarGraph p).neighborFinset u, w u v) =
      2 * ((∑ i : Fin n, ∑ k : Fin (p i), w (.inl i) (.inr ⟨i, k⟩)) +
        ∑ k : Fin (n - 1),
          w (.inl ⟨k.val, by omega⟩) (.inl ⟨k.val + 1, by omega⟩)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sigma]
  have hinr : ∑ i : Fin n, ∑ k : Fin (p i),
      ∑ v ∈ (caterpillarGraph p).neighborFinset (.inr ⟨i, k⟩), w (.inr ⟨i, k⟩) v =
      ∑ i : Fin n, ∑ k : Fin (p i), w (.inl i) (.inr ⟨i, k⟩) := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [neighborFinset_caterpillarGraph_inr p i k, Finset.sum_singleton, hw]
  have hinl : ∑ i : Fin n,
      ∑ v ∈ (caterpillarGraph p).neighborFinset (.inl i), w (.inl i) v =
      (∑ i : Fin n, ∑ k : Fin (p i), w (.inl i) (.inr ⟨i, k⟩)) +
        2 * ∑ k : Fin (n - 1),
          w (.inl ⟨k.val, by omega⟩) (.inl ⟨k.val + 1, by omega⟩) := by
    have hsplit : ∀ i : Fin n,
        ∑ v ∈ (caterpillarGraph p).neighborFinset (.inl i), w (.inl i) v =
        (∑ j ∈ (pathGraph n).neighborFinset i, w (.inl i) (.inl j)) +
          ∑ k : Fin (p i), w (.inl i) (.inr ⟨i, k⟩) := fun i ↦ by
      rw [neighborFinset_caterpillarGraph_inl p i,
        Finset.sum_union (disjoint_spine_pendant_neighbors p i),
        Finset.sum_image (fun a _ b _ h ↦ Sum.inl_injective h),
        Finset.sum_image (fun a _ b _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib,
      sum_path_neighbor_symm hn (fun i j ↦ w (.inl i) (.inl j)) (fun i j ↦ hw _ _),
      add_comm]
  rw [hinr, hinl]
  ring

/-- Exact Albertson irregularity formula for any parameterized caterpillar `caterpillarGraph p`
on `n ≥ 2` spine vertices:
$$\mathrm{irr}(\mathrm{Cat}(p)) = \sum_{i : \mathrm{Fin}\,n} p(i)(\deg(\mathrm{inl}\,i) - 1) +
  \sum_{k=0}^{n-2} \lvert \deg(\mathrm{inl}\,k) - \deg(\mathrm{inl}\,(k+1)) \rvert.$$ -/
theorem albertsonIndex_caterpillarGraph {n : ℕ} (hn : 2 ≤ n) (p : Fin n → ℕ) :
    albertsonIndex (caterpillarGraph p) =
      (∑ i : Fin n, p i * ((caterpillarGraph p).degree (.inl i) - 1)) +
        ∑ k : Fin (n - 1),
          (((caterpillarGraph p).degree (.inl ⟨k.val, by omega⟩) -
              (caterpillarGraph p).degree (.inl ⟨k.val + 1, by omega⟩)) +
            ((caterpillarGraph p).degree (.inl ⟨k.val + 1, by omega⟩) -
              (caterpillarGraph p).degree (.inl ⟨k.val, by omega⟩))) := by
  have h2 : 2 * albertsonIndex (caterpillarGraph p) =
      2 * ((∑ i : Fin n, p i * ((caterpillarGraph p).degree (.inl i) - 1)) +
        ∑ k : Fin (n - 1),
          (((caterpillarGraph p).degree (.inl ⟨k.val, by omega⟩) -
              (caterpillarGraph p).degree (.inl ⟨k.val + 1, by omega⟩)) +
            ((caterpillarGraph p).degree (.inl ⟨k.val + 1, by omega⟩) -
              (caterpillarGraph p).degree (.inl ⟨k.val, by omega⟩)))) := by
    rw [two_mul_albertsonIndex,
      sum_caterpillarGraph_neighbor_symm hn p _ (fun _ _ ↦ Nat.add_comm _ _)]
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hd1 : 1 ≤ (caterpillarGraph p).degree (.inl i) :=
      one_le_degree_caterpillarGraph_inl hn p i
    have hterm : ∀ k : Fin (p i),
        ((caterpillarGraph p).degree (.inl i) - (caterpillarGraph p).degree (.inr ⟨i, k⟩)) +
          ((caterpillarGraph p).degree (.inr ⟨i, k⟩) - (caterpillarGraph p).degree (.inl i)) =
          (caterpillarGraph p).degree (.inl i) - 1 := fun k ↦ by
      rw [degree_caterpillarGraph_inr p i k]
      omega
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  omega

/-- Exact $\sigma$-irregularity formula for any parameterized caterpillar `caterpillarGraph p`
on `n ≥ 2` spine vertices:
$$\sigma(\mathrm{Cat}(p)) = \sum_{i : \mathrm{Fin}\,n} p(i)(\deg(\mathrm{inl}\,i) - 1)^2 +
  \sum_{k=0}^{n-2} (\deg(\mathrm{inl}\,k) - \deg(\mathrm{inl}\,(k+1)))^2.$$ -/
theorem sigmaIndex_caterpillarGraph {n : ℕ} (hn : 2 ≤ n) (p : Fin n → ℕ) :
    sigmaIndex (caterpillarGraph p) =
      (∑ i : Fin n, p i * ((caterpillarGraph p).degree (.inl i) - 1) ^ 2) +
        ∑ k : Fin (n - 1),
          (((caterpillarGraph p).degree (.inl ⟨k.val, by omega⟩) -
              (caterpillarGraph p).degree (.inl ⟨k.val + 1, by omega⟩)) +
            ((caterpillarGraph p).degree (.inl ⟨k.val + 1, by omega⟩) -
              (caterpillarGraph p).degree (.inl ⟨k.val, by omega⟩))) ^ 2 := by
  have h2 : 2 * sigmaIndex (caterpillarGraph p) =
      2 * ((∑ i : Fin n, p i * ((caterpillarGraph p).degree (.inl i) - 1) ^ 2) +
        ∑ k : Fin (n - 1),
          (((caterpillarGraph p).degree (.inl ⟨k.val, by omega⟩) -
              (caterpillarGraph p).degree (.inl ⟨k.val + 1, by omega⟩)) +
            ((caterpillarGraph p).degree (.inl ⟨k.val + 1, by omega⟩) -
              (caterpillarGraph p).degree (.inl ⟨k.val, by omega⟩))) ^ 2) := by
    rw [two_mul_sigmaIndex,
      sum_caterpillarGraph_neighbor_symm hn p _ (fun _ _ ↦ by rw [Nat.add_comm])]
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hd1 : 1 ≤ (caterpillarGraph p).degree (.inl i) :=
      one_le_degree_caterpillarGraph_inl hn p i
    have hterm : ∀ k : Fin (p i),
        (((caterpillarGraph p).degree (.inl i) - (caterpillarGraph p).degree (.inr ⟨i, k⟩)) +
          ((caterpillarGraph p).degree (.inr ⟨i, k⟩) - (caterpillarGraph p).degree (.inl i))) ^ 2 =
          ((caterpillarGraph p).degree (.inl i) - 1) ^ 2 := fun k ↦ by
      rw [degree_caterpillarGraph_inr p i k]
      congr 1
      omega
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  omega

private lemma coe_nat_abs_diff (a b : ℕ) :
    (((a - b) + (b - a) : ℕ) : ℝ) = |(a : ℝ) - (b : ℝ)| := by
  rcases le_total a b with h | h
  · have h0 : a - b = 0 := Nat.sub_eq_zero_of_le h
    rw [h0, zero_add, Nat.cast_sub h, abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr h))]
    ring
  · have h0 : b - a = 0 := Nat.sub_eq_zero_of_le h
    rw [h0, add_zero, Nat.cast_sub h, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]

private lemma coe_nat_sq_diff (a b : ℕ) :
    ((((a - b) + (b - a)) ^ 2 : ℕ) : ℝ) = ((a : ℝ) - (b : ℝ)) ^ 2 := by
  rw [Nat.cast_pow, coe_nat_abs_diff, sq_abs]

/-- Canonical `SimpleGraph.albertsonIrregularity` formula for any parameterized caterpillar
`caterpillarGraph p` on `n ≥ 2` spine vertices. -/
theorem albertsonIrregularity_caterpillarGraph {n : ℕ} (hn : 2 ≤ n) (p : Fin n → ℕ) :
    (caterpillarGraph p).albertsonIrregularity =
      (∑ i : Fin n, (p i : ℝ) * (((caterpillarGraph p).degree (.inl i) : ℝ) - 1)) +
        ∑ k : Fin (n - 1),
          |((caterpillarGraph p).degree (.inl ⟨k.val, by omega⟩) : ℝ) -
            ((caterpillarGraph p).degree (.inl ⟨k.val + 1, by omega⟩) : ℝ)| := by
  rw [← coe_albertsonIndex_eq, albertsonIndex_caterpillarGraph hn,
    Nat.cast_add, Nat.cast_sum, Nat.cast_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Nat.cast_mul, Nat.cast_sub (one_le_degree_caterpillarGraph_inl hn p i), Nat.cast_one]
  · refine Finset.sum_congr rfl fun k _ ↦ coe_nat_abs_diff _ _

/-- Canonical `SimpleGraph.sigmaIrregularity` formula for any parameterized caterpillar
`caterpillarGraph p` on `n ≥ 2` spine vertices. -/
theorem sigmaIrregularity_caterpillarGraph {n : ℕ} (hn : 2 ≤ n) (p : Fin n → ℕ) :
    (caterpillarGraph p).sigmaIrregularity =
      (∑ i : Fin n, (p i : ℝ) * (((caterpillarGraph p).degree (.inl i) : ℝ) - 1) ^ 2) +
        ∑ k : Fin (n - 1),
          (((caterpillarGraph p).degree (.inl ⟨k.val, by omega⟩) : ℝ) -
            ((caterpillarGraph p).degree (.inl ⟨k.val + 1, by omega⟩) : ℝ)) ^ 2 := by
  rw [← coe_sigmaIndex_eq, sigmaIndex_caterpillarGraph hn,
    Nat.cast_add, Nat.cast_sum, Nat.cast_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Nat.cast_mul, Nat.cast_pow,
      Nat.cast_sub (one_le_degree_caterpillarGraph_inl hn p i), Nat.cast_one]
  · refine Finset.sum_congr rfl fun k _ ↦ coe_nat_sq_diff _ _

/-- Every finite caterpillar `G` (`SimpleGraph.IsCaterpillar`) is isomorphic to a parameterized
caterpillar `caterpillarGraph p` (`1 ≤ r`, `p : Fin r → ℕ`) with matching `albertsonIndex`. -/
theorem IsCaterpillar.exists_albertsonIndex_caterpillarGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsCaterpillar) :
    ∃ (r : ℕ) (p : Fin r → ℕ), 1 ≤ r ∧ Nonempty (G ≃g caterpillarGraph p) ∧
      albertsonIndex G = albertsonIndex (caterpillarGraph p) := by
  obtain ⟨r, p, hr, ⟨e⟩⟩ := SimpleGraph.IsCaterpillar.exists_iso_caterpillarGraph hG
  exact ⟨r, p, hr, ⟨e⟩, Iso.albertsonIndex_eq e⟩

/-- Every finite caterpillar `G` (`SimpleGraph.IsCaterpillar`) is isomorphic to a parameterized
caterpillar `caterpillarGraph p` (`1 ≤ r`, `p : Fin r → ℕ`) with matching `sigmaIndex`. -/
theorem IsCaterpillar.exists_sigmaIndex_caterpillarGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsCaterpillar) :
    ∃ (r : ℕ) (p : Fin r → ℕ), 1 ≤ r ∧ Nonempty (G ≃g caterpillarGraph p) ∧
      sigmaIndex G = sigmaIndex (caterpillarGraph p) := by
  obtain ⟨r, p, hr, ⟨e⟩⟩ := SimpleGraph.IsCaterpillar.exists_iso_caterpillarGraph hG
  exact ⟨r, p, hr, ⟨e⟩, Iso.sigmaIndex_eq e⟩

end ParameterizedCaterpillar

/-! ### 2. Balanced Caterpillars $C(n, m)$ (Propositions 3.1, 3.2, 3.3) -/

section BalancedCaterpillar

/-- The balanced caterpillar tree $C(n, m)$ (`SimpleGraph.caterpillarGraph (fun _ : Fin n ↦ m)`)
with a spine path of length $n$ and $m$ pendant leaves attached to each spine vertex. -/
abbrev balancedCaterpillar (n m : ℕ) :=
  SimpleGraph.caterpillarGraph (fun _ : Fin n ↦ m)

/-- **Proposition 3.1 (`\label{projas}`, case $n = 1$)**: for $m \ge 1$, the Albertson index of
$C(1, m)$ is $m(m - 1) = m(m + 1)\cdot 1 - 2m$ (and $0$ when $m = 0$). -/
theorem albertsonIndex_balancedCaterpillar_one (m : ℕ) :
    albertsonIndex (balancedCaterpillar 1 m) = m * (m - 1) := by
  have h2 : 2 * albertsonIndex (balancedCaterpillar 1 m) = 2 * (m * (m - 1)) := by
    rw [two_mul_albertsonIndex, Fintype.sum_sum_type, Fintype.sum_sigma]
    have h0 : ∑ i : Fin 1,
        ∑ v ∈ (balancedCaterpillar 1 m).neighborFinset (.inl i),
          (((balancedCaterpillar 1 m).degree (.inl i) - (balancedCaterpillar 1 m).degree v) +
            ((balancedCaterpillar 1 m).degree v - (balancedCaterpillar 1 m).degree (.inl i))) =
        m * (m - 1) := by
      rw [Fin.sum_univ_one]
      have hnb : (balancedCaterpillar 1 m).neighborFinset (.inl 0) =
          Finset.univ.image (fun k : Fin m ↦
            (Sum.inr ⟨0, k⟩ : Fin 1 ⊕ (Σ j : Fin 1, Fin m))) := by
        ext (j | ⟨j, k⟩)
        · fin_cases j; simp
        · fin_cases j; simp
      rw [hnb, Finset.sum_image (fun a _ b _ h ↦
        eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)]
      have hterm : ∀ k : Fin m,
          (((balancedCaterpillar 1 m).degree (.inl 0) -
              (balancedCaterpillar 1 m).degree (.inr ⟨0, k⟩)) +
            ((balancedCaterpillar 1 m).degree (.inr ⟨0, k⟩) -
              (balancedCaterpillar 1 m).degree (.inl 0))) = m - 1 := fun k ↦ by
        have hm : 1 ≤ m := by have := k.isLt; omega
        rw [degree_caterpillarGraph_inl_of_eq_one _ rfl 0, degree_caterpillarGraph_inr]
        omega
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hinr : ∑ i : Fin 1, ∑ k : Fin m,
        ∑ v ∈ (balancedCaterpillar 1 m).neighborFinset (.inr ⟨i, k⟩),
          (((balancedCaterpillar 1 m).degree (.inr ⟨i, k⟩) - (balancedCaterpillar 1 m).degree v) +
            ((balancedCaterpillar 1 m).degree v -
              (balancedCaterpillar 1 m).degree (.inr ⟨i, k⟩))) = m * (m - 1) := by
      rw [Fin.sum_univ_one]
      have hterm : ∀ k : Fin m,
          ∑ v ∈ (balancedCaterpillar 1 m).neighborFinset (.inr ⟨0, k⟩),
            (((balancedCaterpillar 1 m).degree (.inr ⟨0, k⟩) - (balancedCaterpillar 1 m).degree v) +
              ((balancedCaterpillar 1 m).degree v -
                (balancedCaterpillar 1 m).degree (.inr ⟨0, k⟩))) = m - 1 := fun k ↦ by
        have hm : 1 ≤ m := by have := k.isLt; omega
        rw [neighborFinset_caterpillarGraph_inr (fun _ : Fin 1 ↦ m) 0 k, Finset.sum_singleton,
          degree_caterpillarGraph_inl_of_eq_one _ rfl 0, degree_caterpillarGraph_inr]
        omega
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [h0, hinr]
    ring
  omega

/-- **Proposition 3.1 (`\label{projas}`, case $n = 1$, unified formula)**:
$\mathrm{irr}(C(1, m)) = m(m + 1) \cdot 1 - 2m$. -/
theorem albertsonIndex_balancedCaterpillar_one_formula (m : ℕ) :
    albertsonIndex (balancedCaterpillar 1 m) = m * (m + 1) * 1 - 2 * m := by
  rw [albertsonIndex_balancedCaterpillar_one]
  rcases m with _ | m
  · simp
  · have hm1 : 1 ≤ m + 1 := by omega
    have h2m : 2 * (m + 1) ≤ (m + 1) * (m + 1 + 1) * 1 := by nlinarith
    zify [hm1, h2m]
    ring

/-- **Proposition 3.1 (`\label{projas}`, case $n = 2$)**:
$\mathrm{irr}(C(2, m)) = 2m^2 = m(m + 1)\cdot 2 - 2m$. -/
theorem albertsonIndex_balancedCaterpillar_two (m : ℕ) :
    albertsonIndex (balancedCaterpillar 2 m) = 2 * m ^ 2 := by
  rw [albertsonIndex_caterpillarGraph (by decide)]
  have hd0 : (balancedCaterpillar 2 m).degree (.inl 0) = m + 1 :=
    degree_caterpillarGraph_inl_of_endpoint _ (by decide) (Or.inl rfl)
  have hd1 : (balancedCaterpillar 2 m).degree (.inl 1) = m + 1 :=
    degree_caterpillarGraph_inl_of_endpoint _ (by decide) (Or.inr rfl)
  rw [Fin.sum_univ_two, Fin.sum_univ_one]
  simp only [Fin.val_zero]
  change m * ((balancedCaterpillar 2 m).degree (.inl 0) - 1) +
      m * ((balancedCaterpillar 2 m).degree (.inl 1) - 1) +
    (((balancedCaterpillar 2 m).degree (.inl 0) - (balancedCaterpillar 2 m).degree (.inl 1)) +
      ((balancedCaterpillar 2 m).degree (.inl 1) - (balancedCaterpillar 2 m).degree (.inl 0))) =
    2 * m ^ 2
  rw [hd0, hd1]
  have hs1 : m + 1 - 1 = m := by omega
  have hs2 : m + 1 - (m + 1) = 0 := by omega
  rw [hs1, hs2]
  ring

/-- **Proposition 3.1 (`\label{projas}`, case $n = 2$, unified formula)**:
$\mathrm{irr}(C(2, m)) = m(m + 1) \cdot 2 - 2m$. -/
theorem albertsonIndex_balancedCaterpillar_two_formula (m : ℕ) :
    albertsonIndex (balancedCaterpillar 2 m) = m * (m + 1) * 2 - 2 * m := by
  rw [albertsonIndex_balancedCaterpillar_two]
  have h2m : 2 * m ≤ m * (m + 1) * 2 := by nlinarith
  zify [h2m]
  ring

/-- **Proposition 3.1 (`\label{projas}`, case $n \ge 3$)**:
$\mathrm{irr}(C(n, m)) = m(m + 1)n - 2m + 2$. -/
theorem albertsonIndex_balancedCaterpillar_of_three_le {n : ℕ} (hn : 3 ≤ n) (m : ℕ) :
    albertsonIndex (balancedCaterpillar n m) = m * (m + 1) * n - 2 * m + 2 := by
  rw [albertsonIndex_caterpillarGraph (by omega)]
  have hd_end : ∀ i : Fin n, i.val = 0 ∨ i.val + 1 = n →
      (balancedCaterpillar n m).degree (.inl i) = m + 1 := fun i hi ↦
    degree_caterpillarGraph_inl_of_endpoint _ (by omega) hi
  have hd_int : ∀ i : Fin n, 0 < i.val → i.val + 1 < n →
      (balancedCaterpillar n m).degree (.inl i) = m + 2 := fun i h0 hr ↦
    degree_caterpillarGraph_inl_of_interior _ h0 hr
  have hpendant : ∑ i : Fin n, m * ((balancedCaterpillar n m).degree (.inl i) - 1) =
      2 * m ^ 2 + (n - 2) * (m * (m + 1)) := by
    rw [sum_fin_eq_endpoints_add_interior (by omega),
      hd_end _ (Or.inl rfl), hd_end _ (Or.inr (by dsimp; omega))]
    have hrest : ∑ k : Fin (n - 2),
        m * ((balancedCaterpillar n m).degree (.inl ⟨k.val + 1, by omega⟩) - 1) =
        (n - 2) * (m * (m + 1)) := by
      have hterm : ∀ k : Fin (n - 2),
          m * ((balancedCaterpillar n m).degree (.inl ⟨k.val + 1, by omega⟩) - 1) =
            m * (m + 1) := fun k ↦ by
        rw [hd_int ⟨k.val + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
        have hsub : m + 2 - 1 = m + 1 := by omega
        rw [hsub]
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [hrest]
    have hsub1 : m + 1 - 1 = m := by omega
    rw [hsub1]
    ring
  have hspine : ∑ k : Fin (n - 1),
      (((balancedCaterpillar n m).degree (.inl ⟨k.val, by omega⟩) -
          (balancedCaterpillar n m).degree (.inl ⟨k.val + 1, by omega⟩)) +
        ((balancedCaterpillar n m).degree (.inl ⟨k.val + 1, by omega⟩) -
          (balancedCaterpillar n m).degree (.inl ⟨k.val, by omega⟩))) = 2 := by
    rw [sum_fin_eq_endpoints_add_interior (by omega)]
    have hrest_zero : ∑ k : Fin ((n - 1) - 2),
        (((balancedCaterpillar n m).degree (.inl ⟨k.val + 1, by omega⟩) -
            (balancedCaterpillar n m).degree (.inl ⟨k.val + 1 + 1, by omega⟩)) +
          ((balancedCaterpillar n m).degree (.inl ⟨k.val + 1 + 1, by omega⟩) -
            (balancedCaterpillar n m).degree (.inl ⟨k.val + 1, by omega⟩))) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [hd_int ⟨k.val + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega),
        hd_int ⟨k.val + 1 + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
      omega
    have hlast_idx : (⟨(n - 1) - 1 + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hrest_zero, add_zero, hlast_idx,
      hd_end ⟨0, by omega⟩ (Or.inl rfl),
      hd_int ⟨1, by omega⟩ (by decide : 0 < (1 : ℕ)) (by dsimp; omega),
      hd_int ⟨(n - 1) - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega),
      hd_end ⟨n - 1, by omega⟩ (Or.inr (by dsimp; omega))]
    omega
  rw [hpendant, hspine]
  have h2m : 2 * m ≤ m * (m + 1) * n := by
    have h3 : 3 * (m * (m + 1)) ≤ n * (m * (m + 1)) := Nat.mul_le_mul_right _ hn
    nlinarith
  zify [h2m, (by omega : 2 ≤ n)]
  ring

/-- **Proposition 3.2 (specialization to $C(n, 3)$, $n \ge 3$)**:
$\mathrm{irr}(C(n, 3)) = 12n - 4$. -/
theorem albertsonIndex_balancedCaterpillar_three {n : ℕ} (hn : 3 ≤ n) :
    albertsonIndex (balancedCaterpillar n 3) = 12 * n - 4 := by
  rw [albertsonIndex_balancedCaterpillar_of_three_le hn 3]
  omega

/-- **Proposition 3.2**: Any graph isomorphic to $C(n, m)$ has the exact same Albertson index
$\mathrm{irr}(C(n, m))$, so the maximum and minimum Albertson indices over the
isomorphism class of $C(n, m)$ coincide with $\mathrm{irr}(C(n, m))$. -/
theorem albertsonIndex_balancedCaterpillar_unique {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n m : ℕ}
    (e : G ≃g balancedCaterpillar n m) :
    albertsonIndex G = albertsonIndex (balancedCaterpillar n m) :=
  Iso.albertsonIndex_eq e

/-- **Proposition 3.2 (permutation invariance)**: Permuting the constant pendant-count sequence
of $C(n, m)$ leaves `albertsonIndex` invariant. -/
theorem albertsonIndex_balancedCaterpillar_perm_eq (n m : ℕ) (σ : Equiv.Perm (Fin n)) :
    albertsonIndex (caterpillarGraph ((fun _ : Fin n ↦ m) ∘ σ)) =
      albertsonIndex (balancedCaterpillar n m) := rfl

/-- **Proposition 3.2 (permutation invariance)**: Permuting the constant pendant-count sequence
of $C(n, m)$ leaves `SimpleGraph.albertsonIrregularity` invariant. -/
theorem albertsonIrregularity_balancedCaterpillar_perm_eq (n m : ℕ) (σ : Equiv.Perm (Fin n)) :
    (caterpillarGraph ((fun _ : Fin n ↦ m) ∘ σ)).albertsonIrregularity =
      (balancedCaterpillar n m).albertsonIrregularity := rfl

/-- Canonical `SimpleGraph.albertsonIrregularity` counterpart of
`albertsonIndex_balancedCaterpillar_one` (valid for all $m \ge 0$). -/
theorem albertsonIrregularity_balancedCaterpillar_one (m : ℕ) :
    (balancedCaterpillar 1 m).albertsonIrregularity = (m : ℝ) * ((m : ℝ) - 1) := by
  rw [← coe_albertsonIndex_eq, albertsonIndex_balancedCaterpillar_one]
  rcases m with _ | m
  · simp
  · push_cast; ring

/-- Canonical `SimpleGraph.albertsonIrregularity` counterpart of
`albertsonIndex_balancedCaterpillar_two`. -/
theorem albertsonIrregularity_balancedCaterpillar_two (m : ℕ) :
    (balancedCaterpillar 2 m).albertsonIrregularity = 2 * (m : ℝ) ^ 2 := by
  rw [← coe_albertsonIndex_eq, albertsonIndex_balancedCaterpillar_two]
  push_cast; ring

/-- Canonical `SimpleGraph.albertsonIrregularity` counterpart of
`albertsonIndex_balancedCaterpillar_of_three_le` ($n \ge 3$, valid for all $m \ge 0$). -/
theorem albertsonIrregularity_balancedCaterpillar_of_three_le {n : ℕ} (hn : 3 ≤ n) (m : ℕ) :
    (balancedCaterpillar n m).albertsonIrregularity =
      (m : ℝ) * ((m : ℝ) + 1) * (n : ℝ) - 2 * (m : ℝ) + 2 := by
  rw [← coe_albertsonIndex_eq, albertsonIndex_balancedCaterpillar_of_three_le hn m]
  have h2m : 2 * m ≤ m * (m + 1) * n := by
    have h3 : 3 * (m * (m + 1)) ≤ n * (m * (m + 1)) := Nat.mul_le_mul_right _ hn
    nlinarith
  rw [Nat.cast_add, Nat.cast_sub h2m]
  push_cast; ring

/-- Canonical `SimpleGraph.albertsonIrregularity` counterpart of
`albertsonIndex_balancedCaterpillar_three` ($n \ge 3$). -/
theorem albertsonIrregularity_balancedCaterpillar_three {n : ℕ} (hn : 3 ≤ n) :
    (balancedCaterpillar n 3).albertsonIrregularity = 12 * (n : ℝ) - 4 := by
  rw [albertsonIrregularity_balancedCaterpillar_of_three_le hn 3]
  push_cast; ring

/-- **Proposition 3.3 (repaired, case $n = 1$)**: $\sigma(C(1, m)) = m(m - 1)^2$. -/
theorem sigmaIndex_balancedCaterpillar_one (m : ℕ) :
    sigmaIndex (balancedCaterpillar 1 m) = m * (m - 1) ^ 2 := by
  have h2 : 2 * sigmaIndex (balancedCaterpillar 1 m) = 2 * (m * (m - 1) ^ 2) := by
    rw [two_mul_sigmaIndex, Fintype.sum_sum_type, Fintype.sum_sigma]
    have h0 : ∑ i : Fin 1,
        ∑ v ∈ (balancedCaterpillar 1 m).neighborFinset (.inl i),
          (((balancedCaterpillar 1 m).degree (.inl i) - (balancedCaterpillar 1 m).degree v) +
            ((balancedCaterpillar 1 m).degree v - (balancedCaterpillar 1 m).degree (.inl i))) ^ 2 =
        m * (m - 1) ^ 2 := by
      rw [Fin.sum_univ_one]
      have hnb : (balancedCaterpillar 1 m).neighborFinset (.inl 0) =
          Finset.univ.image (fun k : Fin m ↦
            (Sum.inr ⟨0, k⟩ : Fin 1 ⊕ (Σ j : Fin 1, Fin m))) := by
        ext (j | ⟨j, k⟩)
        · fin_cases j; simp
        · fin_cases j; simp
      rw [hnb, Finset.sum_image (fun a _ b _ h ↦
        eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)]
      have hterm : ∀ k : Fin m,
          (((balancedCaterpillar 1 m).degree (.inl 0) -
              (balancedCaterpillar 1 m).degree (.inr ⟨0, k⟩)) +
            ((balancedCaterpillar 1 m).degree (.inr ⟨0, k⟩) -
              (balancedCaterpillar 1 m).degree (.inl 0))) ^ 2 = (m - 1) ^ 2 := fun k ↦ by
        have hm : 1 ≤ m := by have := k.isLt; omega
        rw [degree_caterpillarGraph_inl_of_eq_one _ rfl 0, degree_caterpillarGraph_inr]
        congr 1
        omega
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hinr : ∑ i : Fin 1, ∑ k : Fin m,
        ∑ v ∈ (balancedCaterpillar 1 m).neighborFinset (.inr ⟨i, k⟩),
          (((balancedCaterpillar 1 m).degree (.inr ⟨i, k⟩) - (balancedCaterpillar 1 m).degree v) +
            ((balancedCaterpillar 1 m).degree v -
              (balancedCaterpillar 1 m).degree (.inr ⟨i, k⟩))) ^ 2 = m * (m - 1) ^ 2 := by
      rw [Fin.sum_univ_one]
      have hterm : ∀ k : Fin m,
          ∑ v ∈ (balancedCaterpillar 1 m).neighborFinset (.inr ⟨0, k⟩),
            (((balancedCaterpillar 1 m).degree (.inr ⟨0, k⟩) - (balancedCaterpillar 1 m).degree v) +
              ((balancedCaterpillar 1 m).degree v -
                (balancedCaterpillar 1 m).degree (.inr ⟨0, k⟩))) ^ 2 = (m - 1) ^ 2 := fun k ↦ by
        have hm : 1 ≤ m := by have := k.isLt; omega
        rw [neighborFinset_caterpillarGraph_inr (fun _ : Fin 1 ↦ m) 0 k, Finset.sum_singleton,
          degree_caterpillarGraph_inl_of_eq_one _ rfl 0, degree_caterpillarGraph_inr]
        congr 1
        omega
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [h0, hinr]
    ring
  omega

/-- **Proposition 3.3 (case $n = 2$)**: $\sigma(C(2, m)) = 2m^3$. -/
theorem sigmaIndex_balancedCaterpillar_two (m : ℕ) :
    sigmaIndex (balancedCaterpillar 2 m) = 2 * m ^ 3 := by
  rw [sigmaIndex_caterpillarGraph (by decide)]
  have hd0 : (balancedCaterpillar 2 m).degree (.inl 0) = m + 1 :=
    degree_caterpillarGraph_inl_of_endpoint _ (by decide) (Or.inl rfl)
  have hd1 : (balancedCaterpillar 2 m).degree (.inl 1) = m + 1 :=
    degree_caterpillarGraph_inl_of_endpoint _ (by decide) (Or.inr rfl)
  rw [Fin.sum_univ_two, Fin.sum_univ_one]
  simp only [Fin.val_zero]
  change m * ((balancedCaterpillar 2 m).degree (.inl 0) - 1) ^ 2 +
      m * ((balancedCaterpillar 2 m).degree (.inl 1) - 1) ^ 2 +
    (((balancedCaterpillar 2 m).degree (.inl 0) - (balancedCaterpillar 2 m).degree (.inl 1)) +
      ((balancedCaterpillar 2 m).degree (.inl 1) - (balancedCaterpillar 2 m).degree (.inl 0))) ^ 2 =
    2 * m ^ 3
  rw [hd0, hd1]
  have hs1 : m + 1 - 1 = m := by omega
  have hs2 : m + 1 - (m + 1) = 0 := by omega
  rw [hs1, hs2]
  ring

/-- **Proposition 3.3 (repaired, case $n \ge 3$)**:
$\sigma(C(n, m)) = 2m^3 + (n - 2)m(m + 1)^2 + 2$. -/
theorem sigmaIndex_balancedCaterpillar_of_three_le {n : ℕ} (hn : 3 ≤ n) (m : ℕ) :
    sigmaIndex (balancedCaterpillar n m) = 2 * m ^ 3 + (n - 2) * m * (m + 1) ^ 2 + 2 := by
  rw [sigmaIndex_caterpillarGraph (by omega)]
  have hd_end : ∀ i : Fin n, i.val = 0 ∨ i.val + 1 = n →
      (balancedCaterpillar n m).degree (.inl i) = m + 1 := fun i hi ↦
    degree_caterpillarGraph_inl_of_endpoint _ (by omega) hi
  have hd_int : ∀ i : Fin n, 0 < i.val → i.val + 1 < n →
      (balancedCaterpillar n m).degree (.inl i) = m + 2 := fun i h0 hr ↦
    degree_caterpillarGraph_inl_of_interior _ h0 hr
  have hpendant : ∑ i : Fin n, m * ((balancedCaterpillar n m).degree (.inl i) - 1) ^ 2 =
      2 * m ^ 3 + (n - 2) * m * (m + 1) ^ 2 := by
    rw [sum_fin_eq_endpoints_add_interior (by omega),
      hd_end _ (Or.inl rfl), hd_end _ (Or.inr (by dsimp; omega))]
    have hrest : ∑ k : Fin (n - 2),
        m * ((balancedCaterpillar n m).degree (.inl ⟨k.val + 1, by omega⟩) - 1) ^ 2 =
        (n - 2) * m * (m + 1) ^ 2 := by
      have hterm : ∀ k : Fin (n - 2),
          m * ((balancedCaterpillar n m).degree (.inl ⟨k.val + 1, by omega⟩) - 1) ^ 2 =
            m * (m + 1) ^ 2 := fun k ↦ by
        rw [hd_int ⟨k.val + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
        have hsub : m + 2 - 1 = m + 1 := by omega
        rw [hsub]
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      ring
    rw [hrest]
    have hsub1 : m + 1 - 1 = m := by omega
    rw [hsub1]
    ring
  have hspine : ∑ k : Fin (n - 1),
      (((balancedCaterpillar n m).degree (.inl ⟨k.val, by omega⟩) -
          (balancedCaterpillar n m).degree (.inl ⟨k.val + 1, by omega⟩)) +
        ((balancedCaterpillar n m).degree (.inl ⟨k.val + 1, by omega⟩) -
          (balancedCaterpillar n m).degree (.inl ⟨k.val, by omega⟩))) ^ 2 = 2 := by
    rw [sum_fin_eq_endpoints_add_interior (by omega)]
    have hrest_zero : ∑ k : Fin ((n - 1) - 2),
        (((balancedCaterpillar n m).degree (.inl ⟨k.val + 1, by omega⟩) -
            (balancedCaterpillar n m).degree (.inl ⟨k.val + 1 + 1, by omega⟩)) +
          ((balancedCaterpillar n m).degree (.inl ⟨k.val + 1 + 1, by omega⟩) -
            (balancedCaterpillar n m).degree (.inl ⟨k.val + 1, by omega⟩))) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [hd_int ⟨k.val + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega),
        hd_int ⟨k.val + 1 + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
      simp
    have hlast_idx : (⟨(n - 1) - 1 + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hrest_zero, add_zero, hlast_idx,
      hd_end ⟨0, by omega⟩ (Or.inl rfl),
      hd_int ⟨1, by omega⟩ (by decide : 0 < (1 : ℕ)) (by dsimp; omega),
      hd_int ⟨(n - 1) - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega),
      hd_end ⟨n - 1, by omega⟩ (Or.inr (by dsimp; omega))]
    have hs1 : m + 1 - (m + 2) = 0 := by omega
    have hs2 : m + 2 - (m + 1) = 1 := by omega
    rw [hs1, hs2]
    rfl
  rw [hpendant, hspine]

/-- Canonical `SimpleGraph.sigmaIrregularity` counterpart of
`sigmaIndex_balancedCaterpillar_one` (valid for all $m \ge 0$). -/
theorem sigmaIrregularity_balancedCaterpillar_one (m : ℕ) :
    (balancedCaterpillar 1 m).sigmaIrregularity = (m : ℝ) * ((m : ℝ) - 1) ^ 2 := by
  rw [← coe_sigmaIndex_eq, sigmaIndex_balancedCaterpillar_one]
  rcases m with _ | m
  · simp
  · push_cast; ring

/-- Canonical `SimpleGraph.sigmaIrregularity` counterpart of
`sigmaIndex_balancedCaterpillar_two`. -/
theorem sigmaIrregularity_balancedCaterpillar_two (m : ℕ) :
    (balancedCaterpillar 2 m).sigmaIrregularity = 2 * (m : ℝ) ^ 3 := by
  rw [← coe_sigmaIndex_eq, sigmaIndex_balancedCaterpillar_two]
  push_cast; ring

/-- Canonical `SimpleGraph.sigmaIrregularity` counterpart of
`sigmaIndex_balancedCaterpillar_of_three_le` ($n \ge 3$, valid for all $m \ge 0$). -/
theorem sigmaIrregularity_balancedCaterpillar_of_three_le {n : ℕ} (hn : 3 ≤ n) (m : ℕ) :
    (balancedCaterpillar n m).sigmaIrregularity =
      2 * (m : ℝ) ^ 3 + ((n : ℝ) - 2) * (m : ℝ) * ((m : ℝ) + 1) ^ 2 + 2 := by
  rw [← coe_sigmaIndex_eq, sigmaIndex_balancedCaterpillar_of_three_le hn m]
  push_cast
  rw [Nat.cast_sub (by omega : 2 ≤ n)]
  push_cast; ring

end BalancedCaterpillar

/-! ### 3. General Spine-Degree Caterpillars (Proposition 3.4) -/

section SpineDegreeCaterpillar

/-- A sequence `d : Fin n → ℕ` (`n ≥ 2`) is a valid caterpillar spine degree sequence if its
endpoint spine vertices have degree `≥ 1` and its interior spine vertices have degree `≥ 2`. -/
@[expose] def IsSpineDegreeSeq {n : ℕ} (d : Fin n → ℕ) : Prop :=
  2 ≤ n ∧ ∀ i : Fin n, (if i.val = 0 ∨ i.val + 1 = n then 1 else 2) ≤ d i

lemma isSpineDegreeSeq_def {n : ℕ} (d : Fin n → ℕ) :
    IsSpineDegreeSeq d =
      (2 ≤ n ∧ ∀ i : Fin n, (if i.val = 0 ∨ i.val + 1 = n then 1 else 2) ≤ d i) := rfl

@[simp, grind =]
lemma isSpineDegreeSeq_iff {n : ℕ} {d : Fin n → ℕ} :
    IsSpineDegreeSeq d ↔
      2 ≤ n ∧ ∀ i : Fin n, (if i.val = 0 ∨ i.val + 1 = n then 1 else 2) ≤ d i := Iff.rfl

/-- Number of pendant leaves attached to spine vertex `i : Fin n` to achieve total spine degree
`d i`. -/
@[expose] def spineLeafCount {n : ℕ} (d : Fin n → ℕ) (i : Fin n) : ℕ :=
  d i - if i.val = 0 ∨ i.val + 1 = n then 1 else 2

lemma spineLeafCount_def {n : ℕ} (d : Fin n → ℕ) (i : Fin n) :
    spineLeafCount d i = d i - if i.val = 0 ∨ i.val + 1 = n then 1 else 2 := rfl

/-- The canonical caterpillar tree `caterpillarGraph (spineLeafCount d)` realizing the spine
degree sequence `d : Fin n → ℕ`. -/
abbrev spineDegreeCaterpillar {n : ℕ} (d : Fin n → ℕ) :=
  SimpleGraph.caterpillarGraph (spineLeafCount d)

/-- Under `IsSpineDegreeSeq d`, every spine vertex `Sum.inl i` of `spineDegreeCaterpillar d` has
exact degree `d i`. -/
theorem degree_spineDegreeCaterpillar_inl {n : ℕ} {d : Fin n → ℕ} (hd : IsSpineDegreeSeq d)
    (i : Fin n) :
    (spineDegreeCaterpillar d).degree (.inl i) = d i := by
  have hi := hd.2 i
  by_cases hend : i.val = 0 ∨ i.val + 1 = n
  · simp only [hend, ↓reduceIte] at hi
    rw [degree_caterpillarGraph_inl_of_endpoint _ hd.1 hend, spineLeafCount_def]
    simp only [hend, ↓reduceIte]
    omega
  · simp only [hend, ↓reduceIte] at hi
    have hi0 : 0 < i.val := by omega
    have hir : i.val + 1 < n := by have := i.isLt; omega
    rw [degree_caterpillarGraph_inl_of_interior _ hi0 hir, spineLeafCount_def]
    simp only [hend, ↓reduceIte]
    omega

/-- **Proposition 3.4**: For any caterpillar with spine degree sequence
$d_0, d_1, \dots, d_{n-1}$ ($n \ge 2$, $d_0, d_{n-1} \ge 1$, and $d_i \ge 2$ for
$0 < i < n - 1$),
$$\mathrm{irr}(G) = (d_{n-1} - 1)^2 + (d_0 - 1)^2 + \sum_{i=1}^{n-2} (d_i - 1)(d_i - 2) +
  \sum_{k=0}^{n-2} \lvert d_k - d_{k+1} \rvert.$$ -/
theorem albertsonIndex_spineDegreeCaterpillar {n : ℕ} {d : Fin n → ℕ}
    (hd : IsSpineDegreeSeq d) :
    albertsonIndex (spineDegreeCaterpillar d) =
      (d ⟨n - 1, by have := hd.1; omega⟩ - 1) ^ 2 + (d ⟨0, by have := hd.1; omega⟩ - 1) ^ 2 +
        (∑ k : Fin (n - 2),
          (d ⟨k.val + 1, by omega⟩ - 1) * (d ⟨k.val + 1, by omega⟩ - 2)) +
        ∑ k : Fin (n - 1),
          ((d ⟨k.val, by have := hd.1; omega⟩ - d ⟨k.val + 1, by have := hd.1; omega⟩) +
            (d ⟨k.val + 1, by have := hd.1; omega⟩ - d ⟨k.val, by have := hd.1; omega⟩)) := by
  have hn := hd.1
  rw [albertsonIndex_caterpillarGraph hn]
  simp_rw [degree_spineDegreeCaterpillar_inl hd]
  have hpendant : ∑ i : Fin n, spineLeafCount d i * (d i - 1) =
      (d ⟨n - 1, by omega⟩ - 1) ^ 2 + (d ⟨0, by omega⟩ - 1) ^ 2 +
        ∑ k : Fin (n - 2),
          (d ⟨k.val + 1, by omega⟩ - 1) * (d ⟨k.val + 1, by omega⟩ - 2) := by
    rw [sum_fin_eq_endpoints_add_interior hn]
    have hterm0 : spineLeafCount d ⟨0, by omega⟩ * (d ⟨0, by omega⟩ - 1) =
        (d ⟨0, by omega⟩ - 1) ^ 2 := by
      rw [spineLeafCount_def]
      simp only [true_or, ↓reduceIte, sq]
    have htermlast : spineLeafCount d ⟨n - 1, by omega⟩ * (d ⟨n - 1, by omega⟩ - 1) =
        (d ⟨n - 1, by omega⟩ - 1) ^ 2 := by
      have hend : (n - 1 : ℕ) = 0 ∨ (n - 1) + 1 = n := Or.inr (by omega)
      rw [spineLeafCount_def]
      simp only [hend, ↓reduceIte, sq]
    have hrest : ∑ k : Fin (n - 2),
        spineLeafCount d ⟨k.val + 1, by omega⟩ * (d ⟨k.val + 1, by omega⟩ - 1) =
        ∑ k : Fin (n - 2),
          (d ⟨k.val + 1, by omega⟩ - 1) * (d ⟨k.val + 1, by omega⟩ - 2) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hnot : ¬ (k.val + 1 = 0 ∨ k.val + 1 + 1 = n) := by omega
      rw [spineLeafCount_def]
      simp only [hnot, ↓reduceIte, mul_comm]
    rw [hterm0, htermlast, hrest]
    ring
  rw [hpendant]

/-- Exact $\sigma$-irregularity formula for any caterpillar with spine degree sequence
$d_0, d_1, \dots, d_{n-1}$ ($n \ge 2$):
$$\sigma(G) = (d_{n-1} - 1)^3 + (d_0 - 1)^3 + \sum_{i=1}^{n-2} (d_i - 2)(d_i - 1)^2 +
  \sum_{k=0}^{n-2} (d_k - d_{k+1})^2.$$ -/
theorem sigmaIndex_spineDegreeCaterpillar {n : ℕ} {d : Fin n → ℕ}
    (hd : IsSpineDegreeSeq d) :
    sigmaIndex (spineDegreeCaterpillar d) =
      (d ⟨n - 1, by have := hd.1; omega⟩ - 1) ^ 3 + (d ⟨0, by have := hd.1; omega⟩ - 1) ^ 3 +
        (∑ k : Fin (n - 2),
          (d ⟨k.val + 1, by omega⟩ - 2) * (d ⟨k.val + 1, by omega⟩ - 1) ^ 2) +
        ∑ k : Fin (n - 1),
          ((d ⟨k.val, by have := hd.1; omega⟩ - d ⟨k.val + 1, by have := hd.1; omega⟩) +
            (d ⟨k.val + 1, by have := hd.1; omega⟩ - d ⟨k.val, by have := hd.1; omega⟩)) ^ 2 := by
  have hn := hd.1
  rw [sigmaIndex_caterpillarGraph hn]
  simp_rw [degree_spineDegreeCaterpillar_inl hd]
  have hpendant : ∑ i : Fin n, spineLeafCount d i * (d i - 1) ^ 2 =
      (d ⟨n - 1, by omega⟩ - 1) ^ 3 + (d ⟨0, by omega⟩ - 1) ^ 3 +
        ∑ k : Fin (n - 2),
          (d ⟨k.val + 1, by omega⟩ - 2) * (d ⟨k.val + 1, by omega⟩ - 1) ^ 2 := by
    rw [sum_fin_eq_endpoints_add_interior hn]
    have hterm0 : spineLeafCount d ⟨0, by omega⟩ * (d ⟨0, by omega⟩ - 1) ^ 2 =
        (d ⟨0, by omega⟩ - 1) ^ 3 := by
      rw [spineLeafCount_def]
      simp only [true_or, ↓reduceIte]
      ring
    have htermlast : spineLeafCount d ⟨n - 1, by omega⟩ * (d ⟨n - 1, by omega⟩ - 1) ^ 2 =
        (d ⟨n - 1, by omega⟩ - 1) ^ 3 := by
      have hend : (n - 1 : ℕ) = 0 ∨ (n - 1) + 1 = n := Or.inr (by omega)
      rw [spineLeafCount_def]
      simp only [hend, ↓reduceIte]
      ring
    have hrest : ∑ k : Fin (n - 2),
        spineLeafCount d ⟨k.val + 1, by omega⟩ * (d ⟨k.val + 1, by omega⟩ - 1) ^ 2 =
        ∑ k : Fin (n - 2),
          (d ⟨k.val + 1, by omega⟩ - 2) * (d ⟨k.val + 1, by omega⟩ - 1) ^ 2 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hnot : ¬ (k.val + 1 = 0 ∨ k.val + 1 + 1 = n) := by omega
      rw [spineLeafCount_def]
      simp only [hnot, ↓reduceIte]
    rw [hterm0, htermlast, hrest]
    ring
  rw [hpendant]

/-- Canonical real-valued Albertson irregularity bridge for `spineDegreeCaterpillar d`. -/
theorem albertsonIrregularity_spineDegreeCaterpillar {n : ℕ} {d : Fin n → ℕ}
    (hd : IsSpineDegreeSeq d) :
    (spineDegreeCaterpillar d).albertsonIrregularity =
      (((d ⟨n - 1, by have := hd.1; omega⟩ - 1) ^ 2 + (d ⟨0, by have := hd.1; omega⟩ - 1) ^ 2 +
        (∑ k : Fin (n - 2),
          (d ⟨k.val + 1, by omega⟩ - 1) * (d ⟨k.val + 1, by omega⟩ - 2)) +
        ∑ k : Fin (n - 1),
          ((d ⟨k.val, by have := hd.1; omega⟩ - d ⟨k.val + 1, by have := hd.1; omega⟩) +
            (d ⟨k.val + 1, by have := hd.1; omega⟩ -
              d ⟨k.val, by have := hd.1; omega⟩)) : ℕ) : ℝ) := by
  rw [← coe_albertsonIndex_eq, albertsonIndex_spineDegreeCaterpillar hd]

/-- Canonical real-valued $\sigma$-irregularity bridge for `spineDegreeCaterpillar d`. -/
theorem sigmaIrregularity_spineDegreeCaterpillar {n : ℕ} {d : Fin n → ℕ}
    (hd : IsSpineDegreeSeq d) :
    (spineDegreeCaterpillar d).sigmaIrregularity =
      (((d ⟨n - 1, by have := hd.1; omega⟩ - 1) ^ 3 + (d ⟨0, by have := hd.1; omega⟩ - 1) ^ 3 +
        (∑ k : Fin (n - 2),
          (d ⟨k.val + 1, by omega⟩ - 2) * (d ⟨k.val + 1, by omega⟩ - 1) ^ 2) +
        ∑ k : Fin (n - 1),
          ((d ⟨k.val, by have := hd.1; omega⟩ - d ⟨k.val + 1, by have := hd.1; omega⟩) +
            (d ⟨k.val + 1, by have := hd.1; omega⟩ -
              d ⟨k.val, by have := hd.1; omega⟩)) ^ 2 : ℕ) : ℝ) := by
  rw [← coe_sigmaIndex_eq, sigmaIndex_spineDegreeCaterpillar hd]

end SpineDegreeCaterpillar

/-! ### 4. Section 4 Corollaries, Comparisons, and Worked Examples -/

section SectionFour

/-- **Corollary 4.1**: For every integer $n \ge 3$,
$\mathrm{irr}(C(n, n)) = n^3 + n^2 - 2n + 2$. -/
theorem albertsonIndex_balancedCaterpillar_diag {n : ℕ} (hn : 3 ≤ n) :
    albertsonIndex (balancedCaterpillar n n) = n ^ 3 + n ^ 2 - 2 * n + 2 := by
  rw [albertsonIndex_balancedCaterpillar_of_three_le hn n]
  have h1 : 3 * n ≤ n * (n + 1) := by nlinarith
  have h2n : 2 * n ≤ n * (n + 1) * n := by nlinarith
  have h2n' : 2 * n ≤ n ^ 3 + n ^ 2 := by nlinarith
  zify [h2n, h2n']
  ring

/-- Canonical `SimpleGraph.albertsonIrregularity` counterpart of
`albertsonIndex_balancedCaterpillar_diag` (**Corollary 4.1**, $n \ge 3$). -/
theorem albertsonIrregularity_balancedCaterpillar_diag {n : ℕ} (hn : 3 ≤ n) :
    (balancedCaterpillar n n).albertsonIrregularity =
      (n : ℝ) ^ 3 + (n : ℝ) ^ 2 - 2 * (n : ℝ) + 2 := by
  rw [albertsonIrregularity_balancedCaterpillar_of_three_le hn n]
  ring

/-- **Corollary 4.2 (repaired)**: For all $n \ge 3$ and $m \ge 1$, the true $\sigma$-index of
$C(n, m)$ strictly exceeds its Albertson index:
$\mathrm{irr}(C(n, m)) < \sigma(C(n, m))$. -/
theorem albertsonIndex_lt_sigmaIndex_balancedCaterpillar {n m : ℕ} (hn : 3 ≤ n) (hm : 1 ≤ m) :
    albertsonIndex (balancedCaterpillar n m) < sigmaIndex (balancedCaterpillar n m) := by
  rw [albertsonIndex_balancedCaterpillar_of_three_le hn m,
    sigmaIndex_balancedCaterpillar_of_three_le hn m]
  have h2m : 2 * m ≤ m * (m + 1) * n := by
    have h3 : 3 * (m * (m + 1)) ≤ n * (m * (m + 1)) := Nat.mul_le_mul_right _ hn
    nlinarith
  zify [h2m, (by omega : 2 ≤ n)]
  have hm1 : (1 : ℤ) ≤ m := by exact_mod_cast hm
  have hn3 : (3 : ℤ) ≤ n := by exact_mod_cast hn
  have hsq : (0 : ℤ) ≤ (m : ℤ) ^ 2 * ((n : ℤ) - 3) := by nlinarith
  have hm2 : (0 : ℤ) ≤ ((m : ℤ) - 1) ^ 2 := sq_nonneg _
  nlinarith

/-- Canonical `SimpleGraph.albertsonIrregularity` / `SimpleGraph.sigmaIrregularity` counterpart
of `albertsonIndex_lt_sigmaIndex_balancedCaterpillar` (**Corollary 4.2**, $n \ge 3$, $m \ge 1$). -/
theorem albertsonIrregularity_lt_sigmaIrregularity_balancedCaterpillar {n m : ℕ} (hn : 3 ≤ n)
    (hm : 1 ≤ m) :
    (balancedCaterpillar n m).albertsonIrregularity <
      (balancedCaterpillar n m).sigmaIrregularity := by
  rw [← coe_albertsonIndex_eq, ← coe_sigmaIndex_eq]
  exact_mod_cast albertsonIndex_lt_sigmaIndex_balancedCaterpillar hn hm

/-- The truncated expression $2m^3 + m - 2$ used for $\sigma(C(n, m))$ in Proposition 3.3 and
Table 1 of `arXiv:2506.08213`. -/
@[expose] def paperSigmaExpr (m : ℕ) : ℕ :=
  2 * m ^ 3 + m - 2

lemma paperSigmaExpr_def (m : ℕ) :
    paperSigmaExpr m = 2 * m ^ 3 + m - 2 := rfl

/-- **Corollary 4.2 (sharp verification on $[3, 10]^2$ for `paperSigmaExpr`)**:
For $n, m \in [3, 10]$, `max (irr(C(n, m))) (paperSigmaExpr m)` agrees with the regime formulas of
Corollary 4.2 (excluding the erroneous pair $(n, m) = (7, 5)$, where $202 < 253$). -/
theorem paperSigmaExpr_comparison_Icc {n m : ℕ}
    (hn : n ∈ Finset.Icc 3 10) (hm : m ∈ Finset.Icc 3 10) :
    (m ≥ n → max (albertsonIndex (balancedCaterpillar n m)) (paperSigmaExpr m) =
      paperSigmaExpr m) ∧
    (n ≥ 5 ∧ m = 3 → max (albertsonIndex (balancedCaterpillar n m)) (paperSigmaExpr m) =
      albertsonIndex (balancedCaterpillar n m)) ∧
    ((n = 7 ∧ m = 4) ∨ (n = 9 ∧ (m = 4 ∨ m = 5)) →
      max (albertsonIndex (balancedCaterpillar n m)) (paperSigmaExpr m) =
        albertsonIndex (balancedCaterpillar n m)) := by
  simp only [Finset.mem_Icc] at hn hm
  rw [albertsonIndex_balancedCaterpillar_of_three_le hn.1 m, paperSigmaExpr_def]
  rcases hn with ⟨hn3, hn10⟩
  rcases hm with ⟨hm3, hm10⟩
  interval_cases n <;> interval_cases m <;> decide

/-- **Repaired Hypothesize 2**: For a caterpillar on $3$ spine vertices with
degrees $d_0 \ge 1, d_1 \ge 2, d_2 \ge 1$,
$$\sigma(T) = (d_0 - 1)^3 + (d_1 - 2)(d_1 - 1)^2 + (d_2 - 1)^3 +
  (d_0 - d_1)^2 + (d_1 - d_2)^2.$$ -/
theorem sigmaIndex_spineDegreeCaterpillar_three {d₀ d₁ d₂ : ℕ}
    (h₀ : 1 ≤ d₀) (h₁ : 2 ≤ d₁) (h₂ : 1 ≤ d₂) :
    sigmaIndex (spineDegreeCaterpillar ![d₀, d₁, d₂]) =
      (d₀ - 1) ^ 3 + (d₁ - 2) * (d₁ - 1) ^ 2 + (d₂ - 1) ^ 3 +
        ((d₀ - d₁) + (d₁ - d₀)) ^ 2 + ((d₁ - d₂) + (d₂ - d₁)) ^ 2 := by
  have hd : IsSpineDegreeSeq (![d₀, d₁, d₂] : Fin 3 → ℕ) := by
    refine ⟨by decide, fun i ↦ ?_⟩
    fin_cases i <;> simp [h₀, h₁, h₂]
  rw [sigmaIndex_spineDegreeCaterpillar hd, Fin.sum_univ_one, Fin.sum_univ_two]
  simp
  ring

/-- Canonical `SimpleGraph.sigmaIrregularity` counterpart of
`sigmaIndex_spineDegreeCaterpillar_three`. -/
theorem sigmaIrregularity_spineDegreeCaterpillar_three {d₀ d₁ d₂ : ℕ}
    (h₀ : 1 ≤ d₀) (h₁ : 2 ≤ d₁) (h₂ : 1 ≤ d₂) :
    (spineDegreeCaterpillar ![d₀, d₁, d₂]).sigmaIrregularity =
      ((d₀ : ℝ) - 1) ^ 3 + ((d₁ : ℝ) - 2) * ((d₁ : ℝ) - 1) ^ 2 + ((d₂ : ℝ) - 1) ^ 3 +
        ((d₀ : ℝ) - (d₁ : ℝ)) ^ 2 + ((d₁ : ℝ) - (d₂ : ℝ)) ^ 2 := by
  rw [← coe_sigmaIndex_eq, sigmaIndex_spineDegreeCaterpillar_three h₀ h₁ h₂,
    Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add,
    coe_nat_sq_diff, coe_nat_sq_diff]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub h₀, Nat.cast_sub h₁,
    Nat.cast_sub (by omega : 1 ≤ d₁), Nat.cast_sub h₂]
  push_cast; ring

/-- **Repaired Hypothesize 3**: For a caterpillar on $4$ spine vertices with degrees
$(a, b, c, d)$ ($a, d \ge 1$ and $b, c \ge 2$),
$$\mathrm{irr}(G) = (a - 1)^2 + (b - 1)(b - 2) + (c - 1)(c - 2) + (d - 1)^2 +
  \lvert a - b \rvert + \lvert b - c \rvert + \lvert c - d \rvert.$$ -/
theorem albertsonIndex_spineDegreeCaterpillar_four {a b c d : ℕ}
    (ha : 1 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) (hd : 1 ≤ d) :
    albertsonIndex (spineDegreeCaterpillar ![a, b, c, d]) =
      (a - 1) ^ 2 + (b - 1) * (b - 2) + (c - 1) * (c - 2) + (d - 1) ^ 2 +
        ((a - b) + (b - a)) + ((b - c) + (c - b)) + ((c - d) + (d - c)) := by
  have hseq : IsSpineDegreeSeq (![a, b, c, d] : Fin 4 → ℕ) := by
    refine ⟨by decide, fun i ↦ ?_⟩
    fin_cases i <;> simp [ha, hb, hc, hd]
  rw [albertsonIndex_spineDegreeCaterpillar hseq, Fin.sum_univ_two, Fin.sum_univ_three]
  simp
  ring

/-- Canonical `SimpleGraph.albertsonIrregularity` counterpart of
`albertsonIndex_spineDegreeCaterpillar_four`. -/
theorem albertsonIrregularity_spineDegreeCaterpillar_four {a b c d : ℕ}
    (ha : 1 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) (hd : 1 ≤ d) :
    (spineDegreeCaterpillar ![a, b, c, d]).albertsonIrregularity =
      ((a : ℝ) - 1) ^ 2 + ((b : ℝ) - 1) * ((b : ℝ) - 2) +
        ((c : ℝ) - 1) * ((c : ℝ) - 2) + ((d : ℝ) - 1) ^ 2 +
        |(a : ℝ) - (b : ℝ)| + |(b : ℝ) - (c : ℝ)| + |(c : ℝ) - (d : ℝ)| := by
  rw [← coe_albertsonIndex_eq, albertsonIndex_spineDegreeCaterpillar_four ha hb hc hd,
    Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add,
    coe_nat_abs_diff, coe_nat_abs_diff, coe_nat_abs_diff]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub ha, Nat.cast_sub hb,
    Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_sub hc, Nat.cast_sub (by omega : 1 ≤ c),
    Nat.cast_sub hd]
  push_cast; ring

/-- **Repaired Hypothesize 4**: For a caterpillar on $4$ spine vertices with
degrees $(d_0, d_1, d_2, d_3)$ ($d_0, d_3 \ge 1$ and $d_1, d_2 \ge 2$),
$$\sigma(T) = (d_0 - 1)^3 + (d_1 - 2)(d_1 - 1)^2 + (d_2 - 2)(d_2 - 1)^2 + (d_3 - 1)^3 +
  \sum_{k=0}^2 (d_k - d_{k+1})^2.$$ -/
theorem sigmaIndex_spineDegreeCaterpillar_four {d₀ d₁ d₂ d₃ : ℕ}
    (h₀ : 1 ≤ d₀) (h₁ : 2 ≤ d₁) (h₂ : 2 ≤ d₂) (h₃ : 1 ≤ d₃) :
    sigmaIndex (spineDegreeCaterpillar ![d₀, d₁, d₂, d₃]) =
      (d₀ - 1) ^ 3 + (d₁ - 2) * (d₁ - 1) ^ 2 + (d₂ - 2) * (d₂ - 1) ^ 2 + (d₃ - 1) ^ 3 +
        ((d₀ - d₁) + (d₁ - d₀)) ^ 2 + ((d₁ - d₂) + (d₂ - d₁)) ^ 2 +
        ((d₂ - d₃) + (d₃ - d₂)) ^ 2 := by
  have hseq : IsSpineDegreeSeq (![d₀, d₁, d₂, d₃] : Fin 4 → ℕ) := by
    refine ⟨by decide, fun i ↦ ?_⟩
    fin_cases i <;> simp [h₀, h₁, h₂, h₃]
  rw [sigmaIndex_spineDegreeCaterpillar hseq, Fin.sum_univ_two, Fin.sum_univ_three]
  simp
  ring

/-- Canonical `SimpleGraph.sigmaIrregularity` counterpart of
`sigmaIndex_spineDegreeCaterpillar_four`. -/
theorem sigmaIrregularity_spineDegreeCaterpillar_four {d₀ d₁ d₂ d₃ : ℕ}
    (h₀ : 1 ≤ d₀) (h₁ : 2 ≤ d₁) (h₂ : 2 ≤ d₂) (h₃ : 1 ≤ d₃) :
    (spineDegreeCaterpillar ![d₀, d₁, d₂, d₃]).sigmaIrregularity =
      ((d₀ : ℝ) - 1) ^ 3 + ((d₁ : ℝ) - 2) * ((d₁ : ℝ) - 1) ^ 2 +
        ((d₂ : ℝ) - 2) * ((d₂ : ℝ) - 1) ^ 2 + ((d₃ : ℝ) - 1) ^ 3 +
        ((d₀ : ℝ) - (d₁ : ℝ)) ^ 2 + ((d₁ : ℝ) - (d₂ : ℝ)) ^ 2 + ((d₂ : ℝ) - (d₃ : ℝ)) ^ 2 := by
  rw [← coe_sigmaIndex_eq, sigmaIndex_spineDegreeCaterpillar_four h₀ h₁ h₂ h₃,
    Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add,
    coe_nat_sq_diff, coe_nat_sq_diff, coe_nat_sq_diff]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub h₀, Nat.cast_sub h₁,
    Nat.cast_sub (by omega : 1 ≤ d₁), Nat.cast_sub h₂, Nat.cast_sub (by omega : 1 ≤ d₂),
    Nat.cast_sub h₃]
  push_cast; ring

/-- **Example 1 (`\mathrm{irr}` evaluations on permutations of `(10, 8, 3, 2)`)**:
Every permutation `(10, 8, 3, 2)`, `(8, 10, 3, 2)`, `(3, 10, 8, 2)`, and `(2, 10, 8, 3)` has
Albertson index `134`. -/
theorem example1_albertsonIndex_cases :
    albertsonIndex (spineDegreeCaterpillar ![10, 8, 3, 2]) = 134 ∧
    albertsonIndex (spineDegreeCaterpillar ![8, 10, 3, 2]) = 134 ∧
    albertsonIndex (spineDegreeCaterpillar ![3, 10, 8, 2]) = 134 ∧
    albertsonIndex (spineDegreeCaterpillar ![2, 10, 8, 3]) = 134 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    rw [albertsonIndex_spineDegreeCaterpillar_four (by decide) (by decide) (by decide)
      (by decide)] <;>
    decide

/-- **Example 1 (`\sigma` evaluations on permutations of `(10, 8, 3, 2)`, repaired)**:
The four permutations `(10, 8, 3, 2)`, `(8, 10, 3, 2)`, `(3, 10, 8, 2)`, and `(2, 10, 8, 3)` have
true $\sigma$-indices `1058`, `1050`, `1040`, and `1044`, respectively. -/
theorem example1_sigmaIndex_cases :
    sigmaIndex (spineDegreeCaterpillar ![10, 8, 3, 2]) = 1058 ∧
    sigmaIndex (spineDegreeCaterpillar ![8, 10, 3, 2]) = 1050 ∧
    sigmaIndex (spineDegreeCaterpillar ![3, 10, 8, 2]) = 1040 ∧
    sigmaIndex (spineDegreeCaterpillar ![2, 10, 8, 3]) = 1044 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    rw [sigmaIndex_spineDegreeCaterpillar_four (by decide) (by decide) (by decide)
      (by decide)] <;>
    decide

/-- **Example 1 (Case 2 `(10, 3, 2, 8)`)**: The spine ordering `(10, 3, 2, 8)` achieves
Albertson index `146` (matching Example 1, Case 2) and true $\sigma$-index `1162`. -/
theorem example1_case2_albertsonIndex_and_sigmaIndex :
    albertsonIndex (spineDegreeCaterpillar ![10, 3, 2, 8]) = 146 ∧
    sigmaIndex (spineDegreeCaterpillar ![10, 3, 2, 8]) = 1162 := by
  refine ⟨?_, ?_⟩
  · rw [albertsonIndex_spineDegreeCaterpillar_four (by decide) (by decide) (by decide)
      (by decide)]
    decide
  · rw [sigmaIndex_spineDegreeCaterpillar_four (by decide) (by decide) (by decide)
      (by decide)]
    decide

/-- **Example 2 (`\mathrm{irr}` evaluations on permutations of `(8, 5, 3, 2)`)**:
The four cases `(8, 5, 3, 2)`, `(2, 8, 5, 3)`, `(8, 3, 2, 5)`, and `(8, 2, 5, 3)` have Albertson
indices `70`, `70`, `76`, and `76`, respectively. -/
theorem example2_albertsonIndex_cases :
    albertsonIndex (spineDegreeCaterpillar ![8, 5, 3, 2]) = 70 ∧
    albertsonIndex (spineDegreeCaterpillar ![2, 8, 5, 3]) = 70 ∧
    albertsonIndex (spineDegreeCaterpillar ![8, 3, 2, 5]) = 76 ∧
    albertsonIndex (spineDegreeCaterpillar ![8, 2, 5, 3]) = 76 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    rw [albertsonIndex_spineDegreeCaterpillar_four (by decide) (by decide) (by decide)
      (by decide)] <;>
    decide

end SectionFour

end Papers.arxiv_2506_08213
