module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sixtus Dakurah, "Topologically Invariant
   Permutation Test", arXiv:2511.06153 (v2), https://arxiv.org/abs/2511.06153v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_06153.Defs
public import Papers.arxiv_2511_06153.GraphFiltration
public import Papers.arxiv_2511_06153.HeatKernelSmoothing
public import Papers.arxiv_2511_06153.HodgeLaplacian
public import Papers.arxiv_2511_06153.SimplicialGraphHomology
public import Papers.arxiv_2511_06153.TopologicalPermutationTest
public import Papers.arxiv_2511_06153.WassersteinBarcodes
import Mathlib.Tactic.FinCases

/-!
# Intended-Domain Witnesses and Proposition 2 Counterexample

This module provides non-degenerate intended-domain instantiations of the formalization in
`Papers/arxiv_2511_06153/` together with a compiling counterexample demonstrating that
unconstrained single-edge variance reduction in Proposition 2 (`draft.article.tex:248-253`) can
fail when edge measurements are correlated across edges. All declarations are verified under
standard Lean axioms:

1. **Complete Weighted Graph Witness (`K_3`)**: verifies `β_0(K_3) = 1`, `β_1(K_3) = 1`,
   `birthCount 3 = 2`, `deathCount 3 = 1`, and the birth–death weight partition on `Fin 3`.
2. **Persistence Diagram 2-Wasserstein Witness**: instantiates `wassersteinDist_birthDiagram_sq`
   on two distinct sorted 0D birth barcodes (`![0, 1]` and `![0, 2]`) at truncation cutoff
   `C = 10`, verifying exact agreement `AlgebraicTopology.wassersteinDist 2 ... ^ 2 = 1 =
   wassersteinSq`.
3. **Two-Sample Permutation Test Witness (`n_1 = 2, n_2 = 2`)**: verifies strictly positive
   within-group loss `L_W`, between-group loss `L_B`, test statistic `T = L_B / L_W`, and
   non-trivial exact permutation `p`-value `0 < permPValue ≤ 1`.
4. **Optimal Truncated Heat Kernel Diffusion Witness (`P_3`)**: instantiates
   `theorem_1_heatTrunc_minimizes_diffusion` on `graphComplex pathGraph3` with unit-weight `L_1`
   eigenbasis, non-zero initial edge signal `f = 2 b_0 + b_1`, and degree `d = 0` at `t = 1`.
5. **Uncorrelated Pointwise Variance Reduction Witness (`P_3`)**: instantiates
   `cellVariance_heatSmooth_le_of_uncorrelated` on `graphComplex pathGraph3` with `M = 4`
   uncorrelated isotropic edge signals (`σ^2 = 1`) at `t = 1`.
6. **Counterexample to Unconstrained Single-Edge Variance Reduction (`P_3`)**: on the 3-vertex
   path graph `P_3` with unit-weight 1st Hodge Laplacian `L_1`, two opposite edge signals
   supported entirely on the second edge have zero initial empirical variance on the first edge
   (`V_{e_0}(f) = 0`), whereas heat kernel smoothing at `t = 1` diffuses mass onto `e_0` and
   produces strictly positive empirical variance `V_{e_0}(K_1 * f) = (e^{-1} - e^{-3})^2 > 0`.

## Main declarations

- `Papers.arxiv_2511_06153.witness_completeGraph_fin3_betti`,
  `Papers.arxiv_2511_06153.witness_completeGraph_fin3_birth_death`.
- `Papers.arxiv_2511_06153.witnessPooledBirth`, `Papers.arxiv_2511_06153.witnessPooledDeath`,
  `Papers.arxiv_2511_06153.witness_wassersteinDist_birthDiagram_sq`,
  `Papers.arxiv_2511_06153.witness_permutationTest_nondegenerate`.
- `Papers.arxiv_2511_06153.pathGraph3`, `Papers.arxiv_2511_06153.pathEdge0`,
  `Papers.arxiv_2511_06153.pathEdge1`,
  `Papers.arxiv_2511_06153.witness_theorem1_heatTrunc_minimizes_diffusion`,
  `Papers.arxiv_2511_06153.witness_proposition2_uncorrelated_variance_reduction`,
  `Papers.arxiv_2511_06153.counterexample_proposition2_single_edge_variance`.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_06153

open PaperLib
open scoped InnerProductSpace

/-! ### 1. Intended-Domain Witnesses on `K_3`, Persistence Diagrams, and Permutation Samples -/

/-- Intended-domain witness on the complete graph `K_3` (`Fin 3`): `β_0(K_3) = 1` and
`β_1(K_3) = 1` (matching `(1/2)*3^2 - (3/2)*3 + 1 = 1`). -/
theorem witness_completeGraph_fin3_betti :
    betti0 (⊤ : SimpleGraph (Fin 3)) = 1 ∧ betti1 (⊤ : SimpleGraph (Fin 3)) = 1 := by
  have hconn : (⊤ : SimpleGraph (Fin 3)).Connected :=
    SimpleGraph.Connected.mk fun u v ↦ by
      rcases eq_or_ne u v with rfl | huv
      · exact SimpleGraph.Reachable.refl u
      · exact SimpleGraph.Adj.reachable huv
  have hb0 : betti0 (⊤ : SimpleGraph (Fin 3)) = 1 := betti0_eq_one_of_connected hconn
  have hnat := betti1_completeGraph_nat (V := Fin 3)
  simp only [Fintype.card_fin] at hnat
  exact ⟨hb0, by omega⟩

/-- Intended-domain witness for the birth–death decomposition on `K_3` (`Fin 3`): there are
`2` 0D birth values and `1` 1D death value, whose multisets partition the edge weights. -/
theorem witness_completeGraph_fin3_birth_death (w : Sym2 (Fin 3) → ℝ) :
    birthCount (Fintype.card (Fin 3)) = 2 ∧
      deathCount (Fintype.card (Fin 3)) = 1 ∧
      Multiset.ofList (List.ofFn (birthValues w)) +
        Multiset.ofList (List.ofFn (deathValues w)) =
        (⊤ : SimpleGraph (Fin 3)).edgeFinset.val.map w := by
  refine ⟨by simp [birthCount_def], by simp [deathCount_def], ?_⟩
  exact birthValues_add_deathValues_multiset w

private def sampleBirth0 : SortedBarcode 2 :=
  ⟨![0, 1], by intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢⟩

private def sampleBirth1 : SortedBarcode 2 :=
  ⟨![0, 2], by intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢⟩

private def sampleBirth2 : SortedBarcode 2 :=
  ⟨![2, 5], by intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢; norm_num⟩

private def sampleBirth3 : SortedBarcode 2 :=
  ⟨![3, 6], by intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢; norm_num⟩

private def sampleDeath0 : SortedBarcode 1 :=
  ⟨![3], by intro i j _; fin_cases i; fin_cases j; exact le_rfl⟩

private def sampleDeath1 : SortedBarcode 1 :=
  ⟨![4], by intro i j _; fin_cases i; fin_cases j; exact le_rfl⟩

private def sampleDeath2 : SortedBarcode 1 :=
  ⟨![7], by intro i j _; fin_cases i; fin_cases j; exact le_rfl⟩

private def sampleDeath3 : SortedBarcode 1 :=
  ⟨![8], by intro i j _; fin_cases i; fin_cases j; exact le_rfl⟩

private theorem sampleBirth0_apply (k : Fin 2) : sampleBirth0 k = ![0, 1] k := rfl
private theorem sampleBirth1_apply (k : Fin 2) : sampleBirth1 k = ![0, 2] k := rfl
private theorem sampleBirth2_apply (k : Fin 2) : sampleBirth2 k = ![2, 5] k := rfl
private theorem sampleBirth3_apply (k : Fin 2) : sampleBirth3 k = ![3, 6] k := rfl
private theorem sampleDeath0_apply (k : Fin 1) : sampleDeath0 k = ![3] k := rfl
private theorem sampleDeath1_apply (k : Fin 1) : sampleDeath1 k = ![4] k := rfl
private theorem sampleDeath2_apply (k : Fin 1) : sampleDeath2 k = ![7] k := rfl
private theorem sampleDeath3_apply (k : Fin 1) : sampleDeath3 k = ![8] k := rfl

/-- Pooled 0D birth barcodes for the 4-network intended-domain permutation test witness. -/
def witnessPooledBirth : Fin (2 + 2) → SortedBarcode 2
  | 0 => sampleBirth0
  | 1 => sampleBirth1
  | 2 => sampleBirth2
  | 3 => sampleBirth3

/-- Pooled 1D death barcodes for the 4-network intended-domain permutation test witness. -/
def witnessPooledDeath : Fin (2 + 2) → SortedBarcode 1
  | 0 => sampleDeath0
  | 1 => sampleDeath1
  | 2 => sampleDeath2
  | 3 => sampleDeath3

/-- Intended-domain witness instantiating `wassersteinDist_birthDiagram_sq` on two distinct
sorted 0D birth barcodes (`![0, 1]` and `![0, 2]`) with truncation cutoff `C = 10`: the squared
2-Wasserstein distance in `AlgebraicTopology.PersistenceDiagram` equals `wassersteinSq = 1`. -/
theorem witness_wassersteinDist_birthDiagram_sq :
    ∃ (hC₁ : ∀ k, witnessPooledBirth 0 k < 10) (hC₂ : ∀ k, witnessPooledBirth 1 k < 10),
      AlgebraicTopology.wassersteinDist 2
          (birthDiagram (witnessPooledBirth 0) 10 hC₁)
          (birthDiagram (witnessPooledBirth 1) 10 hC₂) ^ 2 = 1 ∧
        wassersteinSq (witnessPooledBirth 0) (witnessPooledBirth 1) = 1 := by
  have hC₁ : ∀ k : Fin 2, witnessPooledBirth 0 k < 10 := by
    intro k
    fin_cases k <;> simp [witnessPooledBirth, sampleBirth0_apply]
  have hC₂ : ∀ k : Fin 2, witnessPooledBirth 1 k < 10 := by
    intro k
    fin_cases k <;> simp [witnessPooledBirth, sampleBirth1_apply]; norm_num
  have hC₁' : ∀ i j : Fin 2,
      |witnessPooledBirth 0 i - witnessPooledBirth 1 j| ≤ (10 - witnessPooledBirth 0 i) / 2 := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [witnessPooledBirth, sampleBirth0_apply, sampleBirth1_apply] <;> norm_num
  have hC₂' : ∀ i j : Fin 2,
      |witnessPooledBirth 0 i - witnessPooledBirth 1 j| ≤ (10 - witnessPooledBirth 1 j) / 2 := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [witnessPooledBirth, sampleBirth0_apply, sampleBirth1_apply] <;> norm_num
  have hwsq : wassersteinSq (witnessPooledBirth 0) (witnessPooledBirth 1) = 1 := by
    simp only [wassersteinSq_apply, Fin.sum_univ_two]
    simp [witnessPooledBirth, sampleBirth0_apply, sampleBirth1_apply]
    norm_num
  have hdist := wassersteinDist_birthDiagram_sq
    (witnessPooledBirth 0) (witnessPooledBirth 1) 10 hC₁ hC₂ hC₁' hC₂'
  exact ⟨hC₁, hC₂, hdist.trans hwsq, hwsq⟩

/-- Intended-domain witness for the two-sample topological permutation test (`n_1 = 2, n_2 = 2`):
within-group loss `L_W`, between-group loss `L_B`, and test statistic `T = L_B / L_W` are all
strictly positive, and the permutation `p`-value satisfies `0 < permPValue ≤ 1`. -/
theorem witness_permutationTest_nondegenerate :
    0 < withinGroupLoss
        (groupOneSlice (invariantResample 1 1 witnessPooledBirth witnessPooledDeath))
        (groupTwoSlice (invariantResample 1 1 witnessPooledBirth witnessPooledDeath)) ∧
      0 < betweenGroupLoss
        (groupOneSlice (invariantResample 1 1 witnessPooledBirth witnessPooledDeath))
        (groupTwoSlice (invariantResample 1 1 witnessPooledBirth witnessPooledDeath)) ∧
      0 < resampledTestStatistic 2 2
        (invariantResample 1 1 witnessPooledBirth witnessPooledDeath) ∧
      0 < permPValue 2 2 witnessPooledBirth witnessPooledDeath ∧
      permPValue 2 2 witnessPooledBirth witnessPooledDeath ≤ 1 := by
  have hw : withinGroupLoss
      (groupOneSlice (invariantResample 1 1 witnessPooledBirth witnessPooledDeath))
      (groupTwoSlice (invariantResample 1 1 witnessPooledBirth witnessPooledDeath)) = 5 / 2 := by
    simp only [withinGroupLoss_apply, groupOneSlice_apply, groupTwoSlice_apply,
      invariantResample_one_one, topologicalLoss_apply, wassersteinSq_apply]
    simp only [Fin.sum_univ_two, Fin.sum_univ_one]
    have h12 : (Finset.Ioi (0 : Fin 2)) = {1} := by decide
    have h22 : (Finset.Ioi (1 : Fin 2)) = ∅ := by decide
    rw [h12, h22]
    simp only [Finset.sum_singleton, Finset.sum_empty, add_zero]
    simp [witnessPooledBirth, witnessPooledDeath, sampleBirth0_apply, sampleBirth1_apply,
      sampleBirth2_apply, sampleBirth3_apply, sampleDeath0_apply, sampleDeath1_apply,
      sampleDeath2_apply, sampleDeath3_apply, Nat.choose_self]
    norm_num
  have hb : 0 < betweenGroupLoss
      (groupOneSlice (invariantResample 1 1 witnessPooledBirth witnessPooledDeath))
      (groupTwoSlice (invariantResample 1 1 witnessPooledBirth witnessPooledDeath)) := by
    simp only [betweenGroupLoss_apply, groupOneSlice_apply, groupTwoSlice_apply,
      invariantResample_one_one, topologicalLoss_apply, wassersteinSq_apply]
    simp only [Fin.sum_univ_two, Fin.sum_univ_one]
    simp [witnessPooledBirth, witnessPooledDeath, sampleBirth0_apply, sampleBirth1_apply,
      sampleBirth2_apply, sampleBirth3_apply, sampleDeath0_apply, sampleDeath1_apply,
      sampleDeath2_apply, sampleDeath3_apply]
    norm_num
  have ht : 0 < resampledTestStatistic 2 2
      (invariantResample 1 1 witnessPooledBirth witnessPooledDeath) := by
    rw [resampledTestStatistic_apply, testStatistic_apply, hw]
    exact div_pos hb (by norm_num)
  refine ⟨by linarith, hb, ht,
    permPValue_pos 2 2 witnessPooledBirth witnessPooledDeath,
    permPValue_le_one 2 2 witnessPooledBirth witnessPooledDeath⟩

/-! ### 2. `P_3` 1st Hodge Laplacian Eigenbasis, Witnesses, and Proposition 2 Counterexample -/

/-- The 3-vertex path graph `P_3` on `Fin 3` with edges `{0, 1}` and `{1, 2}`. -/
def pathGraph3 : SimpleGraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
  symm := ⟨fun u v h ↦ by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> cases h⟩

private theorem pathGraph3_pair01_mem : ({0, 1} : Finset (Fin 3)) ∈ graphComplex pathGraph3 := by
  rw [mem_graphComplex_iff]
  exact Or.inr ⟨0, 1, by decide, Or.inl ⟨rfl, rfl⟩, rfl⟩

private theorem pathGraph3_pair12_mem : ({1, 2} : Finset (Fin 3)) ∈ graphComplex pathGraph3 := by
  rw [mem_graphComplex_iff]
  exact Or.inr ⟨1, 2, by decide, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), rfl⟩

/-- First edge `{0, 1}` as a `1`-cell in `graphComplex pathGraph3`. -/
def pathEdge0 : (graphComplex pathGraph3).RealizationCell 1 :=
  ⟨⟨{0, 1}, pathGraph3_pair01_mem⟩, by decide⟩

/-- Second edge `{1, 2}` as a `1`-cell in `graphComplex pathGraph3`. -/
def pathEdge1 : (graphComplex pathGraph3).RealizationCell 1 :=
  ⟨⟨{1, 2}, pathGraph3_pair12_mem⟩, by decide⟩

private theorem pathEdge0_ne_pathEdge1 : pathEdge0 ≠ pathEdge1 := by
  intro h
  have h0 : (0 : Fin 3) ∈ ({1, 2} : Finset (Fin 3)) :=
    (congrArg (fun c ↦ c.1.1) h : ({0, 1} : Finset (Fin 3)) = {1, 2}) ▸ (by simp)
  revert h0; decide

private theorem pathGraph3_cell1_eq_or (c : (graphComplex pathGraph3).RealizationCell 1) :
    c = pathEdge0 ∨ c = pathEdge1 := by
  have hmem := (mem_graphComplex_iff pathGraph3 c.1.1).mp c.1.2
  rcases hmem with ⟨v, hv⟩ | ⟨u, w, huw, hadj, hset⟩
  · have hc := c.2; rw [hv, Finset.card_singleton] at hc; omega
  · fin_cases u <;> fin_cases w <;> dsimp only at huw hadj hset
    · exact absurd rfl huw
    · left; exact AbstractSimplicialComplex.RealizationCell.ext hset
    · exfalso; simp [pathGraph3] at hadj
    · left; exact AbstractSimplicialComplex.RealizationCell.ext (hset.trans (Finset.pair_comm 1 0))
    · exact absurd rfl huw
    · right; exact AbstractSimplicialComplex.RealizationCell.ext hset
    · exfalso; simp [pathGraph3] at hadj
    · right; exact AbstractSimplicialComplex.RealizationCell.ext (hset.trans (Finset.pair_comm 2 1))
    · exact absurd rfl huw

private theorem pathEdge0_vertexEmbedding :
    pathEdge0.vertexEmbedding 0 = 0 ∧ pathEdge0.vertexEmbedding 1 = 1 := by
  have hm0 : pathEdge0.vertexEmbedding 0 ∈ ({0, 1} : Finset (Fin 3)) :=
    pathEdge0.vertexEmbedding_mem 0
  have hm1 : pathEdge0.vertexEmbedding 1 ∈ ({0, 1} : Finset (Fin 3)) :=
    pathEdge0.vertexEmbedding_mem 1
  have hlt := pathEdge0.strictMono_vertexEmbedding (by decide : (0 : Fin 2) < 1)
  generalize hx0 : pathEdge0.vertexEmbedding 0 = x0 at hm0 hlt ⊢
  generalize hx1 : pathEdge0.vertexEmbedding 1 = x1 at hm1 hlt ⊢
  fin_cases x0 <;> fin_cases x1 <;> simp_all

private theorem pathEdge1_vertexEmbedding :
    pathEdge1.vertexEmbedding 0 = 1 ∧ pathEdge1.vertexEmbedding 1 = 2 := by
  have hm0 : pathEdge1.vertexEmbedding 0 ∈ ({1, 2} : Finset (Fin 3)) :=
    pathEdge1.vertexEmbedding_mem 0
  have hm1 : pathEdge1.vertexEmbedding 1 ∈ ({1, 2} : Finset (Fin 3)) :=
    pathEdge1.vertexEmbedding_mem 1
  have hlt := pathEdge1.strictMono_vertexEmbedding (by decide : (0 : Fin 2) < 1)
  generalize hx0 : pathEdge1.vertexEmbedding 0 = x0 at hm0 hlt ⊢
  generalize hx1 : pathEdge1.vertexEmbedding 1 = x1 at hm1 hlt ⊢
  fin_cases x0 <;> fin_cases x1 <;> simp_all

private theorem pathEdge0_face_zero :
    pathEdge0.face 0 =
      AbstractSimplicialComplex.RealizationCell.vertex (graphComplex pathGraph3) 1 := by
  apply AbstractSimplicialComplex.RealizationCell.ext
  rw [AbstractSimplicialComplex.RealizationCell.face_val,
    AbstractSimplicialComplex.RealizationCell.vertex_val, pathEdge0_vertexEmbedding.1]; decide

private theorem pathEdge0_face_one :
    pathEdge0.face 1 =
      AbstractSimplicialComplex.RealizationCell.vertex (graphComplex pathGraph3) 0 := by
  apply AbstractSimplicialComplex.RealizationCell.ext
  rw [AbstractSimplicialComplex.RealizationCell.face_val,
    AbstractSimplicialComplex.RealizationCell.vertex_val, pathEdge0_vertexEmbedding.2]; decide

private theorem pathEdge1_face_zero :
    pathEdge1.face 0 =
      AbstractSimplicialComplex.RealizationCell.vertex (graphComplex pathGraph3) 2 := by
  apply AbstractSimplicialComplex.RealizationCell.ext
  rw [AbstractSimplicialComplex.RealizationCell.face_val,
    AbstractSimplicialComplex.RealizationCell.vertex_val, pathEdge1_vertexEmbedding.1]; decide

private theorem pathEdge1_face_one :
    pathEdge1.face 1 =
      AbstractSimplicialComplex.RealizationCell.vertex (graphComplex pathGraph3) 1 := by
  apply AbstractSimplicialComplex.RealizationCell.ext
  rw [AbstractSimplicialComplex.RealizationCell.face_val,
    AbstractSimplicialComplex.RealizationCell.vertex_val, pathEdge1_vertexEmbedding.2]; decide

private theorem pathGraph3_hilbertChain_one_decomp (x : (graphComplex pathGraph3).HilbertChain 1) :
    x = x pathEdge0 • (graphComplex pathGraph3).hilbertBasis 1 pathEdge0 +
      x pathEdge1 • (graphComplex pathGraph3).hilbertBasis 1 pathEdge1 := by
  ext c
  rcases pathGraph3_cell1_eq_or c with rfl | rfl
  · change x pathEdge0 =
      x pathEdge0 * (graphComplex pathGraph3).hilbertBasis 1 pathEdge0 pathEdge0 +
        x pathEdge1 * (graphComplex pathGraph3).hilbertBasis 1 pathEdge1 pathEdge0
    rw [(graphComplex pathGraph3).hilbertBasis_apply_self,
      (graphComplex pathGraph3).hilbertBasis_apply_of_ne 1 pathEdge0_ne_pathEdge1]; ring
  · change x pathEdge1 =
      x pathEdge0 * (graphComplex pathGraph3).hilbertBasis 1 pathEdge0 pathEdge1 +
        x pathEdge1 * (graphComplex pathGraph3).hilbertBasis 1 pathEdge1 pathEdge1
    rw [(graphComplex pathGraph3).hilbertBasis_apply_of_ne 1 pathEdge0_ne_pathEdge1.symm,
      (graphComplex pathGraph3).hilbertBasis_apply_self]; ring

private theorem pathGraph3_hodgeLaplacian_one_basis :
    let K := graphComplex pathGraph3
    let hw := K.isPositiveSimplicialWeight_unitSimplicialWeight
    let b0 := K.hilbertBasis 1 pathEdge0
    let b1 := K.hilbertBasis 1 pathEdge1
    K.hodgeLaplacian hw 1 b0 = (2 : ℝ) • b0 - b1 ∧
      K.hodgeLaplacian hw 1 b1 = -b0 + (2 : ℝ) • b1 := by
  intro K hw b0 b1
  have hempty2 : IsEmpty (K.RealizationCell 2) :=
    isEmpty_realizationCell_of_two_le pathGraph3 le_rfl
  have hL1 : K.hodgeLaplacian hw 1 =
      ContinuousLinearMap.adjoint (K.weightedBoundary hw 0) ∘L K.weightedBoundary hw 0 :=
    hodgeLaplacian_one_of_isEmpty K hw
  let v0 := K.hilbertBasis 0 (AbstractSimplicialComplex.RealizationCell.vertex K 0)
  let v1 := K.hilbertBasis 0 (AbstractSimplicialComplex.RealizationCell.vertex K 1)
  let v2 := K.hilbertBasis 0 (AbstractSimplicialComplex.RealizationCell.vertex K 2)
  have hd_b0 : K.weightedBoundary hw 0 b0 = v1 - v0 := by
    rw [K.weightedBoundary_hilbertBasis hw 0 pathEdge0, Fin.sum_univ_two]
    simp [K, pathEdge0_face_zero, pathEdge0_face_one, v0, v1, sub_eq_add_neg]
  have hd_b1 : K.weightedBoundary hw 0 b1 = v2 - v1 := by
    rw [K.weightedBoundary_hilbertBasis hw 0 pathEdge1, Fin.sum_univ_two]
    simp [K, pathEdge1_face_zero, pathEdge1_face_one, v1, v2, sub_eq_add_neg]
  have hv_inner : ∀ (i j : Fin 3),
      ⟪K.hilbertBasis 0 (AbstractSimplicialComplex.RealizationCell.vertex K i),
        K.hilbertBasis 0 (AbstractSimplicialComplex.RealizationCell.vertex K j)⟫_ℝ =
      if i = j then 1 else 0 := by
    intro i j
    rw [K.inner_hilbertBasis_left]
    split_ifs with hij
    · subst hij; exact K.hilbertBasis_apply_self 0 _
    · refine K.hilbertBasis_apply_of_ne 0 fun h ↦ hij ?_
      have := congrArg (fun d ↦ d.1.1) h; simpa using this
  have h00 : (K.hodgeLaplacian hw 1 b0) pathEdge0 = 2 := by
    rw [← K.inner_hilbertBasis_left 1 pathEdge0, hL1, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right, hd_b0]
    simp only [v0, v1, inner_sub_left, inner_sub_right, hv_inner]; norm_num
  have h01 : (K.hodgeLaplacian hw 1 b0) pathEdge1 = -1 := by
    rw [← K.inner_hilbertBasis_left 1 pathEdge1, hL1, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right, hd_b0, hd_b1]
    simp only [v0, v1, v2, inner_sub_left, inner_sub_right, hv_inner]; norm_num
  have h10 : (K.hodgeLaplacian hw 1 b1) pathEdge0 = -1 := by
    rw [← K.inner_hilbertBasis_left 1 pathEdge0, hL1, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right, hd_b1, hd_b0]
    simp only [v0, v1, v2, inner_sub_left, inner_sub_right, hv_inner]; norm_num
  have h11 : (K.hodgeLaplacian hw 1 b1) pathEdge1 = 2 := by
    rw [← K.inner_hilbertBasis_left 1 pathEdge1, hL1, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right, hd_b1]
    simp only [v1, v2, inner_sub_left, inner_sub_right, hv_inner]; norm_num
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [pathGraph3_hilbertChain_one_decomp (K.hodgeLaplacian hw 1 b0), h00, h01]
    module
  · conv_lhs => rw [pathGraph3_hilbertChain_one_decomp (K.hodgeLaplacian hw 1 b1), h10, h11]
    module

private def pathScale : ℝ := (Real.sqrt 2)⁻¹

private theorem pathScale_sq : pathScale ^ 2 = 1 / 2 := by
  simp only [pathScale, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num

private def pathEigenVec : Fin 2 → (graphComplex pathGraph3).HilbertChain 1
  | 0 => pathScale • ((graphComplex pathGraph3).hilbertBasis 1 pathEdge0 +
      (graphComplex pathGraph3).hilbertBasis 1 pathEdge1)
  | 1 => pathScale • ((graphComplex pathGraph3).hilbertBasis 1 pathEdge0 -
      (graphComplex pathGraph3).hilbertBasis 1 pathEdge1)

private theorem pathEigenVec_orthonormal : Orthonormal ℝ pathEigenVec := by
  have hb00 : ⟪(graphComplex pathGraph3).hilbertBasis 1 pathEdge0,
      (graphComplex pathGraph3).hilbertBasis 1 pathEdge0⟫_ℝ = 1 := by
    rw [(graphComplex pathGraph3).inner_hilbertBasis_left]
    exact (graphComplex pathGraph3).hilbertBasis_apply_self 1 pathEdge0
  have hb01 : ⟪(graphComplex pathGraph3).hilbertBasis 1 pathEdge0,
      (graphComplex pathGraph3).hilbertBasis 1 pathEdge1⟫_ℝ = 0 := by
    rw [(graphComplex pathGraph3).inner_hilbertBasis_left]
    exact (graphComplex pathGraph3).hilbertBasis_apply_of_ne 1 pathEdge0_ne_pathEdge1
  have hb10 : ⟪(graphComplex pathGraph3).hilbertBasis 1 pathEdge1,
      (graphComplex pathGraph3).hilbertBasis 1 pathEdge0⟫_ℝ = 0 := by
    rw [(graphComplex pathGraph3).inner_hilbertBasis_left]
    exact (graphComplex pathGraph3).hilbertBasis_apply_of_ne 1 pathEdge0_ne_pathEdge1.symm
  have hb11 : ⟪(graphComplex pathGraph3).hilbertBasis 1 pathEdge1,
      (graphComplex pathGraph3).hilbertBasis 1 pathEdge1⟫_ℝ = 1 := by
    rw [(graphComplex pathGraph3).inner_hilbertBasis_left]
    exact (graphComplex pathGraph3).hilbertBasis_apply_self 1 pathEdge1
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;> simp only [pathEigenVec, Fin.zero_eta, Fin.mk_one, zero_ne_one,
    one_ne_zero, ↓reduceIte]
  · simp only [real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right,
      hb00, hb01, hb10, hb11]; linarith [pathScale_sq]
  · simp only [real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_sub_right,
      hb00, hb01, hb10, hb11]; ring
  · simp only [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_add_right,
      hb00, hb01, hb10, hb11]; ring
  · simp only [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right,
      hb00, hb01, hb10, hb11]; linarith [pathScale_sq]

private theorem pathEigenVec_span : ⊤ ≤ Submodule.span ℝ (Set.range pathEigenVec) := by
  intro x _
  let K := graphComplex pathGraph3
  let b0 := K.hilbertBasis 1 pathEdge0
  let b1 := K.hilbertBasis 1 pathEdge1
  have h2s : (2 * pathScale) ≠ 0 := by
    have hsq : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    simp [pathScale, hsq]
  have hv0 : pathEigenVec 0 ∈ Submodule.span ℝ (Set.range pathEigenVec) :=
    Submodule.subset_span ⟨0, rfl⟩
  have hv1 : pathEigenVec 1 ∈ Submodule.span ℝ (Set.range pathEigenVec) :=
    Submodule.subset_span ⟨1, rfl⟩
  have hb0_mem : b0 ∈ Submodule.span ℝ (Set.range pathEigenVec) := by
    have hsum_vec : pathEigenVec 0 + pathEigenVec 1 = (2 * pathScale) • b0 := by
      simp only [pathEigenVec, K, b0]
      module
    have hcomb : (2 * pathScale)⁻¹ • (pathEigenVec 0 + pathEigenVec 1) = b0 := by
      rw [hsum_vec, smul_smul, inv_mul_cancel₀ h2s, one_smul]
    rw [← hcomb]
    exact Submodule.smul_mem _ _ (Submodule.add_mem _ hv0 hv1)
  have hb1_mem : b1 ∈ Submodule.span ℝ (Set.range pathEigenVec) := by
    have hsub_vec : pathEigenVec 0 - pathEigenVec 1 = (2 * pathScale) • b1 := by
      simp only [pathEigenVec, K, b1]
      module
    have hcomb : (2 * pathScale)⁻¹ • (pathEigenVec 0 - pathEigenVec 1) = b1 := by
      rw [hsub_vec, smul_smul, inv_mul_cancel₀ h2s, one_smul]
    rw [← hcomb]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hv0 hv1)
  rw [pathGraph3_hilbertChain_one_decomp x]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ hb0_mem) (Submodule.smul_mem _ _ hb1_mem)

private def pathEigenBasis :
    OrthonormalBasis (Fin 2) ℝ ((graphComplex pathGraph3).HilbertChain 1) :=
  OrthonormalBasis.mk pathEigenVec_orthonormal pathEigenVec_span

private theorem pathEigenBasis_apply (j : Fin 2) : pathEigenBasis j = pathEigenVec j :=
  congrFun (OrthonormalBasis.coe_mk pathEigenVec_orthonormal pathEigenVec_span) j

private def pathEigenVals : Fin 2 → ℝ := ![1, 3]

private theorem pathEigenVals_nonneg (j : Fin 2) : 0 ≤ pathEigenVals j := by
  fin_cases j <;> simp [pathEigenVals]

private theorem pathEigenBasis_eigen (j : Fin 2) :
    let K := graphComplex pathGraph3
    let hw := K.isPositiveSimplicialWeight_unitSimplicialWeight
    K.hodgeLaplacian hw 1 (pathEigenBasis j) = pathEigenVals j • pathEigenBasis j := by
  intro K hw
  obtain ⟨hLb0, hLb1⟩ := pathGraph3_hodgeLaplacian_one_basis
  fin_cases j
  · rw [pathEigenBasis_apply]
    simp only [pathEigenVec, pathEigenVals, Fin.zero_eta, Matrix.cons_val_zero, map_smul, map_add]
    rw [hLb0, hLb1]
    module
  · rw [pathEigenBasis_apply]
    simp only [pathEigenVec, pathEigenVals, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero,
      map_smul, map_sub]
    rw [hLb0, hLb1]
    module

/-- Intended-domain witness instantiating `theorem_1_heatTrunc_minimizes_diffusion` on
`graphComplex pathGraph3` with unit-weight 1st Hodge Laplacian `L_1`, non-zero initial edge
signal `f = 2 b_0 + b_1`, and degree `d = 0` at `t = 1`. -/
theorem witness_theorem1_heatTrunc_minimizes_diffusion :
    let K := graphComplex pathGraph3
    let hw := K.isPositiveSimplicialWeight_unitSimplicialWeight
    ∃ (u : OrthonormalBasis (Fin 2) ℝ (K.HilbertChain 1))
      (lam : Fin 2 → ℝ) (f : K.HilbertChain 1) (y : ℝ → K.HilbertChain 1),
      (∀ j, K.hodgeLaplacian hw 1 (u j) = lam j • u j) ∧
      y 0 = f ∧
      (∀ s : ℝ, HasDerivAt y (-K.hodgeLaplacian hw 1 (y s)) s) ∧
      f ≠ 0 ∧
      let U := Submodule.span ℝ
        ((u : Fin 2 → K.HilbertChain 1) '' (Finset.Iic (0 : Fin 2) : Set (Fin 2)))
      heatTrunc K u lam 1 (Finset.Iic (0 : Fin 2)) f ∈ U ∧
        IsMinOn (fun v ↦ ‖y 1 - v‖ ^ 2) U (heatTrunc K u lam 1 (Finset.Iic (0 : Fin 2)) f) ∧
        ∀ v ∈ U,
          ‖y 1 - v‖ ^ 2 = ‖y 1 - heatTrunc K u lam 1 (Finset.Iic (0 : Fin 2)) f‖ ^ 2 ↔
            v = heatTrunc K u lam 1 (Finset.Iic (0 : Fin 2)) f := by
  intro K hw
  let b0 := K.hilbertBasis 1 pathEdge0
  let b1 := K.hilbertBasis 1 pathEdge1
  let f : K.HilbertChain 1 := (2 : ℝ) • b0 + b1
  let y : ℝ → K.HilbertChain 1 := fun s ↦ heatSmooth K pathEigenBasis pathEigenVals s f
  have hy0 : y 0 = f := heatSmooth_zero K pathEigenBasis pathEigenVals f
  have hy : ∀ s : ℝ, HasDerivAt y (-K.hodgeLaplacian hw 1 (y s)) s := fun s ↦
    hasDerivAt_heatSmooth K hw pathEigenBasis pathEigenVals pathEigenBasis_eigen f s
  have hf_ne : f ≠ 0 := by
    intro h0
    have heval : f pathEdge0 = 0 := by rw [h0]; rfl
    have hval : f pathEdge0 = 2 := by
      simp only [f, b0, b1, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        K.hilbertBasis_apply_self 1 pathEdge0,
        K.hilbertBasis_apply_of_ne 1 pathEdge0_ne_pathEdge1]
      norm_num
    linarith
  obtain ⟨hmem, hmin, huniq⟩ := theorem_1_heatTrunc_minimizes_diffusion K hw pathEigenBasis
    pathEigenVals pathEigenBasis_eigen (0 : Fin 2) f hy0 hy 1
  exact ⟨pathEigenBasis, pathEigenVals, f, y, pathEigenBasis_eigen, hy0, hy, hf_ne,
    hmem, hmin, huniq⟩

/-- Intended-domain witness instantiating `cellVariance_heatSmooth_le_of_uncorrelated` on
`graphComplex pathGraph3` with `M = 4` uncorrelated isotropic edge signals (`σ^2 = 1`) at
diffusion bandwidth `t = 1`. -/
theorem witness_proposition2_uncorrelated_variance_reduction :
    let K := graphComplex pathGraph3
    let hw := K.isPositiveSimplicialWeight_unitSimplicialWeight
    ∃ (u : OrthonormalBasis (Fin 2) ℝ (K.HilbertChain 1))
      (lam : Fin 2 → ℝ) (f : Fin 4 → K.HilbertChain 1),
      (∀ j, 0 ≤ lam j) ∧
      (∀ j, K.hodgeLaplacian hw 1 (u j) = lam j • u j) ∧
      (∀ c₁ c₂ : K.RealizationCell 1,
        (1 / (4 : ℝ)) * ∑ q : Fin 4,
          (f q c₁ - cellMean K f c₁) * (f q c₂ - cellMean K f c₂) =
          if c₁ = c₂ then 1 else 0) ∧
      cellVariance K f pathEdge0 = 1 ∧
      ∀ c : K.RealizationCell 1,
        cellVariance K (fun q ↦ heatSmooth K u lam 1 (f q)) c ≤ cellVariance K f c := by
  intro K hw
  let b0 := K.hilbertBasis 1 pathEdge0
  let b1 := K.hilbertBasis 1 pathEdge1
  let f : Fin 4 → K.HilbertChain 1 := ![b0 + b1, b0 - b1, -b0 + b1, -b0 - b1]
  have hb0_e0 : b0 pathEdge0 = 1 := K.hilbertBasis_apply_self 1 pathEdge0
  have hb1_e0 : b1 pathEdge0 = 0 := K.hilbertBasis_apply_of_ne 1 pathEdge0_ne_pathEdge1
  have hb0_e1 : b0 pathEdge1 = 0 := K.hilbertBasis_apply_of_ne 1 pathEdge0_ne_pathEdge1.symm
  have hb1_e1 : b1 pathEdge1 = 1 := K.hilbertBasis_apply_self 1 pathEdge1
  have hf_e0 : ∀ q : Fin 4, f q pathEdge0 = ![1, 1, -1, -1] q := by
    intro q
    fin_cases q
    · change b0 pathEdge0 + b1 pathEdge0 = 1; rw [hb0_e0, hb1_e0]; norm_num
    · change b0 pathEdge0 - b1 pathEdge0 = 1; rw [hb0_e0, hb1_e0]; norm_num
    · change -(b0 pathEdge0) + b1 pathEdge0 = -1; rw [hb0_e0, hb1_e0]; norm_num
    · change -(b0 pathEdge0) - b1 pathEdge0 = -1; rw [hb0_e0, hb1_e0]; norm_num
  have hf_e1 : ∀ q : Fin 4, f q pathEdge1 = ![1, -1, 1, -1] q := by
    intro q
    fin_cases q
    · change b0 pathEdge1 + b1 pathEdge1 = 1; rw [hb0_e1, hb1_e1]; norm_num
    · change b0 pathEdge1 - b1 pathEdge1 = -1; rw [hb0_e1, hb1_e1]; norm_num
    · change -(b0 pathEdge1) + b1 pathEdge1 = 1; rw [hb0_e1, hb1_e1]; norm_num
    · change -(b0 pathEdge1) - b1 pathEdge1 = -1; rw [hb0_e1, hb1_e1]; norm_num
  have hmean0 : cellMean K f pathEdge0 = 0 := by
    simp only [cellMean_apply, hf_e0, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three]
    norm_num
  have hmean1 : cellMean K f pathEdge1 = 0 := by
    simp only [cellMean_apply, hf_e1, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three]
    norm_num
  have hcov : ∀ c₁ c₂ : K.RealizationCell 1,
      (1 / (4 : ℝ)) * ∑ q : Fin 4,
        (f q c₁ - cellMean K f c₁) * (f q c₂ - cellMean K f c₂) =
        if c₁ = c₂ then 1 else 0 := by
    intro c₁ c₂
    rcases pathGraph3_cell1_eq_or c₁ with rfl | rfl <;>
      rcases pathGraph3_cell1_eq_or c₂ with rfl | rfl
    · simp only [↓reduceIte, hmean0, hf_e0, Fin.sum_univ_four, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
      norm_num
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h pathEdge0_ne_pathEdge1]
      simp only [hmean0, hmean1, hf_e0, hf_e1, Fin.sum_univ_four, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
      norm_num
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h pathEdge0_ne_pathEdge1.symm]
      simp only [hmean0, hmean1, hf_e0, hf_e1, Fin.sum_univ_four, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
      norm_num
    · simp only [↓reduceIte, hmean1, hf_e1, Fin.sum_univ_four, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
      norm_num
  have hvar0 : cellVariance K f pathEdge0 = 1 := by
    have h00 := hcov pathEdge0 pathEdge0
    simp only [↓reduceIte, ← sq] at h00
    simpa [cellVariance_apply] using h00
  refine ⟨pathEigenBasis, pathEigenVals, f, pathEigenVals_nonneg, pathEigenBasis_eigen, hcov,
    hvar0, fun c ↦ ?_⟩
  exact cellVariance_heatSmooth_le_of_uncorrelated K pathEigenBasis pathEigenVals
    pathEigenVals_nonneg (by norm_num) f 1 hcov c

/-- Explicit counterexample to unconstrained pointwise single-edge variance reduction in
Proposition 2 (`draft.article.tex:248-253`): on the 3-vertex path graph `P_3` with unit-weight
1st Hodge Laplacian `L_1`, there exist an orthonormal eigenbasis `(u, lam)` with nonnegative
eigenvalues, a bandwidth `t = 1 > 0`, and a 2-network edge-signal sample `f` such that
`cellVariance K f pathEdge0 = 0` and
`cellVariance K (heatSmooth K u lam 1 ∘ f) pathEdge0 = (exp (-1) - exp (-3))^2 > 0`. -/
theorem counterexample_proposition2_single_edge_variance :
    let K := graphComplex pathGraph3
    let hw := K.isPositiveSimplicialWeight_unitSimplicialWeight
    ∃ (u : OrthonormalBasis (Fin 2) ℝ (K.HilbertChain 1))
      (lam : Fin 2 → ℝ) (t : ℝ) (f : Fin 2 → K.HilbertChain 1),
      (∀ j, 0 ≤ lam j) ∧
      (∀ j, K.hodgeLaplacian hw 1 (u j) = lam j • u j) ∧
      0 < t ∧
      cellVariance K f pathEdge0 <
        cellVariance K (fun q ↦ heatSmooth K u lam t (f q)) pathEdge0 := by
  intro K hw
  let b0 := K.hilbertBasis 1 pathEdge0
  let b1 := K.hilbertBasis 1 pathEdge1
  have hb10 : ⟪b1, (graphComplex pathGraph3).hilbertBasis 1 pathEdge0⟫_ℝ = 0 := by
    rw [K.inner_hilbertBasis_left]; exact K.hilbertBasis_apply_of_ne 1 pathEdge0_ne_pathEdge1.symm
  have hb11 : ⟪b1, (graphComplex pathGraph3).hilbertBasis 1 pathEdge1⟫_ℝ = 1 := by
    rw [K.inner_hilbertBasis_left]; exact K.hilbertBasis_apply_self 1 pathEdge1
  let f : Fin 2 → K.HilbertChain 1 := ![(2 : ℝ) • b1, (-2 : ℝ) • b1]
  refine ⟨pathEigenBasis, pathEigenVals, 1, f, pathEigenVals_nonneg, pathEigenBasis_eigen,
    by norm_num, ?_⟩
  have hb0_e0 : b0 pathEdge0 = 1 := K.hilbertBasis_apply_self 1 pathEdge0
  have hb1_e0 : b1 pathEdge0 = 0 := K.hilbertBasis_apply_of_ne 1 pathEdge0_ne_pathEdge1
  have hvar0 : cellVariance K f pathEdge0 = 0 := by
    simp only [cellVariance_apply, cellMean_apply, Fin.sum_univ_two, f, Matrix.cons_val_zero,
      Matrix.cons_val_one, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hb1_e0]
    norm_num
  have hinner0 : ⟪(2 : ℝ) • b1, pathEigenBasis 0⟫_ℝ = 2 * pathScale := by
    rw [pathEigenBasis_apply 0]
    simp only [pathEigenVec, real_inner_smul_left, real_inner_smul_right, inner_add_right,
      hb10, hb11]
    ring
  have hinner1 : ⟪(2 : ℝ) • b1, pathEigenBasis 1⟫_ℝ = -2 * pathScale := by
    rw [pathEigenBasis_apply 1]
    simp only [pathEigenVec, real_inner_smul_left, real_inner_smul_right, inner_sub_right,
      hb10, hb11]
    ring
  have hs0_e0 :
      (heatSmooth K pathEigenBasis pathEigenVals 1 (f 0)) pathEdge0 =
        Real.exp (-1) - Real.exp (-3) := by
    rw [heatSmooth_apply, Fin.sum_univ_two]
    have hf0 : f 0 = (2 : ℝ) • b1 := rfl
    rw [hf0, hinner0, hinner1, pathEigenBasis_apply 0, pathEigenBasis_apply 1]
    simp only [pathEigenVec, pathEigenVals, Matrix.cons_val_zero, Matrix.cons_val_one,
      lp.coeFn_smul, lp.coeFn_add, lp.coeFn_sub, Pi.smul_apply, Pi.add_apply, Pi.sub_apply,
      smul_eq_mul]
    change Real.exp (-1 * 1) * (2 * pathScale) * (pathScale * (b0 pathEdge0 + b1 pathEdge0)) +
        Real.exp (-3 * 1) * (-2 * pathScale) * (pathScale * (b0 pathEdge0 - b1 pathEdge0)) =
      Real.exp (-1) - Real.exp (-3)
    rw [hb0_e0, hb1_e0]
    have h2s : 2 * pathScale * pathScale = 1 := by
      have : 2 * pathScale * pathScale = 2 * pathScale ^ 2 := by ring
      rw [this, pathScale_sq]
      norm_num
    calc Real.exp (-1 * 1) * (2 * pathScale) * (pathScale * (1 + 0)) +
          Real.exp (-3 * 1) * (-2 * pathScale) * (pathScale * (1 - 0))
        = (2 * pathScale * pathScale) * Real.exp (-1 * 1) -
            (2 * pathScale * pathScale) * Real.exp (-3 * 1) := by ring
      _ = Real.exp (-1) - Real.exp (-3) := by rw [h2s]; norm_num
  have hs1_e0 :
      (heatSmooth K pathEigenBasis pathEigenVals 1 (f 1)) pathEdge0 =
        -(Real.exp (-1) - Real.exp (-3)) := by
    have hf1 : f 1 = (-1 : ℝ) • f 0 := by
      simp only [f, Matrix.cons_val_one, Matrix.cons_val_zero]
      module
    have hsmul : (heatSmooth K pathEigenBasis pathEigenVals 1 ((-1 : ℝ) • f 0)) pathEdge0 =
        (-1 : ℝ) * (heatSmooth K pathEigenBasis pathEigenVals 1 (f 0)) pathEdge0 := by
      rw [heatSmooth_smul]
      rfl
    rw [hf1, hsmul, hs0_e0]
    ring
  have hvar1 :
      cellVariance K (fun q ↦ heatSmooth K pathEigenBasis pathEigenVals 1 (f q)) pathEdge0 =
        (Real.exp (-1) - Real.exp (-3)) ^ 2 := by
    simp only [cellVariance_apply, cellMean_apply, Fin.sum_univ_two, hs0_e0, hs1_e0]
    ring
  rw [hvar0, hvar1]
  have hexp_lt : Real.exp (-3) < Real.exp (-1) := Real.exp_lt_exp.mpr (by norm_num)
  exact sq_pos_of_pos (sub_pos.mpr hexp_lt)

end Papers.arxiv_2511_06153
