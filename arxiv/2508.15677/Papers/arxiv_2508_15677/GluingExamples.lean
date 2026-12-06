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

public import Papers.arxiv_2508_15677.LineGraphExamples
public import Papers.arxiv_2508_15677.MotivatingExamples
public import Papers.arxiv_2508_15677.SpanningTreeCount

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Papers.arxiv_2508_15677.IwasawaInvariants
import Papers.arxiv_2508_15677.TrivialVoltageCovers

/-!
# Section 5 Gluing Examples and Partial Ramification

Concrete gluing, segment decomposition, and partial-ramification examples from Section 5 of
Debanjana Kundu and Katharina Mueller, "Understanding ramification of branched `ℤ_p`-covers"
(`arXiv:2508.15677`), together with an unconditional non-degenerate joint-hypothesis witness
for the headline theorems:

1. **Gluing examples (Examples 5.6–5.8, `main.tex:1867-2140`)**: 1-gluing (`t_1 = t_2 = 1` and
   `t_1 = 1, t_2 = 2`) and 2-gluing (`t_1 = t_2 = 2`) formulas for spanning trees and segmental
   spanning forests.
2. **Segment decomposition on `C_5` (Example 5.15, `main.tex:2279-2307`)**: `C_5` decomposes into
   two 2-segments of lengths `(1, 4)` (adjacent ramification) and `(2, 3)` (non-adjacent
   ramification).
3. **Partial ramification (Examples 5.20–5.21, `main.tex:2510-2536`)**: general base-level count
   `spanningTreeCount_layerGraph_one_totally_ramified` and `cycle5TowerPartial`.
4. **Joint non-vacuity witness (`headline_theorems_nonvacuous`)**: simultaneous non-degenerate
   witness for Theorem A, Proposition B, Theorem C, Theorem 5.18, and Theorem 5.23.
-/

public section

namespace Papers.arxiv_2508_15677

open Matrix TauCeti
open scoped Graph

section Section5Examples

/-- Graph `L_1` from the 1-gluing examples (`v_1=0, v_2=1, v_3=2`; one edge `0-1`, two `0-2`). -/
@[reducible, expose] def ex56L1 : SerreGraph := mkFinGraph 3 3 ![(0, 1), (0, 2), (0, 2)]

/-- Graph `L_2` from the first 1-gluing example (`w_1=0, w_2=1, w_3=2`; two `0-1`, two `0-2`). -/
@[reducible, expose] def ex56L2 : SerreGraph :=
  mkFinGraph 3 4 ![(0, 1), (0, 1), (0, 2), (0, 2)]

/-- Graph `L_2` from the second 1-gluing example (`w_1=0, w_2=1, w_3=2, w_4=3`). -/
@[reducible, expose] def ex57L2 : SerreGraph :=
  mkFinGraph 4 6 ![(0, 1), (0, 1), (0, 2), (0, 2), (1, 3), (0, 3)]

/-- Graph `L_1` from the 2-gluing example (`v_1=0, v_2=1, v_3=2`; `0-1`, `1-2`, two `0-2`). -/
@[reducible, expose] def ex58L1 : SerreGraph := mkFinGraph 3 4 ![(0, 1), (1, 2), (0, 2), (0, 2)]

/-- Graph `L_2` from the 2-gluing example (`w_1=0, w_2=1, w_3=2, w_4=3`). -/
@[reducible, expose] def ex58L2 : SerreGraph :=
  mkFinGraph 4 7 ![(0, 1), (0, 2), (0, 2), (1, 2), (1, 2), (1, 3), (2, 3)]

private lemma ex56L1_spanningTreeCount : ex56L1.toGraph.spanningTreeCount = 2 := by
  have hdet := det_unramifiedLaplacian_singleton_eq_spanningTreeCount ex56L1 0
  let e : Fin 2 ≃ {v : Fin 3 // v ∉ ({0} : Set (Fin 3))} :=
    ⟨fun i ↦ ⟨⟨i.1 + 1, by omega⟩, by
        intro h; have h' := congrArg Fin.val h; dsimp at h'; omega⟩,
     fun v ↦ ⟨v.1.1 - 1, by have : v.1.1 ≠ 0 := fun h ↦ v.2 (Fin.ext h); omega⟩,
     fun i ↦ Fin.ext (by simp),
     fun ⟨v, hv⟩ ↦ by
       have : v.1 ≠ 0 := fun h ↦ hv (Fin.ext h)
       ext; fin_cases v <;> simp_all⟩
  have hmat : (unramifiedLaplacian ex56L1 {0}).submatrix e e = !![1, 0; 0, 2] := by
    ext i j; rw [Matrix.submatrix_apply, unramifiedLaplacian_apply, laplacianMatrix_mkFinGraph,
      valency_mkFinGraph]; fin_cases i <;> fin_cases j <;> decide
  have h2 : (unramifiedLaplacian ex56L1 {0}).det = 2 := by
    rw [← Matrix.det_submatrix_equiv_self e, hmat, Matrix.det_fin_two]; norm_num
  omega

private lemma ex56L2_spanningTreeCount : ex56L2.toGraph.spanningTreeCount = 4 := by
  have hdet := det_unramifiedLaplacian_singleton_eq_spanningTreeCount ex56L2 0
  let e : Fin 2 ≃ {v : Fin 3 // v ∉ ({0} : Set (Fin 3))} :=
    ⟨fun i ↦ ⟨⟨i.1 + 1, by omega⟩, by
        intro h; have h' := congrArg Fin.val h; dsimp at h'; omega⟩,
     fun v ↦ ⟨v.1.1 - 1, by have : v.1.1 ≠ 0 := fun h ↦ v.2 (Fin.ext h); omega⟩,
     fun i ↦ Fin.ext (by simp),
     fun ⟨v, hv⟩ ↦ by
       have : v.1 ≠ 0 := fun h ↦ hv (Fin.ext h)
       ext; fin_cases v <;> simp_all⟩
  have hmat : (unramifiedLaplacian ex56L2 {0}).submatrix e e = !![2, 0; 0, 2] := by
    ext i j; rw [Matrix.submatrix_apply, unramifiedLaplacian_apply, laplacianMatrix_mkFinGraph,
      valency_mkFinGraph]; fin_cases i <;> fin_cases j <;> decide
  have h4 : (unramifiedLaplacian ex56L2 {0}).det = 4 := by
    rw [← Matrix.det_submatrix_equiv_self e, hmat, Matrix.det_fin_two]; norm_num
  omega

private lemma ex57L2_connected : ex57L2.Connected :=
  connected_mkFinGraph (by omega) _ fun v ↦ by
    fin_cases v
    · exact ⟨serrePathNil ex57L2 0⟩
    · exact mkFinGraph_edge_path 0 false rfl rfl
    · exact mkFinGraph_edge_path 2 false rfl rfl
    · exact mkFinGraph_edge_path 5 false rfl rfl

private lemma ex57L2_segmentalForestCount : segmentalForestCount ex57L2 {1, 2} = 9 := by
  have h := segmentalForestCount_pair_eq_det_unramifiedLaplacian ex57L2
    (by decide : (1 : Fin 4) ≠ 2) ex57L2_connected
  let f : Fin 2 → Fin 4 := ![0, 3]
  let e : Fin 2 ≃ {v : Fin 4 // v ∉ ({1, 2} : Set (Fin 4))} :=
    ⟨fun i ↦ ⟨f i, by
        rintro (h1 | h2) <;> have h' := congrArg Fin.val (by assumption) <;>
          fin_cases i <;> simp [f] at h'⟩,
     fun v ↦ ⟨if v.1.1 = 0 then 0 else 1, by split_ifs <;> omega⟩,
     fun i ↦ by fin_cases i <;> rfl,
     fun ⟨v, hv⟩ ↦ by
       have h1 : v.1 ≠ 1 := fun h1 ↦ hv (Or.inl (Fin.ext h1))
       have h2 : v.1 ≠ 2 := fun h2 ↦ hv (Or.inr (Fin.ext h2))
       ext; fin_cases v <;> simp_all [f]⟩
  have hmat : (unramifiedLaplacian ex57L2 {1, 2}).submatrix e e = !![5, -1; -1, 2] := by
    ext i j; rw [Matrix.submatrix_apply, unramifiedLaplacian_apply, laplacianMatrix_mkFinGraph,
      valency_mkFinGraph]; fin_cases i <;> fin_cases j <;> decide
  have h9 : (unramifiedLaplacian ex57L2 {1, 2}).det = 9 := by
    rw [← Matrix.det_submatrix_equiv_self e, hmat, Matrix.det_fin_two]; norm_num
  omega

private lemma ex58L1_connected : ex58L1.Connected :=
  connected_mkFinGraph (by omega) _ fun v ↦ by
    fin_cases v
    · exact ⟨serrePathNil ex58L1 0⟩
    · exact mkFinGraph_edge_path 0 false rfl rfl
    · exact mkFinGraph_edge_path 2 false rfl rfl

private lemma ex58L2_connected : ex58L2.Connected :=
  connected_mkFinGraph (by omega) _ fun v ↦ by
    let ends : Fin 7 → Fin 4 × Fin 4 :=
      ![(0, 1), (0, 2), (0, 2), (1, 2), (1, 2), (1, 3), (2, 3)]
    fin_cases v
    · exact ⟨serrePathNil ex58L2 0⟩
    · exact mkFinGraph_edge_path (ends := ends) 0 false rfl rfl
    · exact mkFinGraph_edge_path (ends := ends) 1 false rfl rfl
    · obtain ⟨p1⟩ := mkFinGraph_edge_path (ends := ends) 0 false rfl rfl
      obtain ⟨p2⟩ := mkFinGraph_edge_path (ends := ends) 5 false rfl rfl
      exact ⟨serrePathComp ex58L2 p1 p2⟩

private lemma ex58L1_segmentalForestCount : segmentalForestCount ex58L1 {0, 1} = 3 := by
  have h := segmentalForestCount_pair_eq_det_unramifiedLaplacian ex58L1
    (by decide : (0 : Fin 3) ≠ 1) ex58L1_connected
  let e : Fin 1 ≃ {v : Fin 3 // v ∉ ({0, 1} : Set (Fin 3))} :=
    ⟨fun _ ↦ ⟨2, by decide⟩, fun _ ↦ (0 : Fin 1), fun i ↦ Fin.ext (by omega),
     fun ⟨v, hv⟩ ↦ by
       have h0 : v.1 ≠ 0 := fun h0 ↦ hv (Or.inl (Fin.ext h0))
       have h1 : v.1 ≠ 1 := fun h1 ↦ hv (Or.inr (Fin.ext h1))
       ext; fin_cases v <;> simp_all⟩
  have hmat : (unramifiedLaplacian ex58L1 {0, 1}).submatrix e e = !![3] := by
    ext i j; rw [Matrix.submatrix_apply, unramifiedLaplacian_apply, laplacianMatrix_mkFinGraph,
      valency_mkFinGraph]; fin_cases i; fin_cases j; decide
  have h3 : (unramifiedLaplacian ex58L1 {0, 1}).det = 3 := by
    rw [← Matrix.det_submatrix_equiv_self e, hmat, Matrix.det_fin_one]; rfl
  omega

private lemma ex58L2_segmentalForestCount : segmentalForestCount ex58L2 {0, 1} = 9 := by
  have h := segmentalForestCount_pair_eq_det_unramifiedLaplacian ex58L2
    (by decide : (0 : Fin 4) ≠ 1) ex58L2_connected
  let e : Fin 2 ≃ {v : Fin 4 // v ∉ ({0, 1} : Set (Fin 4))} :=
    ⟨fun i ↦ ⟨⟨i.1 + 2, by omega⟩, by
        rintro (h0 | h1) <;> have h' := congrArg Fin.val (by assumption) <;>
          dsimp at h' <;> omega⟩,
     fun v ↦ ⟨v.1.1 - 2, by
       have h0 : v.1.1 ≠ 0 := fun h0 ↦ v.2 (Or.inl (Fin.ext h0))
       have h1 : v.1.1 ≠ 1 := fun h1 ↦ v.2 (Or.inr (Fin.ext h1))
       omega⟩,
     fun i ↦ Fin.ext (by simp),
     fun ⟨v, hv⟩ ↦ by
       have h0 : v.1 ≠ 0 := fun h0 ↦ hv (Or.inl (Fin.ext h0))
       have h1 : v.1 ≠ 1 := fun h1 ↦ hv (Or.inr (Fin.ext h1))
       ext; fin_cases v <;> simp_all⟩
  have hmat : (unramifiedLaplacian ex58L2 {0, 1}).submatrix e e = !![5, -1; -1, 2] := by
    ext i j; rw [Matrix.submatrix_apply, unramifiedLaplacian_apply, laplacianMatrix_mkFinGraph,
      valency_mkFinGraph]; fin_cases i <;> fin_cases j <;> decide
  have h9 : (unramifiedLaplacian ex58L2 {0, 1}).det = 9 := by
    rw [← Matrix.det_submatrix_equiv_self e, hmat, Matrix.det_fin_two]; norm_num
  omega

/-- First 1-gluing example (`t_1 = t_2 = 1`): `κ(L_1) = 2`, `κ(L_2) = 4`, and `κ(L) = 8`. -/
theorem gluing_example_one_one :
    ex56L1.toGraph.spanningTreeCount = 2 ∧
      ex56L2.toGraph.spanningTreeCount = 4 ∧
      (oneGluing ex56L1 ex56L2 0 0).toGraph.spanningTreeCount = 8 := by
  refine ⟨ex56L1_spanningTreeCount, ex56L2_spanningTreeCount, ?_⟩
  rw [spanningTreeCount_oneGluing, ex56L1_spanningTreeCount, ex56L2_spanningTreeCount]

/-- Second 1-gluing example (`t_1 = 1, t_2 = 2`): gluing `v_1 = 0` to either `w_2 = 1` or
`w_3 = 2` yields `F_2(L) = 2 * 9 = 18`. -/
theorem gluing_example_one_two :
    segmentalForestCount ex56L1 {0} = 2 ∧
      segmentalForestCount ex57L2 {1, 2} = 9 ∧
      segmentalForestCount (oneGluing ex56L1 ex57L2 0 1)
        (oneGluingRamified ex56L1 ex57L2 0 1 {0} {1, 2}) = 18 ∧
      segmentalForestCount (oneGluing ex56L1 ex57L2 0 2)
        (oneGluingRamified ex56L1 ex57L2 0 2 {0} {2, 1}) = 18 := by
  have h1 : segmentalForestCount ex56L1 {0} = 2 := by
    rw [segmentalForestCount_singleton, ex56L1_spanningTreeCount]
  refine ⟨h1, ex57L2_segmentalForestCount, ?_, ?_⟩
  · rw [segmentalForestCount_oneGluing_one_two, h1, ex57L2_segmentalForestCount]
  · rw [segmentalForestCount_oneGluing_one_two, h1,
      show ({2, 1} : Set (Fin 4)) = {1, 2} from Set.pair_comm 2 1, ex57L2_segmentalForestCount]

/-- Third gluing example (`t_1 = t_2 = 2`): 2-gluing yields `F_2(L) = 3 * 9 = 27`, independent of
which bijection identifies the ramified pairs. -/
theorem gluing_example_two_two :
    segmentalForestCount ex58L1 {0, 1} = 3 ∧
      segmentalForestCount ex58L2 {0, 1} = 9 ∧
      segmentalForestCount (twoGluing ex58L1 ex58L2 0 1 0 1)
        (twoGluingRamified ex58L1 ex58L2 0 1 0 1 {0, 1} {0, 1}) = 27 ∧
      segmentalForestCount (twoGluing ex58L1 ex58L2 0 1 1 0)
        (twoGluingRamified ex58L1 ex58L2 0 1 1 0 {0, 1} {0, 1}) = 27 := by
  have hne1 : (0 : Fin 3) ≠ 1 := by decide
  have hne2 : (0 : Fin 4) ≠ 1 := by decide
  have h1 : segmentalForestCount (twoGluing ex58L1 ex58L2 0 1 0 1)
      (twoGluingRamified ex58L1 ex58L2 0 1 0 1 {0, 1} {0, 1}) = 27 := by
    rw [segmentalForestCount_twoGluing_two_two _ _ hne1 hne2, ex58L1_segmentalForestCount,
      ex58L2_segmentalForestCount]
  refine ⟨ex58L1_segmentalForestCount, ex58L2_segmentalForestCount, h1, ?_⟩
  rw [← segmentalForestCount_twoGluing_swap _ _ hne1 hne2]; exact h1

/-- Path graph of `k` edges (`k + 1` vertices) as a line graph with multiplicity `1`. -/
@[reducible, expose] def unitPathGraph (k : ℕ) : SerreGraph :=
  multiLineGraph (k + 1) (fun _ ↦ 1)

private lemma segmentalForestCount_unitPathGraph (k : ℕ) (hk : 1 ≤ k) :
    segmentalForestCount (unitPathGraph k)
      ({(⟨0, by omega⟩ : Fin (k + 1)), ⟨k, by omega⟩} : Set (Fin (k + 1))) = k := by
  have h := segmentalForestCount_multiLineGraph (k + 1) (by omega) (fun _ ↦ 1)
  simp only [unitPathGraph, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_const_one, smul_eq_mul, mul_one] at h ⊢
  have hsub : k + 1 - 1 = k := by omega
  have hfin : (⟨k + 1 - 1, by omega⟩ : Fin (k + 1)) = ⟨k, by omega⟩ := Fin.ext hsub
  rw [hfin] at h
  exact h.trans hsub

/-- Segmental forest counts of the two 2-segments of `C_5`: `(1, 4)` for adjacent ramification
and `(2, 3)` for non-adjacent ramification. -/
theorem cycle5_segment_counts :
    segmentalForestCount (unitPathGraph 1) ({(0 : Fin 2), 1} : Set (Fin 2)) = 1 ∧
      segmentalForestCount (unitPathGraph 4) ({(0 : Fin 5), 4} : Set (Fin 5)) = 4 ∧
      segmentalForestCount (unitPathGraph 2) ({(0 : Fin 3), 2} : Set (Fin 3)) = 2 ∧
      segmentalForestCount (unitPathGraph 3) ({(0 : Fin 4), 3} : Set (Fin 4)) = 3 :=
  ⟨segmentalForestCount_unitPathGraph 1 (by omega),
   segmentalForestCount_unitPathGraph 4 (by omega),
   segmentalForestCount_unitPathGraph 2 (by omega),
   segmentalForestCount_unitPathGraph 3 (by omega)⟩

private lemma hasWeakSegmentDecomposition_pair (Γ : SerreGraph) {v₁ v₂ : Γ.V} :
    HasWeakSegmentDecomposition Γ {v₁, v₂} := by
  rw [hasWeakSegmentDecomposition_iff_pairwiseEdgeDisjoint]
  intro a b c d _ _ hp₁ hp₂ hne
  exfalso; apply hne
  have hab : s(a, b) = s(v₁, v₂) := by
    rcases hp₁.1 with rfl | rfl <;> rcases hp₁.2.1 with rfl | rfl
    · exact absurd rfl hp₁.2.2.1
    · rfl
    · exact Sym2.eq_swap
    · exact absurd rfl hp₁.2.2.1
  have hcd : s(c, d) = s(v₁, v₂) := by
    rcases hp₂.1 with rfl | rfl <;> rcases hp₂.2.1 with rfl | rfl
    · exact absurd rfl hp₂.2.2.1
    · rfl
    · exact Sym2.eq_swap
    · exact absurd rfl hp₂.2.2.1
  exact hab.trans hcd.symm

/-- `cycle5` with ramified set `{3, 4}` admits a segment decomposition. -/
theorem cycle5_hasSegmentDecomposition_adj : HasSegmentDecomposition cycle5 {3, 4} := by
  rw [hasSegmentDecomposition_iff_weak_and_covered]
  refine ⟨hasWeakSegmentDecomposition_pair cycle5, fun q ↦ ?_⟩
  let d34 : @Quiver.Hom (Fin 5) cycle5.toQuiver 3 4 := ⟨(3, false), rfl, rfl⟩
  let pShort : cycle5.Path 3 4 := @Quiver.Path.cons _ cycle5.toQuiver _ _ _
    (@Quiver.Path.nil _ cycle5.toQuiver 3) d34
  let d40 : @Quiver.Hom (Fin 5) cycle5.toQuiver 4 0 := ⟨(4, false), rfl, rfl⟩
  let d01 : @Quiver.Hom (Fin 5) cycle5.toQuiver 0 1 := ⟨(0, false), rfl, rfl⟩
  let d12 : @Quiver.Hom (Fin 5) cycle5.toQuiver 1 2 := ⟨(1, false), rfl, rfl⟩
  let d23 : @Quiver.Hom (Fin 5) cycle5.toQuiver 2 3 := ⟨(2, false), rfl, rfl⟩
  let pLong : cycle5.Path 4 3 :=
    @Quiver.Path.cons _ cycle5.toQuiver _ _ _
      (@Quiver.Path.cons _ cycle5.toQuiver _ _ _
        (@Quiver.Path.cons _ cycle5.toQuiver _ _ _
          (@Quiver.Path.cons _ cycle5.toQuiver _ _ _
            (@Quiver.Path.nil _ cycle5.toQuiver 4) d40) d01) d12) d23
  have hvShort : Path.vertices cycle5 pShort = [3, 4] := rfl
  have hvLong : Path.vertices cycle5 pLong = [4, 0, 1, 2, 3] := rfl
  have hShort : IsOpenAdmissiblePath cycle5 {3, 4} 3 4 pShort := by
    refine ⟨Or.inl rfl, Or.inr rfl, by decide, ?_, ?_⟩
    · rw [hvShort]; decide
    · intro x hx
      have hx' : x ∈ ([] : List (Fin 5)) := hx
      exact absurd hx' (List.not_mem_nil)
  have hLong : IsOpenAdmissiblePath cycle5 {3, 4} 4 3 pLong := by
    refine ⟨Or.inr rfl, Or.inl rfl, by decide, ?_, ?_⟩
    · rw [hvLong]; decide
    · intro x hx
      have hx' : x ∈ ([0, 1, 2] : List (Fin 5)) := hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
      rcases hx' with rfl | rfl | rfl <;> decide
  obtain ⟨⟨i, b⟩, rfl⟩ := cycle5.edge_surjective q
  have hrev : cycle5.edge (i, true) = cycle5.edge (i, false) := cycle5.edge_rev (i, false)
  have hdShort : SerreGraph.Path.darts cycle5 pShort = [(3, false)] := by
    rw [SerreGraph.Path.darts_cons, SerreGraph.Path.darts_nil]; rfl
  have hdLong : SerreGraph.Path.darts cycle5 pLong =
      [(4, false), (0, false), (1, false), (2, false)] := by
    rw [SerreGraph.Path.darts_cons, SerreGraph.Path.darts_cons, SerreGraph.Path.darts_cons,
      SerreGraph.Path.darts_cons, SerreGraph.Path.darts_nil]; rfl
  have hShort_mem : cycle5.edge (3, false) ∈ Path.edgeSet cycle5 pShort :=
    ⟨(3, false), by rw [hdShort]; simp, rfl⟩
  have hLong_mem : ∀ k : Fin 5, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 4 →
      cycle5.edge (k, false) ∈ Path.edgeSet cycle5 pLong := by
    intro k hk
    refine ⟨(k, false), ?_, rfl⟩
    rw [hdLong]
    rcases hk with rfl | rfl | rfl | rfl <;> simp
  cases b
  · fin_cases i
    · exact Or.inl ⟨4, 3, pLong, hLong, hLong_mem 0 (Or.inl rfl)⟩
    · exact Or.inl ⟨4, 3, pLong, hLong, hLong_mem 1 (Or.inr (Or.inl rfl))⟩
    · exact Or.inl ⟨4, 3, pLong, hLong, hLong_mem 2 (Or.inr (Or.inr (Or.inl rfl)))⟩
    · exact Or.inl ⟨3, 4, pShort, hShort, hShort_mem⟩
    · exact Or.inl ⟨4, 3, pLong, hLong, hLong_mem 4 (Or.inr (Or.inr (Or.inr rfl)))⟩
  · rw [hrev]
    fin_cases i
    · exact Or.inl ⟨4, 3, pLong, hLong, hLong_mem 0 (Or.inl rfl)⟩
    · exact Or.inl ⟨4, 3, pLong, hLong, hLong_mem 1 (Or.inr (Or.inl rfl))⟩
    · exact Or.inl ⟨4, 3, pLong, hLong, hLong_mem 2 (Or.inr (Or.inr (Or.inl rfl)))⟩
    · exact Or.inl ⟨3, 4, pShort, hShort, hShort_mem⟩
    · exact Or.inl ⟨4, 3, pLong, hLong, hLong_mem 4 (Or.inr (Or.inr (Or.inr rfl)))⟩

private lemma prod_segmentalForestCount_cycle5Adj
    (hfin : Finite (SegmentId cycle5 {3, 4})) :
    let _ : Fintype (SegmentId cycle5 {3, 4}) := Fintype.ofFinite (SegmentId cycle5 {3, 4})
    ∏ s : SegmentId cycle5 {3, 4},
      segmentalForestCount (segGraph cycle5 {3, 4} s) (segRamified cycle5 {3, 4} s) = 4 := by
  classical
  let _ : Fintype (SegmentId cycle5 {3, 4}) := Fintype.ofFinite (SegmentId cycle5 {3, 4})
  let T := cycle5TowerAdj 2 (trivialVoltage 2 cycle5)
  have h1 := spanningTreeCount_cycle5Adj 2 (trivialVoltage 2 cycle5) 1
  have h2 := spanningTreeCount_layerGraph_trivial_voltage T cycle5_connected ⟨3, Or.inl rfl⟩
    cycle5_hasSegmentDecomposition_adj (fun _ _ ↦ rfl) (fun _ ↦ rfl) 1
  have hcard : Nat.card T.ramified = 2 := by
    change Nat.card ({3, 4} : Set (Fin 5)) = 2
    rw [Nat.card_coe_set_eq, Set.ncard_pair (by decide : (3 : Fin 5) ≠ 4)]
  rw [hcard, show 1 * (2 - 1) = 1 from rfl, show 2 ^ 1 - 1 = 1 from rfl, pow_one,
    cycle5_spanningTreeCount] at h2
  simp only [pow_one] at h1 h2
  have hEq : 5 * 2 * 4 = 5 * 2 *
      ∏ s : SegmentId cycle5 {3, 4},
        segmentalForestCount (segGraph cycle5 {3, 4} s) (segRamified cycle5 {3, 4} s) := by
    convert h1.symm.trans h2
  omega

private lemma layerInertiaSubgroup_eq_bot_of_le {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    {n : ℕ} {v : T.base.V} (hle : n ≤ T.inertiaLevel v) :
    T.layerInertiaSubgroup n v = ⊥ := by
  by_cases hv : v ∈ T.ramified
  · rw [BranchedTower.layerInertiaSubgroup_def, T.inertiaSubgroup_of_mem hv,
      Subgroup.eq_bot_iff_forall]
    rintro y ⟨x, hx, rfl⟩
    change x ∈ TauCeti.padicIntLevel p (T.inertiaLevel v) at hx
    rw [TauCeti.mem_padicIntLevel_iff] at hx
    have hdvd : (p : ℤ_[p]) ^ n ∣ x.toAdd := (pow_dvd_pow (p : ℤ_[p]) hle).trans hx
    apply Multiplicative.toAdd.injective
    change PadicInt.toZModPow n x.toAdd = 0
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
    exact hdvd
  · rw [BranchedTower.layerInertiaSubgroup_def, T.inertiaSubgroup_of_notMem hv, Subgroup.map_bot]

/-- General partial-ramification base-level count: for any finite connected graph `Γ` with trivial
voltage, one totally ramified vertex `v₀`, and all other ramified vertices having inertia level
`≥ n₀`, the layer `X_{n₀}` has `κ(X_{n₀}) = κ(Γ) ^ (p ^ n₀)`. -/
theorem spanningTreeCount_layerGraph_one_totally_ramified {p : ℕ} [Fact p.Prime]
    (T : BranchedTower p) [Finite T.base.V] [Finite T.base.E]
    (hconn : T.base.Connected) (htriv : ∀ e, T.voltage.1 e = 1)
    {v₀ : T.base.V} (hv₀ : v₀ ∈ T.ramified) (hl₀ : T.inertiaLevel v₀ = 0)
    {n₀ : ℕ} (hother : ∀ v ∈ T.ramified, v ≠ v₀ → n₀ ≤ T.inertiaLevel v) :
    (T.layerGraph n₀).toGraph.spanningTreeCount =
      T.base.toGraph.spanningTreeCount ^ (p ^ n₀) := by
  classical
  let _ : Fintype T.base.V := Fintype.ofFinite T.base.V
  let _ : Fintype T.base.E := Fintype.ofFinite T.base.E
  let T1 : BranchedTower p :=
    { base := T.base, ramified := {v₀}, inertiaLevel := fun _ ↦ 0, voltage := T.voltage }
  have hI : ∀ v : T.base.V, T.layerInertiaSubgroup n₀ v = T1.layerInertiaSubgroup n₀ v := fun v ↦ by
    by_cases hv : v = v₀
    · subst hv
      rw [T.layerInertiaSubgroup_eq_top_of_zero n₀ hv₀ hl₀,
        T1.layerInertiaSubgroup_eq_top_of_zero n₀ rfl rfl]
    · have h1 : T1.layerInertiaSubgroup n₀ v = ⊥ := by
        rw [BranchedTower.layerInertiaSubgroup_def, T1.inertiaSubgroup_of_notMem hv,
          Subgroup.map_bot]
      rw [h1]
      by_cases hvr : v ∈ T.ramified
      · exact layerInertiaSubgroup_eq_bot_of_le T (hother v hvr hv)
      · rw [BranchedTower.layerInertiaSubgroup_def, T.inertiaSubgroup_of_notMem hvr,
          Subgroup.map_bot]
  let mulQ : ∀ (v : T.base.V),
      (Multiplicative (ZMod (p ^ n₀)) ⧸ T.layerInertiaSubgroup n₀ v) →
        (Multiplicative (ZMod (p ^ n₀)) ⧸ T1.layerInertiaSubgroup n₀ v) := fun v ↦
    Quotient.lift QuotientGroup.mk fun h₁ h₂ hr ↦
      Quotient.sound ((QuotientGroup.leftRel_apply).mpr
        (hI v ▸ (QuotientGroup.leftRel_apply).mp hr))
  let mulQInv : ∀ (v : T.base.V),
      (Multiplicative (ZMod (p ^ n₀)) ⧸ T1.layerInertiaSubgroup n₀ v) →
        (Multiplicative (ZMod (p ^ n₀)) ⧸ T.layerInertiaSubgroup n₀ v) := fun v ↦
    Quotient.lift QuotientGroup.mk fun h₁ h₂ hr ↦
      Quotient.sound ((QuotientGroup.leftRel_apply).mpr
        ((hI v).symm ▸ (QuotientGroup.leftRel_apply).mp hr))
  let toHom : SerreGraph.Hom (T.layerGraph n₀) (T1.layerGraph n₀) :=
    { mapV := fun ⟨v, q⟩ ↦ ⟨v, mulQ v q⟩
      mapE := id
      map_src := fun e ↦ by
        rcases e with ⟨e, g⟩
        change (T1.layerGraph n₀).src (e, g) =
          ⟨((T.layerGraph n₀).src (e, g)).1, mulQ ((T.layerGraph n₀).src (e, g)).1
            ((T.layerGraph n₀).src (e, g)).2⟩
        rw [BranchedTower.layerGraph_src T1 n₀ (e, g),
          BranchedTower.layerGraph_src T n₀ (e, g)]
        rfl
      map_rev := fun e ↦ by rcases e with ⟨e, g⟩; rfl }
  let invHom : SerreGraph.Hom (T1.layerGraph n₀) (T.layerGraph n₀) :=
    { mapV := fun ⟨v, q⟩ ↦ ⟨v, mulQInv v q⟩
      mapE := id
      map_src := fun e ↦ by
        rcases e with ⟨e, g⟩
        change (T.layerGraph n₀).src (e, g) =
          ⟨((T1.layerGraph n₀).src (e, g)).1, mulQInv ((T1.layerGraph n₀).src (e, g)).1
            ((T1.layerGraph n₀).src (e, g)).2⟩
        rw [BranchedTower.layerGraph_src T n₀ (e, g),
          BranchedTower.layerGraph_src T1 n₀ (e, g)]
        rfl
      map_rev := fun e ↦ by rcases e with ⟨e, g⟩; rfl }
  let hiso : SerreGraphIso (T.layerGraph n₀) (T1.layerGraph n₀) :=
    { toHom := toHom
      invHom := invHom
      left_inv := by
        ext x
        · rcases x with ⟨v, q⟩
          obtain ⟨h, rfl⟩ := QuotientGroup.mk'_surjective _ q
          rw [SerreGraph.Hom.comp_mapV, SerreGraph.Hom.id_mapV]
          change (⟨v, mulQInv v (mulQ v (QuotientGroup.mk h))⟩ : (T.layerGraph n₀).V) =
            ⟨v, QuotientGroup.mk h⟩
          simp only [mulQ, mulQInv, Quotient.lift_mk]
        · rcases x with ⟨e, g⟩
          rw [SerreGraph.Hom.comp_mapE, SerreGraph.Hom.id_mapE]; rfl
      right_inv := by
        ext x
        · rcases x with ⟨v, q⟩
          obtain ⟨h, rfl⟩ := QuotientGroup.mk'_surjective _ q
          rw [SerreGraph.Hom.comp_mapV, SerreGraph.Hom.id_mapV]
          change (⟨v, mulQ v (mulQInv v (QuotientGroup.mk h))⟩ : (T1.layerGraph n₀).V) =
            ⟨v, QuotientGroup.mk h⟩
          simp only [mulQ, mulQInv, Quotient.lift_mk]
        · rcases x with ⟨e, g⟩
          rw [SerreGraph.Hom.comp_mapE, SerreGraph.Hom.id_mapE]; rfl }
  rw [spanningTreeCount_congr_iso hiso]
  have htriv1 := spanningTreeCount_layerGraph_of_trivial_voltage T1 hconn ⟨v₀, rfl⟩
    (fun _ _ ↦ rfl) htriv n₀
  have hcard : Nat.card T1.ramified = 1 := by
    change Nat.card ({v₀} : Set T.base.V) = 1; rw [Nat.card_coe_set_eq, Set.ncard_singleton]
  rw [hcard, show 1 - 1 = 0 from rfl, mul_zero, pow_zero, one_mul,
    show unramifiedLaplacian T1.base T1.ramified = unramifiedLaplacian T.base {v₀} from rfl,
    det_unramifiedLaplacian_singleton_eq_spanningTreeCount] at htriv1
  have hpow : (T.base.toGraph.spanningTreeCount : ℤ) *
      (T.base.toGraph.spanningTreeCount : ℤ) ^ (p ^ n₀ - 1) =
      (T.base.toGraph.spanningTreeCount : ℤ) ^ (p ^ n₀) := by
    rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_pow n₀ p (Fact.out : p.Prime).pos)]
  rw [hpow] at htriv1
  exact_mod_cast htriv1

/-- Partially ramified trivial-voltage tower on `(C_5, {3, 4})` where `v_5 = 4` is totally ramified
(`inertiaLevel = 0`) and `v_4 = 3` is totally ramified above level `1` (`inertiaLevel = 1`). -/
@[reducible, expose] noncomputable def cycle5TowerPartial (p : ℕ) [Fact p.Prime] :
    BranchedTower p where
  base := cycle5
  ramified := {3, 4}
  inertiaLevel v := if v = 3 then 1 else 0
  voltage := trivialVoltage p cycle5

/-- Partial ramification on `C_5`: `κ(X_1) = 5 ^ p`, `|R_1| = p + 1`, and for all `n ≥ 1`,
`κ(X_n) = 5 ^ p * p ^ ((n - 1) * p) * 4 ^ (p ^ n - p)`. -/
theorem spanningTreeCount_cycle5Partial (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n) :
    ((cycle5TowerPartial p).layerGraph 1).toGraph.spanningTreeCount = 5 ^ p ∧
      Nat.card {x : ((cycle5TowerPartial p).layerGraph 1).V |
        x.1 ∈ (cycle5TowerPartial p).ramified} = p + 1 ∧
      ((cycle5TowerPartial p).layerGraph n).toGraph.spanningTreeCount =
        5 ^ p * p ^ ((n - 1) * p) * 4 ^ (p ^ n - p) := by
  let T := cycle5TowerPartial p
  have hX1 : (T.layerGraph 1).toGraph.spanningTreeCount = 5 ^ p := by
    have h := spanningTreeCount_layerGraph_one_totally_ramified T cycle5_connected (fun _ ↦ rfl)
      (v₀ := 4) (Or.inr rfl) rfl (n₀ := 1) fun v hv hne ↦ by
        rcases hv with rfl | rfl
        · rfl
        · exact absurd rfl hne
    rw [h, cycle5_spanningTreeCount, pow_one]
  have hR1 : Nat.card {x : (T.layerGraph 1).V | x.1 ∈ T.ramified} = p + 1 := by
    have hbot3 : T.layerInertiaSubgroup 1 3 = ⊥ :=
      layerInertiaSubgroup_eq_bot_of_le T (le_refl 1)
    have htop4 : T.layerInertiaSubgroup 1 4 = ⊤ :=
      T.layerInertiaSubgroup_eq_top_of_zero 1 (Or.inr rfl) rfl
    have hsub4 : Subsingleton (Multiplicative (ZMod (p ^ 1)) ⧸ T.layerInertiaSubgroup 1 4) := by
      rw [htop4]; exact QuotientGroup.subsingleton_quotient_top
    let e3 : Multiplicative (ZMod (p ^ 1)) ≃
        (Multiplicative (ZMod (p ^ 1)) ⧸ T.layerInertiaSubgroup 1 3) :=
      (QuotientGroup.quotientBot.symm.trans
        (QuotientGroup.quotientMulEquivOfEq hbot3.symm)).toEquiv
    let e : Option (Multiplicative (ZMod (p ^ 1))) ≃
        {x : (T.layerGraph 1).V | x.1 ∈ T.ramified} :=
      ⟨fun o ↦ match o with
         | none => ⟨⟨4, 1⟩, Or.inr rfl⟩
         | some g => ⟨⟨3, e3 g⟩, Or.inl rfl⟩,
       fun ⟨⟨v, q⟩, hv⟩ ↦
         if hv3 : v = 3 then some (e3.symm (hv3 ▸ q)) else none,
       fun o ↦ match o with
         | none => rfl
         | some g => by
             dsimp only
             rw [dite_eq_left (rfl : (3 : Fin 5) = 3)]
             exact congrArg some (e3.symm_apply_apply g),
       fun ⟨⟨v, q⟩, hv⟩ ↦ by
         by_cases hv3 : v = 3
         · subst hv3
           dsimp only
           rw [dite_eq_left (rfl : (3 : Fin 5) = 3)]
           exact Subtype.ext (Sigma.ext (rfl : (3 : Fin 5) = 3)
             (heq_of_eq (e3.apply_symm_apply q)))
         · have hv4 : v = 4 := by
             rcases hv with h | h
             · exact absurd h hv3
             · exact h
           subst hv4
           dsimp only
           rw [dite_eq_right (by decide : (4 : Fin 5) ≠ 3)]
           exact Subtype.ext (Sigma.ext (rfl : (4 : Fin 5) = 4)
             (heq_of_eq (Subsingleton.elim 1 q)))⟩
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_option,
      Fintype.card_multiplicative, ZMod.card, pow_one]
  refine ⟨hX1, hR1, ?_⟩
  have hfinEdge : Finite cycle5.Edge := Finite.of_surjective cycle5.edge cycle5.edge_surjective
  have hfinSeg : Finite (SegmentId cycle5 {3, 4}) :=
    @segmentId_finite cycle5 hfinEdge {3, 4}
  let _ : Fintype (SegmentId cycle5 {3, 4}) := Fintype.ofFinite (SegmentId cycle5 {3, 4})
  have hrel := spanningTreeCount_layerGraph_relax_totally_ramified T cycle5_connected
    cycle5_hasSegmentDecomposition_adj (fun _ ↦ rfl)
    ⟨4, Or.inr rfl, rfl⟩
    (n₀ := 1) (n := n) (fun v hv ↦ by
      rcases hv with rfl | rfl
      · exact le_refl 1
      · exact Nat.zero_le 1) hn
  rw [hX1, hR1, show p + 1 - 1 = p from rfl, pow_one] at hrel
  have hprod : (∏ s : SegmentId cycle5 {3, 4},
      (segmentalForestCount (segGraph cycle5 {3, 4} s)
        (segRamified cycle5 {3, 4} s)) ^ (p ^ n - p)) = 4 ^ (p ^ n - p) := by
    rw [Finset.prod_pow]
    exact congrArg (· ^ (p ^ n - p)) (prod_segmentalForestCount_cycle5Adj hfinSeg)
  convert hrel.trans (by rw [hprod])

end Section5Examples

section NonVacuity

/-- Unconditional non-degenerate joint-hypothesis witness simultaneously satisfying all hypotheses
of Theorem A (`spanningTreeCount_layerGraph_trivial_voltage`), Proposition B
(`segmentalForestCount_eq_det_unramifiedLaplacian`), Theorem C
(`theorem_C_segment_growth_and_invariants`), Theorem 5.23
(`spanningTreeCount_layerGraph_eq_sum_admissible`), and Theorem 5.18
(`spanningTreeCount_layerGraph_relax_totally_ramified`) on `C_5` at `p = 3`. -/
theorem headline_theorems_nonvacuous :
    let T := cycle5TowerAdj 3 (trivialVoltage 3 cycle5)
    let Tp := cycle5TowerPartial 3
    T.base.Connected ∧
      2 ≤ Nat.card T.ramified ∧
      T.ramified.Nonempty ∧
      T.IsTotallyRamified ∧
      (∀ e, T.voltage.1 e = 1) ∧
      HasSegmentDecomposition T.base T.ramified ∧
      1 ≤ Nat.card ({3, 4} : Set (Fin 5)) ∧
      Nat.card ({3, 4} : Set (Fin 5)) ≤ 2 ∧
      Tp.base.Connected ∧
      HasSegmentDecomposition Tp.base Tp.ramified ∧
      (∀ e, Tp.voltage.1 e = 1) ∧
      (∃ v₀ ∈ Tp.ramified, Tp.inertiaLevel v₀ = 0) ∧
      (∀ v ∈ Tp.ramified, Tp.inertiaLevel v ≤ 1) := by
  have hcard : Nat.card ({3, 4} : Set (Fin 5)) = 2 := by
    rw [Nat.card_coe_set_eq, Set.ncard_pair (by decide : (3 : Fin 5) ≠ 4)]
  refine ⟨cycle5_connected, ?_, ⟨3, Or.inl rfl⟩, fun _ _ ↦ rfl, fun _ ↦ rfl,
    cycle5_hasSegmentDecomposition_adj, ?_, ?_,
    cycle5_connected, cycle5_hasSegmentDecomposition_adj, fun _ ↦ rfl,
    ⟨4, Or.inr rfl, rfl⟩,
    fun v hv ↦ by rcases hv with rfl | rfl <;> simp⟩
  · change 2 ≤ Nat.card ({3, 4} : Set (Fin 5)); omega
  · omega
  · omega

/-- The infinite locally finite line graph on `ℤ` (infinite vertices and infinite darts). -/
@[reducible, expose] def infiniteLineGraph : SerreGraph where
  V := ℤ
  E := ℤ × Bool
  src e := e.1
  rev e := if e.2 then (e.1 + 1, false) else (e.1 - 1, true)
  rev_rev e := by
    rcases e with ⟨k, b⟩
    cases b <;> simp [add_sub_cancel_right, sub_add_cancel]
  rev_ne e h := by
    rcases e with ⟨k, b⟩
    cases b <;> simp at h

instance instLocallyFiniteInfiniteLineGraph : LocallyFinite infiniteLineGraph where
  finite_incident (v : ℤ) := by
    have hsub : {e : infiniteLineGraph.E | infiniteLineGraph.src e = v} ⊆
        ({(v, true), (v, false)} : Set (ℤ × Bool)) := by
      rintro ⟨k, b⟩ hk
      change k = v at hk
      subst hk
      cases b <;> simp
    exact ((Set.finite_singleton (v, false)).insert (v, true)).subset hsub

/-- Translation action of `Multiplicative ℤ` on `infiniteLineGraph`. -/
def infiniteLineShift : Multiplicative ℤ →* infiniteLineGraph.Aut where
  toFun g :=
    { equivV := Equiv.addRight (Multiplicative.toAdd g)
      equivE := (Equiv.addRight (Multiplicative.toAdd g)).prodCongr (Equiv.refl Bool)
      map_src := fun _ ↦ rfl
      map_rev := fun ⟨k, b⟩ ↦ by
        cases b <;> refine Prod.ext ?_ rfl <;> simp [infiniteLineGraph] <;> ring }
  map_one' := by
    ext x
    · simp
    · simp
    · rfl
  map_mul' g₁ g₂ := by
    refine SerreGraph.Iso.ext (fun x ↦ ?_) (fun ⟨k, b⟩ ↦ ?_)
    · change x + Multiplicative.toAdd (g₁ * g₂) =
        (x + Multiplicative.toAdd g₂) + Multiplicative.toAdd g₁
      rw [toAdd_mul]; ring
    · refine Prod.ext ?_ rfl
      change k + Multiplicative.toAdd (g₁ * g₂) =
        (k + Multiplicative.toAdd g₂) + Multiplicative.toAdd g₁
      rw [toAdd_mul]; ring

/-- Lemma 2.6 witness on an infinite locally finite graph: `JacobianGroup infiniteLineGraph`
carries a `MonoidAlgebra ℤ (Multiplicative ℤ)`-module structure under `infiniteLineShift`. -/
theorem infiniteLineGraph_jacobianGroup_module :
    ActsWithoutInversion infiniteLineShift ∧
      ∃ _ : Module (MonoidAlgebra ℤ (Multiplicative ℤ))
        (JacobianGroup infiniteLineGraph), True := by
  have hni : ActsWithoutInversion infiniteLineShift := by
    intro g ⟨k, b⟩ h
    have heq := congrArg Prod.snd h
    cases b <;> change _ = _ at heq <;> contradiction
  exact ⟨hni, ⟨instModuleMonoidAlgebraJacobianGroup infiniteLineShift hni, trivial⟩⟩

end NonVacuity

end Papers.arxiv_2508_15677
