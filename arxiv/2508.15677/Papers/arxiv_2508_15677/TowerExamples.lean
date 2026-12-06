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

public import Papers.arxiv_2508_15677.IwasawaInvariants
public import Papers.arxiv_2508_15677.LayerDeterminant
public import Papers.arxiv_2508_15677.MotivatingExamples
public import Papers.arxiv_2508_15677.SegmentalForests
public import Papers.arxiv_2508_15677.TowerMatrices
public import TauCeti.RingTheory.PowerSeries.Weierstrass.DiscreteValuationRing

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Section 5.3 and Section 6 Tower Examples and Example 6.14 Discrepancy

Concrete branched `ℤ_p`-tower determinant, segmental-forest, and Iwasawa-invariant computations
from Sections 5 and 6 of Debanjana Kundu and Katharina Mueller,
"Understanding ramification of branched `ℤ_p`-covers" (`arXiv:2508.15677`), together with the
repaired Example 6.14 computation and counterexample:

1. **Example 6.3 (`main.tex:2914-3012`)**: triangle `K_3` at `p = 2` with nontrivial voltage on
   one edge, giving `det M = 2`, `F_2 = 2`, `det (D - A_α) = 2`, `det (D' - B) = 2 T^2`.
2. **Examples 5.22 and 6.4 (`main.tex:2544-2779, 3014-3040`)**: 4-vertex base graph with parallel
   edges and nontrivial voltage at `p = 3`, showing `F_2(X) = 5` and `F_2(X_1) = 320 ≠ 5 ^ 3`.
3. **Examples 6.9, 6.12, and 6.14 (`main.tex:3114-3176, 3274-3317, 3353-3376`)**: two 3-vertex
   segments `L_1, L_2` at `p = 3` and their 2-gluing `L`, verifying `det(D - A_α) = 3, 3, 9`,
   the repaired `det(D' - B) = 3 T^2` for `L_1, L_2` and `9 T^2` for `L`, and the counterexample
   refuting the printed `det(D'(L_i) - B(L_i)) = 3 T` and `λ(L_i) = 0`.
-/

public section

namespace Papers.arxiv_2508_15677

open Matrix PowerSeries TauCeti
open scoped Graph

/-! ### 1. Example 6.3 (`K_3`, `p = 2`, Nontrivial Voltage) -/

section Example63

/-- The triangle `K_3` on `Fin 3` (`A = 0, B = 1, C = 2`). -/
@[reducible, expose] def triangleK3 : SerreGraph := mkFinGraph 3 3 ![(0, 1), (0, 2), (1, 2)]

/-- `triangleK3` is connected. -/
theorem triangleK3_connected : triangleK3.Connected :=
  connected_mkFinGraph (by omega) _ fun v ↦ by
    fin_cases v
    · exact ⟨serrePathNil triangleK3 0⟩
    · exact mkFinGraph_edge_path 0 false rfl rfl
    · exact mkFinGraph_edge_path 1 false rfl rfl

/-- Branched `ℤ_2`-tower on `K_3` with ramified set `{1, 2}` (`{B, C}`) and nontrivial voltage
`ofAdd 1` on `e_{AB}`. -/
@[reducible, expose] noncomputable def ex63Tower : BranchedTower 2 where
  base := triangleK3
  ramified := {1, 2}
  inertiaLevel _ := 0
  voltage := mkFinVoltage ![Multiplicative.ofAdd 1, 1, 1]

/-- Example 6.3: `det M = 2`, `F_2 = 2`, `det(D - A_α) = 2`, and `det(D' - B) = 2 * X ^ 2`. -/
theorem example_6_3 :
    (unramifiedLaplacian triangleK3 {1, 2}).det = 2 ∧
      segmentalForestCount triangleK3 {1, 2} = 2 ∧
      (iwasawaMatrix ex63Tower).det = 2 ∧
      (modifiedIwasawaMatrix ex63Tower).det = 2 * PowerSeries.X ^ 2 := by
  let e : Fin 1 ≃ {v : Fin 3 // v ∉ ({1, 2} : Set (Fin 3))} :=
    ⟨fun _ ↦ ⟨0, by decide⟩, fun _ ↦ 0, fun i ↦ by fin_cases i; rfl,
     fun ⟨v, hv⟩ ↦ by
       have h1 : v.1 ≠ 1 := fun h1 ↦ hv (Or.inl (Fin.ext h1))
       have h2 : v.1 ≠ 2 := fun h2 ↦ hv (Or.inr (Fin.ext h2))
       ext; fin_cases v <;> simp_all⟩
  have hM : (unramifiedLaplacian triangleK3 {1, 2}).det = 2 := by
    have hmat : (unramifiedLaplacian triangleK3 {1, 2}).submatrix e e = !![2] := by
      ext i j; rw [Matrix.submatrix_apply, unramifiedLaplacian_apply, laplacianMatrix_mkFinGraph,
        valency_mkFinGraph]; fin_cases i; fin_cases j; decide
    rw [← Matrix.det_submatrix_equiv_self e, hmat, Matrix.det_fin_one]; rfl
  have hF2 : segmentalForestCount triangleK3 {1, 2} = 2 := by
    have h := segmentalForestCount_pair_eq_det_unramifiedLaplacian triangleK3
      (by decide : (1 : Fin 3) ≠ 2) triangleK3_connected
    omega
  have hDet : (iwasawaMatrix ex63Tower).det = 2 := by
    rw [det_iwasawaMatrix_eq_det_iwasawaUnramifiedMatrix ex63Tower]
    have hmat : (iwasawaUnramifiedMatrix ex63Tower).submatrix e e = !![2] := by
      ext i j; fin_cases i; fin_cases j
      rw [Matrix.submatrix_apply, iwasawaUnramifiedMatrix_apply, iwasawaMatrix_apply,
        ramifiedValencyMatrix_apply_self_of_notMem _ (e 0).2,
        ramifiedVoltageAdj_apply_of_notMem _ _ (e 0).2]
      have hval : valency triangleK3 0 = 2 := by rw [valency_mkFinGraph]; decide
      have hempty : ((incidentDarts triangleK3 0).filter fun d ↦ triangleK3.tgt d = 0) = ∅ := by
        rw [incidentDarts_filter_mkFinGraph]; decide
      have h0eq : (e ((fun i ↦ i) ⟨0, by decide⟩)).1 = (0 : Fin 3) := rfl
      rw [h0eq, hval, hempty, Finset.sum_empty, sub_zero]; norm_num
    rw [← Matrix.det_submatrix_equiv_self e, hmat, Matrix.det_fin_one]; rfl
  have hMod : (modifiedIwasawaMatrix ex63Tower).det = 2 * PowerSeries.X ^ 2 := by
    have hcard : Nat.card ex63Tower.ramified = 2 := by
      change Nat.card ({1, 2} : Set (Fin 3)) = 2
      rw [Nat.card_coe_set_eq, Set.ncard_pair (by decide : (1 : Fin 3) ≠ 2)]
    rw [det_modifiedIwasawaMatrix_eq_X_pow_mul ex63Tower, hcard, hDet, mul_comm]
  exact ⟨hM, hF2, hDet, hMod⟩

end Example63

/-! ### 2. Examples 5.22 and 6.4 (Nontrivial Voltage on Parallel Edges, `p = 3`) -/

section Example518And64

/-- Endpoint pairs of the 4-vertex base graph (`v_1=0, v_2=1, v_3=2, v_4=3`): edges `0-1`,
two parallel edges `1-2`, and `2-3`. -/
@[reducible, expose] def ex518Ends : Fin 4 → Fin 4 × Fin 4 :=
  ![(0, 1), (1, 2), (1, 2), (2, 3)]

/-- 4-vertex base graph with two parallel edges between the unramified vertices `1` and `2`. -/
@[reducible, expose] def ex518Graph : SerreGraph := mkFinGraph 4 4 ex518Ends

/-- `ex518Graph` is connected. -/
theorem ex518Graph_connected : ex518Graph.Connected :=
  connected_mkFinGraph (by omega) ex518Ends fun v ↦ by
    obtain ⟨p01⟩ := mkFinGraph_edge_path (ends := ex518Ends) 0 false rfl rfl
    obtain ⟨p12⟩ := mkFinGraph_edge_path (ends := ex518Ends) 1 false rfl rfl
    obtain ⟨p23⟩ := mkFinGraph_edge_path (ends := ex518Ends) 3 false rfl rfl
    fin_cases v
    · exact ⟨serrePathNil ex518Graph 0⟩
    · exact ⟨p01⟩
    · exact ⟨serrePathComp ex518Graph p01 p12⟩
    · exact ⟨serrePathComp ex518Graph (serrePathComp ex518Graph p01 p12) p23⟩

/-- Totally ramified `ℤ_3`-tower on `ex518Graph` with ramified set `{0, 3}` and voltage `ofAdd 1`
on the second parallel edge `(1, 2)`. -/
@[reducible, expose] noncomputable def ex518Tower : BranchedTower 3 where
  base := ex518Graph
  ramified := {0, 3}
  inertiaLevel _ := 0
  voltage := mkFinVoltage ![1, 1, Multiplicative.ofAdd 1, 1]

/-- Base-graph count for Example 5.22: `det(unramifiedLaplacian) = 5` and `F_2(X) = 5`. -/
theorem ex518_base_counts :
    (unramifiedLaplacian ex518Graph {0, 3}).det = 5 ∧
      segmentalForestCount ex518Graph {0, 3} = 5 := by
  let e : Fin 2 ≃ {v : Fin 4 // v ∉ ({0, 3} : Set (Fin 4))} :=
    ⟨fun i ↦ ⟨⟨i.1 + 1, by omega⟩, by fin_cases i <;> decide⟩,
     fun v ↦ ⟨v.1.1 - 1, by
       have h0 : v.1.1 ≠ 0 := fun h ↦ v.2 (Or.inl (Fin.ext h))
       have h3 : v.1.1 ≠ 3 := fun h ↦ v.2 (Or.inr (Fin.ext h))
       omega⟩,
     fun i ↦ by fin_cases i <;> rfl,
     fun ⟨v, hv⟩ ↦ by fin_cases v <;> simp at hv ⊢⟩
  have hmat : (unramifiedLaplacian ex518Graph {0, 3}).submatrix e e = !![3, -2; -2, 3] := by
    ext i j; rw [Matrix.submatrix_apply, unramifiedLaplacian_apply, laplacianMatrix_mkFinGraph,
      valency_mkFinGraph]; fin_cases i <;> fin_cases j <;> decide
  have h5 : (unramifiedLaplacian ex518Graph {0, 3}).det = 5 := by
    rw [← Matrix.det_submatrix_equiv_self e, hmat, Matrix.det_fin_two]; norm_num
  have hF2 : segmentalForestCount ex518Graph {0, 3} = 5 := by
    have h := segmentalForestCount_pair_eq_det_unramifiedLaplacian ex518Graph
      (by decide : (0 : Fin 4) ≠ 3) ex518Graph_connected
    omega
  exact ⟨h5, hF2⟩

private lemma ex518_layer1_voltage (d : ex518Graph.E) :
    (ex518Tower.layerVoltage 1).1 d =
      match d with
      | (2, false) => Multiplicative.ofAdd (1 : ZMod (3 ^ 1))
      | (2, true) => Multiplicative.ofAdd (-1 : ZMod (3 ^ 1))
      | _ => 1 := by
  have h1 : padicQuotientProj 3 1 (Multiplicative.ofAdd (1 : ℤ_[3])) =
      Multiplicative.ofAdd (1 : ZMod (3 ^ 1)) := by
    apply Multiplicative.toAdd.injective; change PadicInt.toZModPow 1 (1 : ℤ_[3]) = 1; simp
  have hm1 : padicQuotientProj 3 1 (Multiplicative.ofAdd (1 : ℤ_[3]))⁻¹ =
      Multiplicative.ofAdd (-1 : ZMod (3 ^ 1)) := by
    rw [map_inv, h1]; rfl
  rcases d with ⟨i, b⟩
  fin_cases i <;> cases b <;>
    simp [ex518Tower, h1, hm1]

private lemma ex518_det_block_320 :
    (Matrix.fromBlocks (3 • (1 : Matrix (Fin 3) (Fin 3) ℤ))
      (-!![1, 1, 0; 0, 1, 1; 1, 0, 1])
      (-!![1, 1, 0; 0, 1, 1; 1, 0, 1]ᵀ)
      (3 • (1 : Matrix (Fin 3) (Fin 3) ℤ))).det = 320 := by
  let e : Fin 6 ≃ Fin 3 ⊕ Fin 3 :=
    ⟨fun i ↦ if h : i.1 < 3 then .inl ⟨i.1, h⟩ else .inr ⟨i.1 - 3, by omega⟩,
     fun | .inl i => ⟨i.1, by omega⟩ | .inr i => ⟨i.1 + 3, by omega⟩,
     fun i ↦ by fin_cases i <;> rfl,
     fun x ↦ by rcases x with i | i <;> fin_cases i <;> rfl⟩
  let M : Matrix (Fin 6) (Fin 6) ℤ :=
    !![3, 0, 0, -1, -1, 0;
       0, 3, 0, 0, -1, -1;
       0, 0, 3, -1, 0, -1;
       -1, 0, -1, 3, 0, 0;
       -1, -1, 0, 0, 3, 0;
       0, -1, -1, 0, 0, 3]
  have hsub : (Matrix.fromBlocks (3 • (1 : Matrix (Fin 3) (Fin 3) ℤ))
      (-!![1, 1, 0; 0, 1, 1; 1, 0, 1])
      (-!![1, 1, 0; 0, 1, 1; 1, 0, 1]ᵀ)
      (3 • (1 : Matrix (Fin 3) (Fin 3) ℤ))).submatrix e e = M := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  rw [← Matrix.det_submatrix_equiv_self e, hsub]
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_six]
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_five, Fin.sum_univ_four,
    Matrix.submatrix_apply]
  decide

private lemma ex518_layer1_inertia_bot (v : Fin 4) (hv : v ∉ ex518Tower.ramified) :
    ex518Tower.layerInertiaSubgroup 1 v = ⊥ := by
  rw [BranchedTower.layerInertiaSubgroup_def, ex518Tower.inertiaSubgroup_of_notMem hv,
    Subgroup.map_bot]

private lemma ex518_layer1_mk_eq {v : Fin 4} (hv : v ∉ ex518Tower.ramified)
    (g₁ g₂ : Multiplicative (ZMod (3 ^ 1))) :
    (QuotientGroup.mk g₁ :
      Multiplicative (ZMod (3 ^ 1)) ⧸ ex518Tower.layerInertiaSubgroup 1 v) =
      QuotientGroup.mk g₂ ↔ g₁ = g₂ := by
  rw [QuotientGroup.eq, ex518_layer1_inertia_bot v hv, Subgroup.mem_bot, inv_mul_eq_one]

private lemma ex518_layer1_valency (v : Fin 4) (hv : v ∉ ex518Tower.ramified)
    (g : Multiplicative (ZMod (3 ^ 1))) :
    valency (ex518Tower.layerGraph 1) ⟨v, QuotientGroup.mk g⟩ =
      valency ex518Graph v := by
  classical
  have h1 : valency (ex518Tower.layerGraph 1) ⟨v, QuotientGroup.mk g⟩ =
      (incidentDarts (ex518Tower.layerGraph 1) ⟨v, QuotientGroup.mk g⟩).card :=
    valency_def _ _
  have h2 : valency ex518Graph v = (incidentDarts ex518Graph v).card :=
    valency_def _ _
  rw [h1, h2]
  refine Finset.card_bij (fun (d : (ex518Tower.layerGraph 1).E) _ ↦ d.1) ?_ ?_ ?_
  · intro d hd
    exact mem_incidentDarts.mpr (congrArg Sigma.fst (mem_incidentDarts.mp hd))
  · intro d₁ h₁ d₂ h₂ h
    rcases d₁ with ⟨d₁, g₁⟩; rcases d₂ with ⟨d₂, g₂⟩
    dsimp only at h; subst h
    have hs1 : (⟨ex518Graph.src d₁, QuotientGroup.mk g₁⟩ : (ex518Tower.layerGraph 1).V) =
        ⟨v, QuotientGroup.mk g⟩ := mem_incidentDarts.mp h₁
    have hs2 : (⟨ex518Graph.src d₁, QuotientGroup.mk g₂⟩ : (ex518Tower.layerGraph 1).V) =
        ⟨v, QuotientGroup.mk g⟩ := mem_incidentDarts.mp h₂
    have hsrc : ex518Graph.src d₁ = v := congrArg Sigma.fst hs1
    subst hsrc
    have hq : (QuotientGroup.mk g₁ :
        Multiplicative (ZMod (3 ^ 1)) ⧸ ex518Tower.layerInertiaSubgroup 1 (ex518Graph.src d₁)) =
        QuotientGroup.mk g₂ :=
      eq_of_heq ((Sigma.ext_iff.mp (hs1.trans hs2.symm)).2)
    exact Prod.ext rfl ((ex518_layer1_mk_eq hv g₁ g₂).mp hq)
  · intro d hd
    have hsrc : ex518Graph.src d = v := mem_incidentDarts.mp hd
    refine ⟨(d, g), mem_incidentDarts.mpr ?_, rfl⟩
    change (⟨ex518Graph.src d, QuotientGroup.mk g⟩ : (ex518Tower.layerGraph 1).V) =
      ⟨v, QuotientGroup.mk g⟩
    subst hsrc; rfl

private lemma ex518_layer1_dart_card
    (vb va : Fin 4) (hvb : vb ∉ ex518Tower.ramified) (hva : va ∉ ex518Tower.ramified)
    (gb ga : Multiplicative (ZMod (3 ^ 1)))
    {dec : DecidablePred fun d : (ex518Tower.layerGraph 1).E ↦
      (ex518Tower.layerGraph 1).tgt d =
        (⟨va, QuotientGroup.mk ga⟩ : (ex518Tower.layerGraph 1).V)} :
    (@Finset.filter _ _ dec (incidentDarts (ex518Tower.layerGraph 1)
      (⟨vb, QuotientGroup.mk gb⟩ : (ex518Tower.layerGraph 1).V))).card =
    ((Finset.univ : Finset (Fin 4 × Bool)).filter fun d ↦
      ex518Graph.src d = vb ∧ ex518Graph.tgt d = va ∧
        gb * (ex518Tower.layerVoltage 1).1 d = ga).card := by
  classical
  refine Finset.card_bij (fun (d : (ex518Tower.layerGraph 1).E) _ ↦ (d.1 : Fin 4 × Bool))
    ?_ ?_ ?_
  · intro dg hd
    rcases dg with ⟨d, g⟩
    obtain ⟨hd1', hd2⟩ := (@Finset.mem_filter _ _ dec _ _).mp hd
    have hd1 := mem_incidentDarts.mp hd1'
    have hsrc : ex518Graph.src d = vb := congrArg Sigma.fst hd1
    have htgt : ex518Graph.tgt d = va := congrArg Sigma.fst hd2
    have hgb : g = gb := by
      have hs' : (⟨ex518Graph.src d, QuotientGroup.mk g⟩ : (ex518Tower.layerGraph 1).V) =
          ⟨vb, QuotientGroup.mk gb⟩ := hd1
      have hsrc' := hsrc; subst hsrc'
      exact (ex518_layer1_mk_eq hvb g gb).mp (eq_of_heq (Sigma.ext_iff.mp hs').2)
    have hga : g * (ex518Tower.layerVoltage 1).1 d = ga := by
      have ht' : (⟨ex518Graph.tgt d, QuotientGroup.mk (g * (ex518Tower.layerVoltage 1).1 d)⟩ :
          (ex518Tower.layerGraph 1).V) = ⟨va, QuotientGroup.mk ga⟩ := hd2
      have htgt' := htgt; subst htgt'
      exact (ex518_layer1_mk_eq hva _ ga).mp (eq_of_heq (Sigma.ext_iff.mp ht').2)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsrc, htgt, hgb ▸ hga⟩
  · intro dg₁ h₁ dg₂ h₂ h
    rcases dg₁ with ⟨d₁, g₁⟩; rcases dg₂ with ⟨d₂, g₂⟩
    have hs1' := mem_incidentDarts.mp ((@Finset.mem_filter _ _ dec _ _).mp h₁).1
    have hs2' := mem_incidentDarts.mp ((@Finset.mem_filter _ _ dec _ _).mp h₂).1
    dsimp only at h; subst h
    have hs1 : (⟨ex518Graph.src d₁, QuotientGroup.mk g₁⟩ : (ex518Tower.layerGraph 1).V) =
        ⟨vb, QuotientGroup.mk gb⟩ := hs1'
    have hs2 : (⟨ex518Graph.src d₁, QuotientGroup.mk g₂⟩ : (ex518Tower.layerGraph 1).V) =
        ⟨vb, QuotientGroup.mk gb⟩ := hs2'
    have hsrc : ex518Graph.src d₁ = vb := congrArg Sigma.fst hs1
    subst hsrc
    exact Prod.ext rfl ((ex518_layer1_mk_eq hvb g₁ g₂).mp
      (eq_of_heq (Sigma.ext_iff.mp (hs1.trans hs2.symm)).2))
  · intro d hd
    rw [Finset.mem_filter] at hd
    rcases hd with ⟨_, hsrc, htgt, hmul⟩
    refine ⟨((d : ex518Tower.base.E), gb),
      (@Finset.mem_filter _ _ dec _ _).mpr ⟨mem_incidentDarts.mpr ?_, ?_⟩, rfl⟩
    · change (⟨ex518Graph.src d, QuotientGroup.mk gb⟩ : (ex518Tower.layerGraph 1).V) =
        ⟨vb, QuotientGroup.mk gb⟩
      subst hsrc; rfl
    · change (⟨ex518Graph.tgt d, QuotientGroup.mk (gb * (ex518Tower.layerVoltage 1).1 d)⟩ :
        (ex518Tower.layerGraph 1).V) = ⟨va, QuotientGroup.mk ga⟩
      subst htgt; rw [hmul]

private lemma ex518_layer1_loops_zero (x : (ex518Tower.layerGraph 1).V) :
    (undirectedLoopsAt (ex518Tower.layerGraph 1) x).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro q hq
  rw [mem_undirectedLoopsAt] at hq
  obtain ⟨dg, rfl⟩ := (ex518Tower.layerGraph 1).edge_surjective q
  have hedges : (ex518Tower.layerGraph 1).edgeEnds ((ex518Tower.layerGraph 1).edge dg) =
      s((ex518Tower.layerGraph 1).src dg, (ex518Tower.layerGraph 1).tgt dg) :=
    SerreGraph.edgeEnds_edge (ex518Tower.layerGraph 1) dg
  rw [hedges] at hq
  have hst : (ex518Tower.layerGraph 1).src dg = (ex518Tower.layerGraph 1).tgt dg := by
    rcases Sym2.eq_iff.mp hq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h1.trans h2.symm
  rcases dg with ⟨⟨i, fl⟩, g⟩
  have hbase : ex518Graph.src (i, fl) = ex518Graph.tgt (i, fl) := congrArg Sigma.fst hst
  rw [tgt_mkFinGraph] at hbase
  fin_cases i <;> cases fl <;> simp [ex518Graph, ex518Ends] at hbase

/-- Examples 5.22 and 6.4 (`p = 3`, `n = 1`): `det(M(X_1)) = 320`, `F_2(X_1) = 320`, and
`F_2(X_1) ≠ F_2(X) ^ 3` (`320 ≠ 125`). -/
theorem example_5_18_and_6_4 :
    (unramifiedLaplacian (ex518Tower.layerGraph 1) (layerRamified ex518Tower 1)).det = 320 ∧
      segmentalForestCount (ex518Tower.layerGraph 1) (layerRamified ex518Tower 1) = 320 ∧
      segmentalForestCount (ex518Tower.layerGraph 1) (layerRamified ex518Tower 1) ≠
        (segmentalForestCount ex518Graph {0, 3}) ^ 3 := by
  let G := Multiplicative (ZMod (3 ^ 1))
  let toG : Fin 3 ≃ G := (ZMod.finEquiv 3).toEquiv.trans Multiplicative.ofAdd
  let toU : Fin 3 ⊕ Fin 3 → {x : (ex518Tower.layerGraph 1).V // x ∉ layerRamified ex518Tower 1}
    | .inl k => ⟨⟨(1 : Fin 4), QuotientGroup.mk (toG k)⟩, by
        intro hmem
        have h1 : (1 : Fin 4) ∈ ex518Tower.ramified :=
          (mem_layerRamified_iff ex518Tower 1 ⟨(1 : Fin 4), QuotientGroup.mk (toG k)⟩).mp hmem
        exact absurd h1 (by decide)⟩
    | .inr k => ⟨⟨(2 : Fin 4), QuotientGroup.mk (toG k)⟩, by
        intro hmem
        have h2 : (2 : Fin 4) ∈ ex518Tower.ramified :=
          (mem_layerRamified_iff ex518Tower 1 ⟨(2 : Fin 4), QuotientGroup.mk (toG k)⟩).mp hmem
        exact absurd h2 (by decide)⟩
  let e : Fin 3 ⊕ Fin 3 ≃
      {x : (ex518Tower.layerGraph 1).V // x ∉ layerRamified ex518Tower 1} :=
    Equiv.ofBijective toU
      ⟨fun x y h ↦ by
        rcases x with k₁ | k₁ <;> rcases y with k₂ | k₂
        · exact congrArg Sum.inl (toG.injective ((ex518_layer1_mk_eq (by decide) _ _).mp
            (eq_of_heq (Sigma.ext_iff.mp (congrArg Subtype.val h)).2)))
        · exact absurd (congrArg (fun z ↦ (z.1.1 : Fin 4)) h) (by decide : (1 : Fin 4) ≠ 2)
        · exact absurd (congrArg (fun z ↦ (z.1.1 : Fin 4)) h) (by decide : (2 : Fin 4) ≠ 1)
        · exact congrArg Sum.inr (toG.injective ((ex518_layer1_mk_eq (by decide) _ _).mp
            (eq_of_heq (Sigma.ext_iff.mp (congrArg Subtype.val h)).2))),
       fun ⟨⟨(v : Fin 4), q⟩, hv⟩ ↦ by
        have hv' : v ∉ ex518Tower.ramified := fun hmem ↦
          hv ((mem_layerRamified_iff ex518Tower 1 ⟨v, q⟩).mpr hmem)
        obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ q
        fin_cases v
        · exact absurd (Or.inl rfl) hv'
        · exact ⟨.inl (toG.symm g), Subtype.ext (Sigma.ext (rfl : (1 : Fin 4) = 1) (heq_of_eq
            (congrArg QuotientGroup.mk (toG.apply_symm_apply g))))⟩
        · exact ⟨.inr (toG.symm g), Subtype.ext (Sigma.ext (rfl : (2 : Fin 4) = 2) (heq_of_eq
            (congrArg QuotientGroup.mk (toG.apply_symm_apply g))))⟩
        · exact absurd (Or.inr rfl) hv'⟩
  have hval1 : valency ex518Graph (1 : Fin 4) = 3 := by rw [valency_mkFinGraph]; decide
  have hval2 : valency ex518Graph (2 : Fin 4) = 3 := by rw [valency_mkFinGraph]; decide
  have hmat : (unramifiedLaplacian (ex518Tower.layerGraph 1)
      (layerRamified ex518Tower 1)).submatrix e e =
      Matrix.fromBlocks (3 • (1 : Matrix (Fin 3) (Fin 3) ℤ))
        (-!![1, 1, 0; 0, 1, 1; 1, 0, 1])
        (-!![1, 1, 0; 0, 1, 1; 1, 0, 1]ᵀ)
        (3 • (1 : Matrix (Fin 3) (Fin 3) ℤ)) := by
    ext a b
    rw [Matrix.submatrix_apply, unramifiedLaplacian_apply]
    have hlap : laplacianMatrix (ex518Tower.layerGraph 1) (e a).1 (e b).1 =
        (if a = b then 3 else 0) -
          (((incidentDarts (ex518Tower.layerGraph 1) (e b).1).filter
            fun d ↦ (ex518Tower.layerGraph 1).tgt d = (e a).1).card : ℤ) := by
      rw [laplacianMatrix_def, Matrix.sub_apply, valencyMatrix_apply]
      by_cases hab : a = b
      · subst hab; simp only [↓reduceIte, adjMatrix_apply_self]
        have hsplit := Finset.card_filter_add_card_filter_not
          (s := incidentDarts (ex518Tower.layerGraph 1) (e a).1)
          (p := fun d ↦ (ex518Tower.layerGraph 1).tgt d = (e a).1)
        have hcard := card_incidentDarts_eq_two_mul_loops_add_nonloops
          (ex518Tower.layerGraph 1) (e a).1
        have hv : valency (ex518Tower.layerGraph 1) (e a).1 = 3 := by
          rcases a with k | k
          · exact (ex518_layer1_valency 1 (by decide) (toG k)).trans hval1
          · exact (ex518_layer1_valency 2 (by decide) (toG k)).trans hval2
        have hinc : (incidentDarts (ex518Tower.layerGraph 1) (e a).1).card = 3 :=
          (valency_def _ _).symm.trans hv
        change _ + ((incidentDarts (ex518Tower.layerGraph 1) (e a).1).filter
          fun d ↦ (ex518Tower.layerGraph 1).tgt d ≠ (e a).1).card = _ at hsplit
        have hloop0 := ex518_layer1_loops_zero (e a).1
        omega
      · have hne : (e a).1 ≠ (e b).1 := fun h ↦ hab (e.injective (Subtype.ext h))
        simp only [hab, hne, ↓reduceIte, adjMatrix_apply_of_ne _ hne, zero_sub, neg_inj,
          Nat.cast_inj]
        rw [card_darts_between_eq_undirectedEdgesBetween _ (Ne.symm hne),
          undirectedEdgesBetween_symm]
    rw [hlap]
    have htoG : ∀ (k₁ k₂ : Fin 3) (d : Fin 4 × Bool),
        (toG k₁ * (ex518Tower.layerVoltage 1).1 d = toG k₂) ↔
          (((k₁.1 : ℤ) + (match d with | (2, false) => 1 | (2, true) => -1 | _ => 0)) % 3 =
            (k₂.1 : ℤ)) := fun k₁ k₂ d ↦ by
      rw [ex518_layer1_voltage d]
      rcases d with ⟨i, fl⟩; fin_cases k₁ <;> fin_cases k₂ <;>
        fin_cases i <;> cases fl <;> decide
    have hcase : ∀ (vb va : Fin 4) (hvb : vb ∉ ex518Tower.ramified)
        (hva : va ∉ ex518Tower.ramified) (kb ka : Fin 3)
        {dec : DecidablePred fun d : (ex518Tower.layerGraph 1).E ↦
          (ex518Tower.layerGraph 1).tgt d =
            (⟨va, QuotientGroup.mk (toG ka)⟩ : (ex518Tower.layerGraph 1).V)},
        ((@Finset.filter _ _ dec (incidentDarts (ex518Tower.layerGraph 1)
          (⟨vb, QuotientGroup.mk (toG kb)⟩ : (ex518Tower.layerGraph 1).V))).card : ℤ) =
        (((Finset.univ : Finset (Fin 4 × Bool)).filter fun d ↦
          ex518Graph.src d = vb ∧ ex518Graph.tgt d = va ∧
            ((kb.1 : ℤ) + (match d with | (2, false) => 1 | (2, true) => -1 | _ => 0)) % 3 =
              (ka.1 : ℤ)).card : ℤ) := fun vb va hvb hva kb ka _ ↦ by
      rw [ex518_layer1_dart_card vb va hvb hva (toG kb) (toG ka)]
      exact congrArg (fun s : Finset (Fin 4 × Bool) ↦ (s.card : ℤ))
        (Finset.filter_congr fun d _ ↦
          and_congr_right fun _ ↦ and_congr_right fun _ ↦ htoG kb ka d)
    rcases a with ka | ka <;> rcases b with kb | kb
    · rw [show (e (.inl ka)).1 = ⟨1, QuotientGroup.mk (toG ka)⟩ from rfl,
        show (e (.inl kb)).1 = ⟨1, QuotientGroup.mk (toG kb)⟩ from rfl,
        hcase 1 1 (by decide) (by decide) kb ka]
      fin_cases ka <;> fin_cases kb <;> decide
    · rw [show (e (.inl ka)).1 = ⟨1, QuotientGroup.mk (toG ka)⟩ from rfl,
        show (e (.inr kb)).1 = ⟨2, QuotientGroup.mk (toG kb)⟩ from rfl,
        hcase 2 1 (by decide) (by decide) kb ka]
      fin_cases ka <;> fin_cases kb <;> decide
    · rw [show (e (.inr ka)).1 = ⟨2, QuotientGroup.mk (toG ka)⟩ from rfl,
        show (e (.inl kb)).1 = ⟨1, QuotientGroup.mk (toG kb)⟩ from rfl,
        hcase 1 2 (by decide) (by decide) kb ka]
      fin_cases ka <;> fin_cases kb <;> decide
    · rw [show (e (.inr ka)).1 = ⟨2, QuotientGroup.mk (toG ka)⟩ from rfl,
        show (e (.inr kb)).1 = ⟨2, QuotientGroup.mk (toG kb)⟩ from rfl,
        hcase 2 2 (by decide) (by decide) kb ka]
      fin_cases ka <;> fin_cases kb <;> decide
  have hdet320 :
      (unramifiedLaplacian (ex518Tower.layerGraph 1) (layerRamified ex518Tower 1)).det = 320 := by
    rw [← Matrix.det_submatrix_equiv_self e, hmat, ex518_det_block_320]
  have hconn1 : (ex518Tower.layerGraph 1).Connected :=
    layerGraph_connected ex518Tower ex518Graph_connected ⟨(0 : Fin 4), Or.inl rfl, rfl⟩ 1
  have hcard1 : Nat.card (layerRamified ex518Tower 1) = 2 := by
    rw [card_layerRamified_of_isTotallyRamified ex518Tower (fun _ _ ↦ rfl) 1]
    change Nat.card ({0, 3} : Set (Fin 4)) = 2
    rw [Nat.card_coe_set_eq, Set.ncard_pair (by decide : (0 : Fin 4) ≠ 3)]
  have hF2 : segmentalForestCount (ex518Tower.layerGraph 1) (layerRamified ex518Tower 1) = 320 := by
    have h := segmentalForestCount_eq_det_unramifiedLaplacian (ex518Tower.layerGraph 1)
      (layerRamified ex518Tower 1) hconn1 (by omega) (by omega)
    omega
  refine ⟨hdet320, hF2, ?_⟩
  rw [hF2, ex518_base_counts.2]; decide

end Example518And64

/-! ### 3. Examples 6.9, 6.12, and 6.14 (Repaired Calculation and Counterexample) -/

section Examples69To615

/-- Base graph shared by `L_1` and `L_2` (`A = 0, B = 1, C = 2`, one `A-B`, two `A-C`). -/
@[reducible, expose] def graphL12 : SerreGraph := mkFinGraph 3 3 ![(0, 1), (0, 2), (0, 2)]

/-- `graphL12` is connected. -/
theorem graphL12_connected : graphL12.Connected :=
  connected_mkFinGraph (by omega) _ fun v ↦ by
    fin_cases v
    · exact ⟨serrePathNil graphL12 0⟩
    · exact mkFinGraph_edge_path (ends := ![(0, 1), (0, 2), (0, 2)]) 0 false rfl rfl
    · exact mkFinGraph_edge_path (ends := ![(0, 1), (0, 2), (0, 2)]) 1 false rfl rfl

/-- Branched `ℤ_3`-tower `L_1` (`p = 3`, ramified `{1, 2}`, voltage `ofAdd 1` on `A-B`). -/
@[reducible, expose] noncomputable def towerL1 : BranchedTower 3 where
  base := graphL12
  ramified := ({1, 2} : Set (Fin 3))
  inertiaLevel _ := 0
  voltage := mkFinVoltage ![Multiplicative.ofAdd 1, 1, 1]

/-- Branched `ℤ_3`-tower `L_2` (`p = 3`, ramified `{1, 2}`, voltage `ofAdd (-1)` on one `A-C`). -/
@[reducible, expose] noncomputable def towerL2 : BranchedTower 3 where
  base := graphL12
  ramified := ({1, 2} : Set (Fin 3))
  inertiaLevel _ := 0
  voltage := mkFinVoltage ![1, Multiplicative.ofAdd (-1), 1]

/-- Glued graph `L` (`A = 0, A' = 1, B = 2, C = 3`, combining `L_1` and `L_2` along `B, C`). -/
@[reducible, expose] def graphL : SerreGraph :=
  mkFinGraph 4 6 ![(0, 2), (0, 3), (0, 3), (1, 2), (1, 3), (1, 3)]

/-- `graphL` is connected. -/
theorem graphL_connected : graphL.Connected :=
  connected_mkFinGraph (by omega) _ fun v ↦ by
    let ends : Fin 6 → Fin 4 × Fin 4 :=
      ![(0, 2), (0, 3), (0, 3), (1, 2), (1, 3), (1, 3)]
    fin_cases v
    · exact ⟨serrePathNil graphL 0⟩
    · obtain ⟨p1⟩ := mkFinGraph_edge_path (ends := ends) 0 false rfl rfl
      obtain ⟨p2⟩ := mkFinGraph_edge_path (ends := ends) 3 true rfl rfl
      exact ⟨serrePathComp graphL p1 p2⟩
    · exact mkFinGraph_edge_path (ends := ends) 0 false rfl rfl
    · exact mkFinGraph_edge_path (ends := ends) 1 false rfl rfl

/-- Branched `ℤ_3`-tower `L` (`p = 3`, ramified `{2, 3}`, combining the voltages of `L_1, L_2`). -/
@[reducible, expose] noncomputable def towerL : BranchedTower 3 where
  base := graphL
  ramified := ({2, 3} : Set (Fin 4))
  inertiaLevel _ := 0
  voltage := mkFinVoltage ![Multiplicative.ofAdd 1, 1, 1, 1, Multiplicative.ofAdd (-1), 1]

private lemma det_iwasawaMatrix_graphL12
    (volt : VoltageAssignment graphL12 (Multiplicative ℤ_[3]))
    (inert : graphL12.V → ℕ) :
    (iwasawaMatrix
      ({ base := graphL12, ramified := ({1, 2} : Set (Fin 3)),
         inertiaLevel := inert, voltage := volt } : BranchedTower 3)).det = 3 := by
  let T : BranchedTower 3 :=
    { base := graphL12, ramified := ({1, 2} : Set (Fin 3)),
      inertiaLevel := inert, voltage := volt }
  change (iwasawaMatrix T).det = 3
  rw [det_iwasawaMatrix_eq_det_iwasawaUnramifiedMatrix T]
  let e : Fin 1 ≃ {v : Fin 3 // v ∉ ({1, 2} : Set (Fin 3))} :=
    ⟨fun _ ↦ ⟨0, by decide⟩, fun _ ↦ 0, fun i ↦ by fin_cases i; rfl,
     fun ⟨v, hv⟩ ↦ by fin_cases v <;> simp at hv ⊢⟩
  have hmat : (iwasawaUnramifiedMatrix T).submatrix e e = !![(3 : ℤ_[3]⟦X⟧)] := by
    ext i j; fin_cases i; fin_cases j
    rw [Matrix.submatrix_apply, iwasawaUnramifiedMatrix_apply, iwasawaMatrix_apply,
      ramifiedValencyMatrix_apply_self_of_notMem _ (e 0).2,
      ramifiedVoltageAdj_apply_of_notMem _ _ (e 0).2]
    have hval : valency graphL12 0 = 3 := by rw [valency_mkFinGraph]; decide
    have hempty : ((incidentDarts graphL12 0).filter fun d ↦ graphL12.tgt d = 0) = ∅ := by
      rw [incidentDarts_filter_mkFinGraph]; decide
    have h0eq : (e ((fun i ↦ i) ⟨0, by decide⟩)).1 = (0 : Fin 3) := rfl
    rw [h0eq, hval, hempty, Finset.sum_empty, sub_zero]; norm_num
  rw [← Matrix.det_submatrix_equiv_self e, hmat, Matrix.det_fin_one]; rfl

/-- Example 6.9: `det(iwasawaMatrix)` equals `3` for both `L_1` and `L_2`, with `μ = 1` and
`λ = 0`. -/
theorem example_6_9 :
    (iwasawaMatrix towerL1).det = 3 ∧
      (iwasawaMatrix towerL1).det.muInvariant = 1 ∧
      (iwasawaMatrix towerL1).det.lambdaInvariant = 0 ∧
      (iwasawaMatrix towerL2).det = 3 ∧
      (iwasawaMatrix towerL2).det.muInvariant = 1 ∧
      (iwasawaMatrix towerL2).det.lambdaInvariant = 0 := by
  have h1 : (iwasawaMatrix towerL1).det = 3 :=
    det_iwasawaMatrix_graphL12 towerL1.voltage towerL1.inertiaLevel
  have h2 : (iwasawaMatrix towerL2).det = 3 :=
    det_iwasawaMatrix_graphL12 towerL2.voltage towerL2.inertiaLevel
  have hmu : (3 : ℤ_[3]⟦X⟧).muInvariant = 1 := by
    rw [show (3 : ℤ_[3]⟦X⟧) = ((3 : ℕ) : ℤ_[3]⟦X⟧) * PowerSeries.X ^ 0 by simp,
      muInvariant_natCast_mul_X_pow, padicInt_addVal_prime 3]
  have hlam : (3 : ℤ_[3]⟦X⟧).lambdaInvariant = 0 := by
    rw [show (3 : ℤ_[3]⟦X⟧) = ((3 : ℕ) : ℤ_[3]⟦X⟧) * PowerSeries.X ^ 0 by simp,
      lambdaInvariant_natCast_mul_X_pow (by decide)]
  exact ⟨h1, h1 ▸ hmu, h1 ▸ hlam, h2, h2 ▸ hmu, h2 ▸ hlam⟩

/-- Example 6.12: `det(iwasawaMatrix towerL) = 9 = det(iwasawaMatrix towerL1) *
det(iwasawaMatrix towerL2)`. -/
theorem example_6_13 :
    (iwasawaMatrix towerL).det = 9 ∧
      (iwasawaMatrix towerL).det =
        (iwasawaMatrix towerL1).det * (iwasawaMatrix towerL2).det := by
  have hL : (iwasawaMatrix towerL).det = 9 := by
    rw [det_iwasawaMatrix_eq_det_iwasawaUnramifiedMatrix towerL]
    let e : Fin 2 ≃ {v : Fin 4 // v ∉ towerL.ramified} :=
      ⟨fun i ↦ ⟨⟨i.1, by omega⟩, by fin_cases i <;> decide⟩,
       fun ⟨(v : Fin 4), hv⟩ ↦ ⟨v.1, by
         have h2 : v.1 ≠ 2 := fun h ↦ hv (Or.inl (Fin.ext h))
         have h3 : v.1 ≠ 3 := fun h ↦ hv (Or.inr (Fin.ext h))
         omega⟩,
       fun i ↦ by fin_cases i <;> rfl,
       fun ⟨(v : Fin 4), hv⟩ ↦ by fin_cases v <;> simp at hv ⊢⟩
    have hmat : (iwasawaUnramifiedMatrix towerL).submatrix e e =
        !![(3 : ℤ_[3]⟦X⟧), 0; 0, 3] := by
      ext i j
      rw [Matrix.submatrix_apply, iwasawaUnramifiedMatrix_apply, iwasawaMatrix_apply,
        ramifiedVoltageAdj_apply_of_notMem _ _ (e j).2]
      have hD : ramifiedValencyMatrix towerL (e i).1 (e j).1 = if i = j then 3 else 0 := by
        rw [ramifiedValencyMatrix_apply]
        by_cases hij : i = j
        · subst hij
          have hval : valency graphL (e i).1 = 3 := by
            rw [valency_mkFinGraph]; fin_cases i <;> decide
          simp [(e i).2, towerL, hval]
        · simp [hij, show (e i).1 ≠ (e j).1 from fun h ↦ hij (e.injective (Subtype.ext h))]
      have hempty : ((incidentDarts graphL (e j).1).filter
          fun d ↦ graphL.tgt d = (e i).1) = ∅ := by
        rw [incidentDarts_filter_mkFinGraph]
        fin_cases i <;> fin_cases j <;> decide
      rw [hD, hempty, Finset.sum_empty, sub_zero]
      fin_cases i <;> fin_cases j <;> simp
    rw [← Matrix.det_submatrix_equiv_self e, hmat, Matrix.det_fin_two]; norm_num
  refine ⟨hL, ?_⟩
  rw [hL, example_6_9.1, example_6_9.2.2.2.1]; norm_num

/-- Example 6.14 (repaired) and counterexample: `det(modifiedIwasawaMatrix)` equals
`9 * X ^ 2` for `L` and `3 * X ^ 2` for both `L_1` and `L_2` (refuting the printed `3 * X`),
while the actual towers and their Jacobian Iwasawa modules satisfy `μ(L) = 2`, `λ(L) = 1`, and
`μ(L_i) = 1`, `λ(L_i) = 1 ≠ 0` (refuting the printed `λ(L_i) = 0`). -/
theorem example_6_15_and_counterexample :
    (modifiedIwasawaMatrix towerL).det = 9 * (PowerSeries.X : ℤ_[3]⟦X⟧) ^ 2 ∧
      towerMu towerL = 2 ∧
      towerLambda towerL = 1 ∧
      TauCeti.Iwasawa.muInvariant ℤ_[3] (jacobianIwasawaModule towerL) = 2 ∧
      TauCeti.Iwasawa.lambdaInvariant ℤ_[3] (jacobianIwasawaModule towerL) = 1 ∧
      (modifiedIwasawaMatrix towerL1).det = 3 * (PowerSeries.X : ℤ_[3]⟦X⟧) ^ 2 ∧
      towerMu towerL1 = 1 ∧
      towerLambda towerL1 = 1 ∧
      towerLambda towerL1 ≠ 0 ∧
      TauCeti.Iwasawa.muInvariant ℤ_[3] (jacobianIwasawaModule towerL1) = 1 ∧
      TauCeti.Iwasawa.lambdaInvariant ℤ_[3] (jacobianIwasawaModule towerL1) = 1 ∧
      (modifiedIwasawaMatrix towerL2).det = 3 * (PowerSeries.X : ℤ_[3]⟦X⟧) ^ 2 ∧
      towerMu towerL2 = 1 ∧
      towerLambda towerL2 = 1 ∧
      towerLambda towerL2 ≠ 0 ∧
      TauCeti.Iwasawa.muInvariant ℤ_[3] (jacobianIwasawaModule towerL2) = 1 ∧
      TauCeti.Iwasawa.lambdaInvariant ℤ_[3] (jacobianIwasawaModule towerL2) = 1 ∧
      (modifiedIwasawaMatrix towerL1).det ≠ 3 * (PowerSeries.X : ℤ_[3]⟦X⟧) ∧
      (modifiedIwasawaMatrix towerL2).det ≠ 3 * (PowerSeries.X : ℤ_[3]⟦X⟧) := by
  classical
  have hcardL : Nat.card towerL.ramified = 2 := by
    change Nat.card ({2, 3} : Set (Fin 4)) = 2
    rw [Nat.card_coe_set_eq, Set.ncard_pair (by decide : (2 : Fin 4) ≠ 3)]
  have hncardL : towerL.ramified.ncard = 2 := by
    rw [← Nat.card_coe_set_eq]; exact hcardL
  have hcard12 : Nat.card ({1, 2} : Set (Fin 3)) = 2 := by
    rw [Nat.card_coe_set_eq, Set.ncard_pair (by decide : (1 : Fin 3) ≠ 2)]
  have hncard1 : towerL1.ramified.ncard = 2 := by
    rw [← Nat.card_coe_set_eq]; exact hcard12
  have hncard2 : towerL2.ramified.ncard = 2 := by
    rw [← Nat.card_coe_set_eq]; exact hcard12
  have hRL : towerL.ramified.Nonempty := ⟨2, Or.inl rfl⟩
  have hR1 : towerL1.ramified.Nonempty := ⟨1, Or.inl rfl⟩
  have hR2 : towerL2.ramified.Nonempty := ⟨1, Or.inl rfl⟩
  have hModL : (modifiedIwasawaMatrix towerL).det = 9 * (PowerSeries.X : ℤ_[3]⟦X⟧) ^ 2 := by
    rw [det_modifiedIwasawaMatrix_eq_X_pow_mul towerL, hcardL, example_6_13.1, mul_comm]
  have hMod1 : (modifiedIwasawaMatrix towerL1).det = 3 * (PowerSeries.X : ℤ_[3]⟦X⟧) ^ 2 := by
    rw [det_modifiedIwasawaMatrix_eq_X_pow_mul towerL1,
      show Nat.card towerL1.ramified = 2 from hcard12, example_6_9.1, mul_comm]
  have hMod2 : (modifiedIwasawaMatrix towerL2).det = 3 * (PowerSeries.X : ℤ_[3]⟦X⟧) ^ 2 := by
    rw [det_modifiedIwasawaMatrix_eq_X_pow_mul towerL2,
      show Nat.card towerL2.ramified = 2 from hcard12, example_6_9.2.2.2.1, mul_comm]
  have hmu9 : (9 : ℤ_[3]⟦X⟧).muInvariant = 2 := by
    rw [show (9 : ℤ_[3]⟦X⟧) = ((9 : ℕ) : ℤ_[3]⟦X⟧) * PowerSeries.X ^ 0 by simp,
      muInvariant_natCast_mul_X_pow,
      show ((9 : ℕ) : ℤ_[3]) = ((3 : ℕ) : ℤ_[3]) * ((3 : ℕ) : ℤ_[3]) by norm_num,
      AddValuation.map_mul, padicInt_addVal_prime 3]; rfl
  have hlam9 : (9 : ℤ_[3]⟦X⟧).lambdaInvariant = 0 := by
    rw [show (9 : ℤ_[3]⟦X⟧) = ((9 : ℕ) : ℤ_[3]⟦X⟧) * PowerSeries.X ^ 0 by simp,
      lambdaInvariant_natCast_mul_X_pow (by decide)]
  obtain ⟨_, _, hmuUL, hlamUL⟩ :=
    unramifiedIwasawaModule_torsion_and_charIdeal towerL graphL_connected hRL
  obtain ⟨_, _, hmuU1, hlamU1⟩ :=
    unramifiedIwasawaModule_torsion_and_charIdeal towerL1 graphL12_connected hR1
  obtain ⟨_, _, hmuU2, hlamU2⟩ :=
    unramifiedIwasawaModule_torsion_and_charIdeal towerL2 graphL12_connected hR2
  have hmuL : towerMu towerL = 2 := by
    rw [towerMu_def]
    have h := hmuUL; rw [example_6_13.1, hmu9] at h; exact_mod_cast h
  have hlamL : towerLambda towerL = 1 := by
    rw [towerLambda_def, hlamUL, example_6_13.1, hlam9, hncardL]
  have hmu1 : towerMu towerL1 = 1 := by
    rw [towerMu_def]
    have h := hmuU1; rw [example_6_9.2.1] at h; exact_mod_cast h
  have hlam1 : towerLambda towerL1 = 1 := by
    rw [towerLambda_def, hlamU1, example_6_9.2.2.1, hncard1]
  have hmu2 : towerMu towerL2 = 1 := by
    rw [towerMu_def]
    have h := hmuU2; rw [example_6_9.2.2.2.2.1] at h; exact_mod_cast h
  have hlam2 : towerLambda towerL2 = 1 := by
    rw [towerLambda_def, hlamU2, example_6_9.2.2.2.2.2, hncard2]
  have hJmuL : TauCeti.Iwasawa.muInvariant ℤ_[3] (jacobianIwasawaModule towerL) = 2 := by
    rw [← towerMu_eq_jacobianIwasawaModule towerL graphL_connected hRL, hmuL]
  have hJlamL : TauCeti.Iwasawa.lambdaInvariant ℤ_[3] (jacobianIwasawaModule towerL) = 1 := by
    rw [← towerLambda_eq_jacobianIwasawaModule towerL graphL_connected hRL, hlamL]
  have hJmu1 : TauCeti.Iwasawa.muInvariant ℤ_[3] (jacobianIwasawaModule towerL1) = 1 := by
    rw [← towerMu_eq_jacobianIwasawaModule towerL1 graphL12_connected hR1, hmu1]
  have hJlam1 : TauCeti.Iwasawa.lambdaInvariant ℤ_[3] (jacobianIwasawaModule towerL1) = 1 := by
    rw [← towerLambda_eq_jacobianIwasawaModule towerL1 graphL12_connected hR1, hlam1]
  have hJmu2 : TauCeti.Iwasawa.muInvariant ℤ_[3] (jacobianIwasawaModule towerL2) = 1 := by
    rw [← towerMu_eq_jacobianIwasawaModule towerL2 graphL12_connected hR2, hmu2]
  have hJlam2 : TauCeti.Iwasawa.lambdaInvariant ℤ_[3] (jacobianIwasawaModule towerL2) = 1 := by
    rw [← towerLambda_eq_jacobianIwasawaModule towerL2 graphL12_connected hR2, hlam2]
  have hne3 : (3 * PowerSeries.X ^ 2 : ℤ_[3]⟦X⟧) ≠ 3 * PowerSeries.X := fun h ↦ by
    have hc := congrArg (PowerSeries.coeff 1) h
    simp [PowerSeries.coeff_X, PowerSeries.coeff_X_pow] at hc
  exact ⟨hModL, hmuL, hlamL, hJmuL, hJlamL, hMod1, hmu1, hlam1, by rw [hlam1]; exact one_ne_zero,
    hJmu1, hJlam1, hMod2, hmu2, hlam2, by rw [hlam2]; exact one_ne_zero, hJmu2, hJlam2,
    hMod1 ▸ hne3, hMod2 ▸ hne3⟩

end Examples69To615

end Papers.arxiv_2508_15677
