module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vedangi Bengali, Nikolaj Tatti, Iiro
   Kumpulainen, Florian Adriaens, Nate Veldt, "The Densest SWAMP problem: subhypergraphs with
   arbitrary monotonic partial edge rewards", arXiv:2506.12998,
   https://arxiv.org/abs/2506.12998. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_12998.Complexity.NPHardnessPolyTime
public import Papers.arxiv_2506_12998.Constrained
public import Papers.arxiv_2506_12998.Projection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Non-Degenerate Intended-Domain Witnesses for `arXiv:2506.12998`

Provides unconditional, concrete, non-degenerate joint-hypothesis witnesses (on multi-vertex
hypergraphs, 3-regular graphs, non-convex and convex reward functions, and multi-class fairness
partitions) certifying non-vacuity of every headline theorem and custom hypothesis predicate in
`Papers.arxiv_2506_12998`.

## Main results

* `Papers.arxiv_2506_12998.witness_corner_theorem`: joint witness for Theorem `thr:corner`
  and `swampDecision_mem_P_of_corner` on `k = 3`, `r = (0, 1, 1, 1)` and a 3-vertex hypergraph.
* `Papers.arxiv_2506_12998.witness_convex_poly_theorem`: joint witness for Theorem `thr:poly`
  (`swampDecision_mem_P_of_convex`) on strictly convex non-corner `r = (0, 0, 1, 3)`.
* `Papers.arxiv_2506_12998.witness_nphard_and_exact_equiv`: joint witness for Theorem
  `prop:nphard` (`swampDecision_npHard`, `npHard_exact_equivalence`, `cubicToSwamp_mem_iff`)
  on `r = (0, 0, 1, 1)` and the 3-regular graph `K_4`.
* `Papers.arxiv_2506_12998.witness_ilp_and_peeling`: joint witness for Section 4 ILP
  equivalence, Theorem `thr:peel`, and Theorem `thm:max_se`.
* `Papers.arxiv_2506_12998.witness_projection_and_integrality`: joint witness for
  Propositions `prop:hat`, `eq:propk`, `approx_of_projectConvex_approx`, and
  `lowerConvexHull_factorial_int`.
* `Papers.arxiv_2506_12998.witness_constrained_card_and_fair`: joint witness for Theorems
  `thr:card` and `thr:fair` on a 4-vertex hypergraph with a 2-class fairness partition.
-/

public section

namespace Papers.arxiv_2506_12998

open Cslib.Complexity

private def witnessHyp3 (r : ℕ → ℝ) (hr0 : r 0 = 0)
    (hrmono : ∀ i j, i ≤ j → j ≤ 3 → r i ≤ r j) : SwampHypergraph (Fin 3) (Fin 2) where
  edge e := if e = 0 then {0, 1, 2} else {0, 1}
  weight e := if e = 0 then 3 else 2
  weight_nonneg e := by split_ifs <;> norm_num
  reward _ := r
  reward_zero _ := hr0
  reward_mono e i j hij hjk := by
    have hcard : (if e = (0 : Fin 2) then ({0, 1, 2} : Finset (Fin 3)) else {0, 1}).card ≤ 3 := by
      fin_cases e <;> decide
    exact hrmono i j hij (hjk.trans hcard)

private def witnessHyp4 : SwampHypergraph (Fin 4) (Fin 2) where
  edge e := if e = 0 then {0, 1, 2} else {1, 2, 3}
  weight _ := 1
  weight_nonneg _ := by norm_num
  reward _ i := if i ≤ 1 then 0 else 1
  reward_zero _ := by simp
  reward_mono _ i j hij _ := by split_ifs <;> norm_num; omega

private def witnessFairPart4 : FairPartition (Fin 4) (Fin 2) where
  classOf c := if c = 0 then {0, 1} else {2, 3}
  disjoint := by
    intro c₁ c₂ hne
    fin_cases c₁ <;> fin_cases c₂
    · exact False.elim (hne rfl)
    · decide
    · decide
    · exact False.elim (hne rfl)
  covers v := by
    fin_cases v
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨1, by decide⟩
  quota _ := 1
  quota_le c := by fin_cases c <;> decide

/-- Non-degenerate joint witness for Theorem `thr:corner` (`exists_singleton_isOptimal_of_corner`)
and `swampDecision_mem_P_of_corner` on `k = 3`, `r = (0, 1, 1, 1)` (non-convex, subadditive) and
a 3-vertex weighted hypergraph. -/
theorem witness_corner_theorem :
    let rQ : ℕ → ℚ := fun i ↦ if i = 0 then 0 else 1
    let rR : ℕ → ℝ := fun i ↦ (rQ i : ℝ)
    IsMonotoneRewardQ 3 rQ ∧ ¬IsConvexRewardQ 3 rQ ∧
    (∀ i, 1 ≤ i → i ≤ 3 → rQ i / (i : ℚ) ≤ rQ 1) ∧
    (∃ H : SwampHypergraph (Fin 3) (Fin 2),
      H.HasMaxEdgeSize 3 ∧ H.HasUniformReward rR ∧
      ∃ o : Fin 3, H.IsOptimal {o}) ∧
    SwampDecision 3 rQ ∈ P encSwampInstance := by
  intro rQ rR
  have hmonoQ : IsMonotoneRewardQ 3 rQ :=
    ⟨by simp [rQ], fun i j hij _ ↦ by
      simp only [rQ]; split_ifs <;> norm_num; omega⟩
  have hnotConv : ¬IsConvexRewardQ 3 rQ := by
    intro hc
    have h1 := hc.step_le 1 le_rfl (by omega)
    norm_num [rQ] at h1
  have hcornerQ : ∀ i, 1 ≤ i → i ≤ 3 → rQ i / (i : ℚ) ≤ rQ 1 := by
    intro i hi1 hi3
    have hi : i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hi with rfl | rfl | rfl <;> norm_num [rQ]
  have hcornerR : ∀ i, 1 ≤ i → i ≤ 3 → rR i / (i : ℝ) ≤ rR 1 := fun i h1 h3 ↦ by
    dsimp only [rR]
    exact_mod_cast hcornerQ i h1 h3
  have hmonoR := hmonoQ.toReal
  let H := witnessHyp3 rR hmonoR.zero hmonoR.mono
  have hmax : H.HasMaxEdgeSize 3 := ⟨fun e ↦ by fin_cases e <;> dsimp [H, witnessHyp3] <;> decide⟩
  have hunif : H.HasUniformReward rR := ⟨fun _ _ _ ↦ rfl⟩
  exact ⟨hmonoQ, hnotConv, hcornerQ,
    ⟨H, hmax, hunif, H.exists_singleton_isOptimal_of_corner hmax hunif hcornerR⟩,
    swampDecision_mem_P_of_corner hmonoQ hcornerQ⟩

/-- Non-degenerate joint witness for Theorem `thr:poly` (`swampDecision_mem_P_of_convex`) on
`k = 3`, strictly convex non-corner `r = (0, 0, 1, 3)`, together with a concrete YES instance on
3 vertices. -/
theorem witness_convex_poly_theorem :
    let rQ : ℕ → ℚ := fun i ↦ if i ≤ 1 then 0 else if i = 2 then 1 else 3
    let inst : SwampInstance := ⟨[0, 1, 2], [(1, [0, 1, 2]), (2, [0, 1])], 1, 1⟩
    IsMonotoneRewardQ 3 rQ ∧ IsConvexRewardQ 3 rQ ∧
    (∃ i, 1 ≤ i ∧ i ≤ 3 ∧ rQ 1 < rQ i / (i : ℚ)) ∧
    inst ∈ SwampDecision 3 rQ ∧
    SwampDecision 3 rQ ∈ P encSwampInstance := by
  intro rQ inst
  have hmono : IsMonotoneRewardQ 3 rQ :=
    ⟨by simp [rQ], fun i j hij _ ↦ by
      simp only [rQ]; split_ifs <;> norm_num <;> omega⟩
  have hconv : IsConvexRewardQ 3 rQ :=
    ⟨fun i hi1 hi3 ↦ by
      have hi : i = 1 ∨ i = 2 := by omega
      rcases hi with rfl | rfl <;> norm_num [rQ]⟩
  have hnonCorner : ∃ i, 1 ≤ i ∧ i ≤ 3 ∧ rQ 1 < rQ i / (i : ℚ) :=
    ⟨2, by omega, by omega, by norm_num [rQ]⟩
  have hmem : inst ∈ SwampDecision 3 rQ := by
    rw [mem_swampDecision_iff]
    refine ⟨by decide, ⟨fun e he ↦ ?_⟩, {0, 1, 2}, by decide, fun v hv ↦ ?_, ?_⟩
    · change e ∈ [(1, [0, 1, 2]), (2, [0, 1])] at he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> decide
    · change v ∈ ([0, 1, 2] : List ℕ)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> decide
    · have hc1 : (([0, 1, 2] : List ℕ).toFinset ∩ {0, 1, 2}).card = 3 := by decide
      have hc2 : (([0, 1] : List ℕ).toFinset ∩ {0, 1, 2}).card = 2 := by decide
      have hcS : ({0, 1, 2} : Finset ℕ).card = 3 := by decide
      change (1 : ℚ) * (({0, 1, 2} : Finset ℕ).card : ℚ) ≤
        (1 : ℚ) * ([(1 : ℚ) * rQ (([0, 1, 2] : List ℕ).toFinset ∩ {0, 1, 2}).card,
          (2 : ℚ) * rQ (([0, 1] : List ℕ).toFinset ∩ {0, 1, 2}).card]).sum
      rw [hc1, hc2, hcS]
      norm_num [rQ]
  exact ⟨hmono, hconv, hnonCorner, hmem, swampDecision_mem_P_of_convex hmono hconv⟩

/-- Non-degenerate joint witness for Theorem `prop:nphard` (`swampDecision_npHard`),
`npHard_exact_equivalence`, and `cubicToSwamp_mem_iff` on `k = 3`, `r = (0, 0, 1, 1)` and the
4-vertex 3-regular graph `K_4`. -/
theorem witness_nphard_and_exact_equiv :
    let rQ : ℕ → ℚ := fun i ↦ if i ≤ 1 then 0 else 1
    let k4 : CubicGraphInstance := ⟨4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)], 1⟩
    IsMonotoneRewardQ 3 rQ ∧
    k4.IsCubic ∧
    k4 ∈ CubicIndependentSet ∧
    NPHard encSwampInstance (SwampDecision 3 rQ) ∧
    ∃ P : NPHardParams 3 rQ, cubicToSwamp 3 rQ P k4 ∈ SwampDecision 3 rQ := by
  intro rQ k4
  have hmono : IsMonotoneRewardQ 3 rQ :=
    ⟨by simp [rQ], fun i j hij _ ↦ by
      simp only [rQ]; split_ifs <;> norm_num; omega⟩
  have hk4_cub : k4.IsCubic := by
    refine ⟨le_rfl, ?_, ?_, ?_⟩
    · change ([(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] : List (ℕ × ℕ)).Nodup
      decide
    · intro e he
      change e ∈ [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] at he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      dsimp only [k4]
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    · intro v hv
      change CubicGraphInstance.edgeDegree
        [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] v = 3
      rw [CubicGraphInstance.edgeDegree_eq]
      dsimp only [k4] at hv
      have hv' : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
      rcases hv' with rfl | rfl | rfl | rfl <;> decide
  have hi : ∃ i, 1 ≤ i ∧ i ≤ 3 ∧ rQ 1 < rQ i / (i : ℚ) :=
    ⟨2, by omega, by omega, by norm_num [rQ]⟩
  have hj : ∃ j, 1 ≤ j ∧ j + 1 ≤ 3 ∧ rQ (j - 1) + rQ (j + 1) < 2 * rQ j :=
    ⟨2, by omega, by omega, by norm_num [rQ]⟩
  have hk4_mem : k4 ∈ CubicIndependentSet := by
    rw [mem_cubicIndependentSet_iff]
    refine ⟨hk4_cub, {0}, ?_, by simp [k4]⟩
    rw [CubicGraphInstance.isIndepSet_iff]
    refine ⟨fun v hv ↦ by simp only [Finset.mem_singleton] at hv; subst hv; decide, ?_⟩
    intro e he ⟨h1, h2⟩
    simp only [Finset.mem_singleton] at h1 h2
    change e ∈ [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  obtain ⟨P⟩ := exists_npHardParams hi hj
  exact ⟨hmono, hk4_cub, hk4_mem, swampDecision_npHard 3 rQ hmono hi hj,
    ⟨P, (cubicToSwamp_mem_iff 3 rQ hmono P k4).mp hk4_mem⟩⟩

/-- Non-degenerate joint witness for Section 4 ILP equivalence
(`exists_density_gt_iff_exists_ilpObj_pos`), Theorem `thr:peel`, and Theorem `thm:max_se` on a
3-vertex weighted hypergraph with non-convex reward `r = (0, 0, 1, 1)`. -/
theorem witness_ilp_and_peeling :
    ∃ H : SwampHypergraph (Fin 3) (Fin 2),
      H.HasMaxEdgeSize 3 ∧
      (∃ x y, H.ILPFeasible x y ∧ 0 < H.ilpObj 1 x y) ∧
      H.IsApprox (1 / 3) (H.peelingRun H.peelMax) ∧
      H.IsApprox (1 / 3) (H.peelingRun (SwampHypergraph.peelZero (E := Fin 2))) ∧
      (∀ e i, i < (H.edge e).card → SwampHypergraph.peelZero e i ≤ H.peelMax e i) := by
  let rR : ℕ → ℝ := fun i ↦ if i ≤ 1 then 0 else 1
  have hmono : IsMonotoneReward 3 rR :=
    ⟨by simp [rR], fun i j hij _ ↦ by
      simp only [rR]; split_ifs <;> norm_num; omega⟩
  let H := witnessHyp3 rR hmono.zero hmono.mono
  have hmax : H.HasMaxEdgeSize 3 := ⟨fun e ↦ by fin_cases e <;> dsimp [H, witnessHyp3] <;> decide⟩
  have hilp : ∃ x y, H.ILPFeasible x y ∧ 0 < H.ilpObj 1 x y := by
    rw [← H.exists_density_gt_iff_exists_ilpObj_pos 1]
    refine ⟨{0, 1}, by decide, ?_⟩
    rw [H.density_eq_div, H.score_eq_sum]
    have hcard : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
    have h0 : (H.edge 0 ∩ {0, 1}).card = 2 := by dsimp [H, witnessHyp3]; decide
    have h1 : (H.edge 1 ∩ {0, 1}).card = 2 := by dsimp [H, witnessHyp3]; decide
    rw [Fin.sum_univ_two, hcard, h0, h1]
    change 1 < (3 * rR 2 + 2 * rR 2) / (2 : ℝ)
    norm_num [rR]
  have hpeelMax := H.peelMax_isApprox (k := 3) (by omega) hmax
  have hpeelZero := H.peelZero_isApprox (k := 3) (by omega) hmax
  norm_num at hpeelMax hpeelZero
  exact ⟨H, hmax, hilp, hpeelMax, hpeelZero, fun e i hi ↦
    (H.peelZero_le_and_le_peelMax H.isValidPeelBound_peelMax e hi).1⟩

/-- Non-degenerate joint witness for convex projection (Propositions `prop:hat` and `eq:propk`,
Theorem `approx_of_projectConvex_approx`, and `lowerConvexHull_factorial_int`) on `k = 3`,
non-convex `r = (0, 0, 1, 1)` and a 3-vertex weighted hypergraph. -/
theorem witness_projection_and_integrality :
    let rR : ℕ → ℝ := fun i ↦ if i ≤ 1 then 0 else 1
    IsMonotoneReward 3 rR ∧ ¬IsConvexReward 3 rR ∧
    (∃ m : ℕ, (Nat.factorial 3 : ℝ) * lowerConvexHull 3 rR 2 = (m : ℝ)) ∧
    ∃ H : SwampHypergraph (Fin 3) (Fin 2),
      H.projectConvex.HasConvexRewards ∧
      ∃ S : Finset (Fin 3), H.IsApprox (1 / 3) S := by
  intro rR
  have hmono : IsMonotoneReward 3 rR :=
    ⟨by simp [rR], fun i j hij _ ↦ by
      simp only [rR]; split_ifs <;> norm_num; omega⟩
  have hnotConv : ¬IsConvexReward 3 rR := by
    intro hc
    have h2 := hc.step_le 2 (by omega) le_rfl
    norm_num [rR] at h2
  have hint : ∀ i ≤ 3, ∃ n : ℕ, rR i = (n : ℝ) := fun i _ ↦ by
    simp only [rR]
    split_ifs
    · exact ⟨0, by norm_num⟩
    · exact ⟨1, by norm_num⟩
  have hfac := (lowerConvexHull_factorial_int hmono hint (i := 2) (by omega)).1
  let H := witnessHyp3 rR hmono.zero hmono.mono
  have hmax : H.HasMaxEdgeSize 3 := ⟨fun e ↦ by fin_cases e <;> dsimp [H, witnessHyp3] <;> decide⟩
  obtain ⟨S, hSopt⟩ := H.projectConvex.exists_isOptimal
  have hS1 : H.projectConvex.IsApprox 1 S :=
    ⟨hSopt.nonempty, fun T hT ↦ by simpa using hSopt.le_density T hT⟩
  have hSapprox := H.approx_of_projectConvex_approx (k := 3) (by omega) hmax (by norm_num) hS1
  norm_num at hSapprox
  exact ⟨hmono, hnotConv, hfac, H, H.hasConvexRewards_projectConvex, S, hSapprox⟩

/-- Non-degenerate joint witness for Theorems `thr:card` (`cardSwamp_peeling_isCardApprox`) and
`thr:fair` (`fairSwamp_peeling_isFairApprox`) on a 4-vertex hypergraph (`k = 3`), cardinality
threshold `ℓ = 2`, and a 2-class fairness partition with quotas `(1, 1)`. -/
theorem witness_constrained_card_and_fair :
    ∃ (H : SwampHypergraph (Fin 4) (Fin 2)) (P : FairPartition (Fin 4) (Fin 2)),
      H.HasMaxEdgeSize 3 ∧
      P.totalQuota = 2 ∧
      (∃ S : Finset (Fin 4), H.IsCardApprox 2 (1 / 4) S) ∧
      (∃ S : Finset (Fin 4), H.IsFairApprox P (1 / 8) S) := by
  have hmax : witnessHyp4.HasMaxEdgeSize 3 := ⟨fun e ↦ by fin_cases e <;> decide⟩
  have htot : witnessFairPart4.totalQuota = 2 := by
    rw [FairPartition.totalQuota_eq_sum, Fin.sum_univ_two]
    rfl
  obtain ⟨hne, hcard⟩ := witnessHyp4.cardSwamp_peeling_isCardApprox (k := 3) (ℓ := 2)
    (by omega) hmax (by omega) (by decide)
  obtain ⟨Sfair, hfair⟩ := witnessHyp4.fairSwamp_peeling_isFairApprox witnessFairPart4 (k := 3)
    (by omega) hmax (by omega)
  norm_num at hcard hfair
  exact ⟨witnessHyp4, witnessFairPart4, hmax, htot, ⟨_, hcard⟩, ⟨Sfair, hfair⟩⟩

end Papers.arxiv_2506_12998
