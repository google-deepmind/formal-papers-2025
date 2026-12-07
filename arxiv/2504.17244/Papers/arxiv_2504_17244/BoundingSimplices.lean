module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoang Ly, Emina Soljanin, "Service Rate
   Regions of MDS Codes & Fractional Matchings in Quasi-uniform Hypergraphs", arXiv:2504.17244
   (v2), https://arxiv.org/abs/2504.17244. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_17244.MaximalMatchingSimplex
public import Mathlib.Analysis.Convex.Combination

/-!
# Axes-Intercept Points, Maximal Achievable Simplex, `S_0(n, k)`, and Example 3

This module formalizes Section 3.2 (`Axes-intercept points and the maximal achievable simplex`,
worst-case factor-`k` gap at `S_k(k, k)`,
and `S_0(n, k)`) of Ly and Soljanin (*Service Rate Regions of MDS Codes & Fractional Matchings in
Quasi-uniform Hypergraphs*, `arXiv:2504.17244v2`) under standard Lean axioms.

## Main declarations

- `piSingle_mem_serviceRateRegion_iff_exists_ge`, `coordMaxDemand_mdsInterpMatrix`,
  `axisIntercept_mdsInterpMatrix`: coordinatewise maxima and Proposition 3 axis-intercept formula.
- `maximalAchievableSimplex`, `convex_maximalAchievableSimplex`,
  `maximalAchievableSimplex_subset_serviceRateRegion`,
  `maximalAchievableSimplex_eq_setOf_weighted_sum_le`: inner bounding simplex and hyperplane form.
- `smul_inv_mem_maximalAchievableSimplex_of_mem_maximalMatchingSimplex`,
  `serviceRateRegion_zero_iff`, `serviceRateRegion_kk_eq_unitCube`, `boundingSimplices_kk`,
  `exampleThree_srr_bounds`: factor-`k` scaling, `S_0(n, k)`, `S_k(k, k)` separation, and
  Example 3 (`S_2(4, 2)`).

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2504_17244

open scoped Matrix

local instance instFactPrime7BS : Fact (Nat.Prime 7) := ⟨by decide⟩

/-! ### Axes-intercept points, maximal achievable simplex, `S_0(n, k)`, and Example 3 -/

section MaximalAchievableSimplex

/-- Zeroing all coordinates except `j` preserves service-region membership, giving the direct
equivalence between axis intercepts and coordinatewise maxima. -/
theorem piSingle_mem_serviceRateRegion_iff_exists_ge {F κ ι : Type*} [Field F]
    [Fintype κ] [Fintype ι] [DecidableEq κ] {G : Matrix κ ι F} {μ : ι → ℝ} (j : κ)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    Pi.single j γ ∈ TauCeti.serviceRateRegion G μ ↔
      ∃ d ∈ TauCeti.serviceRateRegion G μ, γ ≤ d j :=
  ⟨fun h ↦ ⟨Pi.single j γ, h, by simp⟩,
    fun ⟨d, hd, hγd⟩ ↦ TauCeti.piSingle_mem_serviceRateRegion_of_mem hd j hγ hγd⟩

private lemma coordMaxDemand_le_of_isFracVertexCover {F : Type*} [Field F] {k n i : ℕ}
    {M : Matrix (Fin k) (Fin (k + n)) F} (hM : IsSystematicMDSMatrix M)
    (hk2 : 2 ≤ k) (hi : i ≤ k) (hk : k ≤ n) (j : Fin k) {y : Fin n ⊕ Fin i → ℝ}
    (hy : (auxInducedRecoveryHypergraph (mdsInterpMatrix M i hi) i hi hk {j}).IsFracVertexCover y)
    (hy0 : ∀ v, 0 ≤ y v) {c : ℝ} (hc : ∑ v : Fin n ⊕ Fin i, y v ≤ c) :
    TauCeti.coordMaxDemand (mdsInterpMatrix M i hi) j ≤ c := by
  obtain ⟨d, hd, hdj⟩ :=
    TauCeti.exists_mem_serviceRateRegion_eval_eq_coordMaxDemand (mdsInterpMatrix M i hi) j
  have hsum := sum_subset_le_auxInducedVertexCoverNumber_of_mem_serviceRateRegion
    hM hk2 hi hk {j} hd
  rw [Finset.sum_singleton, hdj] at hsum
  have hsz : (auxInducedRecoveryHypergraph (mdsInterpMatrix M i hi) i hi hk {j}).vertexCoverSize
      y ≤ c := by
    rw [MultiHypergraph.vertexCoverSize_def]
    exact (Finset.sum_le_univ_sum_of_nonneg hy0).trans hc
  exact hsum.trans ((MultiHypergraph.vertexCoverNumber_le_vertexCoverSize hy).trans hsz)

/-- Exact characterization of `coordMaxDemand` for `G_i(n, k)` when `j.1 < i` and `k ≤ n - 1`. -/
theorem coordMaxDemand_mdsInterpMatrix_of_lt_of_le {F : Type*} [Field F] {k n i : ℕ}
    {M : Matrix (Fin k) (Fin (k + n)) F} (hM : IsSystematicMDSMatrix M)
    (hk2 : 2 ≤ k) (hi : i ≤ k) (hkn : k ≤ n - 1) {j : Fin k} (hj : j.1 < i) :
    TauCeti.coordMaxDemand (mdsInterpMatrix M i hi) j = 1 + ((n - 1 : ℝ) / k) := by
  classical
  have hk : k ≤ n := by omega
  let G := mdsInterpMatrix M i hi
  let sysCol : Fin n := ⟨j.1, lt_of_lt_of_le j.2 hk⟩
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hle : TauCeti.coordMaxDemand G j ≤ 1 + ((n - 1 : ℝ) / k) := by
    let y : Fin n ⊕ Fin i → ℝ := fun v ↦ match v with
      | Sum.inl l => if l = sysCol then 1 else (k : ℝ)⁻¹
      | Sum.inr _ => 0
    have hy0 : ∀ v, 0 ≤ y v := fun v ↦ by
      rcases v with l | _
      · dsimp only [y]; split_ifs <;> positivity
      · exact le_rfl
    refine coordMaxDemand_le_of_isFracVertexCover hM hk2 hi hk j ?_ hy0 ?_
    · rw [MultiHypergraph.isFracVertexCover_iff]
      refine ⟨fun v _ ↦ hy0 v, fun e he ↦ ?_⟩
      have he_j : e.1.1 = j :=
        Finset.mem_singleton.mp (mem_auxInducedRecoveryHypergraph_edges_iff.mp he)
      rw [auxInducedRecoveryHypergraph_inc_of_mem he]
      rcases (isMinimalRecoverySet_mdsInterpMatrix_iff hM hi hk).mp e.2 with
        ⟨hj', hR⟩ | ⟨hnot_sys, hcard⟩
      · rw [auxRecoveryHypergraph_inc_sys G i hi hk (by rw [hR, Finset.card_singleton]) hj']
        have hl_eq : (⟨e.1.1.1, lt_of_lt_of_le (lt_of_lt_of_le hj' hi) hk⟩ : Fin n) = sysCol :=
          Fin.ext (by simpa [sysCol] using congrArg Fin.val he_j)
        have hmem_v : Sum.inl sysCol ∈ ({Sum.inl ⟨e.1.1.1, lt_of_lt_of_le (lt_of_lt_of_le hj' hi)
            hk⟩, Sum.inr ⟨e.1.1.1, hj'⟩} : Finset (Fin n ⊕ Fin i)) := by
          rw [← hl_eq]; exact Finset.mem_insert_self _ _
        calc (1 : ℝ) = y (Sum.inl sysCol) := by simp [y]
          _ ≤ ∑ v ∈ {Sum.inl ⟨e.1.1.1, lt_of_lt_of_le (lt_of_lt_of_le hj' hi) hk⟩,
                Sum.inr ⟨e.1.1.1, hj'⟩}, y v :=
              Finset.single_le_sum (f := y) (fun v _ ↦ hy0 v) hmem_v
      · have hnot : ¬(e.1.2.card = 1 ∧ e.1.1.1 < i) := fun ⟨hc, _⟩ ↦ by omega
        rw [auxRecoveryHypergraph_inc_nonSys G i hi hk hnot, Finset.sum_map]
        have hsys_not : sysCol ∉ e.1.2 := by
          have := hnot_sys (he_j ▸ hj)
          rwa [show (⟨e.1.1.1, lt_of_lt_of_le e.1.1.2 hk⟩ : Fin n) = sysCol from
            Fin.ext (by simpa [sysCol] using congrArg Fin.val he_j)] at this
        have hterm : ∀ l ∈ e.1.2,
            y ((⟨Sum.inl, Sum.inl_injective⟩ : Fin n ↪ Fin n ⊕ Fin i) l) = (k : ℝ)⁻¹ :=
          fun l hl ↦ by
            have hne : l ≠ sysCol := fun h ↦ hsys_not (h ▸ hl)
            dsimp only [y]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard, nsmul_eq_mul,
          mul_inv_cancel₀ hkpos.ne']
    · rw [Fintype.sum_sum_type, Finset.sum_const_zero, add_zero]
      simp only [y]
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
        show (Finset.univ.filter (fun l : Fin n ↦ l = sysCol)) = {sysCol} by ext l; simp,
        Finset.card_singleton, Nat.cast_one, mul_one,
        show (Finset.univ.filter (fun l : Fin n ↦ ¬l = sysCol)) = Finset.univ.erase sysCol by
          ext l; simp,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, div_eq_mul_inv]
  have hge : 1 + ((n - 1 : ℝ) / k) ≤ TauCeti.coordMaxDemand G j := by
    let S := Finset.univ.erase sysCol
    have hScard : S.card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    obtain ⟨w_ns, hw_ns, hrate_ns, hzero_ns, _⟩ :=
      uniform_j_matching_rate hM hk2 hi hk j S (fun _ h ↦ (Finset.mem_erase.mp h).1 rfl) (by omega)
    let e_sys : TauCeti.RecoveryEdge G :=
      ⟨(j, {sysCol}), (isMinimalRecoverySet_mdsInterpMatrix_iff hM hi hk).mpr (Or.inl ⟨hj, rfl⟩)⟩
    let w : TauCeti.RecoveryEdge G → ℝ := fun e ↦ (if e = e_sys then 1 else 0) + w_ns e
    have hw_match : (TauCeti.recoveryHypergraph G).IsFracMatching w := by
      rw [MultiHypergraph.isFracMatching_iff]
      refine ⟨fun e _ ↦ add_nonneg (by split_ifs <;> norm_num)
        (hw_ns.nonneg (TauCeti.mem_recoveryHypergraph_edges G e)), fun l _ ↦ ?_⟩
      simp_rw [w, Finset.sum_add_distrib, Finset.sum_ite_eq']
      by_cases hl : l = sysCol
      · rw [hzero_ns l (fun h ↦ (Finset.mem_erase.mp h).1 hl), add_zero]; split_ifs <;> norm_num
      · have hes_not : e_sys ∉ (TauCeti.recoveryHypergraph G).incEdges l := fun h ↦ by
          rw [MultiHypergraph.mem_incEdges_iff, TauCeti.recoveryHypergraph_inc] at h
          exact hl (Finset.mem_singleton.mp h.2)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hes_not, zero_add]
        exact hw_ns.sum_incEdges_le (Finset.mem_univ l)
    have hd_mem : TauCeti.serviceRateVec G w ∈ TauCeti.serviceRateRegion G (fun _ ↦ 1) :=
      TauCeti.mem_serviceRateRegion_one_iff_exists_isFracMatching.mpr ⟨w, hw_match, rfl⟩
    have hrate : TauCeti.serviceRateVec G w j = 1 + ((n - 1 : ℝ) / k) := by
      rw [TauCeti.serviceRateVec_apply]
      simp_rw [w, Finset.sum_add_distrib, Finset.sum_ite_eq']
      have hes_in : e_sys ∈ @Finset.filter (TauCeti.RecoveryEdge G) (fun e ↦ e.1.1 = j)
          (Classical.decPred _) (TauCeti.recoveryHypergraph G).edges :=
        (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
          ⟨TauCeti.mem_recoveryHypergraph_edges G e_sys, rfl⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hes_in h, ← TauCeti.serviceRateVec_apply, hrate_ns,
        hScard, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    exact hrate.symm.le.trans (TauCeti.le_coordMaxDemand_of_mem_serviceRateRegion hd_mem j)
  exact le_antisymm hle hge

/-- Exact characterization of `coordMaxDemand` for `G_i(n, k)` when `j.1 < i` and `n = k`. -/
theorem coordMaxDemand_mdsInterpMatrix_of_lt_of_eq {F : Type*} [Field F] {k i : ℕ}
    {M : Matrix (Fin k) (Fin (k + k)) F} (hM : IsSystematicMDSMatrix M)
    (hk2 : 2 ≤ k) (hi : i ≤ k) {j : Fin k} (hj : j.1 < i) :
    TauCeti.coordMaxDemand (mdsInterpMatrix M i hi) j = 1 := by
  classical
  let G := mdsInterpMatrix M i hi
  refine le_antisymm ?_ ?_
  · let y : Fin k ⊕ Fin i → ℝ := fun v ↦ if v = Sum.inl j then 1 else 0
    have hy0 : ∀ v, 0 ≤ y v := fun v ↦ by dsimp only [y]; split_ifs <;> norm_num
    refine coordMaxDemand_le_of_isFracVertexCover hM hk2 hi (le_refl k) j ?_ hy0 (by simp [y])
    rw [MultiHypergraph.isFracVertexCover_iff]
    refine ⟨fun v _ ↦ hy0 v, fun e he ↦ ?_⟩
    have he_j : e.1.1 = j :=
      Finset.mem_singleton.mp (mem_auxInducedRecoveryHypergraph_edges_iff.mp he)
    rw [auxInducedRecoveryHypergraph_inc_of_mem he]
    rcases (isMinimalRecoverySet_mdsInterpMatrix_iff hM hi (le_refl k)).mp e.2 with
      ⟨hj', hR⟩ | ⟨hnot_sys, hcard⟩
    · rw [auxRecoveryHypergraph_inc_sys G i hi (le_refl k)
        (by rw [hR, Finset.card_singleton]) hj']
      have hl_eq :
          (⟨e.1.1.1, lt_of_lt_of_le (lt_of_lt_of_le hj' hi) (le_refl k)⟩ : Fin k) = j :=
        Fin.ext (congrArg Fin.val he_j)
      have hmem_v : Sum.inl j ∈ ({Sum.inl ⟨e.1.1.1, lt_of_lt_of_le (lt_of_lt_of_le hj' hi)
          (le_refl k)⟩, Sum.inr ⟨e.1.1.1, hj'⟩} : Finset (Fin k ⊕ Fin i)) := by
        rw [← hl_eq]; exact Finset.mem_insert_self _ _
      calc (1 : ℝ) = y (Sum.inl j) := by simp [y]
        _ ≤ ∑ v ∈ {Sum.inl ⟨e.1.1.1, lt_of_lt_of_le (lt_of_lt_of_le hj' hi) (le_refl k)⟩,
              Sum.inr ⟨e.1.1.1, hj'⟩}, y v :=
            Finset.single_le_sum (f := y) (fun v _ ↦ hy0 v) hmem_v
    · exfalso
      have hnot : j ∉ e.1.2 := by simpa [he_j] using hnot_sys (he_j ▸ hj)
      have hle_c := Finset.card_le_card (Finset.subset_erase.mpr ⟨Finset.subset_univ _, hnot⟩)
      rw [hcard, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        at hle_c
      omega
  · let e_sys : TauCeti.RecoveryEdge G :=
      ⟨(j, {j}),
        (isMinimalRecoverySet_mdsInterpMatrix_iff hM hi (le_refl k)).mpr (Or.inl ⟨hj, rfl⟩)⟩
    let w : TauCeti.RecoveryEdge G → ℝ := fun e ↦ if e = e_sys then 1 else 0
    have hw_match : (TauCeti.recoveryHypergraph G).IsFracMatching w := by
      rw [MultiHypergraph.isFracMatching_iff]
      refine ⟨fun e _ ↦ by dsimp only [w]; split_ifs <;> norm_num, fun l _ ↦ ?_⟩
      rw [MultiHypergraph.incEdges_def]; dsimp only [w]
      rw [Finset.sum_ite_eq']; split_ifs <;> norm_num
    have hd_mem : TauCeti.serviceRateVec G w ∈ TauCeti.serviceRateRegion G (fun _ ↦ 1) :=
      TauCeti.mem_serviceRateRegion_one_iff_exists_isFracMatching.mpr ⟨w, hw_match, rfl⟩
    have hrate : TauCeti.serviceRateVec G w j = 1 := by
      rw [TauCeti.serviceRateVec_apply]; dsimp only [w]; rw [Finset.sum_ite_eq']
      have hes : e_sys ∈ @Finset.filter (TauCeti.RecoveryEdge G) (fun e ↦ e.1.1 = j)
          (Classical.decPred _) (TauCeti.recoveryHypergraph G).edges :=
        (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
          ⟨TauCeti.mem_recoveryHypergraph_edges G e_sys, rfl⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hes h]
    exact hrate.symm.le.trans (TauCeti.le_coordMaxDemand_of_mem_serviceRateRegion hd_mem j)

/-- Exact characterization of `coordMaxDemand` for `G_i(n, k)` when `i ≤ j.1`. -/
theorem coordMaxDemand_mdsInterpMatrix_of_ge {F : Type*} [Field F] {k n i : ℕ}
    {M : Matrix (Fin k) (Fin (k + n)) F} (hM : IsSystematicMDSMatrix M)
    (hk2 : 2 ≤ k) (hi : i ≤ k) (hk : k ≤ n) {j : Fin k} (hj : i ≤ j.1) :
    TauCeti.coordMaxDemand (mdsInterpMatrix M i hi) j = (n : ℝ) / k := by
  classical
  let G := mdsInterpMatrix M i hi
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  refine le_antisymm ?_ ?_
  · let y : Fin n ⊕ Fin i → ℝ := fun v ↦ match v with
      | Sum.inl _ => (k : ℝ)⁻¹
      | Sum.inr _ => 0
    have hy0 : ∀ v, 0 ≤ y v := fun v ↦ by rcases v with _ | _ <;> simp [y]
    refine coordMaxDemand_le_of_isFracVertexCover hM hk2 hi hk j ?_ hy0
      (by rw [Fintype.sum_sum_type]; simp [y, div_eq_mul_inv])
    rw [MultiHypergraph.isFracVertexCover_iff]
    refine ⟨fun v _ ↦ hy0 v, fun e he ↦ ?_⟩
    rw [auxInducedRecoveryHypergraph_inc_of_mem he]
    rcases (isMinimalRecoverySet_mdsInterpMatrix_iff hM hi hk).mp e.2 with
      ⟨hj', _⟩ | ⟨_, hcard⟩
    · have he_j : e.1.1 = j :=
        Finset.mem_singleton.mp (mem_auxInducedRecoveryHypergraph_edges_iff.mp he)
      exfalso; omega
    · have hnot : ¬(e.1.2.card = 1 ∧ e.1.1.1 < i) := fun ⟨hc, _⟩ ↦ by omega
      rw [auxRecoveryHypergraph_inc_nonSys G i hi hk hnot, Finset.sum_map]
      simp [y, hcard, mul_inv_cancel₀ hkpos.ne']
  · obtain ⟨w, hw_ns, hrate_ns, _⟩ := uniform_j_matching_rate hM hk2 hi hk j Finset.univ
      (fun hlt ↦ absurd hlt (Nat.not_lt_of_ge hj)) (by simpa using hk)
    have hd_mem : TauCeti.serviceRateVec G w ∈ TauCeti.serviceRateRegion G (fun _ ↦ 1) :=
      TauCeti.mem_serviceRateRegion_one_iff_exists_isFracMatching.mpr ⟨w, hw_ns, rfl⟩
    rw [Finset.card_univ, Fintype.card_fin] at hrate_ns
    exact hrate_ns.symm.le.trans (TauCeti.le_coordMaxDemand_of_mem_serviceRateRegion hd_mem j)

/-- Unified piecewise formula for `coordMaxDemand` in `S_i(n, k)`. -/
theorem coordMaxDemand_mdsInterpMatrix {F : Type*} [Field F] {k n i : ℕ}
    {M : Matrix (Fin k) (Fin (k + n)) F} (hM : IsSystematicMDSMatrix M)
    (hk2 : 2 ≤ k) (hi : i ≤ k) (hk : k ≤ n) (j : Fin k) :
    TauCeti.coordMaxDemand (mdsInterpMatrix M i hi) j =
      if j.1 < i then (if k ≤ n - 1 then 1 + ((n - 1 : ℝ) / k) else 1)
      else (n : ℝ) / k := by
  by_cases hj : j.1 < i
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h]
    by_cases hkn : k ≤ n - 1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hkn h]
      exact coordMaxDemand_mdsInterpMatrix_of_lt_of_le hM hk2 hi hkn hj
    · have hnk : n = k := by omega
      subst hnk
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkn]
      exact coordMaxDemand_mdsInterpMatrix_of_lt_of_eq hM hk2 hi hj
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj]
    exact coordMaxDemand_mdsInterpMatrix_of_ge hM hk2 hi hk (Nat.le_of_not_lt hj)

/-- Axis-intercept formula for `G_i(n, k)`. -/
theorem axisIntercept_mdsInterpMatrix {F : Type*} [Field F] {k n i : ℕ}
    {M : Matrix (Fin k) (Fin (k + n)) F} (hM : IsSystematicMDSMatrix M)
    (hk2 : 2 ≤ k) (hi : i ≤ k) (hk : k ≤ n) (j : Fin k) :
    TauCeti.axisIntercept (mdsInterpMatrix M i hi) j =
      if j.1 < i then (if k ≤ n - 1 then 1 + ((n - 1 : ℝ) / k) else 1)
      else (n : ℝ) / k := by
  rw [TauCeti.axisIntercept_eq_coordMaxDemand]
  exact coordMaxDemand_mdsInterpMatrix hM hk2 hi hk j

/-- The maximal achievable simplex `conv({0} ∪ {coordMaxDemand G j • e_j | j})`. -/
noncomputable def maximalAchievableSimplex {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) : Set (Fin k → ℝ) :=
  convexHull ℝ (insert 0 (Set.range fun j : Fin k ↦ Pi.single j (TauCeti.coordMaxDemand G j)))

/-- Definitional unfolding of `maximalAchievableSimplex`. -/
lemma maximalAchievableSimplex_def {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) :
    maximalAchievableSimplex G =
      convexHull ℝ
        (insert 0 (Set.range fun j : Fin k ↦ Pi.single j (TauCeti.coordMaxDemand G j))) := rfl

/-- `0` lies in `maximalAchievableSimplex G`. -/
@[simp]
lemma zero_mem_maximalAchievableSimplex {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) : (0 : Fin k → ℝ) ∈ maximalAchievableSimplex G :=
  subset_convexHull ℝ _ (Set.mem_insert _ _)

/-- Every axis intercept `Pi.single j (coordMaxDemand G j)` lies in
`maximalAchievableSimplex G`. -/
@[simp]
lemma piSingle_coordMaxDemand_mem_maximalAchievableSimplex {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (j : Fin k) :
    Pi.single j (TauCeti.coordMaxDemand G j) ∈ maximalAchievableSimplex G :=
  subset_convexHull ℝ _ (Set.mem_insert_of_mem _ ⟨j, rfl⟩)

/-- `maximalAchievableSimplex G` is convex over `ℝ`. -/
theorem convex_maximalAchievableSimplex {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) : Convex ℝ (maximalAchievableSimplex G) :=
  convex_convexHull ℝ _

/-- Inner simplex inclusion: `maximalAchievableSimplex G ⊆ TauCeti.serviceRateRegion G (fun _ ↦ 1)`.
-/
theorem maximalAchievableSimplex_subset_serviceRateRegion {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) :
    maximalAchievableSimplex G ⊆ TauCeti.serviceRateRegion G (fun _ ↦ 1) := by
  rw [maximalAchievableSimplex_def]
  refine convexHull_min ?_ (TauCeti.convex_serviceRateRegion G (fun _ ↦ 1))
  rintro d (rfl | ⟨j, rfl⟩)
  · exact TauCeti.zero_mem_serviceRateRegion G fun _ ↦ zero_le_one
  · exact TauCeti.piSingle_coordMaxDemand_mem_serviceRateRegion G j

private lemma convexHull_piSingle_eq_setOf_weighted_sum_le {k : ℕ} {c : Fin k → ℝ}
    (hc : ∀ j, 0 < c j) :
    convexHull ℝ (insert 0 (Set.range fun j : Fin k ↦ Pi.single j (c j))) =
      {d : Fin k → ℝ | (∀ j, 0 ≤ d j) ∧ ∑ j : Fin k, d j / c j ≤ 1} := by
  refine Set.Subset.antisymm (convexHull_min ?_ ?_) ?_
  · rintro d (rfl | ⟨j, rfl⟩)
    · exact ⟨fun _ ↦ le_rfl, by simp⟩
    · refine ⟨fun l ↦ ?_, ?_⟩
      · dsimp only
        by_cases hlj : l = j
        · subst hlj; simp [(hc l).le]
        · simp [Pi.single_eq_of_ne hlj]
      · rw [Finset.sum_eq_single j (fun l _ hlj ↦ by simp [Pi.single_eq_of_ne hlj]) (by simp)]
        simp [div_self (hc j).ne']
  · rintro d₁ hd₁ d₂ hd₂ a b ha hb hab
    refine ⟨fun j ↦ add_nonneg (mul_nonneg ha (hd₁.1 j)) (mul_nonneg hb (hd₂.1 j)), ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_div, mul_div_assoc,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    calc a * ∑ j : Fin k, d₁ j / c j + b * ∑ j : Fin k, d₂ j / c j
        ≤ a * 1 + b * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hd₁.2 ha) (mul_le_mul_of_nonneg_left hd₂.2 hb)
      _ = 1 := by rw [mul_one, mul_one, hab]
  · intro d hd
    let w : Option (Fin k) → ℝ | none => 1 - ∑ j : Fin k, d j / c j | some j => d j / c j
    let z : Option (Fin k) → (Fin k → ℝ) | none => 0 | some j => Pi.single j (c j)
    refine mem_convexHull_of_exists_fintype w z ?_ ?_ ?_ ?_
    · rintro (_ | j)
      · exact sub_nonneg.mpr hd.2
      · exact div_nonneg (hd.1 j) (hc j).le
    · rw [Fintype.sum_option]; simp [w]
    · rintro (_ | j)
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ ⟨j, rfl⟩
    · rw [Fintype.sum_option]; ext l
      simp only [z, w, smul_zero, zero_add, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single l (fun j _ hjl ↦ by simp [Pi.single_eq_of_ne (Ne.symm hjl)])
        (by simp)]
      simp [div_mul_cancel₀ _ (hc l).ne']

/-- Explicit weighted-hyperplane characterization of `maximalAchievableSimplex` for `G_i(n, k)`.
-/
theorem maximalAchievableSimplex_eq_setOf_weighted_sum_le {F : Type*} [Field F] {k n i : ℕ}
    {M : Matrix (Fin k) (Fin (k + n)) F} (hM : IsSystematicMDSMatrix M)
    (hk2 : 2 ≤ k) (hi : i ≤ k) (hk : k ≤ n) :
    maximalAchievableSimplex (mdsInterpMatrix M i hi) =
      {d : Fin k → ℝ | (∀ j, 0 ≤ d j) ∧
        ∑ j : Fin k, d j / TauCeti.coordMaxDemand (mdsInterpMatrix M i hi) j ≤ 1} := by
  refine convexHull_piSingle_eq_setOf_weighted_sum_le fun j ↦ ?_
  rw [coordMaxDemand_mdsInterpMatrix hM hk2 hi hk j]
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ n))
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  split_ifs
  · linarith [div_nonneg hn1 hkpos.le]
  · exact zero_lt_one
  · exact div_pos hnpos hkpos

/-- Every vector in `maximalMatchingSimplex k n i` scales by `(k : ℝ)⁻¹` into
`maximalAchievableSimplex (mdsInterpMatrix M i hi)`, reflecting the general factor-of-`k` gap. -/
theorem smul_inv_mem_maximalAchievableSimplex_of_mem_maximalMatchingSimplex {F : Type*} [Field F]
    {k n i : ℕ} {M : Matrix (Fin k) (Fin (k + n)) F} (hM : IsSystematicMDSMatrix M)
    (hk2 : 2 ≤ k) (hi : i ≤ k) (hk : k ≤ n) {d : Fin k → ℝ}
    (hd : d ∈ maximalMatchingSimplex k n i) :
    (k : ℝ)⁻¹ • d ∈ maximalAchievableSimplex (mdsInterpMatrix M i hi) := by
  rw [maximalAchievableSimplex_eq_setOf_weighted_sum_le hM hk2 hi hk]
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hcast_i : ((n - i : ℕ) : ℝ) = (n : ℝ) - i := Nat.cast_sub (hi.trans hk)
  have hbound_pos : 0 < maximalMatchingBound k n i := by
    by_cases hle : k ≤ n - i
    · rw [maximalMatchingBound_of_le hle]
      have hdiv : 1 ≤ ((n - i : ℝ) / k) := by rw [one_le_div hkpos, ← hcast_i]; exact_mod_cast hle
      linarith [show (0 : ℝ) ≤ i by positivity]
    · rw [maximalMatchingBound_of_lt (Nat.lt_of_not_ge hle)]
      exact Nat.cast_pos.mpr (by omega)
  have hmb_le_n : maximalMatchingBound k n i ≤ n := by
    have hdiv_le : (n - i : ℝ) / k ≤ n - i :=
      div_le_self (sub_nonneg.mpr (Nat.cast_le.mpr (hi.trans hk)))
        (by exact_mod_cast (by omega : 1 ≤ k))
    by_cases hle : k ≤ n - i
    · rw [maximalMatchingBound_of_le hle]; linarith
    · rw [maximalMatchingBound_of_lt (Nat.lt_of_not_ge hle)]; exact Nat.cast_le.mpr (hi.trans hk)
  have hle_mul : ∀ j : Fin k,
      maximalMatchingBound k n i ≤ (k : ℝ) * TauCeti.coordMaxDemand (mdsInterpMatrix M i hi) j := by
    intro j; rw [coordMaxDemand_mdsInterpMatrix hM hk2 hi hk j]
    by_cases hj : j.1 < i
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h]
      by_cases hkn : k ≤ n - 1
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hkn h, mul_add, mul_one,
          mul_div_cancel₀ _ hkpos.ne']
        have hk2R : (2 : ℝ) ≤ k := by exact_mod_cast hk2
        linarith
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkn, mul_one,
          maximalMatchingBound_of_lt (by omega)]
        exact Nat.cast_le.mpr hi
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj, mul_div_cancel₀ _ hkpos.ne']
      exact hmb_le_n
  refine ⟨fun j ↦ mul_nonneg (inv_nonneg.mpr hkpos.le) (hd.1 j), ?_⟩
  calc ∑ j : Fin k, ((k : ℝ)⁻¹ * d j) / TauCeti.coordMaxDemand (mdsInterpMatrix M i hi) j
      = ∑ j : Fin k, d j / ((k : ℝ) * TauCeti.coordMaxDemand (mdsInterpMatrix M i hi) j) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [inv_mul_eq_div, div_div]
    _ ≤ ∑ j : Fin k, d j / maximalMatchingBound k n i :=
        Finset.sum_le_sum fun j _ ↦ div_le_div_of_nonneg_left (hd.1 j) hbound_pos (hle_mul j)
    _ = (∑ j : Fin k, d j) / maximalMatchingBound k n i := (Finset.sum_div _ _ _).symm
    _ ≤ 1 := (div_le_one hbound_pos).mpr hd.2

/-- Exact characterization of the non-systematic service rate region `S_0(n, k)` as the simplex
`{d ≥ 0 | ∑ d ≤ n / k}`. -/
theorem serviceRateRegion_zero_iff {F : Type*} [Field F] {k n : ℕ}
    {M : Matrix (Fin k) (Fin (k + n)) F} (hM : IsSystematicMDSMatrix M)
    (hk2 : 2 ≤ k) (hk : k ≤ n) {d : Fin k → ℝ} :
    d ∈ TauCeti.serviceRateRegion (mdsInterpMatrix M 0 (Nat.zero_le k)) (fun _ ↦ 1) ↔
      (∀ j, 0 ≤ d j) ∧ ∑ j : Fin k, d j ≤ (n : ℝ) / k := by
  constructor
  · intro hd
    have hd_sub := serviceRateRegion_subset_maximalMatchingSimplex hM hk2 (Nat.zero_le k) hk hd
    rw [mem_maximalMatchingSimplex_iff, maximalMatchingBound_of_le (by omega)] at hd_sub
    simpa using hd_sub
  · rintro ⟨hd0, hdsum⟩
    apply maximalAchievableSimplex_subset_serviceRateRegion (mdsInterpMatrix M 0 (Nat.zero_le k))
    rw [maximalAchievableSimplex_eq_setOf_weighted_sum_le hM hk2 (Nat.zero_le k) hk]
    refine ⟨hd0, ?_⟩
    have hcoord : ∀ j : Fin k,
        TauCeti.coordMaxDemand (mdsInterpMatrix M 0 (Nat.zero_le k)) j = (n : ℝ) / k :=
      fun j ↦ coordMaxDemand_mdsInterpMatrix_of_ge hM hk2 (Nat.zero_le k) hk (Nat.zero_le j.1)
    simp_rw [hcoord, ← Finset.sum_div]
    exact (div_le_one (div_pos (Nat.cast_pos.mpr (by omega))
      (Nat.cast_pos.mpr (by omega)))).mpr hdsum

/-- Exact characterization of `S_k(k, k)` as the unit cube `[0, 1]^k`. -/
theorem serviceRateRegion_kk_eq_unitCube {F : Type*} [Field F] {k : ℕ}
    {M : Matrix (Fin k) (Fin (k + k)) F} (hM : IsSystematicMDSMatrix M) (hk2 : 2 ≤ k) :
    TauCeti.serviceRateRegion (mdsInterpMatrix M k (le_refl k)) (fun _ ↦ 1) =
      {d : Fin k → ℝ | ∀ j, 0 ≤ d j ∧ d j ≤ 1} := by
  classical
  let Gk := mdsInterpMatrix M k (le_refl k)
  ext d; constructor
  · intro hd j
    refine ⟨TauCeti.nonneg_of_mem_serviceRateRegion hd j, ?_⟩
    have hle := TauCeti.le_coordMaxDemand_of_mem_serviceRateRegion hd j
    rwa [coordMaxDemand_mdsInterpMatrix_of_lt_of_eq hM hk2 (le_refl k) j.isLt] at hle
  · intro hd
    let w : TauCeti.RecoveryEdge Gk → ℝ := fun e ↦ if e.1.2 = {e.1.1} then d e.1.1 else 0
    let eOf : Fin k → TauCeti.RecoveryEdge Gk := fun j ↦
      ⟨(j, {j}), (isMinimalRecoverySet_mdsInterpMatrix_iff hM (le_refl k) (le_refl k)).mpr
        (Or.inl ⟨j.isLt, rfl⟩)⟩
    have hw_eOf : ∀ j, w (eOf j) = d j := fun j ↦ by simp [w, eOf]
    have hw_match : (TauCeti.recoveryHypergraph Gk).IsFracMatching w := by
      rw [MultiHypergraph.isFracMatching_iff]
      refine ⟨fun e _ ↦ by
        dsimp only [w]; split_ifs
        · exact (hd e.1.1).1
        · exact le_rfl, fun l _ ↦ ?_⟩
      have hl : eOf l ∈ (TauCeti.recoveryHypergraph Gk).incEdges l :=
        MultiHypergraph.mem_incEdges_iff.mpr
          ⟨TauCeti.mem_recoveryHypergraph_edges Gk _, Finset.mem_singleton_self l⟩
      rw [Finset.sum_eq_single (eOf l) (fun e he hne ↦ by
        dsimp only [w]; rw [ite_eq_right_iff]; intro hR
        rw [MultiHypergraph.mem_incEdges_iff, TauCeti.recoveryHypergraph_inc, hR,
          Finset.mem_singleton] at he
        exact absurd (Subtype.ext (Prod.ext he.2.symm (by rw [hR, he.2]))) hne)
        (fun h ↦ absurd hl h), hw_eOf]
      exact (hd l).2
    refine TauCeti.mem_serviceRateRegion_one_iff_exists_isFracMatching.mpr ⟨w, hw_match, ?_⟩
    ext j; rw [TauCeti.serviceRateVec_apply]
    have hj_mem : eOf j ∈ @Finset.filter (TauCeti.RecoveryEdge Gk) (fun e ↦ e.1.1 = j)
        (Classical.decPred _) (TauCeti.recoveryHypergraph Gk).edges :=
      (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
        ⟨TauCeti.mem_recoveryHypergraph_edges Gk _, rfl⟩
    rw [Finset.sum_eq_single (eOf j) (fun e he hne ↦ by
      dsimp only [w]; rw [ite_eq_right_iff]; intro hR
      have hj' := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp he).2
      exact absurd (Subtype.ext (Prod.ext hj' (by rw [hR, hj']))) hne)
      (fun h ↦ absurd hj_mem h), hw_eOf]

/-- Worst-case ratio of `k` between the two bounding simplices at `S_k(k, k)`: the outer simplex
has sum-rate bound `k` (attained inside `S_k(k, k)` at `(1, ..., 1)`), while the inner simplex
has sum-rate bound `1`. -/
theorem boundingSimplices_kk {F : Type*} [Field F] {k : ℕ}
    {M : Matrix (Fin k) (Fin (k + k)) F} (hM : IsSystematicMDSMatrix M) (hk2 : 2 ≤ k) :
    let Gk := mdsInterpMatrix M k (le_refl k)
    maximalMatchingBound k k k = k ∧
      maximalMatchingSimplex k k k = {d : Fin k → ℝ | (∀ j, 0 ≤ d j) ∧ ∑ j : Fin k, d j ≤ k} ∧
      (∀ j : Fin k, TauCeti.coordMaxDemand Gk j = 1) ∧
      maximalAchievableSimplex Gk = {d : Fin k → ℝ | (∀ j, 0 ≤ d j) ∧ ∑ j : Fin k, d j ≤ 1} ∧
      (fun _ : Fin k ↦ (1 : ℝ)) ∈ TauCeti.serviceRateRegion Gk (fun _ ↦ 1) ∧
      (fun _ : Fin k ↦ (1 : ℝ)) ∈ maximalMatchingSimplex k k k ∧
      (fun _ : Fin k ↦ (1 : ℝ)) ∉ maximalAchievableSimplex Gk := by
  dsimp only
  let Gk := mdsInterpMatrix M k (le_refl k)
  have hbound : maximalMatchingBound k k k = k := by rw [maximalMatchingBound_of_lt (by omega)]
  have hms : maximalMatchingSimplex k k k =
      {d : Fin k → ℝ | (∀ j, 0 ≤ d j) ∧ ∑ j : Fin k, d j ≤ k} := by
    ext d; simp [hbound]
  have hcoord : ∀ j : Fin k, TauCeti.coordMaxDemand Gk j = 1 := fun j ↦
    coordMaxDemand_mdsInterpMatrix_of_lt_of_eq hM hk2 (le_refl k) j.isLt
  have hmas : maximalAchievableSimplex Gk =
      {d : Fin k → ℝ | (∀ j, 0 ≤ d j) ∧ ∑ j : Fin k, d j ≤ 1} := by
    rw [maximalAchievableSimplex_eq_setOf_weighted_sum_le hM hk2 (le_refl k) (le_refl k)]
    dsimp only [Gk] at hcoord
    ext d; simp_rw [hcoord, div_one]
  have hones_mem : (fun _ : Fin k ↦ (1 : ℝ)) ∈ TauCeti.serviceRateRegion Gk (fun _ ↦ 1) := by
    rw [serviceRateRegion_kk_eq_unitCube hM hk2]; exact fun _ ↦ ⟨zero_le_one, le_rfl⟩
  have hones_ms : (fun _ : Fin k ↦ (1 : ℝ)) ∈ maximalMatchingSimplex k k k := by
    rw [hms]; exact ⟨fun _ ↦ zero_le_one, by simp⟩
  have hones_not_mas : (fun _ : Fin k ↦ (1 : ℝ)) ∉ maximalAchievableSimplex Gk := by
    rw [hmas]; intro ⟨_, hsum⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hsum
    have hk2R : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    linarith
  exact ⟨hbound, hms, hcoord, hmas, hones_mem, hones_ms, hones_not_mas⟩

/-- Concrete service-rate region and bounding-simplex separation on `S_2(4, 2)` over `ZMod 7`:
both axis intercepts equal `5 / 2`, the maximal matching bound equals `3`, `![3 / 2, 3 / 2]` lies
on the boundary of the maximal matching simplex and inside `S_2(4, 2)` (outside the maximal
achievable simplex), and `![3, 0]` lies in the maximal matching simplex and outside `S_2(4, 2)`.
-/
theorem exampleThree_srr_bounds :
    let G := mdsInterpMatrix zmodSevenSysMDSMatrix 2 (le_refl 2)
    (∀ j : Fin 2, TauCeti.axisIntercept G j = 5 / 2 ∧ TauCeti.coordMaxDemand G j = 5 / 2) ∧
      maximalMatchingBound 2 4 2 = 3 ∧
      (![3 / 2, 3 / 2] : Fin 2 → ℝ) ∈ maximalMatchingSimplex 2 4 2 ∧
      ∑ j : Fin 2, (![3 / 2, 3 / 2] : Fin 2 → ℝ) j = maximalMatchingBound 2 4 2 ∧
      (![3 / 2, 3 / 2] : Fin 2 → ℝ) ∈ frontier (maximalMatchingSimplex 2 4 2) ∧
      (![3 / 2, 3 / 2] : Fin 2 → ℝ) ∈ TauCeti.serviceRateRegion G (fun _ ↦ 1) ∧
      (![3 / 2, 3 / 2] : Fin 2 → ℝ) ∉ maximalAchievableSimplex G ∧
      (![3, 0] : Fin 2 → ℝ) ∈ maximalMatchingSimplex 2 4 2 ∧
      (![3, 0] : Fin 2 → ℝ) ∉ TauCeti.serviceRateRegion G (fun _ ↦ 1) := by
  classical
  dsimp only
  have hM := isSystematicMDSMatrix_zmodSevenSysMDSMatrix
  let G := mdsInterpMatrix zmodSevenSysMDSMatrix 2 (le_refl 2)
  have hinter : ∀ j : Fin 2,
      TauCeti.axisIntercept G j = 5 / 2 ∧ TauCeti.coordMaxDemand G j = 5 / 2 := fun j ↦ by
    have hc : TauCeti.coordMaxDemand G j = 5 / 2 := by
      rw [coordMaxDemand_mdsInterpMatrix_of_lt_of_le hM (by decide) (le_refl 2) (by decide) j.isLt]
      norm_num
    exact ⟨(TauCeti.axisIntercept_eq_coordMaxDemand G j).trans hc, hc⟩
  have hbound : maximalMatchingBound 2 4 2 = 3 := by
    rw [maximalMatchingBound_of_le (by decide)]; norm_num
  have hmem_ms_half : (![3 / 2, 3 / 2] : Fin 2 → ℝ) ∈ maximalMatchingSimplex 2 4 2 := by
    rw [mem_maximalMatchingSimplex_iff, hbound]
    exact ⟨fun j ↦ by fin_cases j <;> norm_num, by norm_num [Fin.sum_univ_two]⟩
  have hsum_half : ∑ j : Fin 2, (![3 / 2, 3 / 2] : Fin 2 → ℝ) j = maximalMatchingBound 2 4 2 := by
    rw [hbound, Fin.sum_univ_two]; norm_num
  have hfront_half : (![3 / 2, 3 / 2] : Fin 2 → ℝ) ∈ frontier (maximalMatchingSimplex 2 4 2) := by
    have hclosed : IsClosed (maximalMatchingSimplex 2 4 2) := by
      have h1 : IsClosed {d : Fin 2 → ℝ | ∀ j, 0 ≤ d j} := by
        rw [show {d : Fin 2 → ℝ | ∀ j, 0 ≤ d j} = ⋂ j : Fin 2, {d | 0 ≤ d j} by ext; simp]
        exact isClosed_iInter fun j ↦ isClosed_le continuous_const (continuous_apply j)
      have h2 : IsClosed {d : Fin 2 → ℝ | ∑ j : Fin 2, d j ≤ maximalMatchingBound 2 4 2} :=
        isClosed_le (continuous_finsetSum _ fun j _ ↦ continuous_apply j) continuous_const
      exact h1.inter h2
    refine ⟨by rwa [hclosed.closure_eq], fun hint ↦ ?_⟩
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
    let d' : Fin 2 → ℝ := ![3 / 2 + r / 2, 3 / 2]
    have hdist : dist d' (![3 / 2, 3 / 2] : Fin 2 → ℝ) < r := by
      rw [dist_pi_lt_iff hr]; intro j; fin_cases j
      · have hsub : d' 0 - 3 / 2 = r / 2 := by dsimp [d']; ring
        rw [Real.dist_eq]; change |d' 0 - 3 / 2| < r
        rw [hsub, abs_of_pos (half_pos hr)]; exact half_lt_self hr
      · simpa [d'] using hr
    have hd'_mem := hball hdist
    rw [mem_maximalMatchingSimplex_iff, hbound, Fin.sum_univ_two] at hd'_mem
    dsimp [d'] at hd'_mem; linarith
  let mkE := fun (j : Fin 2) (R : Finset (Fin 4))
      (h : (j.1 < 2 ∧ R = {⟨j.1, lt_of_lt_of_le j.2 (by decide)⟩}) ∨
        ((j.1 < 2 → ⟨j.1, lt_of_lt_of_le j.2 (by decide)⟩ ∉ R) ∧ R.card = 2)) =>
    (⟨(j, R), (isMinimalRecoverySet_mdsInterpMatrix_iff hM (le_refl 2) (by decide)).mpr h⟩ :
      TauCeti.RecoveryEdge G)
  let e0 := mkE 0 {0} (Or.inl ⟨by decide, rfl⟩)
  let e1 := mkE 1 {1} (Or.inl ⟨by decide, rfl⟩)
  let e2 := mkE 0 {2, 3} (Or.inr ⟨by decide, by decide⟩)
  let e3 := mkE 1 {2, 3} (Or.inr ⟨by decide, by decide⟩)
  let w : TauCeti.RecoveryEdge G → ℝ := fun e ↦
    (if e = e0 then 1 else 0) + (if e = e1 then 1 else 0) +
      (if e = e2 then 1 / 2 else 0) + (if e = e3 then 1 / 2 else 0)
  have hterm : ∀ (P : TauCeti.RecoveryEdge G → Prop) [DecidablePred P]
      (a : TauCeti.RecoveryEdge G) (r : ℝ),
      ∑ e ∈ (TauCeti.recoveryHypergraph G).edges.filter P, (if e = a then r else 0) =
        if P a then r else 0 := fun P _ a r ↦ by
    rw [Finset.sum_ite_eq']; by_cases hPa : P a <;> simp [hPa]
  have hw_match : (TauCeti.recoveryHypergraph G).IsFracMatching w := by
    rw [MultiHypergraph.isFracMatching_iff]
    refine ⟨fun e _ ↦ by dsimp only [w]; repeat' first | apply add_nonneg | split_ifs | norm_num,
      fun l _ ↦ ?_⟩
    rw [show (TauCeti.recoveryHypergraph G).incEdges l =
      (TauCeti.recoveryHypergraph G).edges.filter (fun e ↦ l ∈ e.1.2) by ext e; simp]
    simp only [w, Finset.sum_add_distrib, hterm]
    fin_cases l <;> simp [e0, e1, e2, e3, mkE] <;> norm_num
  have hsr : TauCeti.serviceRateVec G w = ![3 / 2, 3 / 2] := by
    ext j; rw [TauCeti.serviceRateVec_apply]
    have hfilt : @Finset.filter (TauCeti.RecoveryEdge G) (fun e ↦ e.1.1 = j) (Classical.decPred _)
        (TauCeti.recoveryHypergraph G).edges =
        (TauCeti.recoveryHypergraph G).edges.filter (fun e ↦ e.1.1 = j) := by congr!
    rw [hfilt]; simp only [w, Finset.sum_add_distrib, hterm]
    fin_cases j <;> simp [e0, e1, e2, e3, mkE] <;> norm_num
  have hmem_srr_half : (![3 / 2, 3 / 2] : Fin 2 → ℝ) ∈ TauCeti.serviceRateRegion G (fun _ ↦ 1) :=
    TauCeti.mem_serviceRateRegion_one_iff_exists_isFracMatching.mpr ⟨w, hw_match, hsr⟩
  have hnot_mas_half : (![3 / 2, 3 / 2] : Fin 2 → ℝ) ∉ maximalAchievableSimplex G := by
    rw [maximalAchievableSimplex_eq_setOf_weighted_sum_le hM (by decide) (le_refl 2) (by decide)]
    intro ⟨_, hsum⟩; rw [Fin.sum_univ_two] at hsum
    rw [(hinter 0).2, (hinter 1).2] at hsum; norm_num at hsum
  have hmem_ms_30 : (![3, 0] : Fin 2 → ℝ) ∈ maximalMatchingSimplex 2 4 2 := by
    rw [mem_maximalMatchingSimplex_iff, hbound]
    exact ⟨fun j ↦ by fin_cases j <;> norm_num, by norm_num [Fin.sum_univ_two]⟩
  have hnot_srr_30 : (![3, 0] : Fin 2 → ℝ) ∉ TauCeti.serviceRateRegion G (fun _ ↦ 1) := by
    intro hd
    have hle := TauCeti.le_coordMaxDemand_of_mem_serviceRateRegion hd 0
    rw [(hinter 0).2] at hle; norm_num at hle
  exact ⟨hinter, hbound, hmem_ms_half, hsum_half, hfront_half, hmem_srr_half, hnot_mas_half,
    hmem_ms_30, hnot_srr_30⟩

end MaximalAchievableSimplex

end Papers.arxiv_2504_17244
