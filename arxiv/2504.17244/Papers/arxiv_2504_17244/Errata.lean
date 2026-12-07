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

public import Papers.arxiv_2504_17244.Defs

/-!
# Compiled-Source Discrepancies and Sharp Repairs

This module formalizes three mathematical discrepancies observed in the compiled source
`SRR_of_MDS_T-IT_revision1.tex` (`arXiv:2504.17244v2`), together
with explicit counterexamples built on genuine systematic MDS generator matrices over finite prime
fields and sharp repaired statements.

1. **Section 6.1 (`\label{eq:lambdaRemain:define}`, L1017–1025) and Theorem 3
   (`\label{theo:FWMatching}`, L1028–1030):**
   Expanding the preceding display (L1010–1015) gives the right-hand side `n + i_A (k - 1)`
   (later used at L1275), whereas `\label{eq:lambdaRemain:define}` writes `n + k - i_A`.
   - *Necessity counterexample (`k = 3, i = 2, n = 5` over `ZMod 11`, `q = 11 ≥ 9`)*:
     `λ = (3/2, 3/2, 0) ∈ S_2(5, 3)` with `A = {0, 1}`, `i_A = 2` has left-hand side
     `9 > 6 = n + k - i_A`, while matching `n + i_A (k - 1) = 9`.
   - *Sufficiency counterexample (`k = 2, i = 1, n = 3` over `ZMod 7`, `q = 7 ≥ 6`)*:
     `λ = (1/2, 9/4)` satisfies the literal bound at `A = ∅` (`5 ≤ 3 + 2 - 0 = 5`), yet
     `λ ∉ S_1(3, 2)` (rejected by the repaired bound `3 + 0 · 1 = 3 < 5` and
     `λ_0 + λ_1 = 11/4 > 2`).
   - *Sharp repair*: `sharp_capacity_bound_mdsInterpMatrix` establishes the bound with right-hand
     side `n + |A| (k - 1)` for all `A ⊆ Fin i` and all `λ ∈ S_i(n, k)`.

2. **Section 4, Theorem 1 (`\label{theo:polytopeInclusion}`, L769–777):**
   The strict inclusion `S_0 ⊊ S_1` does not hold when `n = k`.
   - *General equality (`n = k`, `i = 0`)*: for any `k ≥ 1` and any systematic MDS matrix,
     `S_0(k, k) = S_1(k, k) = {d ≥ 0 | ∑ j, d j ≤ 1}`.
   - *Concrete `[4, 2]` witness over `ZMod 5` (`k = 2, n = 2, q = 5 ≥ 5`)*: explicit systematic
     MDS matrix with `S_0(2, 2) = S_1(2, 2)`.
   - *Sharp repair*: `mdsInterpMatrix_serviceRateRegion_subset_succ` proves `S_i ⊆ S_{i+1}` for
     all `i + 1 ≤ k ≤ n`, and `mdsInterpMatrix_serviceRateRegion_ssubset_succ_iff` proves
     `S_i(n, k) ⊂ S_{i+1}(n, k) ↔ k < n ∨ 1 ≤ i` for `2 ≤ k ≤ n` and `i + 1 ≤ k`.

3. **Section 6.4, Case 2 convex-combination step of Theorem 6 (L1596–1615):**
   Theorem 6 itself holds, while the intermediate claim in its Case 2 proof—that every tight
   Case-2 point `λ` is a convex combination of servable endpoints `λ_A` (satisfying L1599–1600)
   and `λ_B` (satisfying L1606–1607)—does not hold in general.
   - *Concrete counterexample (`k = 4, i = 4, n = 7` over `ZMod 13`, `q = 13 ≥ 12`)*:
     `λ = (9/4, 9/10, 1/20, 1/20)` satisfies all Case-2 hypotheses and lies in `S_4(7, 4)` via an
     explicit 10-edge fractional matching, yet admits no such convex decomposition because algebra
     forces `λ_B = (2, 9/5, 1/10, 1/10)`, which violates the `{0, 1}` capacity bound
     `4 (d_0 + d_1) + d_2 + d_3 ≤ 13`.
   - *Sharp repair*: `erratum3_repaired_two_point_necessary_cond` shows that any servable such
     decomposition forces `λ_B b ≤ 1` for all `b ∉ A`, hence `(|B| - 1) λ_b ≤ ∑_{m ∈ B} λ_m`.

## Main declarations

- `sharp_capacity_bound_mdsInterpMatrix`, `erratum1_necessity_counterexample`,
  `erratum1_sufficiency_counterexample`: Erratum 1 sharp capacity bound and counterexamples.
- `srr_zero_eq_simplex_of_eq`, `srr_one_eq_simplex_of_eq`, `srr_zero_eq_srr_one_of_eq`,
  `erratum2_zmod5_counterexample`, `mdsInterpMatrix_serviceRateRegion_subset_succ`,
  `mdsInterpMatrix_serviceRateRegion_ssubset_succ_iff`: Erratum 2 equality and exact strictness
  characterization.
- `erratum3_mem_serviceRateRegion`, `erratum3_sharp_capacity_obstruction`,
  `erratum3_not_exists_convex_comb`, `erratum3_zmod13_counterexample`,
  `erratum3_repaired_two_point_necessary_cond`: Erratum 3 counterexample, impossibility of the
  two-point convex decomposition, and sharp necessary obstruction.
-/

@[expose] public section

namespace Papers.arxiv_2504_17244

open scoped Matrix

/-! ### Private fractional-matching, sum-partition, and edge helpers -/

section Helpers

private lemma mem_serviceRateRegion_of_edges {F α : Type*} [Field F] [Fintype α] {k n : ℕ}
    {G : Matrix (Fin k) (Fin n) F} (es : α → TauCeti.RecoveryEdge G)
    (c : α → ℝ) (hc : ∀ t, 0 ≤ c t) {d : Fin k → ℝ}
    (hd : ∀ j : Fin k, (∑ t : α, if (es t).1.1 = j then c t else 0) = d j)
    (hcap : ∀ l : Fin n, (∑ t : α, if l ∈ (es t).1.2 then c t else 0) ≤ 1) :
    d ∈ TauCeti.serviceRateRegion G (fun _ ↦ 1) := by
  classical
  let w : TauCeti.RecoveryEdge G → ℝ := fun e ↦ ∑ t : α, if e = es t then c t else 0
  have hsum_filter : ∀ (P : TauCeti.RecoveryEdge G → Prop) [DecidablePred P],
      ∑ e ∈ @Finset.filter (TauCeti.RecoveryEdge G) P (Classical.decPred _)
          (TauCeti.recoveryHypergraph G).edges, w e =
        ∑ t : α, if P (es t) then c t else 0 := by
    intro P _
    have hfilt : @Finset.filter (TauCeti.RecoveryEdge G) P (Classical.decPred _)
          (TauCeti.recoveryHypergraph G).edges =
        (TauCeti.recoveryHypergraph G).edges.filter P := by congr!
    rw [hfilt]
    simp only [w]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.sum_ite_eq']
    by_cases hPt : P (es t)
    · simp [hPt]
    · simp [hPt]
  refine ⟨w, fun e ↦ Finset.sum_nonneg fun t _ ↦ ?_, ?_, fun l ↦ ?_⟩
  · split_ifs
    · exact hc t
    · exact le_rfl
  · ext j
    rw [TauCeti.serviceRateVec_apply, hsum_filter (fun e ↦ e.1.1 = j)]
    exact hd j
  · rw [hsum_filter (fun e ↦ l ∈ e.1.2)]
    exact hcap l

private lemma sum_fin_split_partition {k i : ℕ} (hi : i ≤ k) (A : Finset (Fin i))
    (u : Fin k → ℝ) :
    ∑ j : Fin k, u j =
      ∑ j ∈ A, u (Fin.castLE hi j) +
        ∑ j ∈ Finset.univ \ A, u (Fin.castLE hi j) +
        ∑ j : Fin k with i ≤ j.1, u j := by
  classical
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin k))
    (fun j : Fin k ↦ j.1 < i) u
  have hfilt_lt : Finset.univ.filter (fun j : Fin k ↦ j.1 < i) =
      Finset.univ.map ⟨Fin.castLE hi, Fin.castLE_injective hi⟩ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    exact ⟨fun hj ↦ ⟨⟨j.1, hj⟩, rfl⟩, fun ⟨a, ha⟩ ↦ ha ▸ a.2⟩
  have hfilt_ge : Finset.univ.filter (fun j : Fin k ↦ ¬ j.1 < i) =
      Finset.univ.filter (fun j : Fin k ↦ i ≤ j.1) := by
    ext j; simp
  rw [← hsplit, hfilt_lt, Finset.sum_map, hfilt_ge]
  dsimp only [Function.Embedding.coeFn_mk]
  have hA : ∑ a : Fin i, u (Fin.castLE hi a) =
      ∑ a ∈ A, u (Fin.castLE hi a) + ∑ a ∈ Finset.univ \ A, u (Fin.castLE hi a) := by
    rw [← Finset.compl_eq_univ_sdiff, Finset.sum_add_sum_compl]
  rw [hA]

private noncomputable def sysEdge {F : Type*} [Field F] {k n i : ℕ}
    {M : Matrix (Fin k) (Fin (k + n)) F} (hM : IsSystematicMDSMatrix M)
    (hi : i ≤ k) (hk : k ≤ n) (j : Fin k) (hj : j.1 < i) :
    TauCeti.RecoveryEdge (mdsInterpMatrix M i hi) :=
  ⟨(j, {⟨j.1, lt_of_lt_of_le j.2 hk⟩}),
    (isMinimalRecoverySet_mdsInterpMatrix_iff hM hi hk).mpr (Or.inl ⟨hj, rfl⟩)⟩

private noncomputable def nonSysEdge {F : Type*} [Field F] {k n i : ℕ}
    {M : Matrix (Fin k) (Fin (k + n)) F} (hM : IsSystematicMDSMatrix M)
    (hi : i ≤ k) (hk : k ≤ n) (j : Fin k) (R : Finset (Fin n))
    (havoid : j.1 < i → ⟨j.1, lt_of_lt_of_le j.2 hk⟩ ∉ R) (hcard : R.card = k) :
    TauCeti.RecoveryEdge (mdsInterpMatrix M i hi) :=
  ⟨(j, R), (isMinimalRecoverySet_mdsInterpMatrix_iff hM hi hk).mpr (Or.inr ⟨havoid, hcard⟩)⟩

end Helpers

/-! ### Sharp capacity inequality and counterexamples to the literal capacity RHS -/

section ErratumOne

/-- **Sharp capacity bound for interpolated MDS codes.** For any systematic MDS matrix `M`, any
`i ≤ k ≤ n`, any `d` in the unit-capacity service rate region of `G_i(n, k)`, and any subset
`A` of the systematic indices `Fin i`,
`k * (∑ j ∈ A, d j + ∑ i ≤ j, d j) + ∑ j ∉ A, d j ≤ n + |A| * (k - 1)`. -/
theorem sharp_capacity_bound_mdsInterpMatrix {F : Type*} [Field F] {k n i : ℕ}
    {M : Matrix (Fin k) (Fin (k + n)) F} (hM : IsSystematicMDSMatrix M)
    (hi : i ≤ k) (hk : k ≤ n) {d : Fin k → ℝ}
    (hd : d ∈ TauCeti.serviceRateRegion (mdsInterpMatrix M i hi) (fun _ ↦ 1))
    (A : Finset (Fin i)) :
    (k : ℝ) * (∑ j ∈ A, d (Fin.castLE hi j) +
        ∑ j : Fin k with i ≤ j.1, d j) +
      ∑ j ∈ Finset.univ \ A, d (Fin.castLE hi j) ≤
      (n : ℝ) + (A.card : ℝ) * ((k : ℝ) - 1) := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · have hi0 : i = 0 := Nat.le_zero.mp hi
    subst hi0
    have hA : A = ∅ := Finset.eq_empty_of_isEmpty A
    simp [hA]
  · let G := mdsInterpMatrix M i hi
    let H := TauCeti.recoveryHypergraph G
    obtain ⟨w, hw, rfl⟩ := TauCeti.mem_serviceRateRegion_one_iff_exists_isFracMatching.mp hd
    let c : Fin k → ℝ := fun j ↦
      if hj : j.1 < i then (if ⟨j.1, hj⟩ ∈ A then (k : ℝ) else 1) else (k : ℝ)
    have hLHS :
        ∑ j : Fin k, TauCeti.serviceRateVec G w j * c j =
          (k : ℝ) * (∑ j ∈ A, TauCeti.serviceRateVec G w (Fin.castLE hi j) +
              ∑ j : Fin k with i ≤ j.1, TauCeti.serviceRateVec G w j) +
            ∑ j ∈ Finset.univ \ A, TauCeti.serviceRateVec G w (Fin.castLE hi j) := by
      have hpart := sum_fin_split_partition hi A
        (fun j ↦ TauCeti.serviceRateVec G w j * c j)
      have hA_eq : ∑ j ∈ A, TauCeti.serviceRateVec G w (Fin.castLE hi j) * c (Fin.castLE hi j) =
          (k : ℝ) * ∑ j ∈ A, TauCeti.serviceRateVec G w (Fin.castLE hi j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        simp [c, j.2, hj, mul_comm]
      have hB_eq : ∑ j ∈ Finset.univ \ A,
            TauCeti.serviceRateVec G w (Fin.castLE hi j) * c (Fin.castLE hi j) =
          ∑ j ∈ Finset.univ \ A, TauCeti.serviceRateVec G w (Fin.castLE hi j) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hnj : j ∉ A := (Finset.mem_sdiff.mp hj).2
        simp [c, j.2, hnj]
      have hC_eq : ∑ j : Fin k with i ≤ j.1, TauCeti.serviceRateVec G w j * c j =
          (k : ℝ) * ∑ j : Fin k with i ≤ j.1, TauCeti.serviceRateVec G w j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hnot : ¬ j.1 < i := Nat.not_lt.mpr (Finset.mem_filter.mp hj).2
        simp [c, hnot, mul_comm]
      rw [hpart, hA_eq, hB_eq, hC_eq]
      ring
    have hswap_j :
        ∑ j : Fin k, TauCeti.serviceRateVec G w j * c j =
          ∑ e ∈ H.edges, w e * c e.1.1 := by
      have hterm : ∀ j : Fin k,
          TauCeti.serviceRateVec G w j * c j =
            ∑ e ∈ H.edges with e.1.1 = j, w e * c e.1.1 := fun j ↦ by
        rw [TauCeti.serviceRateVec_apply]
        have hfilt : @Finset.filter (TauCeti.RecoveryEdge G) (fun e ↦ e.1.1 = j)
              (Classical.decPred _) H.edges =
            H.edges.filter (fun e ↦ e.1.1 = j) := by congr!
        rw [hfilt, Finset.sum_mul]
        exact Finset.sum_congr rfl fun e he ↦ by rw [(Finset.mem_filter.mp he).2]
      simp_rw [hterm]
      exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
    have hk1_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
    have hk_sub_nonneg : (0 : ℝ) ≤ (k : ℝ) - 1 := sub_nonneg.mpr hk1_real
    have hpt : ∀ e ∈ H.edges,
        w e * c e.1.1 ≤
          w e * ((e.1.2.card : ℝ) + ((k : ℝ) - 1) *
            ∑ a ∈ A, if Fin.castLE (hi.trans hk) a ∈ e.1.2 then (1 : ℝ) else 0) :=
      fun e he ↦ by
        refine mul_le_mul_of_nonneg_left ?_ (hw.nonneg he)
        have hsum_nonneg :
            (0 : ℝ) ≤ ∑ a ∈ A, if Fin.castLE (hi.trans hk) a ∈ e.1.2 then (1 : ℝ) else 0 :=
          Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
        rcases (isMinimalRecoverySet_mdsInterpMatrix_iff hM hi hk).mp e.2 with
          ⟨hj, hR⟩ | ⟨_, hcard⟩
        · let a₀ : Fin i := ⟨e.1.1.1, hj⟩
          by_cases ha₀ : a₀ ∈ A
          · have hc_eq : c e.1.1 = (k : ℝ) := by simp [c, hj, a₀, ha₀]
            have hmem : Fin.castLE (hi.trans hk) a₀ ∈ e.1.2 := by
              rw [hR]; simp [a₀]
            have h1 : (1 : ℝ) ≤
                ∑ a ∈ A, if Fin.castLE (hi.trans hk) a ∈ e.1.2 then (1 : ℝ) else 0 := by
              simpa [hmem] using Finset.single_le_sum
                (fun a _ ↦ show (0 : ℝ) ≤ if Fin.castLE (hi.trans hk) a ∈ e.1.2 then 1 else 0
                  from by split_ifs <;> norm_num) ha₀
            have hcard1 : (e.1.2.card : ℝ) = 1 := by rw [hR, Finset.card_singleton]; norm_num
            rw [hc_eq, hcard1]
            nlinarith
          · have hc_eq : c e.1.1 = 1 := by simp [c, hj, a₀, ha₀]
            have hcard1 : (e.1.2.card : ℝ) = 1 := by rw [hR, Finset.card_singleton]; norm_num
            rw [hc_eq, hcard1]
            nlinarith [mul_nonneg hk_sub_nonneg hsum_nonneg]
        · have hc_le : c e.1.1 ≤ (k : ℝ) := by
            dsimp only [c]
            split_ifs <;> linarith
          have hcard_eq : (e.1.2.card : ℝ) = (k : ℝ) := by exact_mod_cast hcard
          rw [hcard_eq]
          nlinarith [mul_nonneg hk_sub_nonneg hsum_nonneg]
    have hcap_sum :
        ∑ e ∈ H.edges, w e * ((e.1.2.card : ℝ) + ((k : ℝ) - 1) *
            ∑ a ∈ A, if Fin.castLE (hi.trans hk) a ∈ e.1.2 then (1 : ℝ) else 0) =
          (∑ e ∈ H.edges, w e * ((H.inc e).card : ℝ)) +
            ((k : ℝ) - 1) * ∑ a ∈ A, ∑ e ∈ H.incEdges (Fin.castLE (hi.trans hk) a), w e := by
      have h1 :
          ∑ e ∈ H.edges, w e * ((e.1.2.card : ℝ) + ((k : ℝ) - 1) *
              ∑ a ∈ A, if Fin.castLE (hi.trans hk) a ∈ e.1.2 then (1 : ℝ) else 0) =
            (∑ e ∈ H.edges, w e * ((H.inc e).card : ℝ)) + ((k : ℝ) - 1) *
              ∑ e ∈ H.edges, ∑ a ∈ A,
                (if Fin.castLE (hi.trans hk) a ∈ e.1.2 then w e else 0) := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, mul_comm (w _) ((k : ℝ) - 1),
          mul_assoc, ← Finset.mul_sum, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
        split_ifs <;> ring
      rw [h1, Finset.sum_comm]
      congr 2
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hfilt : H.incEdges (Fin.castLE (hi.trans hk) a) =
          H.edges.filter (fun e ↦ Fin.castLE (hi.trans hk) a ∈ e.1.2) := by
        ext e; rw [MultiHypergraph.mem_incEdges_iff, Finset.mem_filter]; rfl
      rw [hfilt, Finset.sum_filter]
    have hbound1 : ∑ e ∈ H.edges, w e * ((H.inc e).card : ℝ) ≤ (n : ℝ) := by
      have hb := sum_mul_card_inc_le_card_verts hw
      simpa [H, TauCeti.recoveryHypergraph_verts, Fintype.card_fin] using hb
    have hbound2 :
        ((k : ℝ) - 1) * ∑ a ∈ A, ∑ e ∈ H.incEdges (Fin.castLE (hi.trans hk) a), w e ≤
          (A.card : ℝ) * ((k : ℝ) - 1) := by
      have hA_le : ∑ a ∈ A, ∑ e ∈ H.incEdges (Fin.castLE (hi.trans hk) a), w e ≤ (A.card : ℝ) := by
        calc ∑ a ∈ A, ∑ e ∈ H.incEdges (Fin.castLE (hi.trans hk) a), w e
            ≤ ∑ _a ∈ A, (1 : ℝ) :=
              Finset.sum_le_sum fun a _ ↦ hw.sum_incEdges_le (by simp)
          _ = (A.card : ℝ) := by simp
      calc ((k : ℝ) - 1) * ∑ a ∈ A, ∑ e ∈ H.incEdges (Fin.castLE (hi.trans hk) a), w e
          ≤ ((k : ℝ) - 1) * (A.card : ℝ) := mul_le_mul_of_nonneg_left hA_le hk_sub_nonneg
        _ = (A.card : ℝ) * ((k : ℝ) - 1) := mul_comm _ _
    calc (k : ℝ) * (∑ j ∈ A, TauCeti.serviceRateVec G w (Fin.castLE hi j) +
            ∑ j : Fin k with i ≤ j.1, TauCeti.serviceRateVec G w j) +
          ∑ j ∈ Finset.univ \ A, TauCeti.serviceRateVec G w (Fin.castLE hi j)
        = ∑ e ∈ H.edges, w e * c e.1.1 := by rw [← hLHS, hswap_j]
      _ ≤ ∑ e ∈ H.edges, w e * ((e.1.2.card : ℝ) + ((k : ℝ) - 1) *
            ∑ a ∈ A, if Fin.castLE (hi.trans hk) a ∈ e.1.2 then (1 : ℝ) else 0) :=
          Finset.sum_le_sum hpt
      _ = (∑ e ∈ H.edges, w e * ((H.inc e).card : ℝ)) +
            ((k : ℝ) - 1) * ∑ a ∈ A, ∑ e ∈ H.incEdges (Fin.castLE (hi.trans hk) a), w e :=
          hcap_sum
      _ ≤ (n : ℝ) + (A.card : ℝ) * ((k : ℝ) - 1) := add_le_add hbound1 hbound2

local instance instFactPrime11Errata : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- **Necessity counterexample (`k = 3, i = 2, n = 5` over `ZMod 11`).** Over `ZMod 11` (`11 ≥ 9`),
there exists a genuine systematic MDS matrix whose interpolated code `G_2(5, 3)` serves
`![3 / 2, 3 / 2, 0]`, giving capacity-bound left-hand side `9 > 6 = 5 + 3 - 2` while attaining the
repaired bound `5 + 2 * (3 - 1) = 9`. -/
theorem erratum1_necessity_counterexample :
    3 + 5 + 1 ≤ Fintype.card (ZMod 11) ∧
    ∃ M : Matrix (Fin 3) (Fin (3 + 5)) (ZMod 11), IsSystematicMDSMatrix M ∧
      let G := mdsInterpMatrix M 2 (by decide)
      let d : Fin 3 → ℝ := ![3 / 2, 3 / 2, 0]
      let A : Finset (Fin 2) := {0, 1}
      (1 ≤ d 0 ∧ 1 ≤ d 1 ∧ d 2 ≤ d 1 ∧ d 1 ≤ d 0) ∧
        d ∈ TauCeti.serviceRateRegion G (fun _ ↦ 1) ∧
        (3 : ℝ) * (∑ j ∈ A, d (Fin.castLE (by decide) j) +
          ∑ j : Fin 3 with 2 ≤ j.1, d j) +
          ∑ j ∈ Finset.univ \ A, d (Fin.castLE (by decide) j) = 9 ∧
        (5 : ℝ) + 3 - (A.card : ℝ) < 9 ∧
        (5 : ℝ) + (A.card : ℝ) * ((3 : ℝ) - 1) = 9 := by
  have hcard : 3 + 5 + 1 ≤ Fintype.card (ZMod 11) := by decide
  obtain ⟨M, hM⟩ := exists_systematicMDSMatrix_of_le_card (F := ZMod 11) (k := 3) (n := 5)
    (by decide) (by decide)
  refine ⟨hcard, M, hM, ?_⟩
  dsimp only
  let G := mdsInterpMatrix M 2 (by decide)
  let d : Fin 3 → ℝ := ![3 / 2, 3 / 2, 0]
  let es : Fin 4 → TauCeti.RecoveryEdge G :=
    ![sysEdge hM (by decide) (by decide) 0 (by decide),
      sysEdge hM (by decide) (by decide) 1 (by decide),
      nonSysEdge hM (by decide) (by decide) 0 {2, 3, 4} (by decide) (by decide),
      nonSysEdge hM (by decide) (by decide) 1 {2, 3, 4} (by decide) (by decide)]
  let c : Fin 4 → ℝ := ![1, 1, 1 / 2, 1 / 2]
  have hmem : d ∈ TauCeti.serviceRateRegion G (fun _ ↦ 1) := by
    refine mem_serviceRateRegion_of_edges es c (fun t ↦ by fin_cases t <;> norm_num [c])
      (fun j ↦ ?_) (fun l ↦ ?_)
    · rw [Fin.sum_univ_four]
      fin_cases j <;> simp [es, c, d, sysEdge, nonSysEdge] <;> norm_num
    · rw [Fin.sum_univ_four]
      fin_cases l <;> simp [es, c, sysEdge, nonSysEdge] <;> norm_num
  have hA_eq : ({0, 1} : Finset (Fin 2)) = Finset.univ := by decide
  have hA_card : ({0, 1} : Finset (Fin 2)).card = 2 := by decide
  have hdiff : Finset.univ \ ({0, 1} : Finset (Fin 2)) = ∅ := by decide
  have hfilt : Finset.univ.filter (fun j : Fin 3 ↦ 2 ≤ j.1) = {2} := by decide
  refine ⟨by norm_num [d], hmem, ?_, ?_, ?_⟩
  · rw [hdiff, hfilt, hA_eq]
    simp [Fin.sum_univ_two]
    norm_num
  · rw [hA_card]; norm_num
  · rw [hA_card]; norm_num

local instance instFactPrime7Errata : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- **Sufficiency counterexample (`k = 2, i = 1, n = 3` over `ZMod 7`).** Over `ZMod 7` (`7 ≥ 6`),
there exists a genuine systematic MDS matrix whose interpolated code `G_1(3, 2)` rejects
`![1 / 2, 9 / 4]`, even though it satisfies the literal upper bound `5 ≤ 3 + 2 - 0`; the repaired
bound `3 + 0 * 1 = 3 < 5` (and `11 / 4 > 2`) cleanly excludes it. -/
theorem erratum1_sufficiency_counterexample :
    2 + 3 + 1 ≤ Fintype.card (ZMod 7) ∧
    ∃ M : Matrix (Fin 2) (Fin (2 + 3)) (ZMod 7), IsSystematicMDSMatrix M ∧
      let G := mdsInterpMatrix M 1 (by decide)
      let d : Fin 2 → ℝ := ![1 / 2, 9 / 4]
      let A : Finset (Fin 1) := ∅
      (0 ≤ d 0 ∧ 0 ≤ d 1 ∧ d 0 < 1) ∧
        (2 : ℝ) * (∑ j ∈ A, d (Fin.castLE (by decide) j) +
            ∑ j : Fin 2 with 1 ≤ j.1, d j) +
          ∑ j ∈ Finset.univ \ A, d (Fin.castLE (by decide) j) = 5 ∧
        (5 : ℝ) ≤ (3 : ℝ) + 2 - (A.card : ℝ) ∧
        (3 : ℝ) + (A.card : ℝ) * ((2 : ℝ) - 1) < 5 ∧
        1 + ((3 : ℝ) - 1) / 2 < d 0 + d 1 ∧
        d ∉ TauCeti.serviceRateRegion G (fun _ ↦ 1) := by
  have hcard : 2 + 3 + 1 ≤ Fintype.card (ZMod 7) := by decide
  obtain ⟨M, hM⟩ := exists_systematicMDSMatrix_of_le_card (F := ZMod 7) (k := 2) (n := 3)
    (by decide) (by decide)
  refine ⟨hcard, M, hM, ?_⟩
  dsimp only
  let d : Fin 2 → ℝ := ![1 / 2, 9 / 4]
  let A : Finset (Fin 1) := ∅
  have hfilt : Finset.univ.filter (fun j : Fin 2 ↦ 1 ≤ j.1) = {1} := by decide
  have hdiff : Finset.univ \ A = {0} := by decide
  have hLHS : (2 : ℝ) * (∑ j ∈ A, d (Fin.castLE (by decide) j) +
      ∑ j : Fin 2 with 1 ≤ j.1, d j) +
      ∑ j ∈ Finset.univ \ A, d (Fin.castLE (by decide) j) = 5 := by
    rw [hfilt, hdiff]
    simp [A, d]
    norm_num
  refine ⟨by norm_num [d], hLHS, by simp; norm_num, by simp; norm_num, by norm_num [d],
    fun hd ↦ ?_⟩
  have hbound := sharp_capacity_bound_mdsInterpMatrix hM (by decide) (by decide) hd A
  rw [hfilt, hdiff] at hbound
  simp only [A, Finset.sum_empty, Finset.sum_singleton, zero_add, Finset.card_empty,
    Nat.cast_zero, zero_mul, add_zero] at hbound
  norm_num [d] at hbound

end ErratumOne

/-! ### Equality at `n = k, i = 0` and exact strict-inclusion characterization -/

section ErratumTwo

/-- For `1 ≤ k` and any systematic MDS matrix `M : Matrix (Fin k) (Fin (k + k)) F`, the service
rate region of `G_0(k, k)` equals `{d : Fin k → ℝ | (∀ j, 0 ≤ d j) ∧ ∑ j, d j ≤ 1}`. -/
theorem srr_zero_eq_simplex_of_eq {F : Type*} [Field F] {k : ℕ} (hk1 : 1 ≤ k)
    {M : Matrix (Fin k) (Fin (k + k)) F} (hM : IsSystematicMDSMatrix M) :
    TauCeti.serviceRateRegion (mdsInterpMatrix M 0 (Nat.zero_le k)) (fun _ ↦ 1) =
      {d : Fin k → ℝ | (∀ j, 0 ≤ d j) ∧ ∑ j, d j ≤ 1} := by
  ext d
  refine ⟨fun hd ↦ ⟨TauCeti.nonneg_of_mem_serviceRateRegion hd, ?_⟩, fun ⟨hd0, hd1⟩ ↦ ?_⟩
  · have hb := sharp_capacity_bound_mdsInterpMatrix hM (Nat.zero_le k) (le_refl k) hd ∅
    have hfilt : Finset.univ.filter (fun j : Fin k ↦ 0 ≤ j.1) = Finset.univ := by
      ext j; simp
    have hdiff : Finset.univ \ (∅ : Finset (Fin 0)) = ∅ := by simp
    simp only [Finset.sum_empty, hfilt, hdiff, zero_add, add_zero, Finset.card_empty,
      Nat.cast_zero, zero_mul] at hb
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    nlinarith
  · let es : Fin k → TauCeti.RecoveryEdge (mdsInterpMatrix M 0 (Nat.zero_le k)) := fun j ↦
      nonSysEdge hM (Nat.zero_le k) (le_refl k) j Finset.univ (fun h ↦ by omega) (by simp)
    refine mem_serviceRateRegion_of_edges es d hd0 (fun j ↦ ?_) (fun l ↦ ?_)
    · have hite : (∑ t : Fin k, if (es t).1.1 = j then d t else 0) =
          ∑ t : Fin k, if t = j then d t else 0 := rfl
      rw [hite, Finset.sum_ite_eq']
      simp
    · simp [es, nonSysEdge, hd1]

/-- For `1 ≤ k` and any systematic MDS matrix `M : Matrix (Fin k) (Fin (k + k)) F`, the service
rate region of `G_1(k, k)` also equals `{d : Fin k → ℝ | (∀ j, 0 ≤ d j) ∧ ∑ j, d j ≤ 1}`. -/
theorem srr_one_eq_simplex_of_eq {F : Type*} [Field F] {k : ℕ} (hk1 : 1 ≤ k)
    {M : Matrix (Fin k) (Fin (k + k)) F} (hM : IsSystematicMDSMatrix M) :
    TauCeti.serviceRateRegion (mdsInterpMatrix M 1 hk1) (fun _ ↦ 1) =
      {d : Fin k → ℝ | (∀ j, 0 ≤ d j) ∧ ∑ j, d j ≤ 1} := by
  classical
  let G := mdsInterpMatrix M 1 hk1
  let H := TauCeti.recoveryHypergraph G
  let l₀ : Fin k := ⟨0, hk1⟩
  ext d
  refine ⟨fun hd ↦ ⟨TauCeti.nonneg_of_mem_serviceRateRegion hd, ?_⟩, fun ⟨hd0, hd1⟩ ↦ ?_⟩
  · obtain ⟨w, hw, rfl⟩ := TauCeti.mem_serviceRateRegion_one_iff_exists_isFracMatching.mp hd
    have hl₀_mem : ∀ e : TauCeti.RecoveryEdge G, l₀ ∈ e.1.2 := fun e ↦ by
      rcases (isMinimalRecoverySet_mdsInterpMatrix_iff hM hk1 (le_refl k)).mp e.2 with
        ⟨hj, hR⟩ | ⟨_, hcard⟩
      · have he0 : e.1.1.1 = 0 := by omega
        rw [hR]; simp [l₀, he0]
      · have huniv : e.1.2 = Finset.univ := Finset.eq_univ_of_card e.1.2 (by simpa using hcard)
        rw [huniv]; exact Finset.mem_univ l₀
    have hsum_eq : ∑ j : Fin k, TauCeti.serviceRateVec G w j = ∑ e ∈ H.incEdges l₀, w e := by
      rw [TauCeti.sum_serviceRateVec_eq]
      have hL : (TauCeti.inducedRecoveryHypergraph G Finset.univ).edges = H.edges := by
        ext e; simp [H]
      have hR : H.incEdges l₀ = H.edges := by
        ext e
        rw [MultiHypergraph.mem_incEdges_iff]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hl₀_mem e⟩⟩
      rw [hL, hR]
    rw [hsum_eq]
    exact hw.sum_incEdges_le (by simp)
  · let es : Fin k → TauCeti.RecoveryEdge G := fun j ↦
      if hj : j.1 < 1 then sysEdge hM hk1 (le_refl k) j hj
      else nonSysEdge hM hk1 (le_refl k) j Finset.univ (fun h ↦ absurd h hj) (by simp)
    refine mem_serviceRateRegion_of_edges es d hd0 (fun j ↦ ?_) (fun l ↦ ?_)
    · have hes_id : ∀ t : Fin k, (es t).1.1 = t := fun t ↦ by
        dsimp only [es]; split_ifs <;> rfl
      simp only [hes_id]
      rw [Finset.sum_ite_eq']
      simp
    · calc ∑ t : Fin k, (if l ∈ (es t).1.2 then d t else 0)
          ≤ ∑ t : Fin k, d t := Finset.sum_le_sum fun t _ ↦ by
            split_ifs
            · exact le_rfl
            · exact hd0 t
        _ ≤ 1 := hd1

/-- Whenever `n = k ≥ 1`, `G_0(k, k)` and `G_1(k, k)` have identical service rate regions. -/
theorem srr_zero_eq_srr_one_of_eq {F : Type*} [Field F] {k : ℕ} (hk1 : 1 ≤ k)
    {M : Matrix (Fin k) (Fin (k + k)) F} (hM : IsSystematicMDSMatrix M) :
    TauCeti.serviceRateRegion (mdsInterpMatrix M 0 (Nat.zero_le k)) (fun _ ↦ 1) =
      TauCeti.serviceRateRegion (mdsInterpMatrix M 1 hk1) (fun _ ↦ 1) :=
  (srr_zero_eq_simplex_of_eq hk1 hM).trans (srr_one_eq_simplex_of_eq hk1 hM).symm

local instance instFactPrime5Errata : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- **Concrete `[4, 2]` counterexample over `ZMod 5`.** Over `ZMod 5` (`5 ≥ 2 + 2 + 1`), there
exists a systematic MDS matrix `M : Matrix (Fin 2) (Fin 4) (ZMod 5)` with
`S_0(2, 2) = S_1(2, 2)`. -/
theorem erratum2_zmod5_counterexample :
    2 + 2 + 1 ≤ Fintype.card (ZMod 5) ∧
    ∃ M : Matrix (Fin 2) (Fin (2 + 2)) (ZMod 5), IsSystematicMDSMatrix M ∧
      TauCeti.serviceRateRegion (mdsInterpMatrix M 0 (by decide)) (fun _ ↦ 1) =
        TauCeti.serviceRateRegion (mdsInterpMatrix M 1 (by decide)) (fun _ ↦ 1) := by
  have hcard : 2 + 2 + 1 ≤ Fintype.card (ZMod 5) := by decide
  obtain ⟨M, hM⟩ := exists_systematicMDSMatrix_of_le_card (F := ZMod 5) (k := 2) (n := 2)
    (by decide) (by decide)
  exact ⟨hcard, M, hM, srr_zero_eq_srr_one_of_eq (by decide) hM⟩

/-- **Non-strict monotonicity across all `0 ≤ i < k ≤ n`.** Increasing the number of systematic
columns never shrinks the service rate region: `S_i(n, k) ⊆ S_{i+1}(n, k)`. -/
theorem mdsInterpMatrix_serviceRateRegion_subset_succ {F : Type*} [Field F] {k n i : ℕ}
    {M : Matrix (Fin k) (Fin (k + n)) F} (hM : IsSystematicMDSMatrix M)
    (hi' : i + 1 ≤ k) (hk : k ≤ n) :
    TauCeti.serviceRateRegion (mdsInterpMatrix M i (Nat.le_of_succ_le hi')) (fun _ ↦ 1) ⊆
      TauCeti.serviceRateRegion (mdsInterpMatrix M (i + 1) hi') (fun _ ↦ 1) := by
  classical
  let hi := Nat.le_of_succ_le hi'
  let G₀ := mdsInterpMatrix M i hi
  let G₁ := mdsInterpMatrix M (i + 1) hi'
  let H₀ := TauCeti.recoveryHypergraph G₀
  let H₁ := TauCeti.recoveryHypergraph G₁
  let lᵢ : Fin n := ⟨i, by omega⟩
  have hφ_else : ∀ e : TauCeti.RecoveryEdge G₀, ¬(e.1.1.1 = i ∧ lᵢ ∈ e.1.2) →
      TauCeti.IsMinimalRecoverySet G₁ e.1.1 e.1.2 := fun e h ↦ by
    rcases (isMinimalRecoverySet_mdsInterpMatrix_iff hM hi hk).mp e.2 with
      ⟨hj, hR⟩ | ⟨havoid, hcard⟩
    · exact (isMinimalRecoverySet_mdsInterpMatrix_iff hM hi' hk).mpr (Or.inl ⟨by omega, hR⟩)
    · refine (isMinimalRecoverySet_mdsInterpMatrix_iff hM hi' hk).mpr (Or.inr ⟨fun hj1 ↦ ?_, hcard⟩)
      by_cases hji : e.1.1.1 = i
      · intro hmem
        apply h
        refine ⟨hji, ?_⟩
        simpa [lᵢ, hji] using hmem
      · exact havoid (by omega)
  let φ : TauCeti.RecoveryEdge G₀ → TauCeti.RecoveryEdge G₁ := fun e ↦
    if h : e.1.1.1 = i ∧ lᵢ ∈ e.1.2 then
      sysEdge hM hi' hk e.1.1 (by omega)
    else
      ⟨e.1, hφ_else e h⟩
  have hφ_obj : ∀ e, (φ e).1.1 = e.1.1 := fun e ↦ by
    dsimp only [φ]; split_ifs <;> rfl
  have hφ_sub : ∀ e, (φ e).1.2 ⊆ e.1.2 := fun e ↦ by
    dsimp only [φ]
    split_ifs with h
    · intro x hx
      simp only [sysEdge] at hx
      rw [Finset.mem_singleton] at hx
      rw [hx]
      simpa [lᵢ, h.1] using h.2
    · exact Finset.Subset.rfl
  intro d hd
  obtain ⟨w, hw, rfl⟩ := TauCeti.mem_serviceRateRegion_one_iff_exists_isFracMatching.mp hd
  let w' : TauCeti.RecoveryEdge G₁ → ℝ := fun e' ↦
    ∑ e ∈ H₀.edges with φ e = e', w e
  refine (TauCeti.mem_serviceRateRegion_one_iff_exists_isFracMatching).mpr ⟨w', ⟨fun e' _ ↦ ?_,
    fun l _ ↦ ?_⟩, ?_⟩
  · exact Finset.sum_nonneg fun e he ↦ hw.nonneg (Finset.mem_filter.mp he).1
  · have hinc₁ : H₁.incEdges l = H₁.edges.filter (fun e' ↦ l ∈ e'.1.2) := by
      ext e'; rw [MultiHypergraph.mem_incEdges_iff, Finset.mem_filter]; rfl
    rw [hinc₁]
    have hbi :
        ∑ e' ∈ H₁.edges.filter (fun e' ↦ l ∈ e'.1.2), ∑ e ∈ H₀.edges with φ e = e', w e =
          ∑ e ∈ H₀.edges with l ∈ (φ e).1.2, w e := by
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext e
        simp only [Finset.mem_biUnion, Finset.mem_filter]
        exact ⟨fun ⟨e', hl, hφ⟩ ↦ ⟨hφ.1, hφ.2 ▸ hl.2⟩,
          fun hl ↦ ⟨φ e, ⟨TauCeti.mem_recoveryHypergraph_edges G₁ _, hl.2⟩, hl.1, rfl⟩⟩
      · intro e₁ _ e₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro e he₁ he₂
        simp only [Finset.mem_filter] at he₁ he₂
        exact hne (he₁.2.symm.trans he₂.2)
    rw [hbi]
    have hsub : H₀.edges.filter (fun e ↦ l ∈ (φ e).1.2) ⊆ H₀.incEdges l := by
      intro e he
      rw [MultiHypergraph.mem_incEdges_iff]
      have hf := Finset.mem_filter.mp he
      exact ⟨hf.1, hφ_sub e hf.2⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ ↦
      hw.nonneg (TauCeti.mem_recoveryHypergraph_edges G₀ e)).trans
      (hw.sum_incEdges_le (by simp))
  · ext j
    rw [TauCeti.serviceRateVec_apply, TauCeti.serviceRateVec_apply]
    have hf₀ : @Finset.filter (TauCeti.RecoveryEdge G₀) (fun e ↦ e.1.1 = j)
        (Classical.decPred _) H₀.edges = H₀.edges.filter (fun e ↦ e.1.1 = j) := by congr!
    have hf₁ : @Finset.filter (TauCeti.RecoveryEdge G₁) (fun e' ↦ e'.1.1 = j)
        (Classical.decPred _) H₁.edges = H₁.edges.filter (fun e' ↦ e'.1.1 = j) := by congr!
    rw [hf₀, hf₁]
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext e
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun ⟨e', hj', hφ⟩ ↦ ⟨hφ.1, (hφ_obj e).symm.trans (hφ.2 ▸ hj'.2)⟩,
        fun hj' ↦ ⟨φ e, ⟨TauCeti.mem_recoveryHypergraph_edges G₁ _, (hφ_obj e).trans hj'.2⟩,
          hj'.1, rfl⟩⟩
    · intro e₁ _ e₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro e he₁ he₂
      simp only [Finset.mem_filter] at he₁ he₂
      exact hne (he₁.2.symm.trans he₂.2)

private lemma mdsInterpMatrix_strict_of_lt {F : Type*} [Field F] {k n i : ℕ}
    (hk2 : 2 ≤ k) (hi' : i + 1 ≤ k) (hkn : k < n)
    {M : Matrix (Fin k) (Fin (k + n)) F} (hM : IsSystematicMDSMatrix M) :
    TauCeti.serviceRateRegion (mdsInterpMatrix M i (Nat.le_of_succ_le hi')) (fun _ ↦ 1) ⊂
      TauCeti.serviceRateRegion (mdsInterpMatrix M (i + 1) hi') (fun _ ↦ 1) := by
  classical
  let hi := Nat.le_of_succ_le hi'
  have hk : k ≤ n := hkn.le
  let G₀ := mdsInterpMatrix M i hi
  let G₁ := mdsInterpMatrix M (i + 1) hi'
  refine ssubset_iff_subset_ne.mpr
    ⟨mdsInterpMatrix_serviceRateRegion_subset_succ hM hi' hk, ?_⟩
  let jᵢ : Fin k := ⟨i, by omega⟩
  let lᵢ : Fin n := ⟨i, by omega⟩
  let d : Fin k → ℝ := Pi.single jᵢ (1 + ((n : ℝ) - 1) / (k : ℝ))
  have hd_not : d ∉ TauCeti.serviceRateRegion G₀ (fun _ ↦ 1) := by
    intro hd
    have hb := sharp_capacity_bound_mdsInterpMatrix hM hi hk hd ∅
    have hdiff : Finset.univ \ (∅ : Finset (Fin i)) = Finset.univ := by simp
    have hsum_ge : ∑ j : Fin k with i ≤ j.1, d j = 1 + ((n : ℝ) - 1) / (k : ℝ) := by
      rw [Finset.sum_eq_single jᵢ]
      · simp [d]
      · intro j _ hne; simp [d, Pi.single_eq_of_ne hne]
      · intro hj
        exact False.elim (hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [jᵢ]⟩))
    have hsum_lt : ∑ j : Fin i, d (Fin.castLE hi j) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : Fin.castLE hi j ≠ jᵢ := fun h ↦ by
        have := congrArg Fin.val h; simp [jᵢ] at this; omega
      simp [d, Pi.single_eq_of_ne hne]
    simp only [Finset.sum_empty, hdiff, zero_add, Finset.card_empty, Nat.cast_zero,
      zero_mul, add_zero, hsum_ge, hsum_lt] at hb
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    have hk_ge : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    have hmul : (k : ℝ) * (1 + ((n : ℝ) - 1) / (k : ℝ)) = (k : ℝ) + (n : ℝ) - 1 := by
      field_simp [hk0]; ring
    linarith
  have hd_mem : d ∈ TauCeti.serviceRateRegion G₁ (fun _ ↦ 1) := by
    let U : Finset (Fin n) := Finset.univ.erase lᵢ
    let S : Finset (Finset (Fin n)) := U.powersetCard k
    let chooseDenom : ℕ := (n - 2).choose (k - 1)
    have hchoose_pos : 0 < chooseDenom := Nat.choose_pos (by omega)
    have hchoose_real_pos : (0 : ℝ) < (chooseDenom : ℝ) := by exact_mod_cast hchoose_pos
    let w₀ : ℝ := 1 / (chooseDenom : ℝ)
    let eSys : TauCeti.RecoveryEdge G₁ := sysEdge hM hi' hk jᵢ (by simp [jᵢ])
    let es : Option S → TauCeti.RecoveryEdge G₁ := fun t ↦ match t with
      | none => eSys
      | some R => nonSysEdge hM hi' hk jᵢ R.1 (fun _ hmem ↦
          (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp R.2).1 hmem)).1 rfl)
          (Finset.mem_powersetCard.mp R.2).2
    let c : Option S → ℝ := fun t ↦ match t with
      | none => 1
      | some _ => w₀
    have hc : ∀ t, 0 ≤ c t := fun t ↦ by
      cases t with
      | none => exact zero_le_one
      | some _ => exact div_nonneg zero_le_one hchoose_real_pos.le
    have hU_card : U.card = n - 1 := by
      simp [U, Finset.card_erase_of_mem (Finset.mem_univ _)]
    have hS_card : S.card = (n - 1).choose k := by
      simp [S, Finset.card_powersetCard, hU_card]
    have h_bij_count : ∀ l ∈ U, (S.filter (fun R ↦ l ∈ R)).card = chooseDenom :=
      fun l hl ↦ by
        have hcard_eq : (S.filter (fun R ↦ l ∈ R)).card =
            ((U.erase l).powersetCard (k - 1)).card := by
          refine Finset.card_bij (fun R _ ↦ R.erase l) ?_ ?_ ?_
          · intro R hR
            rcases Finset.mem_filter.mp hR with ⟨hRS, hlR⟩
            rcases Finset.mem_powersetCard.mp hRS with ⟨hRU, hRc⟩
            refine Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase l hRU, ?_⟩
            rw [Finset.card_erase_of_mem hlR, hRc]
          · intro R₁ hR₁ R₂ hR₂ heq
            have hl₁ := (Finset.mem_filter.mp hR₁).2
            have hl₂ := (Finset.mem_filter.mp hR₂).2
            rw [← Finset.insert_erase hl₁, ← Finset.insert_erase hl₂, heq]
          · intro R' hR'
            rcases Finset.mem_powersetCard.mp hR' with ⟨hsub, hc⟩
            have hlR' : l ∉ R' := fun hmem ↦
              (Finset.mem_erase.mp (hsub hmem)).1 rfl
            refine ⟨insert l R', Finset.mem_filter.mpr
              ⟨Finset.mem_powersetCard.mpr ⟨Finset.insert_subset_iff.mpr
                ⟨hl, hsub.trans (Finset.erase_subset _ _)⟩, ?_⟩,
                Finset.mem_insert_self _ _⟩, Finset.erase_insert hlR'⟩
            rw [Finset.card_insert_of_notMem hlR', hc]; omega
        rw [hcard_eq, Finset.card_powersetCard, Finset.card_erase_of_mem hl, hU_card]
        simp [chooseDenom, show n - 1 - 1 = n - 2 by omega]
    refine mem_serviceRateRegion_of_edges es c hc (fun j ↦ ?_) (fun l ↦ ?_)
    · rw [Fintype.sum_option]
      have hobj : ∀ t : Option S, (es t).1.1 = jᵢ := fun t ↦ by
        cases t <;> rfl
      by_cases hj : j = jᵢ
      · subst hj
        simp only [hobj, ↓reduceIte, c]
        have hsum_const : ∑ _R : S, w₀ = (S.card : ℝ) * w₀ := by simp
        rw [hsum_const, hS_card]
        have hchoose_id : (n - 1) * chooseDenom = (n - 1).choose k * k := by
          have h := Nat.add_one_mul_choose_eq (n - 2) (k - 1)
          have hn2 : n - 2 + 1 = n - 1 := by omega
          have hk1 : k - 1 + 1 = k := by omega
          simpa [hn2, hk1, chooseDenom] using h
        have hchoose_real : ((n - 1 : ℕ) : ℝ) * (chooseDenom : ℝ) =
            ((n - 1).choose k : ℝ) * (k : ℝ) := by exact_mod_cast hchoose_id
        have hk_real : (k : ℝ) ≠ 0 := by positivity
        have hn1_real : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          have hn1 : 1 ≤ n := by omega
          simpa using (Nat.cast_sub hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - (1 : ℕ))
        have hdiv : ((n - 1).choose k : ℝ) * w₀ = ((n : ℝ) - 1) / (k : ℝ) := by
          dsimp only [w₀]
          rw [mul_one_div, div_eq_div_iff hchoose_real_pos.ne' hk_real, ← hn1_real]
          exact hchoose_real.symm
        rw [hdiv]
        simp [d]
      · have hne : jᵢ ≠ j := Ne.symm hj
        simp [hobj, hne, d]
    · rw [Fintype.sum_option]
      by_cases hl : l = lᵢ
      · subst hl
        have hnot_mem : ∀ R : S, lᵢ ∉ (es (some R)).1.2 := fun R hmem ↦
          (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp R.2).1 hmem)).1 rfl
        have hmem_sys : lᵢ ∈ (es none).1.2 := by simp [es, eSys, sysEdge, lᵢ, jᵢ]
        simp [hmem_sys, hnot_mem, c]
      · have hlU : l ∈ U := Finset.mem_erase.mpr ⟨hl, Finset.mem_univ _⟩
        have hnot_sys : l ∉ (es none).1.2 := by
          simp [es, eSys, sysEdge, lᵢ, jᵢ, hl]
        simp only [hnot_sys, ↓reduceIte, zero_add, c]
        have hR_inc : ∀ R : S, (es (some R)).1.2 = R.1 := fun _ ↦ rfl
        simp_rw [hR_inc]
        have hsum_eq : ∑ R : S, (if l ∈ R.1 then w₀ else 0) =
            ((S.filter (fun R ↦ l ∈ R)).card : ℝ) * w₀ := by
          rw [Finset.sum_coe_sort S (fun R ↦ if l ∈ R then w₀ else 0)]
          simp [Finset.sum_ite]
        rw [hsum_eq, h_bij_count l hlU]
        simp [w₀, hchoose_real_pos.ne']
  exact fun heq ↦ hd_not (heq ▸ hd_mem)

/-- **Sharp strict-inclusion characterization for `S_i(n, k) ⊂ S_{i+1}(n, k)`.** For `2 ≤ k`,
`k ≤ n`, and `i + 1 ≤ k`, the inclusion `S_i(n, k) ⊆ S_{i+1}(n, k)` is strict if and only if
either `k < n` or `1 ≤ i`. -/
theorem mdsInterpMatrix_serviceRateRegion_ssubset_succ_iff {F : Type*} [Field F] {k n i : ℕ}
    (hk2 : 2 ≤ k) (hi' : i + 1 ≤ k) (hk : k ≤ n)
    {M : Matrix (Fin k) (Fin (k + n)) F} (hM : IsSystematicMDSMatrix M) :
    TauCeti.serviceRateRegion (mdsInterpMatrix M i (Nat.le_of_succ_le hi')) (fun _ ↦ 1) ⊂
      TauCeti.serviceRateRegion (mdsInterpMatrix M (i + 1) hi') (fun _ ↦ 1) ↔
      k < n ∨ 1 ≤ i := by
  classical
  let hi := Nat.le_of_succ_le hi'
  let G₀ := mdsInterpMatrix M i hi
  let G₁ := mdsInterpMatrix M (i + 1) hi'
  constructor
  · intro hss
    by_contra hnot
    push Not at hnot
    have hnk : n = k := le_antisymm hnot.1 hk
    have hi0 : i = 0 := Nat.lt_one_iff.mp hnot.2
    subst n hi0
    exact hss.ne (srr_zero_eq_srr_one_of_eq (by omega) hM)
  · rintro (hkn | hi1)
    · exact mdsInterpMatrix_strict_of_lt hk2 hi' hkn hM
    · by_cases hkn : k < n
      · exact mdsInterpMatrix_strict_of_lt hk2 hi' hkn hM
      · have hnk : n = k := le_antisymm (Nat.not_lt.mp hkn) hk
        subst n
        refine ssubset_iff_subset_ne.mpr
          ⟨mdsInterpMatrix_serviceRateRegion_subset_succ hM hi' (le_refl k), ?_⟩
        let j₀ : Fin k := ⟨0, by omega⟩
        let jᵢ : Fin k := ⟨i, by omega⟩
        have hj_ne : j₀ ≠ jᵢ := fun h ↦ by
          have hv := congrArg Fin.val h; simp [j₀, jᵢ] at hv; omega
        let d : Fin k → ℝ := fun j ↦ if j = j₀ ∨ j = jᵢ then 1 else 0
        have hd_mem : d ∈ TauCeti.serviceRateRegion G₁ (fun _ ↦ 1) := by
          let es : Fin 2 → TauCeti.RecoveryEdge G₁ :=
            ![sysEdge hM hi' (le_refl k) j₀ (by simp [j₀]),
              sysEdge hM hi' (le_refl k) jᵢ (by simp [jᵢ])]
          refine mem_serviceRateRegion_of_edges es (![1, 1])
            (fun t ↦ by fin_cases t <;> norm_num) (fun j ↦ ?_) (fun l ↦ ?_)
          · rw [Fin.sum_univ_two]
            by_cases h0 : j = j₀ <;> by_cases hi0 : j = jᵢ
            · exact absurd (h0.symm.trans hi0) hj_ne
            · subst h0; simp [es, sysEdge, d, hj_ne, hj_ne.symm]
            · subst hi0; simp [es, sysEdge, d, hj_ne, hj_ne.symm]
            · simp [es, sysEdge, d, Ne.symm h0, Ne.symm hi0, h0, hi0]
          · rw [Fin.sum_univ_two]
            have hes0 : (es 0).1.2 = {j₀} := by simp [es, sysEdge, j₀]
            have hes1 : (es 1).1.2 = {jᵢ} := by simp [es, sysEdge, jᵢ]
            rw [hes0, hes1]
            by_cases h0 : l = j₀ <;> by_cases hi0 : l = jᵢ
            · exact absurd (h0.symm.trans hi0) hj_ne
            · subst h0; simp [hj_ne]
            · subst hi0; simp [hj_ne.symm]
            · simp [h0, hi0]
        have hd_not : d ∉ TauCeti.serviceRateRegion G₀ (fun _ ↦ 1) := by
          intro hd
          obtain ⟨w, hw, hw_eq⟩ := TauCeti.mem_serviceRateRegion_one_iff_exists_isFracMatching.mp hd
          let H₀ := TauCeti.recoveryHypergraph G₀
          have hmem_j₀ : ∀ e : TauCeti.RecoveryEdge G₀,
              e.1.1 = j₀ ∨ e.1.1 = jᵢ → e ∈ H₀.incEdges j₀ := fun e he ↦ by
            rw [MultiHypergraph.mem_incEdges_iff]
            refine ⟨TauCeti.mem_recoveryHypergraph_edges G₀ e, ?_⟩
            rw [TauCeti.recoveryHypergraph_inc]
            rcases (isMinimalRecoverySet_mdsInterpMatrix_iff hM hi (le_refl k)).mp e.2 with
              ⟨hj, hR⟩ | ⟨_, hcard⟩
            · rcases he with h0 | h1
              · rw [hR, h0]; simp [j₀]
              · simp [h1, jᵢ] at hj
            · have huniv : e.1.2 = Finset.univ :=
                Finset.eq_univ_of_card e.1.2 (by simpa using hcard)
              rw [huniv]; exact Finset.mem_univ _
          have hdisj : Disjoint (H₀.edges.filter (fun e ↦ e.1.1 = j₀))
              (H₀.edges.filter (fun e ↦ e.1.1 = jᵢ)) := by
            rw [Finset.disjoint_left]
            intro e h1 h2
            exact hj_ne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
          have hsub : H₀.edges.filter (fun e ↦ e.1.1 = j₀) ∪
              H₀.edges.filter (fun e ↦ e.1.1 = jᵢ) ⊆ H₀.incEdges j₀ := by
            intro e he
            rcases Finset.mem_union.mp he with h1 | h2
            · exact hmem_j₀ e (Or.inl (Finset.mem_filter.mp h1).2)
            · exact hmem_j₀ e (Or.inr (Finset.mem_filter.mp h2).2)
          have hsum_le :
              d j₀ + d jᵢ ≤ ∑ e ∈ H₀.incEdges j₀, w e := by
            have hd0' : d j₀ = ∑ e ∈ H₀.edges.filter (fun e ↦ e.1.1 = j₀), w e := by
              rw [← hw_eq, TauCeti.serviceRateVec_apply]; congr!
            have hdi' : d jᵢ = ∑ e ∈ H₀.edges.filter (fun e ↦ e.1.1 = jᵢ), w e := by
              rw [← hw_eq, TauCeti.serviceRateVec_apply]; congr!
            rw [hd0', hdi', ← Finset.sum_union hdisj]
            exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ ↦
              hw.nonneg (TauCeti.mem_recoveryHypergraph_edges G₀ e)
          have hcap := hsum_le.trans (hw.sum_incEdges_le (by simp))
          simp [d] at hcap
          linarith
        exact fun heq ↦ hd_not (heq ▸ hd_mem)

end ErratumTwo

/-! ### Counterexample and obstruction to the Case-2 convex-combination step -/

section ErratumThree

/-- **Feasibility of the node-capacity-tight counterexample point in `G_4(7, 4)`.** For any
systematic MDS matrix `M : Matrix (Fin 4) (Fin (4 + 7)) F`, the vector
`d = ![9 / 4, 9 / 10, 1 / 20, 1 / 20]` satisfies the interior sum-rate and tight node-capacity
hypotheses (`0 ≤ d`, `A = {0}`, `∑ d = 13 / 4 < 4`, and `4 (d 0 - 1) + d 1 + d 2 + d 3 = 6`)
and belongs to `serviceRateRegion (G_4(7, 4)) 1` via an explicit 10-edge fractional matching. -/
theorem erratum3_mem_serviceRateRegion {F : Type*} [Field F]
    {M : Matrix (Fin 4) (Fin (4 + 7)) F} (hM : IsSystematicMDSMatrix M) :
    let G := mdsInterpMatrix M 4 (le_refl 4)
    let d : Fin 4 → ℝ := ![9 / 4, 9 / 10, 1 / 20, 1 / 20]
    (∀ j, 0 ≤ d j) ∧
      1 ≤ d 0 ∧ d 1 < 1 ∧ d 2 < 1 ∧ d 3 < 1 ∧
      ∑ j : Fin 4, d j = 13 / 4 ∧ ∑ j : Fin 4, d j < 4 ∧
      4 * (d 0 - 1) + (d 1 + d 2 + d 3) = 6 ∧
      d ∈ TauCeti.serviceRateRegion G (fun _ ↦ 1) := by
  dsimp only
  let G := mdsInterpMatrix M 4 (le_refl 4)
  let d : Fin 4 → ℝ := ![9 / 4, 9 / 10, 1 / 20, 1 / 20]
  let es : Fin 10 → TauCeti.RecoveryEdge G :=
    ![sysEdge hM (le_refl 4) (by decide) 0 (by decide),
      sysEdge hM (le_refl 4) (by decide) 1 (by decide),
      sysEdge hM (le_refl 4) (by decide) 2 (by decide),
      sysEdge hM (le_refl 4) (by decide) 3 (by decide),
      nonSysEdge hM (le_refl 4) (by decide) 0 {1, 4, 5, 6} (by decide) (by decide),
      nonSysEdge hM (le_refl 4) (by decide) 0 {3, 4, 5, 6} (by decide) (by decide),
      nonSysEdge hM (le_refl 4) (by decide) 0 {2, 4, 5, 6} (by decide) (by decide),
      nonSysEdge hM (le_refl 4) (by decide) 0 {2, 3, 5, 6} (by decide) (by decide),
      nonSysEdge hM (le_refl 4) (by decide) 0 {2, 3, 4, 6} (by decide) (by decide),
      nonSysEdge hM (le_refl 4) (by decide) 0 {2, 3, 4, 5} (by decide) (by decide)]
  let c : Fin 10 → ℝ := ![1, 9 / 10, 1 / 20, 1 / 20, 1 / 10, 1 / 5, 1 / 5, 1 / 4, 1 / 4, 1 / 4]
  have hmem : d ∈ TauCeti.serviceRateRegion G (fun _ ↦ 1) := by
    refine mem_serviceRateRegion_of_edges es c (fun t ↦ by fin_cases t <;> norm_num [c])
      (fun j ↦ ?_) (fun l ↦ ?_)
    · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
      fin_cases j <;> simp [es, c, d, sysEdge, nonSysEdge]; norm_num
    · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
      fin_cases l <;> simp [es, c, sysEdge, nonSysEdge] <;> norm_num
  refine ⟨fun j ↦ by fin_cases j <;> norm_num [d], by norm_num [d], by norm_num [d],
    by norm_num [d], by norm_num [d], ?_, ?_, ?_, hmem⟩
  · rw [Fin.sum_univ_four]; norm_num [d]
  · rw [Fin.sum_univ_four]; norm_num [d]
  · norm_num [d]

/-- **Sharp `{0, 1}` capacity obstruction in `G_4(7, 4)`.** Every vector `u` in
`serviceRateRegion (G_4(7, 4)) 1` satisfies `4 * (u 0 + u 1) + u 2 + u 3 ≤ 13`. -/
theorem erratum3_sharp_capacity_obstruction {F : Type*} [Field F]
    {M : Matrix (Fin 4) (Fin (4 + 7)) F} (hM : IsSystematicMDSMatrix M)
    {u : Fin 4 → ℝ}
    (hu : u ∈ TauCeti.serviceRateRegion (mdsInterpMatrix M 4 (le_refl 4)) (fun _ ↦ 1)) :
    4 * (u 0 + u 1) + u 2 + u 3 ≤ 13 := by
  have hb := sharp_capacity_bound_mdsInterpMatrix hM (le_refl 4) (by decide) hu {0, 1}
  have hdiff : Finset.univ \ ({0, 1} : Finset (Fin 4)) = {2, 3} := by decide
  have hfilt : Finset.univ.filter (fun j : Fin 4 ↦ 4 ≤ j.1) = ∅ := by decide
  have hA_card : ({0, 1} : Finset (Fin 4)).card = 2 := by decide
  have hsumA : ∑ j ∈ ({0, 1} : Finset (Fin 4)), u (Fin.castLE (le_refl 4) j) = u 0 + u 1 := by
    simp [Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1)]
  have hsumB : ∑ j ∈ ({2, 3} : Finset (Fin 4)), u (Fin.castLE (le_refl 4) j) = u 2 + u 3 := by
    simp [Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3)]
  rw [hdiff, hfilt, hA_card, hsumA, hsumB] at hb
  simp only [Finset.sum_empty, add_zero] at hb
  norm_num at hb
  linarith

/-- **Impossibility of the two-point convex decomposition at `G_4(7, 4)`.** The servable point
`d = ![9 / 4, 9 / 10, 1 / 20, 1 / 20]` admits no convex decomposition `(1 - t) • dA + t • dB`
into servable points `dA, dB ∈ serviceRateRegion (G_4(7, 4)) 1` satisfying the two endpoint
equality systems. -/
theorem erratum3_not_exists_convex_comb {F : Type*} [Field F]
    {M : Matrix (Fin 4) (Fin (4 + 7)) F} (hM : IsSystematicMDSMatrix M) :
    let G := mdsInterpMatrix M 4 (le_refl 4)
    let d : Fin 4 → ℝ := ![9 / 4, 9 / 10, 1 / 20, 1 / 20]
    ¬ ∃ (dA dB : Fin 4 → ℝ) (t : ℝ),
        0 ≤ t ∧ t ≤ 1 ∧ d = (1 - t) • dA + t • dB ∧
          dA ∈ TauCeti.serviceRateRegion G (fun _ ↦ 1) ∧
          4 * (dA 0 - 1) + (dA 1 + dA 2 + dA 3) = 6 ∧
          ∑ j : Fin 4, dA j = (4 + 4 - 1 - 1 : ℝ) / 4 + 1 ∧
          dB ∈ TauCeti.serviceRateRegion G (fun _ ↦ 1) ∧
          4 * (dB 0 - 1) + (dB 1 + dB 2 + dB 3) = 6 ∧
          ∑ j : Fin 4, dB j = 4 := by
  dsimp only
  rintro ⟨dA, dB, t, _ht0, _ht1, hconv, hA_mem, hA_cap, hA_sum, hB_mem, hB_cap, hB_sum⟩
  rw [Fin.sum_univ_four] at hA_sum hB_sum
  have hA_nonneg : ∀ j : Fin 4, 0 ≤ dA j := TauCeti.nonneg_of_mem_serviceRateRegion hA_mem
  have hA0_val : dA 0 = 5 / 2 := by linarith
  have hA_tail : dA 1 + dA 2 + dA 3 = 0 := by linarith
  have hA1 : dA 1 = 0 := by linarith [hA_nonneg 1, hA_nonneg 2, hA_nonneg 3]
  have hA2 : dA 2 = 0 := by linarith [hA_nonneg 1, hA_nonneg 2, hA_nonneg 3]
  have hA3 : dA 3 = 0 := by linarith [hA_nonneg 1, hA_nonneg 2, hA_nonneg 3]
  have hB0_val : dB 0 = 2 := by linarith
  have hc0 := congrFun hconv 0
  have hc1 := congrFun hconv 1
  have hc2 := congrFun hconv 2
  have hc3 := congrFun hconv 3
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] at hc0 hc1 hc2 hc3
  have ht_val : t = 1 / 2 := by rw [hA0_val, hB0_val] at hc0; linarith
  have hB1_val : dB 1 = 9 / 5 := by rw [hA1, ht_val] at hc1; linarith
  have hB2_val : dB 2 = 1 / 10 := by rw [hA2, ht_val] at hc2; linarith
  have hB3_val : dB 3 = 1 / 10 := by rw [hA3, ht_val] at hc3; linarith
  have hobs := erratum3_sharp_capacity_obstruction hM hB_mem
  rw [hB0_val, hB1_val, hB2_val, hB3_val] at hobs
  norm_num at hobs

local instance instFactPrime13Errata : Fact (Nat.Prime 13) := ⟨by decide⟩

/-- **Concrete `ZMod 13` counterexample (`k = 4, i = 4, n = 7`, `13 ≥ 12`).** There exists a
genuine systematic MDS matrix over `ZMod 13` such that `![9 / 4, 9 / 10, 1 / 20, 1 / 20]` is
servable in `G_4(7, 4)`, satisfies the interior sum-rate and tight node-capacity hypotheses, and
admits no servable two-point convex decomposition between the boundary endpoints. -/
theorem erratum3_zmod13_counterexample :
    4 + 7 + 1 ≤ Fintype.card (ZMod 13) ∧
    ∃ M : Matrix (Fin 4) (Fin (4 + 7)) (ZMod 13), IsSystematicMDSMatrix M ∧
      let G := mdsInterpMatrix M 4 (le_refl 4)
      let d : Fin 4 → ℝ := ![9 / 4, 9 / 10, 1 / 20, 1 / 20]
      (∑ j : Fin 4, d j = 13 / 4 ∧ ∑ j : Fin 4, d j < 4 ∧
        4 * (d 0 - 1) + (d 1 + d 2 + d 3) = 6 ∧
        d ∈ TauCeti.serviceRateRegion G (fun _ ↦ 1)) ∧
      ¬ ∃ (dA dB : Fin 4 → ℝ) (t : ℝ),
          0 ≤ t ∧ t ≤ 1 ∧ d = (1 - t) • dA + t • dB ∧
            dA ∈ TauCeti.serviceRateRegion G (fun _ ↦ 1) ∧
            4 * (dA 0 - 1) + (dA 1 + dA 2 + dA 3) = 6 ∧
            ∑ j : Fin 4, dA j = (4 + 4 - 1 - 1 : ℝ) / 4 + 1 ∧
            dB ∈ TauCeti.serviceRateRegion G (fun _ ↦ 1) ∧
            4 * (dB 0 - 1) + (dB 1 + dB 2 + dB 3) = 6 ∧
            ∑ j : Fin 4, dB j = 4 := by
  have hcard : 4 + 7 + 1 ≤ Fintype.card (ZMod 13) := by decide
  obtain ⟨M, hM⟩ := exists_systematicMDSMatrix_of_le_card (F := ZMod 13) (k := 4) (n := 7)
    (by decide) (by decide)
  have hmem := erratum3_mem_serviceRateRegion hM
  have hno := erratum3_not_exists_convex_comb hM
  exact ⟨hcard, M, hM, ⟨hmem.2.2.2.2.2.1, hmem.2.2.2.2.2.2.1, hmem.2.2.2.2.2.2.2.1,
    hmem.2.2.2.2.2.2.2.2⟩, hno⟩

/-- **Repaired necessary condition for two-point node-capacity-tight convex decompositions.**
Whenever `2 ≤ k`, `1 ≤ i ≤ k`, `n + 1 = k + i`, and a vector `d` is a nonnegative combination
`(1 - t) • dA + t • dB` (`0 ≤ t`) of two servable vectors
`dA, dB ∈ serviceRateRegion (G_i(n, k)) 1` satisfying the two endpoint equalities relative to
`A ⊆ Fin i` (`B = Finset.univ \ A`), the `{A ∪ {b}}` capacity bounds force `dB b ≤ 1` for all
`b ∈ B`, `∑ b ∈ B, dB b = |B| - 1`, and consequently `(|B| - 1) * d b ≤ ∑ m ∈ B, d m` for every
`b ∈ B`. -/
theorem erratum3_repaired_two_point_necessary_cond {F : Type*} [Field F] {k n i : ℕ}
    (hk2 : 2 ≤ k) (hi1 : 1 ≤ i) (hi : i ≤ k) (hn : n + 1 = k + i)
    {M : Matrix (Fin k) (Fin (k + n)) F} (hM : IsSystematicMDSMatrix M)
    (A : Finset (Fin i)) {d dA dB : Fin k → ℝ} {t : ℝ}
    (ht0 : 0 ≤ t) (hconv : d = (1 - t) • dA + t • dB)
    (hA_mem : dA ∈ TauCeti.serviceRateRegion (mdsInterpMatrix M i hi) (fun _ ↦ 1))
    (hA_cap : (k : ℝ) * (∑ j ∈ A, (dA (Fin.castLE hi j) - 1) +
        ∑ j : Fin k with i ≤ j.1, dA j) +
        ∑ j ∈ Finset.univ \ A, dA (Fin.castLE hi j) =
      (k : ℝ) + (i : ℝ) - 1 - (A.card : ℝ))
    (hA_sum : ∑ j : Fin k, dA j =
      ((k : ℝ) + (i : ℝ) - 1 - (A.card : ℝ)) / (k : ℝ) + (A.card : ℝ))
    (hB_mem : dB ∈ TauCeti.serviceRateRegion (mdsInterpMatrix M i hi) (fun _ ↦ 1))
    (hB_cap : (k : ℝ) * (∑ j ∈ A, (dB (Fin.castLE hi j) - 1) +
        ∑ j : Fin k with i ≤ j.1, dB j) +
        ∑ j ∈ Finset.univ \ A, dB (Fin.castLE hi j) =
      (k : ℝ) + (i : ℝ) - 1 - (A.card : ℝ))
    (hB_sum : ∑ j : Fin k, dB j = (i : ℝ)) :
    (∀ b ∈ Finset.univ \ A, dB (Fin.castLE hi b) ≤ 1) ∧
      ∑ b ∈ Finset.univ \ A, dB (Fin.castLE hi b) =
        ((Finset.univ \ A).card : ℝ) - 1 ∧
      ∀ b ∈ Finset.univ \ A,
        (((Finset.univ \ A).card : ℝ) - 1) * d (Fin.castLE hi b) ≤
          ∑ m ∈ Finset.univ \ A, d (Fin.castLE hi m) := by
  let B := Finset.univ \ A
  have hk_gt1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk2
  have hk_ne : (k : ℝ) ≠ 0 := by linarith
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := sub_pos.mpr hk_gt1
  have hk1_ne : (k : ℝ) - 1 ≠ 0 := hk1_pos.ne'
  have hB_card_real : (B.card : ℝ) = (i : ℝ) - (A.card : ℝ) := by
    have hc : B.card = i - A.card := by
      simp [B, Finset.card_univ_sdiff]
    have hle : A.card ≤ i := by
      simpa using Finset.card_le_univ A
    rw [hc, Nat.cast_sub hle]
  have hA_split := sum_fin_split_partition hi A dA
  have hA_sub : ∑ j ∈ A, (dA (Fin.castLE hi j) - 1) =
      ∑ j ∈ A, dA (Fin.castLE hi j) - (A.card : ℝ) := by
    simp [Finset.sum_sub_distrib]
  rw [hA_sub] at hA_cap
  change (k : ℝ) * (∑ j ∈ A, dA (Fin.castLE hi j) - (A.card : ℝ) +
      ∑ j : Fin k with i ≤ j.1, dA j) + ∑ j ∈ B, dA (Fin.castLE hi j) =
    (k : ℝ) + (i : ℝ) - 1 - (A.card : ℝ) at hA_cap
  rw [mul_add, mul_sub] at hA_cap
  change ∑ j : Fin k, dA j =
      ∑ j ∈ A, dA (Fin.castLE hi j) + ∑ j ∈ B, dA (Fin.castLE hi j) +
        ∑ j : Fin k with i ≤ j.1, dA j at hA_split
  have hSA_eq : ∑ j ∈ B, dA (Fin.castLE hi j) = 0 := by
    have hmul : (k : ℝ) * (∑ j : Fin k, dA j) =
        (k : ℝ) + (i : ℝ) - 1 - (A.card : ℝ) + (k : ℝ) * (A.card : ℝ) := by
      rw [hA_sum]; field_simp [hk_ne]
    rw [hA_split, mul_add, mul_add] at hmul
    have hlin : ((k : ℝ) - 1) * ∑ j ∈ B, dA (Fin.castLE hi j) = 0 := by linarith
    exact (mul_eq_zero.mp hlin).resolve_left hk1_ne
  have hA_zero : ∀ b ∈ B, dA (Fin.castLE hi b) = 0 := by
    have hnn : ∀ b ∈ B, 0 ≤ dA (Fin.castLE hi b) := fun b _ ↦
      TauCeti.nonneg_of_mem_serviceRateRegion hA_mem _
    exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hSA_eq
  have hB_split := sum_fin_split_partition hi A dB
  have hB_sub : ∑ j ∈ A, (dB (Fin.castLE hi j) - 1) =
      ∑ j ∈ A, dB (Fin.castLE hi j) - (A.card : ℝ) := by
    simp [Finset.sum_sub_distrib]
  rw [hB_sub] at hB_cap
  change (k : ℝ) * (∑ j ∈ A, dB (Fin.castLE hi j) - (A.card : ℝ) +
      ∑ j : Fin k with i ≤ j.1, dB j) + ∑ j ∈ B, dB (Fin.castLE hi j) =
    (k : ℝ) + (i : ℝ) - 1 - (A.card : ℝ) at hB_cap
  rw [mul_add, mul_sub] at hB_cap
  change ∑ j : Fin k, dB j =
      ∑ j ∈ A, dB (Fin.castLE hi j) + ∑ j ∈ B, dB (Fin.castLE hi j) +
        ∑ j : Fin k with i ≤ j.1, dB j at hB_split
  have hSB_eq : ∑ j ∈ B, dB (Fin.castLE hi j) = (B.card : ℝ) - 1 := by
    have hB_mul : (k : ℝ) * ∑ j : Fin k, dB j = (k : ℝ) * (i : ℝ) :=
      congrArg ((k : ℝ) * ·) hB_sum
    rw [hB_split, mul_add, mul_add] at hB_mul
    have hlin : ((k : ℝ) - 1) * ∑ j ∈ B, dB (Fin.castLE hi j) =
        ((k : ℝ) - 1) * ((i : ℝ) - (A.card : ℝ) - 1) := by linarith
    rw [← hB_card_real] at hlin
    exact mul_left_cancel₀ hk1_ne hlin
  have hB_le_one : ∀ b ∈ B, dB (Fin.castLE hi b) ≤ 1 := fun b hb ↦ by
    have hb_not : b ∉ A := (Finset.mem_sdiff.mp hb).2
    have hkn : k ≤ n := by omega
    have hbound := sharp_capacity_bound_mdsInterpMatrix hM hi hkn hB_mem (insert b A)
    have hcard_ins : ((insert b A).card : ℝ) = (A.card : ℝ) + 1 := by
      rw [Finset.card_insert_of_notMem hb_not]; simp
    have hsdiff_eq : Finset.univ \ insert b A = B.erase b := by
      ext x; simp [B, Finset.mem_erase]
    have hsum_ins :
        ∑ j ∈ insert b A, dB (Fin.castLE hi j) =
          dB (Fin.castLE hi b) + ∑ j ∈ A, dB (Fin.castLE hi j) :=
      Finset.sum_insert hb_not
    have hsum_erase :
        ∑ j ∈ B.erase b, dB (Fin.castLE hi j) + dB (Fin.castLE hi b) =
          ∑ j ∈ B, dB (Fin.castLE hi j) :=
      Finset.sum_erase_add B (fun j ↦ dB (Fin.castLE hi j)) hb
    have hn_real : (n : ℝ) = (k : ℝ) + (i : ℝ) - 1 := by
      have h1 : (n : ℝ) + 1 = (k : ℝ) + (i : ℝ) := by exact_mod_cast hn
      linarith
    rw [hcard_ins, hsdiff_eq, hsum_ins, hn_real] at hbound
    rw [mul_add, mul_add, add_mul, one_mul] at hbound
    have hmul : ((k : ℝ) - 1) * dB (Fin.castLE hi b) ≤ (k : ℝ) - 1 := by linarith
    exact (mul_le_iff_le_one_right hk1_pos).mp hmul
  refine ⟨hB_le_one, hSB_eq, fun b hb ↦ ?_⟩
  have hb_card : (0 : ℝ) ≤ (B.card : ℝ) - 1 := by
    have hpos : 1 ≤ B.card := Finset.card_pos.mpr ⟨b, hb⟩
    have h1 : (1 : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hpos
    linarith
  have hd_eq : ∀ m ∈ B, d (Fin.castLE hi m) = t * dB (Fin.castLE hi m) := fun m hm ↦ by
    have hpt := congrFun hconv (Fin.castLE hi m)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hA_zero m hm, mul_zero, zero_add] at hpt
    exact hpt
  have hd_le_t : d (Fin.castLE hi b) ≤ t := by
    rw [hd_eq b hb]
    simpa using mul_le_mul_of_nonneg_left (hB_le_one b hb) ht0
  have hd_sum : ∑ m ∈ B, d (Fin.castLE hi m) = t * ((B.card : ℝ) - 1) := by
    calc ∑ m ∈ B, d (Fin.castLE hi m)
        = ∑ m ∈ B, t * dB (Fin.castLE hi m) := Finset.sum_congr rfl hd_eq
      _ = t * ∑ m ∈ B, dB (Fin.castLE hi m) := (Finset.mul_sum _ _ _).symm
      _ = t * ((B.card : ℝ) - 1) := by rw [hSB_eq]
  rw [hd_sum, mul_comm t]
  exact mul_le_mul_of_nonneg_left hd_le_t hb_card

end ErratumThree

end Papers.arxiv_2504_17244
