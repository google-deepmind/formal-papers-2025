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

public import Papers.arxiv_2504_17244.TightBoundaryPolytopes
public import Papers.arxiv_2504_17244.InclusionAndGreedy

/-!
# Special Regimes: Systematic `S_k(k + 1, k)` and Unique Greedy Regime `k ≤ n ≤ k + i - 2`

This module formalizes Section 6.3 (`\mathcal{S}_k(k+1, k)` of systematic coding, Lemma 2,
Theorem 5, and Figure 8 left `\label{mds_example}` for `G_3(4, 3)`) and
Section 6.5 (`k \le n < k + i - 1`, Theorem 7 `\label{thm:greedy_optimal}`) of Ly and Soljanin
(*Service Rate Regions of MDS Codes & Fractional Matchings in Quasi-uniform Hypergraphs*,
`arXiv:2504.17244v2`) under standard Lean axioms.

## Main declarations

- `sum_pair_le_two_of_mem_serviceRateRegion_add_one`: pairwise vertex-cover upper bound
  `d a + d b ≤ 2` (`Lemma 2`, L1335).
- `serviceRateRegion_systematic_add_one_iff`,
  `serviceRateRegion_systematic_add_one_iff_pairwise`: exact polytope characterization of
  `S_k(k + 1, k)` (`Theorem 5`, Eqs. (14)–(16)), together with the algebraic deduction of Eq. (16)
  from Eqs. (14)–(15).
- `figureEight_left_G343`: concrete `G_3(4, 3)` witness over `ZMod 11`, H-representation, and
  exact 5-vertex convex hull `{0, (2,0,0), (0,2,0), (0,0,2), (1,1,1)}` matching Figure 8 (left).
- `greedyOptimalDemand`, `greedyOptimalDemand_mem_serviceRateRegion`,
  `eq_greedyOptimalMatching_of_sum_eq_of_le_add_sub_two`,
  `serviceRateRegion_unique_of_sum_eq_of_le_add_sub_two`: unique maximum sum-rate point
  `(1, ..., 1, 0, ..., 0)` and uniqueness of the Greedy matching in the regime
  `k ≤ n ≤ k + i - 2` (`Theorem 7`).

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2504_17244

open scoped Matrix

/-! ### Private fractional-matching builder for `S_k(k + 1, k)` -/

section Helpers

private lemma mem_serviceRateRegion_of_edges_sr {F α : Type*} [Field F] [Fintype α] {k n : ℕ}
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

end Helpers

/-! ### Section 6.3: `S_k(k + 1, k)` and Figure 8 left (`G_3(4, 3)`) -/

section SystematicAddOne

/-- **Section 6.3 Lemma 2 (L1335–1346)**: in `S_k(k + 1, k)` (`2 ≤ k`), every distinct pair of
object demands satisfies `d a + d b ≤ 2`. -/
theorem sum_pair_le_two_of_mem_serviceRateRegion_add_one {F : Type*} [Field F] {k : ℕ}
    (hk2 : 2 ≤ k) {M : Matrix (Fin k) (Fin (k + (k + 1))) F} (hM : IsSystematicMDSMatrix M)
    {d : Fin k → ℝ}
    (hd : d ∈ TauCeti.serviceRateRegion (mdsInterpMatrix M k (le_refl k)) (fun _ ↦ 1))
    {a b : Fin k} (hab : a ≠ b) :
    d a + d b ≤ 2 := by
  classical
  have hk : k ≤ k + 1 := by omega
  let G := mdsInterpMatrix M k (le_refl k)
  let HauxI := auxInducedRecoveryHypergraph G k (le_refl k) hk {a, b}
  let la : Fin (k + 1) := ⟨a.1, lt_of_lt_of_le a.2 hk⟩
  let lb : Fin (k + 1) := ⟨b.1, lt_of_lt_of_le b.2 hk⟩
  have hlab : la ≠ lb := fun h ↦ hab (Fin.ext (by simpa [la, lb] using congrArg Fin.val h))
  let y : Fin (k + 1) ⊕ Fin k → ℝ := fun v ↦
    if v = Sum.inl la ∨ v = Sum.inl lb then 1 else 0
  have hy0 : ∀ v, 0 ≤ y v := fun v ↦ by dsimp only [y]; split_ifs <;> norm_num
  have hy_cov : HauxI.IsFracVertexCover y := by
    rw [MultiHypergraph.isFracVertexCover_iff]
    refine ⟨fun v _ ↦ hy0 v, fun e he ↦ ?_⟩
    have he_ab : e.1.1 = a ∨ e.1.1 = b := by
      simpa [Finset.mem_insert, Finset.mem_singleton] using
        mem_auxInducedRecoveryHypergraph_edges_iff.mp he
    rw [auxInducedRecoveryHypergraph_inc_of_mem he]
    rcases (isMinimalRecoverySet_mdsInterpMatrix_iff hM (le_refl k) hk).mp e.2 with
      ⟨hj, hR⟩ | ⟨_, hcard⟩
    · rw [auxRecoveryHypergraph_inc_sys G k (le_refl k) hk (by rw [hR, Finset.card_singleton]) hj]
      rcases he_ab with ha | hb
      · have hmem : Sum.inl la ∈
            ({Sum.inl ⟨e.1.1.1, lt_of_lt_of_le (lt_of_lt_of_le hj (le_refl k)) hk⟩,
              Sum.inr ⟨e.1.1.1, hj⟩} : Finset (Fin (k + 1) ⊕ Fin k)) := by
          rw [Finset.mem_insert]; left
          exact congrArg Sum.inl (Fin.ext (by simp [la, ha]))
        calc (1 : ℝ) = y (Sum.inl la) := by simp [y]
          _ ≤ ∑ v ∈ _, y v := Finset.single_le_sum (f := y) (fun v _ ↦ hy0 v) hmem
      · have hmem : Sum.inl lb ∈
            ({Sum.inl ⟨e.1.1.1, lt_of_lt_of_le (lt_of_lt_of_le hj (le_refl k)) hk⟩,
              Sum.inr ⟨e.1.1.1, hj⟩} : Finset (Fin (k + 1) ⊕ Fin k)) := by
          rw [Finset.mem_insert]; left
          exact congrArg Sum.inl (Fin.ext (by simp [lb, hb]))
        calc (1 : ℝ) = y (Sum.inl lb) := by simp [y]
          _ ≤ ∑ v ∈ _, y v := Finset.single_le_sum (f := y) (fun v _ ↦ hy0 v) hmem
    · have hnot : ¬(e.1.2.card = 1 ∧ e.1.1.1 < k) := fun ⟨hc, _⟩ ↦ by omega
      rw [auxRecoveryHypergraph_inc_nonSys G k (le_refl k) hk hnot]
      have hex : la ∈ e.1.2 ∨ lb ∈ e.1.2 := by
        by_contra hnone
        push Not at hnone
        have hsub : e.1.2 ⊆ (Finset.univ.erase la).erase lb := by
          intro l hl
          refine Finset.mem_erase.mpr ⟨fun hlb ↦ hnone.2 (hlb ▸ hl),
            Finset.mem_erase.mpr ⟨fun hla ↦ hnone.1 (hla ▸ hl), Finset.mem_univ _⟩⟩
        have hle := Finset.card_le_card hsub
        have hl_mem : lb ∈ Finset.univ.erase la :=
          Finset.mem_erase.mpr ⟨hlab.symm, Finset.mem_univ _⟩
        rw [Finset.card_erase_of_mem hl_mem, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin, hcard] at hle
        omega
      let emb : Fin (k + 1) ↪ Fin (k + 1) ⊕ Fin k := ⟨Sum.inl, Sum.inl_injective⟩
      rcases hex with hla | hlb
      · have hmem : Sum.inl la ∈ e.1.2.map emb := Finset.mem_map.mpr ⟨la, hla, rfl⟩
        calc (1 : ℝ) = y (Sum.inl la) := by simp [y]
          _ ≤ ∑ v ∈ e.1.2.map emb, y v := Finset.single_le_sum (f := y) (fun v _ ↦ hy0 v) hmem
      · have hmem : Sum.inl lb ∈ e.1.2.map emb := Finset.mem_map.mpr ⟨lb, hlb, rfl⟩
        calc (1 : ℝ) = y (Sum.inl lb) := by simp [y]
          _ ≤ ∑ v ∈ e.1.2.map emb, y v := Finset.single_le_sum (f := y) (fun v _ ↦ hy0 v) hmem
  have hy_sz : HauxI.vertexCoverSize y = 2 := by
    rw [MultiHypergraph.vertexCoverSize_def]
    have hsub : {Sum.inl la, Sum.inl lb} ⊆ HauxI.verts := by
      have ha_edge : sysRecoveryEdge hM (le_refl k) hk a a.2 ∈ HauxI.edges :=
        mem_auxInducedRecoveryHypergraph_edges_iff.mpr (Finset.mem_insert_self _ _)
      have hb_edge : sysRecoveryEdge hM (le_refl k) hk b b.2 ∈ HauxI.edges :=
        mem_auxInducedRecoveryHypergraph_edges_iff.mpr
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hla_mem : Sum.inl la ∈ HauxI.inc (sysRecoveryEdge hM (le_refl k) hk a a.2) := by
        rw [auxInducedRecoveryHypergraph_inc_of_mem ha_edge,
          auxRecoveryHypergraph_inc_sys _ k (le_refl k) hk rfl a.2]
        exact Finset.mem_insert_self _ _
      have hlb_mem : Sum.inl lb ∈ HauxI.inc (sysRecoveryEdge hM (le_refl k) hk b b.2) := by
        rw [auxInducedRecoveryHypergraph_inc_of_mem hb_edge,
          auxRecoveryHypergraph_inc_sys _ k (le_refl k) hk rfl b.2]
        exact Finset.mem_insert_self _ _
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact HauxI.mem_verts_of_mem_inc hla_mem
      · exact HauxI.mem_verts_of_mem_inc hlb_mem
    have hzero : ∀ v ∈ HauxI.verts, v ∉ ({Sum.inl la, Sum.inl lb} :
        Finset (Fin (k + 1) ⊕ Fin k)) → y v = 0 := fun v _ hv ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      simp [y, hv.1, hv.2]
    have hsum_eq : ∑ v ∈ HauxI.verts, y v =
        ∑ v ∈ ({Sum.inl la, Sum.inl lb} : Finset (Fin (k + 1) ⊕ Fin k)), y v :=
      (Finset.sum_subset hsub hzero).symm
    have hpair_ne : (Sum.inl la : Fin (k + 1) ⊕ Fin k) ≠ Sum.inl lb := fun h ↦
      hlab (Sum.inl.inj h)
    rw [hsum_eq, Finset.sum_pair hpair_ne]
    simp [y]
    norm_num
  have hsum := sum_subset_le_auxInducedVertexCoverNumber_of_mem_serviceRateRegion
    hM hk2 (le_refl k) hk {a, b} hd
  rw [Finset.sum_pair hab] at hsum
  exact hsum.trans ((MultiHypergraph.vertexCoverNumber_le_vertexCoverSize hy_cov).trans_eq hy_sz)

private lemma mem_serviceRateRegion_add_one_of_pairwise {F : Type*} [Field F] {k : ℕ}
    (hk2 : 2 ≤ k) {M : Matrix (Fin k) (Fin (k + (k + 1))) F} (hM : IsSystematicMDSMatrix M)
    {d : Fin k → ℝ} (hd0 : ∀ j : Fin k, 0 ≤ d j)
    (hpair : ∀ a b : Fin k, a ≠ b → d a + d b ≤ 2) :
    d ∈ TauCeti.serviceRateRegion (mdsInterpMatrix M k (le_refl k)) (fun _ ↦ 1) := by
  classical
  have hk : k ≤ k + 1 := by omega
  let G := mdsInterpMatrix M k (le_refl k)
  by_cases hle1 : ∀ j : Fin k, d j ≤ 1
  · let es : Fin k → TauCeti.RecoveryEdge G := fun j ↦
      sysRecoveryEdge hM (le_refl k) hk j j.2
    refine mem_serviceRateRegion_of_edges_sr es d hd0 (fun j ↦ ?_) (fun l ↦ ?_)
    · have hid : ∀ t : Fin k, (es t).1.1 = t := fun _ ↦ rfl
      simp only [hid, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · by_cases hl : l.1 < k
      · let j₀ : Fin k := ⟨l.1, hl⟩
        rw [Finset.sum_eq_single j₀]
        · have hmem : l ∈ (es j₀).1.2 := by simp [es, j₀]
          simp [hmem, hle1 j₀]
        · intro j _ hj
          have hnot : l ∉ (es j).1.2 := fun h ↦ by
            simp only [es, sysRecoveryEdge_set, Finset.mem_singleton, Fin.ext_iff] at h
            exact hj (Fin.ext h.symm)
          simp [hnot]
        · simp
      · refine (Finset.sum_eq_zero fun j _ ↦ ?_).trans_le zero_le_one
        have hnot : l ∉ (es j).1.2 := fun h ↦ by
          simp only [es, sysRecoveryEdge_set, Finset.mem_singleton, Fin.ext_iff] at h
          omega
        simp [hnot]
  · push Not at hle1
    obtain ⟨a, ha⟩ := hle1
    let la : Fin (k + 1) := ⟨a.1, lt_of_lt_of_le a.2 hk⟩
    have hother : ∀ b : Fin k, b ≠ a → d b < 1 := fun b hba ↦ by
      have h2 := hpair a b hba.symm
      linarith
    have ha_le2 : d a ≤ 2 := by
      let b₀ : Fin k := if a.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      have hb₀ : b₀ ≠ a := by
        intro h
        have hval := congrArg Fin.val h
        by_cases ha0 : a.1 = 0
        · simp [b₀, ha0] at hval
        · simp [b₀, ha0] at hval; exact ha0 hval.symm
      have h2 := hpair a b₀ hb₀.symm
      linarith [hd0 b₀]
    let δ : ℝ := d a - 1
    have hδ0 : 0 ≤ δ := by dsimp only [δ]; linarith
    have hδ1 : δ ≤ 1 := by dsimp only [δ]; linarith
    let S : Finset (Fin (k + 1)) := Finset.univ.erase la
    have hScard : S.card = k := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    let e_ns : TauCeti.RecoveryEdge G :=
      ⟨(a, S), (isMinimalRecoverySet_mdsInterpMatrix_iff hM (le_refl k) hk).mpr
        (Or.inr ⟨fun _ hmem ↦ (Finset.mem_erase.mp hmem).1 rfl, hScard⟩)⟩
    let es : Option (Fin k) → TauCeti.RecoveryEdge G := fun t ↦ match t with
      | none => e_ns
      | some j => sysRecoveryEdge hM (le_refl k) hk j j.2
    let c : Option (Fin k) → ℝ := fun t ↦ match t with
      | none => δ
      | some j => if j = a then 1 else d j
    refine mem_serviceRateRegion_of_edges_sr es c (fun t ↦ ?_) (fun j ↦ ?_) (fun l ↦ ?_)
    · rcases t with _ | j
      · exact hδ0
      · dsimp only [c]
        split_ifs
        · exact zero_le_one
        · exact hd0 j
    · rw [Fintype.sum_option]
      have hsys : ∀ t : Fin k, (es (some t)).1.1 = t := fun _ ↦ rfl
      simp only [hsys, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, es, e_ns, c]
      by_cases hja : j = a
      · subst hja; simp [δ]
      · have hne : a ≠ j := Ne.symm hja
        simp [hne, hja]
    · rw [Fintype.sum_option]
      by_cases hl : l.1 < k
      · let j₀ : Fin k := ⟨l.1, hl⟩
        have hsys_l :
            (∑ t : Fin k, if l ∈ (es (some t)).1.2 then c (some t) else 0) = c (some j₀) := by
          rw [Finset.sum_eq_single j₀]
          · have hmem : l ∈ (es (some j₀)).1.2 := by simp [es, j₀]
            simp [hmem]
          · intro t _ ht
            have hnot : l ∉ (es (some t)).1.2 := fun h ↦ by
              simp only [es, sysRecoveryEdge_set, Finset.mem_singleton, Fin.ext_iff] at h
              exact ht (Fin.ext h.symm)
            simp [hnot]
          · simp
        rw [hsys_l]
        by_cases hja : j₀ = a
        · have hla : l = la := Fin.ext (by simpa [j₀, la] using congrArg Fin.val hja)
          have hnot_ns : l ∉ (es none).1.2 := by
            simp [es, e_ns, S, hla]
          simp [hnot_ns, c, hja]
        · have hla : l ≠ la := fun h ↦ hja (Fin.ext (by simpa [j₀, la] using congrArg Fin.val h))
          have hmem_ns : l ∈ (es none).1.2 := by
            simp [es, e_ns, S, hla]
          simp only [hmem_ns, ↓reduceIte, c, hja]
          have h2 := hpair j₀ a hja
          dsimp only [δ]
          linarith
      · have hsys_zero :
            (∑ t : Fin k, if l ∈ (es (some t)).1.2 then c (some t) else 0) = 0 := by
          refine Finset.sum_eq_zero fun t _ ↦ ?_
          have hnot : l ∉ (es (some t)).1.2 := fun h ↦ by
            simp only [es, sysRecoveryEdge_set, Finset.mem_singleton, Fin.ext_iff] at h
            omega
          simp [hnot]
        have hla : l ≠ la := fun h ↦ hl (by rw [h]; exact a.2)
        have hmem_ns : l ∈ (es none).1.2 := by simp [es, e_ns, S, hla]
        rw [hsys_zero, add_zero]
        simp [hmem_ns, c, hδ1]

/-- **Section 6.3 Theorem 5 (`eq:non-negative-k+1`, `eq:vertex-cover-k+1`,
`eq:node-capacity-k+1`)**: the service rate region `S_k(k + 1, k)` (`2 ≤ k`) is characterized by
nonnegativity, the pairwise vertex-cover inequalities `d a + d b ≤ 2`, and the node-capacity
inequality at `A = {j : Fin k | 1 < d j}`. -/
theorem serviceRateRegion_systematic_add_one_iff {F : Type*} [Field F] {k : ℕ}
    (hk2 : 2 ≤ k) {M : Matrix (Fin k) (Fin (k + (k + 1))) F} (hM : IsSystematicMDSMatrix M)
    {d : Fin k → ℝ} :
    d ∈ TauCeti.serviceRateRegion (mdsInterpMatrix M k (le_refl k)) (fun _ ↦ 1) ↔
      (∀ j : Fin k, 0 ≤ d j) ∧
        (∀ a b : Fin k, a ≠ b → d a + d b ≤ 2) ∧
        let A := @Finset.filter (Fin k) (fun j ↦ 1 < d j) (Classical.decPred _) Finset.univ
        (k : ℝ) * (∑ j ∈ A, d j - (A.card : ℝ)) + ∑ j ∈ Finset.univ \ A, d j ≤
          (k : ℝ) + 1 - (A.card : ℝ) := by
  classical
  have hk : k ≤ k + 1 := by omega
  constructor
  · intro hd
    refine ⟨TauCeti.nonneg_of_mem_serviceRateRegion hd,
      fun a b hab ↦ sum_pair_le_two_of_mem_serviceRateRegion_add_one hk2 hM hd hab, ?_⟩
    dsimp only
    let A := @Finset.filter (Fin k) (fun j ↦ 1 < d j) (Classical.decPred _) Finset.univ
    have hb := sharp_capacity_bound_mdsInterpMatrix hM (le_refl k) hk hd A
    have hfilt : Finset.univ.filter (fun j : Fin k ↦ k ≤ j.1) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro j hj; exact absurd (Finset.mem_filter.mp hj).2 (Nat.not_le.mpr j.2)
    rw [hfilt, Finset.sum_empty, add_zero] at hb
    simp only [Fin.castLE_refl, Nat.cast_add, Nat.cast_one] at hb
    linarith
  · rintro ⟨hd0, hpair, _⟩
    exact mem_serviceRateRegion_add_one_of_pairwise hk2 hM hd0 hpair

/-- **Section 6.3 pairwise characterization of `S_k(k + 1, k)`**: for `2 ≤ k`, the node-capacity
inequality of Theorem 5 is already implied by nonnegativity and pairwise bounds `d a + d b ≤ 2`.
-/
theorem serviceRateRegion_systematic_add_one_iff_pairwise {F : Type*} [Field F] {k : ℕ}
    (hk2 : 2 ≤ k) {M : Matrix (Fin k) (Fin (k + (k + 1))) F} (hM : IsSystematicMDSMatrix M)
    {d : Fin k → ℝ} :
    d ∈ TauCeti.serviceRateRegion (mdsInterpMatrix M k (le_refl k)) (fun _ ↦ 1) ↔
      (∀ j : Fin k, 0 ≤ d j) ∧ ∀ a b : Fin k, a ≠ b → d a + d b ≤ 2 :=
  ⟨fun hd ↦ ⟨TauCeti.nonneg_of_mem_serviceRateRegion hd,
      fun _ _ hab ↦ sum_pair_le_two_of_mem_serviceRateRegion_add_one hk2 hM hd hab⟩,
    fun ⟨hd0, hpair⟩ ↦ mem_serviceRateRegion_add_one_of_pairwise hk2 hM hd0 hpair⟩

local instance instFactPrime11SR : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- **Figure 8 (left, L1651–1715): `S_3(4, 3)` over `ZMod 11`**:
establishes existence of a systematic `[7, 3]` MDS matrix over `ZMod 11`, its exact half-space
characterization `{d ≥ 0 | d 0 + d 1 ≤ 2, d 0 + d 2 ≤ 2, d 1 + d 2 ≤ 2}`, and exact equality
with the convex hull of the 5 vertices `(0,0,0), (2,0,0), (0,2,0), (0,0,2), (1,1,1)`. -/
theorem figureEight_left_G343 :
    3 + 4 + 1 ≤ Fintype.card (ZMod 11) ∧
    ∃ M : Matrix (Fin 3) (Fin (3 + 4)) (ZMod 11), IsSystematicMDSMatrix M ∧
      let G := mdsInterpMatrix M 3 (le_refl 3)
      (∀ d : Fin 3 → ℝ, d ∈ TauCeti.serviceRateRegion G (fun _ ↦ 1) ↔
        (∀ j : Fin 3, 0 ≤ d j) ∧
          d 0 + d 1 ≤ 2 ∧ d 0 + d 2 ≤ 2 ∧ d 1 + d 2 ≤ 2) ∧
      TauCeti.serviceRateRegion G (fun _ ↦ 1) =
        convexHull ℝ ({![0, 0, 0], ![2, 0, 0], ![0, 2, 0], ![0, 0, 2], ![1, 1, 1]} :
          Set (Fin 3 → ℝ)) := by
  have hcard : 3 + 4 + 1 ≤ Fintype.card (ZMod 11) := by decide
  obtain ⟨M, hM⟩ := exists_systematicMDSMatrix_of_le_card (F := ZMod 11) (k := 3) (n := 4)
    (by decide) (by decide)
  let G := mdsInterpMatrix M 3 (le_refl 3)
  have hiff : ∀ d : Fin 3 → ℝ, d ∈ TauCeti.serviceRateRegion G (fun _ ↦ 1) ↔
      (∀ j : Fin 3, 0 ≤ d j) ∧ d 0 + d 1 ≤ 2 ∧ d 0 + d 2 ≤ 2 ∧ d 1 + d 2 ≤ 2 := fun d ↦ by
    rw [serviceRateRegion_systematic_add_one_iff_pairwise (k := 3) (by decide) hM]
    refine and_congr_right fun _ ↦ ⟨fun h ↦ ⟨h 0 1 (by decide), h 0 2 (by decide),
      h 1 2 (by decide)⟩, fun ⟨h01, h02, h12⟩ a b hab ↦ ?_⟩
    rcases (by fin_cases a <;> simp : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl <;>
      rcases (by fin_cases b <;> simp : b = 0 ∨ b = 1 ∨ b = 2) with rfl | rfl | rfl
    · exact absurd rfl hab
    · exact h01
    · exact h02
    · linarith
    · exact absurd rfl hab
    · exact h12
    · linarith
    · linarith
    · exact absurd rfl hab
  have hconv : TauCeti.serviceRateRegion G (fun _ ↦ 1) =
      convexHull ℝ ({![0, 0, 0], ![2, 0, 0], ![0, 2, 0], ![0, 0, 2], ![1, 1, 1]} :
        Set (Fin 3 → ℝ)) := by
    refine Set.Subset.antisymm ?_ ?_
    · intro d hd
      obtain ⟨hd0, h01, h02, h12⟩ := (hiff d).mp hd
      let m : ℝ := min (d 0) (min (d 1) (d 2))
      have hm0 : 0 ≤ m := le_min (hd0 0) (le_min (hd0 1) (hd0 2))
      have hm_le0 : m ≤ d 0 := min_le_left _ _
      have hm_le1 : m ≤ d 1 := (min_le_right _ _).trans (min_le_left _ _)
      have hm_le2 : m ≤ d 2 := (min_le_right _ _).trans (min_le_right _ _)
      have hm_cases : m = d 0 ∨ m = d 1 ∨ m = d 2 := by
        rcases min_cases (d 0) (min (d 1) (d 2)) with ⟨h, _⟩ | ⟨h, _⟩
        · exact Or.inl h
        · right
          rcases min_cases (d 1) (d 2) with ⟨h', _⟩ | ⟨h', _⟩
          · exact Or.inl (h.trans h')
          · exact Or.inr (h.trans h')
      have hsum_le2 : d 0 + d 1 + d 2 - m ≤ 2 := by
        rcases hm_cases with h | h | h <;> linarith
      let c0 : ℝ := (d 0 - m) / 2
      let c1 : ℝ := (d 1 - m) / 2
      let c2 : ℝ := (d 2 - m) / 2
      let cz : ℝ := 1 - (c0 + c1 + c2 + m)
      let w : Fin 5 → ℝ := ![cz, c0, c1, c2, m]
      let z : Fin 5 → (Fin 3 → ℝ) :=
        ![![0, 0, 0], ![2, 0, 0], ![0, 2, 0], ![0, 0, 2], ![1, 1, 1]]
      refine mem_convexHull_of_exists_fintype w z ?_ ?_ ?_ ?_
      · intro r
        rcases (by fin_cases r <;> simp :
            r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4) with rfl | rfl | rfl | rfl | rfl <;>
          dsimp only [w, cz, c0, c1, c2, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val]
        · linarith
        · linarith
        · linarith
        · linarith
        · exact hm0
      · simp only [Fin.sum_univ_five, w, cz, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        ring
      · intro r
        rcases (by fin_cases r <;> simp :
            r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4) with rfl | rfl | rfl | rfl | rfl <;>
          simp [z]
      · ext j
        rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
          simp [Fin.sum_univ_five, w, z, c0, c1, c2]
    · refine convexHull_min ?_ (TauCeti.convex_serviceRateRegion G (fun _ ↦ 1))
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;>
        exact (hiff _).mpr ⟨fun j ↦ by fin_cases j <;> norm_num,
          by norm_num, by norm_num, by norm_num⟩
  exact ⟨hcard, M, hM, hiff, hconv⟩

end SystematicAddOne

/-! ### Section 6.5: Unique Greedy Regime (`k ≤ n ≤ k + i - 2`, Theorem 7) -/

section GreedyOptimalRegime

/-- The unique maximum sum-rate demand vector `(1, ..., 1, 0, ..., 0)` with `1` in the first `i`
coordinates and `0` thereafter. -/
def greedyOptimalDemand (k i : ℕ) : Fin k → ℝ := fun j ↦ if j.1 < i then 1 else 0

/-- Definitional unfolding of `greedyOptimalDemand`. -/
lemma greedyOptimalDemand_def (k i : ℕ) :
    greedyOptimalDemand k i = fun j ↦ if j.1 < i then 1 else 0 := rfl

/-- Coordinate evaluation of `greedyOptimalDemand`. -/
@[simp, grind =]
lemma greedyOptimalDemand_apply (k i : ℕ) (j : Fin k) :
    greedyOptimalDemand k i j = if j.1 < i then 1 else 0 := rfl

/-- Total demand of `greedyOptimalDemand k i` equals `i` whenever `i ≤ k`. -/
lemma sum_greedyOptimalDemand {k i : ℕ} (hi : i ≤ k) :
    ∑ j : Fin k, greedyOptimalDemand k i j = (i : ℝ) := by
  have hcard : (Finset.univ.filter (fun j : Fin k ↦ j.1 < i)).card = i :=
    card_filter_lt_fin k i hi
  simp_rw [greedyOptimalDemand_apply, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul, mul_one, hcard]

/-- Whenever `i ≤ k ≤ n`, `greedyOptimalDemand k i` belongs to `serviceRateRegion (G_i(n, k)) 1`
and has total sum rate `i`. -/
theorem greedyOptimalDemand_mem_serviceRateRegion {F : Type*} [Field F] {k n i : ℕ}
    (hi : i ≤ k) (hk : k ≤ n) {M : Matrix (Fin k) (Fin (k + n)) F}
    (hM : IsSystematicMDSMatrix M) :
    greedyOptimalDemand k i ∈ TauCeti.serviceRateRegion (mdsInterpMatrix M i hi) (fun _ ↦ 1) ∧
      ∑ j : Fin k, greedyOptimalDemand k i j = (i : ℝ) := by
  classical
  let G := mdsInterpMatrix M i hi
  let es : Fin i → TauCeti.RecoveryEdge G := fun m ↦
    sysRecoveryEdge hM hi hk (Fin.castLE hi m) m.2
  have hmem : greedyOptimalDemand k i ∈ TauCeti.serviceRateRegion G (fun _ ↦ 1) := by
    refine mem_serviceRateRegion_of_edges_sr es (fun _ ↦ 1) (fun _ ↦ zero_le_one)
      (fun j ↦ ?_) (fun l ↦ ?_)
    · by_cases hj : j.1 < i
      · let m₀ : Fin i := ⟨j.1, hj⟩
        rw [Finset.sum_eq_single m₀]
        · have heq : (es m₀).1.1 = j := Fin.ext rfl
          simp [heq, hj]
        · intro m _ hm
          have hne : (es m).1.1 ≠ j := fun h ↦
            hm (Fin.ext (by simpa [m₀, es] using congrArg Fin.val h))
          simp [hne]
        · simp
      · refine (Finset.sum_eq_zero fun m _ ↦ ?_).trans (by simp [hj])
        have hne : (es m).1.1 ≠ j := fun h ↦ by
          have hm : m.1 = j.1 := congrArg Fin.val h
          omega
        simp [hne]
    · by_cases hl : l.1 < i
      · let m₀ : Fin i := ⟨l.1, hl⟩
        rw [Finset.sum_eq_single m₀]
        · have hmem_l : l ∈ (es m₀).1.2 := by simp [es, m₀]
          simp [hmem_l]
        · intro m _ hm
          have hnot : l ∉ (es m).1.2 := fun h ↦ by
            simp only [es, sysRecoveryEdge_set, Finset.mem_singleton, Fin.ext_iff] at h
            exact hm (Fin.ext h.symm)
          simp [hnot]
        · simp
      · refine (Finset.sum_eq_zero fun m _ ↦ ?_).trans_le zero_le_one
        have hnot : l ∉ (es m).1.2 := fun h ↦ by
          simp only [es, sysRecoveryEdge_set, Finset.mem_singleton, Fin.ext_iff,
            Fin.val_castLE] at h
          exact hl (h ▸ m.2)
        simp [hnot]
  exact ⟨hmem, sum_greedyOptimalDemand hi⟩

/-- In the regime `2 ≤ k`, `i ≤ k ≤ n`, `n ≤ k + i - 2`, every fractional matching `w` in
`TauCeti.recoveryHypergraph (G_i(n, k))` achieving sum rate `i` is uniquely determined: it vanishes
on all non-systematic edges, assigns weight `1` to every systematic edge, achieves
`greedyOptimalDemand k i`, and is a Greedy matching. -/
theorem eq_greedyOptimalMatching_of_sum_eq_of_le_add_sub_two {F : Type*} [Field F] {k n i : ℕ}
    (hk2 : 2 ≤ k) (hi : i ≤ k) (hkn : k ≤ n) (hni : n ≤ k + i - 2)
    {M : Matrix (Fin k) (Fin (k + n)) F} (hM : IsSystematicMDSMatrix M)
    {w : TauCeti.RecoveryEdge (mdsInterpMatrix M i hi) → ℝ}
    (hw : (TauCeti.recoveryHypergraph (mdsInterpMatrix M i hi)).IsFracMatching w)
    (hsum : ∑ j : Fin k, TauCeti.serviceRateVec (mdsInterpMatrix M i hi) w j = (i : ℝ)) :
    TauCeti.serviceRateVec (mdsInterpMatrix M i hi) w = greedyOptimalDemand k i ∧
      (∀ e : TauCeti.RecoveryEdge (mdsInterpMatrix M i hi),
        w e = if e.1.2.card = 1 ∧ e.1.1.1 < i then 1 else 0) ∧
      IsGreedyMatching hM hi hkn (greedyOptimalDemand k i) w := by
  classical
  let G := mdsInterpMatrix M i hi
  let H := TauCeti.recoveryHypergraph G
  let E_sys := H.edges.filter (fun e ↦ e.1.2.card = 1 ∧ e.1.1.1 < i)
  let E_ns := H.edges.filter (fun e ↦ ¬(e.1.2.card = 1 ∧ e.1.1.1 < i))
  let V_sys : Finset (Fin n) := Finset.univ.filter (fun l : Fin n ↦ l.1 < i)
  let V_ns : Finset (Fin n) := Finset.univ.filter (fun l : Fin n ↦ i ≤ l.1)
  have hin : i ≤ n := hi.trans hkn
  have hV_sys_card : V_sys.card = i := card_filter_lt_fin n i hin
  have hV_ns_card : V_ns.card = n - i := card_filter_ge_fin n i hin
  have hw0 : ∀ e, 0 ≤ w e := fun e ↦ hw.nonneg (TauCeti.mem_recoveryHypergraph_edges G e)
  have hsum_edges : ∑ e ∈ E_sys, w e + ∑ e ∈ E_ns, w e = (i : ℝ) := by
    have h1 := TauCeti.sum_serviceRateVec_eq G w Finset.univ
    have heq : (TauCeti.inducedRecoveryHypergraph G Finset.univ).edges = H.edges := by
      ext e; simp [H]
    rw [hsum, heq, ← Finset.sum_filter_add_sum_filter_not H.edges
      (fun e ↦ e.1.2.card = 1 ∧ e.1.1.1 < i)] at h1
    exact h1.symm
  have hV_sys_cap : ∑ l ∈ V_sys, ∑ e ∈ H.incEdges l, w e ≤ (i : ℝ) := by
    calc ∑ l ∈ V_sys, ∑ e ∈ H.incEdges l, w e
        ≤ ∑ _l ∈ V_sys, (1 : ℝ) :=
          Finset.sum_le_sum fun l _ ↦ hw.sum_incEdges_le (Finset.mem_univ l)
      _ = (i : ℝ) := by simp [hV_sys_card]
  have hswap_sys :
      ∑ l ∈ V_sys, ∑ e ∈ H.incEdges l, w e =
        ∑ e ∈ H.edges, w e * ((e.1.2 ∩ V_sys).card : ℝ) := by
    have hL :
        ∑ l ∈ V_sys, ∑ e ∈ H.incEdges l, w e =
          ∑ l ∈ V_sys, ∑ e ∈ H.edges, if l ∈ e.1.2 then w e else 0 := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hfilt : H.incEdges l = H.edges.filter (fun e ↦ l ∈ e.1.2) := by
        ext e; simp [H]
      rw [hfilt, Finset.sum_filter]
    have hR :
        ∑ e ∈ H.edges, ∑ l ∈ V_sys, (if l ∈ e.1.2 then w e else 0) =
          ∑ e ∈ H.edges, w e * ((e.1.2 ∩ V_sys).card : ℝ) := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [← Finset.sum_filter]
      have hfilt : V_sys.filter (fun l ↦ l ∈ e.1.2) = e.1.2 ∩ V_sys := by
        ext l; rw [Finset.mem_filter, Finset.mem_inter]; exact and_comm
      rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hL, Finset.sum_comm, hR]
  have hsys_inter : ∀ e ∈ E_sys, ((e.1.2 ∩ V_sys).card : ℝ) = 1 := fun e he ↦ by
    have hes := (Finset.mem_filter.mp he).2
    obtain ⟨hj, hR⟩ := (sysEdges_mem_iff hM hk2 hi hkn e).mp hes
    let l₀ : Fin n := ⟨e.1.1.1, lt_of_lt_of_le (lt_of_lt_of_le hj hi) hkn⟩
    have hl₀V : l₀ ∈ V_sys := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
    have hinter : e.1.2 ∩ V_sys = {l₀} := by
      rw [hR]; ext l
      simp only [Finset.mem_inter, Finset.mem_singleton]
      exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, h ▸ hl₀V⟩⟩
    rw [hinter, Finset.card_singleton, Nat.cast_one]
  have hns_inter : ∀ e ∈ E_ns, (2 : ℝ) ≤ ((e.1.2 ∩ V_sys).card : ℝ) := fun e he ↦ by
    have hnot := (Finset.mem_filter.mp he).2
    have hcard_k : e.1.2.card = k := by
      rcases (isMinimalRecoverySet_mdsInterpMatrix_iff hM hi hkn).mp e.2 with
        ⟨hj, hR⟩ | ⟨_, hcard⟩
      · exact False.elim (hnot ⟨by rw [hR, Finset.card_singleton], hj⟩)
      · exact hcard
    have hpart : e.1.2 = (e.1.2 ∩ V_sys) ∪ (e.1.2 ∩ V_ns) := by
      ext l
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
        true_and, V_sys, V_ns]
      constructor
      · intro hl
        rcases lt_or_ge l.1 i with hlt | hge
        · exact Or.inl ⟨hl, hlt⟩
        · exact Or.inr ⟨hl, hge⟩
      · rintro (⟨hl, _⟩ | ⟨hl, _⟩) <;> exact hl
    have hdisj : Disjoint (e.1.2 ∩ V_sys) (e.1.2 ∩ V_ns) := by
      rw [Finset.disjoint_left]
      intro l hl₁ hl₂
      have h1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hl₁).2).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hl₂).2).2
      omega
    have hsum_c := Finset.card_union_of_disjoint hdisj
    rw [← hpart, hcard_k] at hsum_c
    have hns_le : (e.1.2 ∩ V_ns).card ≤ n - i :=
      (Finset.card_le_card Finset.inter_subset_right).trans_eq hV_ns_card
    have htwo : 2 ≤ (e.1.2 ∩ V_sys).card := by omega
    exact_mod_cast htwo
  have hsys_term :
      ∑ e ∈ E_sys, w e * ((e.1.2 ∩ V_sys).card : ℝ) = ∑ e ∈ E_sys, w e :=
    Finset.sum_congr rfl fun e he ↦ by rw [hsys_inter e he, mul_one]
  have hns_term :
      2 * ∑ e ∈ E_ns, w e ≤ ∑ e ∈ E_ns, w e * ((e.1.2 ∩ V_sys).card : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun e he ↦ ?_
    rw [mul_comm (2 : ℝ) (w e)]
    exact mul_le_mul_of_nonneg_left (hns_inter e he) (hw0 e)
  have hsplit_swap :
      ∑ e ∈ H.edges, w e * ((e.1.2 ∩ V_sys).card : ℝ) =
        ∑ e ∈ E_sys, w e * ((e.1.2 ∩ V_sys).card : ℝ) +
          ∑ e ∈ E_ns, w e * ((e.1.2 ∩ V_sys).card : ℝ) :=
    (Finset.sum_filter_add_sum_filter_not H.edges (fun e ↦ e.1.2.card = 1 ∧ e.1.1.1 < i) _).symm
  have hns_sum_zero : ∑ e ∈ E_ns, w e = 0 := by
    have hle : ∑ e ∈ E_sys, w e + 2 * ∑ e ∈ E_ns, w e ≤ (i : ℝ) := by
      calc ∑ e ∈ E_sys, w e + 2 * ∑ e ∈ E_ns, w e
          ≤ ∑ e ∈ E_sys, w e * ((e.1.2 ∩ V_sys).card : ℝ) +
              ∑ e ∈ E_ns, w e * ((e.1.2 ∩ V_sys).card : ℝ) := by
              rw [hsys_term]; exact add_le_add le_rfl hns_term
        _ = ∑ l ∈ V_sys, ∑ e ∈ H.incEdges l, w e := by rw [← hsplit_swap, ← hswap_sys]
        _ ≤ (i : ℝ) := hV_sys_cap
    have hnn : 0 ≤ ∑ e ∈ E_ns, w e := Finset.sum_nonneg fun e _ ↦ hw0 e
    linarith
  have hns_zero : ∀ e ∈ E_ns, w e = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun e _ ↦ hw0 e).mp hns_sum_zero
  have hsys_sum_i : ∑ e ∈ E_sys, w e = (i : ℝ) := by linarith
  have hsys_le_one : ∀ e ∈ E_sys, w e ≤ 1 := fun e he ↦ by
    obtain ⟨hj, hR⟩ := (sysEdges_mem_iff hM hk2 hi hkn e).mp (Finset.mem_filter.mp he).2
    let l₀ : Fin n := ⟨e.1.1.1, lt_of_lt_of_le (lt_of_lt_of_le hj hi) hkn⟩
    have he_inc : e ∈ H.incEdges l₀ := MultiHypergraph.mem_incEdges_iff.mpr
      ⟨TauCeti.mem_recoveryHypergraph_edges G e,
        by rw [TauCeti.recoveryHypergraph_inc, hR]; simp [l₀]⟩
    exact (Finset.single_le_sum (fun e' _ ↦ hw0 e') he_inc).trans
      (hw.sum_incEdges_le (Finset.mem_univ l₀))
  have hE_sys_card : E_sys.card = i := by
    have heq : E_sys = (auxRecoveryHypergraph G i hi hkn).edges.filter
        (fun e ↦ e.1.2.card = 1 ∧ e.1.1.1 < i) := by
      ext e; simp [E_sys, H, TauCeti.mem_recoveryHypergraph_edges]
    rw [heq]
    exact sysEdges_card_eq hM hk2 hi hkn
  have hsys_one : ∀ e ∈ E_sys, w e = 1 := fun e he ↦ by
    by_contra hne
    have hlt : w e < 1 := lt_of_le_of_ne (hsys_le_one e he) hne
    have hlt_sum : ∑ e' ∈ E_sys, w e' < ∑ _e' ∈ E_sys, (1 : ℝ) :=
      Finset.sum_lt_sum (fun e' he' ↦ hsys_le_one e' he') ⟨e, he, hlt⟩
    rw [Finset.sum_const, hE_sys_card, nsmul_eq_mul, mul_one] at hlt_sum
    linarith
  have hw_eq : ∀ e : TauCeti.RecoveryEdge G,
      w e = if e.1.2.card = 1 ∧ e.1.1.1 < i then 1 else 0 := fun e ↦ by
    by_cases he : e.1.2.card = 1 ∧ e.1.1.1 < i
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd he h]
      exact hsys_one e (Finset.mem_filter.mpr ⟨TauCeti.mem_recoveryHypergraph_edges G e, he⟩)
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h he]
      exact hns_zero e (Finset.mem_filter.mpr ⟨TauCeti.mem_recoveryHypergraph_edges G e, he⟩)
  have hsr_eq : TauCeti.serviceRateVec G w = greedyOptimalDemand k i := by
    ext j
    rw [TauCeti.serviceRateVec_apply, greedyOptimalDemand_apply]
    have hfilt : @Finset.filter (TauCeti.RecoveryEdge G) (fun e ↦ e.1.1 = j)
        (Classical.decPred _) H.edges = H.edges.filter (fun e ↦ e.1.1 = j) := by congr!
    rw [hfilt]
    by_cases hj : j.1 < i
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h]
      let e₀ := sysRecoveryEdge hM hi hkn j hj
      have he₀_mem : e₀ ∈ H.edges.filter (fun e ↦ e.1.1 = j) :=
        Finset.mem_filter.mpr ⟨TauCeti.mem_recoveryHypergraph_edges G e₀, rfl⟩
      rw [Finset.sum_eq_single e₀]
      · rw [hw_eq e₀, ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, hj⟩ h]
      · intro e he hne
        have hej : e.1.1 = j := (Finset.mem_filter.mp he).2
        have hnot : ¬(e.1.2.card = 1 ∧ e.1.1.1 < i) := fun hc ↦ by
          obtain ⟨_, hR⟩ := (sysEdges_mem_iff hM hk2 hi hkn e).mp hc
          exact hne (Subtype.ext (Prod.ext hej (by rw [hR, hej]; rfl)))
        rw [hw_eq e, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
      · intro h; exact absurd he₀_mem h
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj]
      refine Finset.sum_eq_zero fun e he ↦ ?_
      have hej : e.1.1 = j := (Finset.mem_filter.mp he).2
      have hnot : ¬(e.1.2.card = 1 ∧ e.1.1.1 < i) := fun ⟨_, hlt⟩ ↦ by omega
      rw [hw_eq e, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
  refine ⟨hsr_eq, hw_eq, hw, hsr_eq, fun j hj ↦ ?_⟩
  rw [hw_eq, greedyOptimalDemand_apply, ite_eq_left_iff.mpr fun h ↦ absurd hj h,
    ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, hj⟩ h]
  norm_num

/-- **Section 6.5 Theorem 7 (`thm:greedy_optimal`, L1793–1861)**:
For `2 ≤ k`, `i ≤ k`, `k ≤ n`, and `n ≤ k + i - 2`:
1. `greedyOptimalDemand k i = (1, ..., 1, 0, ..., 0)` belongs to `S_i(n, k)` with sum rate `i`;
2. it is the unique vector in `S_i(n, k)` satisfying `∑ j, d j = i`;
3. there is a unique fractional matching `w` in `TauCeti.recoveryHypergraph (G_i(n, k))` serving
   `greedyOptimalDemand k i`, and this unique matching is a Greedy matching. -/
theorem serviceRateRegion_unique_of_sum_eq_of_le_add_sub_two {F : Type*} [Field F] {k n i : ℕ}
    (hk2 : 2 ≤ k) (hi : i ≤ k) (hkn : k ≤ n) (hni : n ≤ k + i - 2)
    {M : Matrix (Fin k) (Fin (k + n)) F} (hM : IsSystematicMDSMatrix M) :
    let G := mdsInterpMatrix M i hi
    greedyOptimalDemand k i ∈ TauCeti.serviceRateRegion G (fun _ ↦ 1) ∧
      (∑ j : Fin k, greedyOptimalDemand k i j = (i : ℝ)) ∧
      (∀ d ∈ TauCeti.serviceRateRegion G (fun _ ↦ 1),
        ∑ j : Fin k, d j = (i : ℝ) → d = greedyOptimalDemand k i) ∧
      (∃! w : TauCeti.RecoveryEdge G → ℝ,
        (TauCeti.recoveryHypergraph G).IsFracMatching w ∧
          TauCeti.serviceRateVec G w = greedyOptimalDemand k i ∧
          IsGreedyMatching hM hi hkn (greedyOptimalDemand k i) w) ∧
      (∀ w : TauCeti.RecoveryEdge G → ℝ,
        (TauCeti.recoveryHypergraph G).IsFracMatching w →
        TauCeti.serviceRateVec G w = greedyOptimalDemand k i →
        IsGreedyMatching hM hi hkn (greedyOptimalDemand k i) w) := by
  dsimp only
  let G := mdsInterpMatrix M i hi
  obtain ⟨hmem, hsum_star⟩ := greedyOptimalDemand_mem_serviceRateRegion hi hkn hM
  obtain ⟨w₀, hw₀_match, hw₀_sr⟩ :=
    TauCeti.mem_serviceRateRegion_one_iff_exists_isFracMatching.mp hmem
  have hw₀_all := eq_greedyOptimalMatching_of_sum_eq_of_le_add_sub_two hk2 hi hkn hni hM
    hw₀_match (by rw [hw₀_sr, hsum_star])
  refine ⟨hmem, hsum_star, fun d hd hsum_d ↦ ?_, ⟨w₀, ⟨hw₀_match, hw₀_sr, hw₀_all.2.2⟩,
    fun w ⟨hw_match, hw_sr, _⟩ ↦ ?_⟩, fun w hw_match hw_sr ↦ ?_⟩
  · obtain ⟨w, hw_match, rfl⟩ :=
      TauCeti.mem_serviceRateRegion_one_iff_exists_isFracMatching.mp hd
    exact (eq_greedyOptimalMatching_of_sum_eq_of_le_add_sub_two hk2 hi hkn hni hM
      hw_match hsum_d).1
  · have hw_all := eq_greedyOptimalMatching_of_sum_eq_of_le_add_sub_two hk2 hi hkn hni hM
      hw_match (by rw [hw_sr, hsum_star])
    ext e
    rw [hw_all.2.1 e, hw₀_all.2.1 e]
  · exact (eq_greedyOptimalMatching_of_sum_eq_of_le_add_sub_two hk2 hi hkn hni hM
      hw_match (by rw [hw_sr, hsum_star])).2.2

end GreedyOptimalRegime

end Papers.arxiv_2504_17244
