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
# Induced Subhypergraph Bounds, Auxiliary-Hypergraph Helpers, and Example 2

This module formalizes the `I`-induced recovery hypergraph `auxInducedRecoveryHypergraph`, its
fractional-matching and LP-duality equivalence with `TauCeti.inducedRecoveryHypergraph`, Remark
4, Example 2, and shared combinatorial
and uniform-matching rate helpers used for bounding simplices and SRR polytopes in
Ly and Soljanin (*Service Rate Regions of MDS Codes & Fractional Matchings in Quasi-uniform
Hypergraphs*, `arXiv:2504.17244v2`) under standard Lean axioms.

## Main declarations

- `auxInducedRecoveryHypergraph`, `auxInducedRecoveryHypergraph_isFracMatching_iff`,
  `auxInducedRecoveryHypergraph_matchingNumber_eq`,
  `auxInducedRecoveryHypergraph_vertexCoverNumber_eq`,
  `sum_subset_le_auxInducedVertexCoverNumber_of_mem_serviceRateRegion`: `I`-induced recovery
  hypergraphs and LP equivalence (`Remark 4`).
- `exampleTwo_vertexCover_bound`: Example 2 fractional vertex cover and matching-number witness on
  `Γ_2(4, 2)` over `ZMod 7`.
- `uniform_j_matching_rate`, `sysEdges_mem_iff`, `sysEdges_card_eq`,
  `sysEdges_incEdges_card_le_one`: shared uniform `k`-subset matching and systematic-edge
  counting helpers.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2504_17244

open scoped Matrix

local instance instFactPrime7IC : Fact (Nat.Prime 7) := ⟨by decide⟩

/-! ### Shared combinatorial and auxiliary-hypergraph helpers -/

section Helpers

/-- Cardinality of `{l : Fin n | l.1 < i}` when `i ≤ n`. -/
lemma card_filter_lt_fin (n i : ℕ) (hi : i ≤ n) :
    (Finset.univ.filter (fun l : Fin n ↦ l.1 < i)).card = i := by
  refine Finset.card_eq_of_bijective (fun a ha ↦ ⟨a, lt_of_lt_of_le ha hi⟩) ?_ ?_ ?_
  · rintro ⟨x, _⟩ hmem
    exact ⟨x, (Finset.mem_filter.mp hmem).2, Fin.ext rfl⟩
  · intro a ha; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
  · intro _ _ _ _ h; exact congrArg Fin.val h

/-- Cardinality of `{l : Fin n | i ≤ l.1}` when `i ≤ n`. -/
lemma card_filter_ge_fin (n i : ℕ) (hi : i ≤ n) :
    (Finset.univ.filter (fun l : Fin n ↦ i ≤ l.1)).card = n - i := by
  have hdisj : Disjoint (Finset.univ.filter (fun l : Fin n ↦ l.1 < i))
      (Finset.univ.filter (fun l : Fin n ↦ i ≤ l.1)) := by
    rw [Finset.disjoint_left]; intro l hl₁ hl₂
    rw [Finset.mem_filter] at hl₁ hl₂; omega
  have hunion : Finset.univ.filter (fun l : Fin n ↦ l.1 < i) ∪
      Finset.univ.filter (fun l : Fin n ↦ i ≤ l.1) = Finset.univ := by
    ext l; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact lt_or_ge l.1 i
  have hsum := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_univ, Fintype.card_fin, card_filter_lt_fin n i hi] at hsum
  omega

/-- Number of `k`-element subsets of `S` containing `x ∈ S`. -/
lemma card_filter_powersetCard_mem {α : Type*} [DecidableEq α]
    (S : Finset α) (x : α) (hx : x ∈ S) (k : ℕ) (hk : 1 ≤ k) :
    ((S.powersetCard k).filter (x ∈ ·)).card = (S.card - 1).choose (k - 1) := by
  rw [← Finset.card_erase_of_mem hx, ← Finset.card_powersetCard]
  refine Finset.card_bij (fun R _ ↦ R.erase x) ?_ ?_ ?_
  · intro R hR
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hR
    exact Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase x hR.1.1,
      by rw [Finset.card_erase_of_mem hR.2, hR.1.2]⟩
  · intro R₁ hR₁ R₂ hR₂ heq
    rw [← Finset.insert_erase (Finset.mem_filter.mp hR₁).2,
      ← Finset.insert_erase (Finset.mem_filter.mp hR₂).2, heq]
  · intro R' hR'
    rw [Finset.mem_powersetCard] at hR'
    have hxR' : x ∉ R' := fun h ↦ (Finset.mem_erase.mp (hR'.1 h)).1 rfl
    refine ⟨insert x R', Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.insert_subset_iff.mpr ⟨hx, hR'.1.trans (Finset.erase_subset _ _)⟩,
        by rw [Finset.card_insert_of_notMem hxR', hR'.2]; omega⟩,
      Finset.mem_insert_self _ _⟩, Finset.erase_insert hxR'⟩

/-- Binomial identity `(m.choose r) / ((m - 1).choose (r - 1)) = m / r`. -/
lemma choose_div_choose_pred {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) (hrm : r ≤ m) :
    ((m.choose r : ℝ) / ((m - 1).choose (r - 1) : ℝ)) = (m : ℝ) / r := by
  have hpos : 0 < (m - 1).choose (r - 1) := Nat.choose_pos (by omega)
  have hid := Nat.add_one_mul_choose_eq (m - 1) (r - 1)
  rw [show (m - 1) + 1 = m by omega, show (r - 1) + 1 = r by omega] at hid
  have hidR : (m : ℝ) * ((m - 1).choose (r - 1) : ℝ) = (m.choose r : ℝ) * (r : ℝ) := by
    exact_mod_cast hid
  have hne₁ : ((m - 1).choose (r - 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  have hne₂ : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hne₁, hne₂]; linarith

/-- Membership of server vertex `Sum.inl l` in `auxRecoveryHypergraph` incidence. -/
lemma auxRecoveryHypergraph_inl_mem_inc_iff {F : Type*} [Field F] {k n i : ℕ}
    {M : Matrix (Fin k) (Fin (k + n)) F} (hM : IsSystematicMDSMatrix M)
    (hk2 : 2 ≤ k) (hi : i ≤ k) (hk : k ≤ n)
    (l : Fin n) (e : TauCeti.RecoveryEdge (mdsInterpMatrix M i hi)) :
    Sum.inl l ∈ (auxRecoveryHypergraph (mdsInterpMatrix M i hi) i hi hk).inc e ↔ l ∈ e.1.2 := by
  rcases (isMinimalRecoverySet_mdsInterpMatrix_iff hM hi hk).mp e.2 with
    ⟨hj, hR⟩ | ⟨_, hcard⟩
  · rw [auxRecoveryHypergraph_inc_sys _ i hi hk (by rw [hR, Finset.card_singleton]) hj]
    simp [hR, Fin.ext_iff]
  · have hnot : ¬(e.1.2.card = 1 ∧ e.1.1.1 < i) := fun ⟨hc, _⟩ ↦ by omega
    rw [auxRecoveryHypergraph_inc_nonSys _ i hi hk hnot]; simp

/-- Consequences of `Sum.inr m` lying in `auxRecoveryHypergraph` incidence. -/
lemma auxRecoveryHypergraph_inr_mem_inc_imp {F : Type*} [Field F] {k n i : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (hi : i ≤ k) (hk : k ≤ n)
    {m : Fin i} {e : TauCeti.RecoveryEdge G}
    (hm : Sum.inr m ∈ (auxRecoveryHypergraph G i hi hk).inc e) :
    e.1.2.card = 1 ∧ e.1.1.1 = m.1 ∧
      Sum.inl ⟨m.1, lt_of_lt_of_le (lt_of_lt_of_le m.2 hi) hk⟩ ∈
        (auxRecoveryHypergraph G i hi hk).inc e := by
  by_cases h : e.1.2.card = 1 ∧ e.1.1.1 < i
  · rw [auxRecoveryHypergraph_inc_sys G i hi hk h.1 h.2] at hm ⊢
    rcases Finset.mem_insert.mp hm with h_abs | h_inr
    · cases h_abs
    · have hm_eq : e.1.1.1 = m.1 :=
        congrArg Fin.val (Sum.inr.inj (Finset.mem_singleton.mp h_inr)).symm
      exact ⟨h.1, hm_eq, Finset.mem_insert.mpr (Or.inl (by simp [hm_eq]))⟩
  · rw [auxRecoveryHypergraph_inc_nonSys G i hi hk h] at hm; simp at hm

/-- Characterization of systematic edges in `mdsInterpMatrix M i hi`. -/
lemma sysEdges_mem_iff {F : Type*} [Field F] {k n i : ℕ}
    {M : Matrix (Fin k) (Fin (k + n)) F} (hM : IsSystematicMDSMatrix M)
    (hk2 : 2 ≤ k) (hi : i ≤ k) (hk : k ≤ n)
    (e : TauCeti.RecoveryEdge (mdsInterpMatrix M i hi)) :
    (e.1.2.card = 1 ∧ e.1.1.1 < i) ↔
      e.1.1.1 < i ∧ e.1.2 = {⟨e.1.1.1, lt_of_lt_of_le e.1.1.2 hk⟩} := by
  constructor
  · rintro ⟨hc, hj⟩
    rcases (isMinimalRecoverySet_mdsInterpMatrix_iff hM hi hk).mp e.2 with
      ⟨_, hR⟩ | ⟨_, hcard⟩
    · exact ⟨hj, hR⟩
    · omega
  · rintro ⟨hj, hR⟩; exact ⟨by rw [hR, Finset.card_singleton], hj⟩

/-- Exact count `i` of systematic edges in `auxRecoveryHypergraph`. -/
lemma sysEdges_card_eq {F : Type*} [Field F] {k n i : ℕ}
    {M : Matrix (Fin k) (Fin (k + n)) F} (hM : IsSystematicMDSMatrix M)
    (hk2 : 2 ≤ k) (hi : i ≤ k) (hk : k ≤ n) :
    ((auxRecoveryHypergraph (mdsInterpMatrix M i hi) i hi hk).edges.filter
      (fun e ↦ e.1.2.card = 1 ∧ e.1.1.1 < i)).card = i := by
  refine Finset.card_eq_of_bijective
    (fun a ha ↦ ⟨(⟨a, lt_of_lt_of_le ha hi⟩, {⟨a, lt_of_lt_of_le (lt_of_lt_of_le ha hi) hk⟩}),
      (isMinimalRecoverySet_mdsInterpMatrix_iff hM hi hk).mpr (Or.inl ⟨ha, rfl⟩)⟩) ?_ ?_ ?_
  · intro e he
    rw [Finset.mem_filter] at he
    obtain ⟨hj, hR⟩ := (sysEdges_mem_iff hM hk2 hi hk e).mp he.2
    exact ⟨e.1.1.1, hj, Subtype.ext (Prod.ext (Fin.ext rfl) hR.symm)⟩
  · intro a ha
    exact Finset.mem_filter.mpr ⟨mem_auxRecoveryHypergraph_edges _ _ _ _ _,
      (sysEdges_mem_iff hM hk2 hi hk _).mpr ⟨ha, rfl⟩⟩
  · intro _ _ _ _ h; exact congrArg (fun e ↦ e.1.1.1) h

/-- Every vertex of `auxRecoveryHypergraph` touches at most one systematic edge. -/
lemma sysEdges_incEdges_card_le_one {F : Type*} [Field F] {k n i : ℕ}
    {M : Matrix (Fin k) (Fin (k + n)) F} (hM : IsSystematicMDSMatrix M)
    (hk2 : 2 ≤ k) (hi : i ≤ k) (hk : k ≤ n) (v : Fin n ⊕ Fin i) :
    ((auxRecoveryHypergraph (mdsInterpMatrix M i hi) i hi hk).incEdges v ∩
      (auxRecoveryHypergraph (mdsInterpMatrix M i hi) i hi hk).edges.filter
        (fun e ↦ e.1.2.card = 1 ∧ e.1.1.1 < i)).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ ↦ ?_
  rw [Finset.mem_inter, MultiHypergraph.mem_incEdges_iff, Finset.mem_filter] at he₁ he₂
  obtain ⟨_, hR₁⟩ := (sysEdges_mem_iff hM hk2 hi hk e₁).mp he₁.2.2
  obtain ⟨_, hR₂⟩ := (sysEdges_mem_iff hM hk2 hi hk e₂).mp he₂.2.2
  have hj_eq : e₁.1.1 = e₂.1.1 := by
    rcases v with l | m
    · have h1 := (auxRecoveryHypergraph_inl_mem_inc_iff hM hk2 hi hk l e₁).mp he₁.1.2
      have h2 := (auxRecoveryHypergraph_inl_mem_inc_iff hM hk2 hi hk l e₂).mp he₂.1.2
      rw [hR₁, Finset.mem_singleton] at h1; rw [hR₂, Finset.mem_singleton] at h2
      exact Fin.ext ((congrArg Fin.val h1).symm.trans (congrArg Fin.val h2))
    · have h1 := (auxRecoveryHypergraph_inr_mem_inc_imp _ hi hk he₁.1.2).2.1
      have h2 := (auxRecoveryHypergraph_inr_mem_inc_imp _ hi hk he₂.1.2).2.1
      exact Fin.ext (h1.trans h2.symm)
  exact Subtype.ext (Prod.ext hj_eq (by rw [hR₁, hR₂, hj_eq]))

/-- Uniform fractional matching over `k`-subsets of `S` serving symbol `j`. -/
lemma uniform_j_matching_rate {F : Type*} [Field F] {k n i : ℕ}
    {M : Matrix (Fin k) (Fin (k + n)) F} (hM : IsSystematicMDSMatrix M)
    (hk2 : 2 ≤ k) (hi : i ≤ k) (hk : k ≤ n) (j : Fin k) (S : Finset (Fin n))
    (hS_sub : j.1 < i → ⟨j.1, lt_of_lt_of_le j.2 hk⟩ ∉ S) (hSk : k ≤ S.card) :
    ∃ w : TauCeti.RecoveryEdge (mdsInterpMatrix M i hi) → ℝ,
      (TauCeti.recoveryHypergraph (mdsInterpMatrix M i hi)).IsFracMatching w ∧
        TauCeti.serviceRateVec (mdsInterpMatrix M i hi) w j = (S.card : ℝ) / k ∧
        (∀ l ∉ S, ∑ e ∈ (TauCeti.recoveryHypergraph (mdsInterpMatrix M i hi)).incEdges l,
          w e = 0) ∧
        (∀ e, e.1.2.card ≠ k → w e = 0) := by
  classical
  let G := mdsInterpMatrix M i hi
  let denom : ℕ := (S.card - 1).choose (k - 1)
  have hdenom_pos : 0 < denom := Nat.choose_pos (by omega)
  have hdenom_ne : (denom : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdenom_pos.ne'
  let E_S : Finset (TauCeti.RecoveryEdge G) :=
    (TauCeti.recoveryHypergraph G).edges.filter (fun e ↦ e.1.1 = j ∧ e.1.2 ⊆ S ∧ e.1.2.card = k)
  let w : TauCeti.RecoveryEdge G → ℝ := fun e ↦ if e ∈ E_S then (denom : ℝ)⁻¹ else 0
  have hE_mem : ∀ e, e ∈ E_S ↔ e.1.1 = j ∧ e.1.2 ∈ S.powersetCard k := fun e ↦ by
    simp [E_S, TauCeti.mem_recoveryHypergraph_edges, Finset.mem_powersetCard]
  let mkEdge : ∀ R ∈ S.powersetCard k, TauCeti.RecoveryEdge G := fun R hR ↦
    let hR' := Finset.mem_powersetCard.mp hR
    ⟨(j, R), (isMinimalRecoverySet_mdsInterpMatrix_iff hM hi hk).mpr
      (Or.inr ⟨fun hj hmem ↦ hS_sub hj (hR'.1 hmem), hR'.2⟩)⟩
  have hE_card : E_S.card = S.card.choose k := by
    rw [← Finset.card_powersetCard]
    refine Finset.card_bij (fun e _ ↦ e.1.2) (fun e he ↦ ((hE_mem e).mp he).2)
      (fun e₁ he₁ e₂ he₂ hR ↦ Subtype.ext
        (Prod.ext (((hE_mem e₁).mp he₁).1.trans ((hE_mem e₂).mp he₂).1.symm) hR))
      (fun R hR ↦ ⟨mkEdge R hR, (hE_mem (mkEdge R hR)).mpr ⟨rfl, hR⟩, rfl⟩)
  have hsum_notMem : ∀ l ∉ S, ∑ e ∈ (TauCeti.recoveryHypergraph G).incEdges l, w e = 0 :=
    fun l hl ↦ Finset.sum_eq_zero fun e he ↦ by
      rw [MultiHypergraph.mem_incEdges_iff, TauCeti.recoveryHypergraph_inc] at he
      dsimp only [w]; rw [ite_eq_right_iff]; intro heE
      exact absurd ((Finset.mem_powersetCard.mp ((hE_mem e).mp heE).2).1 he.2) hl
  refine ⟨w, ?_, ?_, hsum_notMem, fun e hc ↦ by
    dsimp only [w]; rw [ite_eq_right_iff]; intro heE
    exact absurd (Finset.mem_powersetCard.mp ((hE_mem e).mp heE).2).2 hc⟩
  · rw [MultiHypergraph.isFracMatching_iff]
    refine ⟨fun e _ ↦ by dsimp only [w]; split_ifs <;> positivity, fun l _ ↦ ?_⟩
    by_cases hl : l ∈ S
    · simp_rw [w, Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul]
      have hcard_l : ((TauCeti.recoveryHypergraph G).incEdges l ∩ E_S).card = denom := by
        dsimp only [denom]; rw [← card_filter_powersetCard_mem S l hl k (by omega)]
        refine Finset.card_bij (fun e _ ↦ e.1.2)
          (fun e he ↦ by
            rw [Finset.mem_inter, MultiHypergraph.mem_incEdges_iff,
              TauCeti.recoveryHypergraph_inc] at he
            exact Finset.mem_filter.mpr ⟨((hE_mem e).mp he.2).2, he.1.2⟩)
          (fun e₁ he₁ e₂ he₂ hR ↦ Subtype.ext
            (Prod.ext (((hE_mem e₁).mp (Finset.mem_inter.mp he₁).2).1.trans
              ((hE_mem e₂).mp (Finset.mem_inter.mp he₂).2).1.symm) hR))
          (fun R hR ↦ by
            rw [Finset.mem_filter] at hR
            refine ⟨mkEdge R hR.1, Finset.mem_inter.mpr ⟨?_,
              (hE_mem (mkEdge R hR.1)).mpr ⟨rfl, hR.1⟩⟩, rfl⟩
            rw [MultiHypergraph.mem_incEdges_iff, TauCeti.recoveryHypergraph_inc]
            exact ⟨TauCeti.mem_recoveryHypergraph_edges G _, hR.2⟩)
      rw [hcard_l, mul_inv_cancel₀ hdenom_ne]
    · rw [hsum_notMem l hl]; exact zero_le_one
  · rw [TauCeti.serviceRateVec_apply]
    simp_rw [w, Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul]
    have hinter : @Finset.filter (TauCeti.RecoveryEdge G) (fun e ↦ e.1.1 = j) (Classical.decPred _)
        (TauCeti.recoveryHypergraph G).edges ∩ E_S = E_S := by
      ext e; simp [E_S, TauCeti.mem_recoveryHypergraph_edges]
    rw [hinter, hE_card, ← div_eq_mul_inv, choose_div_choose_pred (by omega) (by omega) hSk]

private lemma sum_incEdges_le_one_of_forall {V E : Type*} (H : MultiHypergraph V E) (w : E → ℝ)
    (hw : ∀ v ∈ H.verts, ∑ e ∈ H.incEdges v, w e ≤ 1) (v : V) :
    ∑ e ∈ H.incEdges v, w e ≤ 1 := by
  by_cases hv : v ∈ H.verts
  · exact hw v hv
  · have hempty : H.incEdges v = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦
      hv (H.mem_verts_of_mem_inc (MultiHypergraph.mem_incEdges_iff.mp he).2)
    rw [hempty, Finset.sum_empty]; exact zero_le_one

end Helpers

/-! ### Induced subhypergraphs of `Γ_i(n, k)` and Example 2 (`ex:vc_bound`) -/

section InducedAndExampleTwo

/-- The `I`-induced subhypergraph of `auxRecoveryHypergraph G i hi hk` retaining edges whose target
symbol belongs to `I : Finset (Fin k)`. -/
noncomputable def auxInducedRecoveryHypergraph {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (i : ℕ) (hi : i ≤ k) (hk : k ≤ n) (I : Finset (Fin k)) :
    MultiHypergraph (Fin n ⊕ Fin i) (TauCeti.RecoveryEdge G) :=
  (auxRecoveryHypergraph G i hi hk).induceEdges
    (@Finset.filter (TauCeti.RecoveryEdge G) (fun e ↦ e.1.1 ∈ I) (Classical.decPred _)
      (auxRecoveryHypergraph G i hi hk).edges)

/-- Definitional unfolding of `auxInducedRecoveryHypergraph`. -/
lemma auxInducedRecoveryHypergraph_def {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (i : ℕ) (hi : i ≤ k) (hk : k ≤ n) (I : Finset (Fin k)) :
    auxInducedRecoveryHypergraph G i hi hk I =
      (auxRecoveryHypergraph G i hi hk).induceEdges
        (@Finset.filter (TauCeti.RecoveryEdge G) (fun e ↦ e.1.1 ∈ I) (Classical.decPred _)
          (auxRecoveryHypergraph G i hi hk).edges) := rfl

/-- Membership characterization of `(auxInducedRecoveryHypergraph G i hi hk I).edges`. -/
@[simp, grind =]
lemma mem_auxInducedRecoveryHypergraph_edges_iff {F : Type*} [Field F] {k n : ℕ}
    {G : Matrix (Fin k) (Fin n) F} {i : ℕ} {hi : i ≤ k} {hk : k ≤ n} {I : Finset (Fin k)}
    {e : TauCeti.RecoveryEdge G} :
    e ∈ (auxInducedRecoveryHypergraph G i hi hk I).edges ↔ e.1.1 ∈ I := by
  rw [auxInducedRecoveryHypergraph_def, MultiHypergraph.mem_induceEdges_edges_iff,
    @Finset.mem_filter _ _ (Classical.decPred _)]
  exact ⟨fun ⟨_, h⟩ ↦ h.2, fun h ↦ ⟨mem_auxRecoveryHypergraph_edges G i hi hk e,
    mem_auxRecoveryHypergraph_edges G i hi hk e, h⟩⟩

/-- On active edges of `auxInducedRecoveryHypergraph`, incidence agrees with
`auxRecoveryHypergraph`. -/
lemma auxInducedRecoveryHypergraph_inc_of_mem {F : Type*} [Field F] {k n : ℕ}
    {G : Matrix (Fin k) (Fin n) F} {i : ℕ} {hi : i ≤ k} {hk : k ≤ n} {I : Finset (Fin k)}
    {e : TauCeti.RecoveryEdge G} (he : e ∈ (auxInducedRecoveryHypergraph G i hi hk I).edges) :
    (auxInducedRecoveryHypergraph G i hi hk I).inc e = (auxRecoveryHypergraph G i hi hk).inc e :=
  MultiHypergraph.induceEdges_inc_of_mem he

/-- Every active hyperedge of `auxInducedRecoveryHypergraph` is nonempty. -/
theorem auxInducedRecoveryHypergraph_inc_nonempty {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (i : ℕ) (hi : i ≤ k) (hk : k ≤ n) (I : Finset (Fin k)) :
    ∀ e ∈ (auxInducedRecoveryHypergraph G i hi hk I).edges,
      ((auxInducedRecoveryHypergraph G i hi hk I).inc e).Nonempty := fun e he ↦ by
  rw [auxInducedRecoveryHypergraph_inc_of_mem he]
  exact auxRecoveryHypergraph_inc_nonempty G i hi hk e (mem_auxRecoveryHypergraph_edges G i hi hk e)

/-- A weight vector `w` is a fractional matching on `auxInducedRecoveryHypergraph` iff it is a
fractional matching on `TauCeti.inducedRecoveryHypergraph`. -/
theorem auxInducedRecoveryHypergraph_isFracMatching_iff {F : Type*} [Field F] {k n i : ℕ}
    {M : Matrix (Fin k) (Fin (k + n)) F} (hM : IsSystematicMDSMatrix M)
    (hk2 : 2 ≤ k) (hi : i ≤ k) (hk : k ≤ n) (I : Finset (Fin k))
    (w : TauCeti.RecoveryEdge (mdsInterpMatrix M i hi) → ℝ) :
    (auxInducedRecoveryHypergraph (mdsInterpMatrix M i hi) i hi hk I).IsFracMatching w ↔
      (TauCeti.inducedRecoveryHypergraph (mdsInterpMatrix M i hi) I).IsFracMatching w := by
  classical
  let G := mdsInterpMatrix M i hi
  let HauxI := auxInducedRecoveryHypergraph G i hi hk I
  let HI := TauCeti.inducedRecoveryHypergraph G I
  have hedge_eq : ∀ e : TauCeti.RecoveryEdge G, e ∈ HauxI.edges ↔ e ∈ HI.edges := fun e ↦ by
    rw [mem_auxInducedRecoveryHypergraph_edges_iff, TauCeti.mem_inducedRecoveryHypergraph_edges_iff]
  have hincEdges_inl : ∀ l : Fin n, HauxI.incEdges (Sum.inl l) = HI.incEdges l := fun l ↦ by
    ext e; rw [MultiHypergraph.mem_incEdges_iff, MultiHypergraph.mem_incEdges_iff]
    constructor
    · rintro ⟨he, hl⟩
      have he' : e ∈ HI.edges := (hedge_eq e).mp he
      rw [auxInducedRecoveryHypergraph_inc_of_mem he] at hl
      refine ⟨he', ?_⟩
      dsimp only [HI] at he' ⊢
      rw [TauCeti.inducedRecoveryHypergraph_def, MultiHypergraph.induceEdges_inc_of_mem he',
        TauCeti.recoveryHypergraph_inc]
      exact (auxRecoveryHypergraph_inl_mem_inc_iff hM hk2 hi hk l e).mp hl
    · rintro ⟨he, hl⟩
      have he' : e ∈ HauxI.edges := (hedge_eq e).mpr he
      refine ⟨he', ?_⟩
      rw [auxInducedRecoveryHypergraph_inc_of_mem he']
      dsimp only [HI] at he hl
      rw [TauCeti.inducedRecoveryHypergraph_def, MultiHypergraph.induceEdges_inc_of_mem he,
        TauCeti.recoveryHypergraph_inc] at hl
      exact (auxRecoveryHypergraph_inl_mem_inc_iff hM hk2 hi hk l e).mpr hl
  rw [MultiHypergraph.isFracMatching_iff, MultiHypergraph.isFracMatching_iff]
  constructor
  · rintro ⟨hw0, hwc⟩
    refine ⟨fun e he ↦ hw0 e ((hedge_eq e).mpr he), fun l _ ↦ ?_⟩
    rw [← hincEdges_inl l]; exact sum_incEdges_le_one_of_forall HauxI w hwc (Sum.inl l)
  · rintro ⟨hw0, hwc⟩
    refine ⟨fun e he ↦ hw0 e ((hedge_eq e).mp he), fun v _ ↦ ?_⟩
    rcases v with l | m
    · rw [hincEdges_inl l]; exact sum_incEdges_le_one_of_forall HI w hwc l
    · let l₀ : Fin n := ⟨m.1, lt_of_lt_of_le (lt_of_lt_of_le m.2 hi) hk⟩
      have hsub : HauxI.incEdges (Sum.inr m) ⊆ HauxI.incEdges (Sum.inl l₀) := fun e he ↦ by
        rw [MultiHypergraph.mem_incEdges_iff] at he ⊢
        refine ⟨he.1, ?_⟩
        rw [auxInducedRecoveryHypergraph_inc_of_mem he.1] at he ⊢
        exact (auxRecoveryHypergraph_inr_mem_inc_imp G hi hk he.2).2.2
      calc ∑ e ∈ HauxI.incEdges (Sum.inr m), w e
          ≤ ∑ e ∈ HauxI.incEdges (Sum.inl l₀), w e :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun e he _ ↦
              hw0 e ((hedge_eq e).mp (HauxI.incEdges_subset_edges _ he))
        _ = ∑ e ∈ HI.incEdges l₀, w e := by rw [hincEdges_inl l₀]
        _ ≤ 1 := sum_incEdges_le_one_of_forall HI w hwc l₀

/-- Fractional matching number of `auxInducedRecoveryHypergraph` equals that of
`TauCeti.inducedRecoveryHypergraph`. -/
theorem auxInducedRecoveryHypergraph_matchingNumber_eq {F : Type*} [Field F] {k n i : ℕ}
    {M : Matrix (Fin k) (Fin (k + n)) F} (hM : IsSystematicMDSMatrix M)
    (hk2 : 2 ≤ k) (hi : i ≤ k) (hk : k ≤ n) (I : Finset (Fin k)) :
    (auxInducedRecoveryHypergraph (mdsInterpMatrix M i hi) i hi hk I).matchingNumber =
      (TauCeti.inducedRecoveryHypergraph (mdsInterpMatrix M i hi) I).matchingNumber := by
  let G := mdsInterpMatrix M i hi
  have hsz : ∀ w, (auxInducedRecoveryHypergraph G i hi hk I).matchingSize w =
      (TauCeti.inducedRecoveryHypergraph G I).matchingSize w := fun w ↦ by
    rw [MultiHypergraph.matchingSize_def, MultiHypergraph.matchingSize_def]
    exact Finset.sum_congr (by ext e; simp) fun _ _ ↦ rfl
  rw [MultiHypergraph.matchingNumber_def, MultiHypergraph.matchingNumber_def]
  congr 1; ext r; constructor <;> rintro ⟨w, hw, rfl⟩
  · exact ⟨w, (auxInducedRecoveryHypergraph_isFracMatching_iff hM hk2 hi hk I w).mp hw,
      (hsz w).symm⟩
  · exact ⟨w, (auxInducedRecoveryHypergraph_isFracMatching_iff hM hk2 hi hk I w).mpr hw, hsz w⟩

/-- Fractional vertex cover number of `auxInducedRecoveryHypergraph` equals that of
`TauCeti.inducedRecoveryHypergraph`. -/
theorem auxInducedRecoveryHypergraph_vertexCoverNumber_eq {F : Type*} [Field F] {k n i : ℕ}
    {M : Matrix (Fin k) (Fin (k + n)) F} (hM : IsSystematicMDSMatrix M)
    (hk2 : 2 ≤ k) (hi : i ≤ k) (hk : k ≤ n) (I : Finset (Fin k)) :
    (auxInducedRecoveryHypergraph (mdsInterpMatrix M i hi) i hi hk I).vertexCoverNumber =
      (TauCeti.inducedRecoveryHypergraph (mdsInterpMatrix M i hi) I).vertexCoverNumber := by
  rw [← MultiHypergraph.matchingNumber_eq_vertexCoverNumber
      (auxInducedRecoveryHypergraph_inc_nonempty _ i hi hk I),
    ← TauCeti.matchingNumber_inducedRecoveryHypergraph_eq_vertexCoverNumber]
  exact auxInducedRecoveryHypergraph_matchingNumber_eq hM hk2 hi hk I

/-- Induced-subgraph vertex-cover sum bound on `auxInducedRecoveryHypergraph`: every demand vector
`d ∈ S_i(n, k)` satisfies `∑ j ∈ I, d j ≤ τ*(Γ_I)`. -/
theorem sum_subset_le_auxInducedVertexCoverNumber_of_mem_serviceRateRegion
    {F : Type*} [Field F] {k n i : ℕ} {M : Matrix (Fin k) (Fin (k + n)) F}
    (hM : IsSystematicMDSMatrix M) (hk2 : 2 ≤ k) (hi : i ≤ k) (hk : k ≤ n)
    (I : Finset (Fin k)) {d : Fin k → ℝ}
    (hd : d ∈ TauCeti.serviceRateRegion (mdsInterpMatrix M i hi) (fun _ ↦ 1)) :
    ∑ j ∈ I, d j ≤
      (auxInducedRecoveryHypergraph (mdsInterpMatrix M i hi) i hi hk I).vertexCoverNumber := by
  rw [auxInducedRecoveryHypergraph_vertexCoverNumber_eq hM hk2 hi hk I]
  exact TauCeti.sum_subset_le_inducedVertexCoverNumber_of_mem_serviceRateRegion I hd

private noncomputable def zmodSevenEdge (j : Fin 2) (R : Finset (Fin 4))
    (h : TauCeti.IsMinimalRecoverySet (mdsInterpMatrix zmodSevenSysMDSMatrix 2 (le_refl 2)) j R) :
    TauCeti.RecoveryEdge (mdsInterpMatrix zmodSevenSysMDSMatrix 2 (le_refl 2)) :=
  ⟨(j, R), h⟩

/-- Explicit `{1, 1, 1, 0, 0, 0}` fractional vertex cover of `Γ_2(4, 2)` over `ZMod 7`, proving
`ν*(Γ_2) = τ*(Γ_2) = 3` and `d 0 + d 1 ≤ 3` for all feasible demand vectors `d`. -/
theorem exampleTwo_vertexCover_bound :
    let G := mdsInterpMatrix zmodSevenSysMDSMatrix 2 (le_refl 2)
    let Haux := auxRecoveryHypergraph G 2 (le_refl 2) (by decide)
    let y : Fin 4 ⊕ Fin 2 → ℝ := fun v ↦
      if v = Sum.inl 0 ∨ v = Sum.inl 1 ∨ v = Sum.inl 2 then 1 else 0
    Haux.IsFracVertexCover y ∧ Haux.vertexCoverSize y = 3 ∧
      Haux.matchingNumber = 3 ∧ Haux.vertexCoverNumber = 3 ∧
      ∀ d ∈ TauCeti.serviceRateRegion G (fun _ ↦ 1), d 0 + d 1 ≤ 3 := by
  classical
  dsimp only
  have hM := isSystematicMDSMatrix_zmodSevenSysMDSMatrix
  let G := mdsInterpMatrix zmodSevenSysMDSMatrix 2 (le_refl 2)
  let Haux := auxRecoveryHypergraph G 2 (le_refl 2) (by decide)
  let y : Fin 4 ⊕ Fin 2 → ℝ := fun v ↦
    if v = Sum.inl 0 ∨ v = Sum.inl 1 ∨ v = Sum.inl 2 then 1 else 0
  have hy0 : ∀ v, 0 ≤ y v := fun v ↦ by dsimp only [y]; split_ifs <;> norm_num
  have hy_cover : Haux.IsFracVertexCover y := by
    rw [MultiHypergraph.isFracVertexCover_iff]
    refine ⟨fun v _ ↦ hy0 v, fun e _ ↦ ?_⟩
    rcases (isMinimalRecoverySet_mdsInterpMatrix_iff hM (le_refl 2) (by decide)).mp e.2 with
      ⟨hj, hR⟩ | ⟨_, hcard⟩
    · rw [auxRecoveryHypergraph_inc_sys G 2 (le_refl 2) (by decide)
        (by rw [hR, Finset.card_singleton]) hj]
      let l₀ : Fin 4 := ⟨e.1.1.1, lt_of_lt_of_le e.1.1.2 (by decide)⟩
      have hy_l₀ : y (Sum.inl l₀) = 1 := by
        have h01 : e.1.1.1 = 0 ∨ e.1.1.1 = 1 := by have := e.1.1.isLt; omega
        rcases h01 with h0 | h1
        · simp [y, l₀, Fin.ext_iff, h0]
        · simp [y, l₀, Fin.ext_iff, h1]
      calc (1 : ℝ) = y (Sum.inl l₀) := hy_l₀.symm
        _ ≤ ∑ v ∈ {Sum.inl l₀, Sum.inr ⟨e.1.1.1, hj⟩}, y v :=
          Finset.single_le_sum (f := y) (fun v _ ↦ hy0 v) (Finset.mem_insert_self (Sum.inl l₀) _)
    · have hnot : ¬(e.1.2.card = 1 ∧ e.1.1.1 < 2) := fun ⟨hc, _⟩ ↦ by omega
      rw [auxRecoveryHypergraph_inc_nonSys G 2 (le_refl 2) (by decide) hnot]
      have hne_sub : ¬ e.1.2 ⊆ ({3} : Finset (Fin 4)) := fun hsub ↦ by
        have hle := Finset.card_le_card hsub; rw [Finset.card_singleton, hcard] at hle; omega
      obtain ⟨l, hl_mem, hl_ne⟩ := Finset.not_subset.mp hne_sub
      have hl_ne3 : l ≠ 3 := by simpa using hl_ne
      have hy_l : y (Sum.inl l) = 1 := by fin_cases l <;> simp_all [y]
      let emb : Fin 4 ↪ Fin 4 ⊕ Fin 2 := ⟨Sum.inl, Sum.inl_injective⟩
      have hl_inc : Sum.inl l ∈ e.1.2.map emb :=
        Finset.mem_map.mpr ⟨l, hl_mem, rfl⟩
      calc (1 : ℝ) = y (Sum.inl l) := hy_l.symm
        _ ≤ ∑ v ∈ e.1.2.map emb, y v :=
          Finset.single_le_sum (f := y) (fun v _ ↦ hy0 v) hl_inc
  have hy_sz : Haux.vertexCoverSize y = 3 := by
    rw [MultiHypergraph.vertexCoverSize_def, auxRecoveryHypergraph_verts, Fintype.sum_sum_type,
      Fin.sum_univ_four, Fin.sum_univ_two]
    simp [y]; norm_num
  let mkE := fun j R h ↦ zmodSevenEdge j R
    ((isMinimalRecoverySet_mdsInterpMatrix_iff hM (le_refl 2) (by decide)).mpr h)
  let e0 := mkE 0 {0} (Or.inl ⟨by decide, rfl⟩)
  let e1 := mkE 1 {1} (Or.inl ⟨by decide, rfl⟩)
  let e2 := mkE 0 {2, 3} (Or.inr ⟨by decide, by decide⟩)
  let w : TauCeti.RecoveryEdge G → ℝ := fun e ↦
    (if e = e0 then 1 else 0) + (if e = e1 then 1 else 0) + (if e = e2 then 1 else 0)
  have hterm : ∀ (P : TauCeti.RecoveryEdge G → Prop) [DecidablePred P] (a : TauCeti.RecoveryEdge G),
      ∑ e ∈ Haux.edges.filter P, (if e = a then (1 : ℝ) else 0) = if P a then 1 else 0 :=
    fun P _ a ↦ by
      rw [Finset.sum_ite_eq']
      by_cases hPa : P a <;> simp [hPa, Haux, mem_auxRecoveryHypergraph_edges]
  have hw_match : Haux.IsFracMatching w := by
    rw [MultiHypergraph.isFracMatching_iff]
    refine ⟨fun e _ ↦ by dsimp only [w]; repeat' first | apply add_nonneg | split_ifs | norm_num,
      fun v _ ↦ ?_⟩
    rw [show Haux.incEdges v = Haux.edges.filter (fun e ↦ v ∈ Haux.inc e) by
      ext e; rw [MultiHypergraph.mem_incEdges_iff, Finset.mem_filter]]
    simp only [w, Finset.sum_add_distrib, hterm]
    have hinc0 : Haux.inc e0 = {Sum.inl 0, Sum.inr 0} := by
      simpa [e0, mkE, zmodSevenEdge] using auxRecoveryHypergraph_inc_sys G 2 (le_refl 2)
        (by decide) (e := e0) rfl (by simp [e0, mkE, zmodSevenEdge])
    have hinc1 : Haux.inc e1 = {Sum.inl 1, Sum.inr 1} := by
      simpa [e1, mkE, zmodSevenEdge] using auxRecoveryHypergraph_inc_sys G 2 (le_refl 2)
        (by decide) (e := e1) rfl (by simp [e1, mkE, zmodSevenEdge])
    have hinc2 : Haux.inc e2 = ({2, 3} : Finset (Fin 4)).map ⟨Sum.inl, Sum.inl_injective⟩ := by
      simpa [e2, mkE, zmodSevenEdge] using auxRecoveryHypergraph_inc_nonSys G 2 (le_refl 2)
        (by decide) (e := e2) (by simp [e2, mkE, zmodSevenEdge])
    rcases v with l | m
    · fin_cases l <;> simp [hinc0, hinc1, hinc2]
    · fin_cases m <;> simp [hinc0, hinc1, hinc2]
  have hw_sz : Haux.matchingSize w = 3 := by
    rw [MultiHypergraph.matchingSize_def,
      show Haux.edges = Haux.edges.filter (fun _ ↦ True) by simp]
    simp only [w, Finset.sum_add_distrib, hterm]; norm_num
  have hne := auxRecoveryHypergraph_inc_nonempty G 2 (le_refl 2) (by decide)
  have hmatch_eq : Haux.matchingNumber = 3 := le_antisymm
    ((MultiHypergraph.matchingNumber_eq_vertexCoverNumber hne).symm ▸
      hy_sz ▸ MultiHypergraph.vertexCoverNumber_le_vertexCoverSize hy_cover)
    (hw_sz ▸ MultiHypergraph.matchingSize_le_matchingNumber hne hw_match)
  have hvc_eq : Haux.vertexCoverNumber = 3 :=
    (MultiHypergraph.matchingNumber_eq_vertexCoverNumber hne).symm.trans hmatch_eq
  refine ⟨hy_cover, hy_sz, hmatch_eq, hvc_eq, fun d hd ↦ ?_⟩
  have hsum := sum_le_auxVertexCoverNumber_of_mem_serviceRateRegion hM (by decide) (le_refl 2)
    (by decide) hd
  rwa [Fin.sum_univ_two, hvc_eq] at hsum

end InducedAndExampleTwo

end Papers.arxiv_2504_17244
