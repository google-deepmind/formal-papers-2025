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

public import Papers.arxiv_2504_17244.InducedCover

/-!
# Maximal Matching Simplex for Interpolated MDS Codes

This module formalizes Section 3.1 (`Maximal matching simplex`, Eqs. (7)–(11)) of Ly and Soljanin
(*Service Rate Regions of MDS Codes & Fractional Matchings in Quasi-uniform Hypergraphs*,
`arXiv:2504.17244v2`) under standard Lean axioms.

## Main declarations

- `maximalMatchingBound`, `maximalMatchingSimplex`, `convex_maximalMatchingSimplex`: outer simplex
  bound and convexity.
- `maximalMatching_witness_of_le`, `maximalMatching_witness_of_lt`,
  `auxRecoveryHypergraph_matchingNumber_eq_maximalMatchingBound`,
  `auxRecoveryHypergraph_vertexCoverNumber_eq_maximalMatchingBound`: explicit matching and vertex
  cover witnesses establishing `ν*(Γ_i) = τ*(Γ_i) = maximalMatchingBound k n i`.
- `serviceRateRegion_subset_maximalMatchingSimplex`,
  `maximalMatchingBound_le_of_serviceRateRegion_subset`: containment and tightness (minimality).

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2504_17244

open scoped Matrix

/-! ### Maximal matching simplex -/

section MaximalMatchingSimplex

/-- The maximal matching upper bound `i + (n - i) / k` when `k ≤ n - i`, and `i` otherwise. -/
noncomputable def maximalMatchingBound (k n i : ℕ) : ℝ :=
  if k ≤ n - i then (i : ℝ) + ((n - i : ℝ) / k) else i

/-- Definitional unfolding of `maximalMatchingBound`. -/
lemma maximalMatchingBound_def (k n i : ℕ) :
    maximalMatchingBound k n i =
      if k ≤ n - i then (i : ℝ) + ((n - i : ℝ) / k) else i := rfl

/-- Evaluation of `maximalMatchingBound` when `k ≤ n - i`. -/
@[simp, grind =]
lemma maximalMatchingBound_of_le {k n i : ℕ} (h : k ≤ n - i) :
    maximalMatchingBound k n i = (i : ℝ) + ((n - i : ℝ) / k) := by
  simp [maximalMatchingBound_def, h]

/-- Evaluation of `maximalMatchingBound` when `n - i < k`. -/
@[simp, grind =]
lemma maximalMatchingBound_of_lt {k n i : ℕ} (h : n - i < k) :
    maximalMatchingBound k n i = i := by
  simp [maximalMatchingBound_def, Nat.not_le.mpr h]

/-- `maximalMatchingBound` is nonnegative whenever `i ≤ n`. -/
lemma maximalMatchingBound_nonneg {k n i : ℕ} (hi : i ≤ n) :
    0 ≤ maximalMatchingBound k n i := by
  by_cases h : k ≤ n - i
  · rw [maximalMatchingBound_of_le h]
    have hni : (0 : ℝ) ≤ (n : ℝ) - i := sub_nonneg.mpr (Nat.cast_le.mpr hi)
    positivity
  · rw [maximalMatchingBound_of_lt (Nat.lt_of_not_ge h)]
    positivity

/-- The outer maximal matching simplex `{d : Fin k → ℝ | (∀ j, 0 ≤ d j) ∧ ∑ j, d j ≤ B}`. -/
noncomputable def maximalMatchingSimplex (k n i : ℕ) : Set (Fin k → ℝ) :=
  {d : Fin k → ℝ | (∀ j, 0 ≤ d j) ∧ ∑ j : Fin k, d j ≤ maximalMatchingBound k n i}

/-- Definitional unfolding of `maximalMatchingSimplex`. -/
lemma maximalMatchingSimplex_def (k n i : ℕ) :
    maximalMatchingSimplex k n i =
      {d : Fin k → ℝ | (∀ j, 0 ≤ d j) ∧ ∑ j : Fin k, d j ≤ maximalMatchingBound k n i} := rfl

/-- Membership characterization of `maximalMatchingSimplex`. -/
@[simp, grind =]
lemma mem_maximalMatchingSimplex_iff {k n i : ℕ} {d : Fin k → ℝ} :
    d ∈ maximalMatchingSimplex k n i ↔
      (∀ j, 0 ≤ d j) ∧ ∑ j : Fin k, d j ≤ maximalMatchingBound k n i := Iff.rfl

/-- `maximalMatchingSimplex k n i` is convex over `ℝ`. -/
theorem convex_maximalMatchingSimplex (k n i : ℕ) : Convex ℝ (maximalMatchingSimplex k n i) := by
  rintro d₁ hd₁ d₂ hd₂ a b ha hb hab
  refine ⟨fun j ↦ add_nonneg (mul_nonneg ha (hd₁.1 j)) (mul_nonneg hb (hd₂.1 j)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  calc a * ∑ j : Fin k, d₁ j + b * ∑ j : Fin k, d₂ j
      ≤ a * maximalMatchingBound k n i + b * maximalMatchingBound k n i :=
        add_le_add (mul_le_mul_of_nonneg_left hd₁.2 ha) (mul_le_mul_of_nonneg_left hd₂.2 hb)
    _ = maximalMatchingBound k n i := by rw [← add_mul, hab, one_mul]

/-- Explicit fractional vertex cover and fractional matching on `auxRecoveryHypergraph` in the
regime `k ≤ n - i`, both achieving size `i + (n - i) / k`. -/
theorem maximalMatching_witness_of_le {F : Type*} [Field F] {k n i : ℕ}
    {M : Matrix (Fin k) (Fin (k + n)) F} (hM : IsSystematicMDSMatrix M)
    (hk2 : 2 ≤ k) (hi : i ≤ k) (hk : k ≤ n) (hle : k ≤ n - i) :
    let G := mdsInterpMatrix M i hi
    let Haux := auxRecoveryHypergraph G i hi hk
    let y : Fin n ⊕ Fin i → ℝ := fun v ↦ match v with
      | Sum.inl l => if l.1 < i then 1 else (k : ℝ)⁻¹
      | Sum.inr _ => 0
    let w : TauCeti.RecoveryEdge G → ℝ := fun e ↦
      if e.1.2.card = 1 ∧ e.1.1.1 < i then 1
      else if ∃ l ∈ e.1.2, l.1 < i then 0
      else ((k * (n - i - 1).choose (k - 1) : ℕ) : ℝ)⁻¹
    Haux.IsFracVertexCover y ∧ Haux.vertexCoverSize y = (i : ℝ) + ((n - i : ℝ) / k) ∧
      Haux.IsFracMatching w ∧ Haux.matchingSize w = (i : ℝ) + ((n - i : ℝ) / k) := by
  classical
  dsimp only
  let G := mdsInterpMatrix M i hi
  let Haux := auxRecoveryHypergraph G i hi hk
  let y : Fin n ⊕ Fin i → ℝ := fun v ↦ match v with
    | Sum.inl l => if l.1 < i then 1 else (k : ℝ)⁻¹
    | Sum.inr _ => 0
  let w : TauCeti.RecoveryEdge G → ℝ := fun e ↦
    if e.1.2.card = 1 ∧ e.1.1.1 < i then 1
    else if ∃ l ∈ e.1.2, l.1 < i then 0
    else ((k * (n - i - 1).choose (k - 1) : ℕ) : ℝ)⁻¹
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hkinv_le_one : (k : ℝ)⁻¹ ≤ 1 := by
    rw [inv_le_one_iff₀]; right; exact_mod_cast (by omega : 1 ≤ k)
  have hy0 : ∀ v, 0 ≤ y v := fun v ↦ by
    rcases v with l | _
    · dsimp only [y]; split_ifs <;> positivity
    · exact le_rfl
  have hy_cover : Haux.IsFracVertexCover y := by
    rw [MultiHypergraph.isFracVertexCover_iff]
    refine ⟨fun v _ ↦ hy0 v, fun e _ ↦ ?_⟩
    rcases (isMinimalRecoverySet_mdsInterpMatrix_iff hM hi hk).mp e.2 with
      ⟨hj, hR⟩ | ⟨_, hcard⟩
    · rw [auxRecoveryHypergraph_inc_sys G i hi hk (by rw [hR, Finset.card_singleton]) hj]
      let l₀ : Fin n := ⟨e.1.1.1, lt_of_lt_of_le (lt_of_lt_of_le hj hi) hk⟩
      calc (1 : ℝ) = y (Sum.inl l₀) := by simp [y, l₀, hj]
        _ ≤ ∑ v ∈ {Sum.inl l₀, Sum.inr ⟨e.1.1.1, hj⟩}, y v :=
          Finset.single_le_sum (f := y) (fun v _ ↦ hy0 v) (Finset.mem_insert_self (Sum.inl l₀) _)
    · have hnot : ¬(e.1.2.card = 1 ∧ e.1.1.1 < i) := fun ⟨hc, _⟩ ↦ by omega
      rw [auxRecoveryHypergraph_inc_nonSys G i hi hk hnot, Finset.sum_map]
      calc (1 : ℝ) = (k : ℝ) * (k : ℝ)⁻¹ := (mul_inv_cancel₀ hkpos.ne').symm
        _ = ∑ _ ∈ e.1.2, (k : ℝ)⁻¹ := by rw [Finset.sum_const, hcard, nsmul_eq_mul]
        _ ≤ ∑ l ∈ e.1.2, y (Sum.inl l) := Finset.sum_le_sum fun l _ ↦ by
          dsimp only [y]; split_ifs <;> [exact hkinv_le_one; exact le_rfl]
  have hin : i ≤ n := hi.trans hk
  have hcast_sub : ((n - i : ℕ) : ℝ) = (n : ℝ) - i := Nat.cast_sub hin
  have hy_sz : Haux.vertexCoverSize y = (i : ℝ) + ((n - i : ℝ) / k) := by
    rw [MultiHypergraph.vertexCoverSize_def, auxRecoveryHypergraph_verts, Fintype.sum_sum_type]
    have hsum_inl : (∑ l : Fin n, y (Sum.inl l)) = (i : ℝ) + ((n - i : ℝ) / k) := by
      simp only [y]
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one,
        card_filter_lt_fin n i hin, show (Finset.univ.filter (fun l : Fin n ↦ ¬l.1 < i)) =
          Finset.univ.filter (fun l : Fin n ↦ i ≤ l.1) by ext l; simp,
        card_filter_ge_fin n i hin, hcast_sub, div_eq_mul_inv]
    simpa [y] using hsum_inl
  let nonSysVerts : Finset (Fin n) := Finset.univ.filter (fun l : Fin n ↦ i ≤ l.1)
  have hnonSysVerts_card : nonSysVerts.card = n - i := card_filter_ge_fin n i hin
  let sysEdges : Finset (TauCeti.RecoveryEdge G) :=
    Haux.edges.filter (fun e ↦ e.1.2.card = 1 ∧ e.1.1.1 < i)
  let pureNonSysEdges : Finset (TauCeti.RecoveryEdge G) :=
    Haux.edges.filter (fun e ↦ ¬(e.1.2.card = 1 ∧ e.1.1.1 < i) ∧ ¬∃ l ∈ e.1.2, l.1 < i)
  have hdisj : Disjoint sysEdges pureNonSysEdges := by
    rw [Finset.disjoint_left]; intro e he₁ he₂
    rw [Finset.mem_filter] at he₁ he₂; exact he₂.2.1 he₁.2
  let denom : ℕ := k * (n - i - 1).choose (k - 1)
  have hdenom_pos : 0 < denom := Nat.mul_pos (by omega) (Nat.choose_pos (by omega))
  have hdenom_ne : (denom : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdenom_pos.ne'
  let α : ℝ := (denom : ℝ)⁻¹
  have hw_split : ∀ e : TauCeti.RecoveryEdge G,
      w e = (if e ∈ sysEdges then 1 else 0) + (if e ∈ pureNonSysEdges then α else 0) :=
    fun e ↦ by
      dsimp only [w]
      by_cases h1 : e.1.2.card = 1 ∧ e.1.1.1 < i
      · have hes : e ∈ sysEdges :=
          Finset.mem_filter.mpr ⟨mem_auxRecoveryHypergraph_edges _ _ _ _ e, h1⟩
        simp [h1, hes, Finset.disjoint_left.mp hdisj hes]
      · by_cases h2 : ∃ l ∈ e.1.2, l.1 < i
        · have hes : e ∉ sysEdges := fun h ↦ h1 (Finset.mem_filter.mp h).2
          have hep : e ∉ pureNonSysEdges := fun h ↦ (Finset.mem_filter.mp h).2.2 h2
          simp [h1, h2, hes, hep]
        · have hes : e ∉ sysEdges := fun h ↦ h1 (Finset.mem_filter.mp h).2
          have hep : e ∈ pureNonSysEdges :=
            Finset.mem_filter.mpr ⟨mem_auxRecoveryHypergraph_edges _ _ _ _ e, h1, h2⟩
          simp [h1, h2, hes, hep, α, denom]
  have hmem_pure_iff : ∀ e : TauCeti.RecoveryEdge G,
      e ∈ pureNonSysEdges ↔ e.1.2 ⊆ nonSysVerts ∧ e.1.2.card = k := fun e ↦ by
    rw [Finset.mem_filter, and_iff_right (mem_auxRecoveryHypergraph_edges _ _ _ _ e)]
    constructor
    · rintro ⟨hnot1, hnot2⟩
      rcases (isMinimalRecoverySet_mdsInterpMatrix_iff hM hi hk).mp e.2 with
        ⟨hj, hR⟩ | ⟨_, hcard⟩
      · exact False.elim (hnot1 ⟨by rw [hR, Finset.card_singleton], hj⟩)
      · refine ⟨fun l hl ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hcard⟩
        by_contra hlt; exact hnot2 ⟨l, hl, Nat.lt_of_not_ge hlt⟩
    · rintro ⟨hsub, hcard⟩
      exact ⟨fun ⟨hc, _⟩ ↦ by omega,
        fun ⟨l, hl, hlt⟩ ↦ by have hge := (Finset.mem_filter.mp (hsub hl)).2; omega⟩
  have hsys_card : sysEdges.card = i := sysEdges_card_eq hM hk2 hi hk
  have hcard_T : ∀ T ⊆ nonSysVerts.powersetCard k,
      (pureNonSysEdges.filter (fun e ↦ e.1.2 ∈ T)).card = k * T.card := fun T hT ↦ by
    have hprod : (Finset.univ ×ˢ T : Finset (Fin k × Finset (Fin n))).card = k * T.card := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    rw [← hprod]
    refine Finset.card_bij (fun e _ ↦ e.1)
      (fun e he ↦ Finset.mem_product.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun p hp ↦ ?_)
    rw [Finset.mem_product] at hp
    have hp_mem := Finset.mem_powersetCard.mp (hT hp.2)
    refine ⟨⟨p, (isMinimalRecoverySet_mdsInterpMatrix_iff hM hi hk).mpr (Or.inr ⟨fun hj hmem ↦
      absurd hj (Nat.not_lt_of_ge (Finset.mem_filter.mp (hp_mem.1 hmem)).2), hp_mem.2⟩)⟩,
      Finset.mem_filter.mpr ⟨(hmem_pure_iff _).mpr hp_mem, hp.2⟩, rfl⟩
  have hpure_card : pureNonSysEdges.card = k * (n - i).choose k := by
    have hfilt : pureNonSysEdges.filter (fun e ↦ e.1.2 ∈ nonSysVerts.powersetCard k) =
        pureNonSysEdges := Finset.filter_true_of_mem fun e he ↦
      Finset.mem_powersetCard.mpr ((hmem_pure_iff e).mp he)
    rw [← hfilt, hcard_T _ Finset.Subset.rfl, Finset.card_powersetCard, hnonSysVerts_card]
  have hsum_filter : ∀ S : Finset (TauCeti.RecoveryEdge G),
      ∑ e ∈ S, w e = ((S ∩ sysEdges).card : ℝ) + ((S ∩ pureNonSysEdges).card : ℝ) * α := fun S ↦ by
    simp_rw [hw_split, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul,
      mul_one]
  have hw_match : Haux.IsFracMatching w := by
    rw [MultiHypergraph.isFracMatching_iff]
    refine ⟨fun e _ ↦ by dsimp only [w]; split_ifs <;> positivity, fun v _ ↦ ?_⟩
    rw [hsum_filter]
    have hs_le : (Haux.incEdges v ∩ sysEdges).card ≤ 1 :=
      sysEdges_incEdges_card_le_one hM hk2 hi hk v
    rcases v with l | m
    · by_cases hl : l.1 < i
      · have hp : Haux.incEdges (Sum.inl l) ∩ pureNonSysEdges = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro e he
          rw [Finset.mem_inter, MultiHypergraph.mem_incEdges_iff] at he
          have hl_ge := (Finset.mem_filter.mp (((hmem_pure_iff e).mp he.2).1
            ((auxRecoveryHypergraph_inl_mem_inc_iff hM hk2 hi hk l e).mp he.1.2))).2
          omega
        rw [hp, Finset.card_empty, Nat.cast_zero, zero_mul, add_zero]; exact_mod_cast hs_le
      · have hs : Haux.incEdges (Sum.inl l) ∩ sysEdges = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro e he
          rw [Finset.mem_inter, MultiHypergraph.mem_incEdges_iff, Finset.mem_filter] at he
          obtain ⟨_, hR⟩ := (sysEdges_mem_iff hM hk2 hi hk e).mp he.2.2
          have hl_mem := (auxRecoveryHypergraph_inl_mem_inc_iff hM hk2 hi hk l e).mp he.1.2
          rw [hR, Finset.mem_singleton] at hl_mem
          have hval : l.1 = e.1.1.1 := congrArg Fin.val hl_mem
          omega
        have hl_mem_ns : l ∈ nonSysVerts := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        have hinter_eq : Haux.incEdges (Sum.inl l) ∩ pureNonSysEdges =
            pureNonSysEdges.filter
              (fun e ↦ e.1.2 ∈ (nonSysVerts.powersetCard k).filter (l ∈ ·)) := by
          ext e
          simp only [Finset.mem_inter, MultiHypergraph.mem_incEdges_iff, Finset.mem_filter,
            Finset.mem_powersetCard]
          rw [auxRecoveryHypergraph_inl_mem_inc_iff hM hk2 hi hk l e]
          exact ⟨fun ⟨⟨_, hl_e⟩, hp_e⟩ ↦ ⟨hp_e, (hmem_pure_iff e).mp hp_e, hl_e⟩,
            fun ⟨hp_e, _, hl_e⟩ ↦ ⟨⟨mem_auxRecoveryHypergraph_edges _ _ _ _ e, hl_e⟩, hp_e⟩⟩
        have hp : (Haux.incEdges (Sum.inl l) ∩ pureNonSysEdges).card = denom := by
          rw [hinter_eq, hcard_T _ (Finset.filter_subset _ _),
            card_filter_powersetCard_mem nonSysVerts l hl_mem_ns k (by omega), hnonSysVerts_card]
        rw [hs, Finset.card_empty, Nat.cast_zero, zero_add, hp]
        exact (mul_inv_cancel₀ hdenom_ne).le
    · have hp : Haux.incEdges (Sum.inr m) ∩ pureNonSysEdges = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro e he
        rw [Finset.mem_inter, MultiHypergraph.mem_incEdges_iff] at he
        have hc1 := (auxRecoveryHypergraph_inr_mem_inc_imp G hi hk he.1.2).1
        have hc2 := ((hmem_pure_iff e).mp he.2).2; omega
      rw [hp, Finset.card_empty, Nat.cast_zero, zero_mul, add_zero]; exact_mod_cast hs_le
  have hw_sz : Haux.matchingSize w = (i : ℝ) + ((n - i : ℝ) / k) := by
    rw [MultiHypergraph.matchingSize_def, hsum_filter,
      Finset.inter_eq_right.mpr (Finset.filter_subset _ _),
      Finset.inter_eq_right.mpr (Finset.filter_subset _ _), hsys_card, hpure_card]
    simp only [α, denom, Nat.cast_mul]
    rw [mul_inv, ← mul_assoc, mul_comm ((k : ℝ) * ((n - i).choose k : ℝ)) (k : ℝ)⁻¹,
      ← mul_assoc, inv_mul_cancel₀ hkpos.ne', one_mul, ← div_eq_mul_inv,
      choose_div_choose_pred (by omega) (by omega) hle, hcast_sub]
  exact ⟨hy_cover, hy_sz, hw_match, hw_sz⟩

/-- Explicit fractional vertex cover and fractional matching on `auxRecoveryHypergraph` in the
regime `n - i < k`, both achieving size `i`. -/
theorem maximalMatching_witness_of_lt {F : Type*} [Field F] {k n i : ℕ}
    {M : Matrix (Fin k) (Fin (k + n)) F} (hM : IsSystematicMDSMatrix M)
    (hk2 : 2 ≤ k) (hi : i ≤ k) (hk : k ≤ n) (hlt : n - i < k) :
    let G := mdsInterpMatrix M i hi
    let Haux := auxRecoveryHypergraph G i hi hk
    let y : Fin n ⊕ Fin i → ℝ := fun v ↦ match v with
      | Sum.inl l => if l.1 < i then 1 else 0
      | Sum.inr _ => 0
    let w : TauCeti.RecoveryEdge G → ℝ := fun e ↦
      if e.1.2.card = 1 ∧ e.1.1.1 < i then 1 else 0
    Haux.IsFracVertexCover y ∧ Haux.vertexCoverSize y = (i : ℝ) ∧
      Haux.IsFracMatching w ∧ Haux.matchingSize w = (i : ℝ) := by
  classical
  dsimp only
  let G := mdsInterpMatrix M i hi
  let Haux := auxRecoveryHypergraph G i hi hk
  let y : Fin n ⊕ Fin i → ℝ := fun v ↦ match v with
    | Sum.inl l => if l.1 < i then 1 else 0
    | Sum.inr _ => 0
  let w : TauCeti.RecoveryEdge G → ℝ := fun e ↦
    if e.1.2.card = 1 ∧ e.1.1.1 < i then 1 else 0
  have hin : i ≤ n := hi.trans hk
  have hy0 : ∀ v, 0 ≤ y v := fun v ↦ by
    rcases v with l | _
    · dsimp only [y]; split_ifs <;> norm_num
    · exact le_rfl
  have hy_cover : Haux.IsFracVertexCover y := by
    rw [MultiHypergraph.isFracVertexCover_iff]
    refine ⟨fun v _ ↦ hy0 v, fun e _ ↦ ?_⟩
    rcases (isMinimalRecoverySet_mdsInterpMatrix_iff hM hi hk).mp e.2 with
      ⟨hj, hR⟩ | ⟨_, hcard⟩
    · rw [auxRecoveryHypergraph_inc_sys G i hi hk (by rw [hR, Finset.card_singleton]) hj]
      let l₀ : Fin n := ⟨e.1.1.1, lt_of_lt_of_le (lt_of_lt_of_le hj hi) hk⟩
      calc (1 : ℝ) = y (Sum.inl l₀) := by simp [y, l₀, hj]
        _ ≤ ∑ v ∈ {Sum.inl l₀, Sum.inr ⟨e.1.1.1, hj⟩}, y v :=
          Finset.single_le_sum (f := y) (fun v _ ↦ hy0 v) (Finset.mem_insert_self (Sum.inl l₀) _)
    · have hnot : ¬(e.1.2.card = 1 ∧ e.1.1.1 < i) := fun ⟨hc, _⟩ ↦ by omega
      rw [auxRecoveryHypergraph_inc_nonSys G i hi hk hnot]
      have hex : ∃ l ∈ e.1.2, l.1 < i := by
        by_contra hnone; push Not at hnone
        have hsub : e.1.2 ⊆ Finset.univ.filter (fun l : Fin n ↦ i ≤ l.1) :=
          fun l hl ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnone l hl⟩
        have hle := (Finset.card_le_card hsub).trans_eq (card_filter_ge_fin n i hin)
        omega
      rcases hex with ⟨l, hl, hlt_i⟩
      let emb : Fin n ↪ Fin n ⊕ Fin i := ⟨Sum.inl, Sum.inl_injective⟩
      have hmem_map : Sum.inl l ∈ e.1.2.map emb := Finset.mem_map.mpr ⟨l, hl, rfl⟩
      calc (1 : ℝ) = y (Sum.inl l) := by simp [y, hlt_i]
        _ ≤ ∑ v ∈ e.1.2.map emb, y v := Finset.single_le_sum (f := y) (fun v _ ↦ hy0 v) hmem_map
  have hy_sz : Haux.vertexCoverSize y = (i : ℝ) := by
    rw [MultiHypergraph.vertexCoverSize_def, auxRecoveryHypergraph_verts, Fintype.sum_sum_type]
    have hsum_inl : (∑ l : Fin n, y (Sum.inl l)) = (i : ℝ) := by
      simp only [y]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        mul_one, card_filter_lt_fin n i hin]
    simpa [y] using hsum_inl
  let sysEdges : Finset (TauCeti.RecoveryEdge G) :=
    Haux.edges.filter (fun e ↦ e.1.2.card = 1 ∧ e.1.1.1 < i)
  have hw_eq : ∀ e : TauCeti.RecoveryEdge G,
      (if e.1.2.card = 1 ∧ e.1.1.1 < i then (1 : ℝ) else 0) =
        if e ∈ sysEdges then 1 else 0 := fun e ↦ by
    simp [sysEdges, Haux, mem_auxRecoveryHypergraph_edges]
  refine ⟨hy_cover, hy_sz, ?_, ?_⟩
  · rw [MultiHypergraph.isFracMatching_iff]
    refine ⟨fun e _ ↦ by split_ifs <;> norm_num, fun v _ ↦ ?_⟩
    simp_rw [hw_eq, Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast sysEdges_incEdges_card_le_one hM hk2 hi hk v
  · rw [MultiHypergraph.matchingSize_def]
    simp_rw [hw_eq, Finset.sum_ite_mem]
    rw [Finset.inter_eq_right.mpr (Finset.filter_subset _ _), Finset.sum_const, nsmul_eq_mul,
      mul_one, sysEdges_card_eq hM hk2 hi hk]

/-- The fractional matching number of `Γ_i(n, k)` equals `maximalMatchingBound k n i`. -/
theorem auxRecoveryHypergraph_matchingNumber_eq_maximalMatchingBound {F : Type*} [Field F]
    {k n i : ℕ} {M : Matrix (Fin k) (Fin (k + n)) F} (hM : IsSystematicMDSMatrix M)
    (hk2 : 2 ≤ k) (hi : i ≤ k) (hk : k ≤ n) :
    (auxRecoveryHypergraph (mdsInterpMatrix M i hi) i hi hk).matchingNumber =
      maximalMatchingBound k n i := by
  have hne := auxRecoveryHypergraph_inc_nonempty (mdsInterpMatrix M i hi) i hi hk
  by_cases hle : k ≤ n - i
  · obtain ⟨hy, hy_sz, hw, hw_sz⟩ := maximalMatching_witness_of_le hM hk2 hi hk hle
    rw [maximalMatchingBound_of_le hle]
    refine le_antisymm ?_ (hw_sz ▸ MultiHypergraph.matchingSize_le_matchingNumber hne hw)
    rw [MultiHypergraph.matchingNumber_eq_vertexCoverNumber hne, ← hy_sz]
    exact MultiHypergraph.vertexCoverNumber_le_vertexCoverSize hy
  · have hlt := Nat.lt_of_not_ge hle
    obtain ⟨hy, hy_sz, hw, hw_sz⟩ := maximalMatching_witness_of_lt hM hk2 hi hk hlt
    rw [maximalMatchingBound_of_lt hlt]
    refine le_antisymm ?_ (hw_sz ▸ MultiHypergraph.matchingSize_le_matchingNumber hne hw)
    rw [MultiHypergraph.matchingNumber_eq_vertexCoverNumber hne, ← hy_sz]
    exact MultiHypergraph.vertexCoverNumber_le_vertexCoverSize hy

/-- The fractional vertex cover number of `Γ_i(n, k)` equals `maximalMatchingBound k n i`. -/
theorem auxRecoveryHypergraph_vertexCoverNumber_eq_maximalMatchingBound {F : Type*} [Field F]
    {k n i : ℕ} {M : Matrix (Fin k) (Fin (k + n)) F} (hM : IsSystematicMDSMatrix M)
    (hk2 : 2 ≤ k) (hi : i ≤ k) (hk : k ≤ n) :
    (auxRecoveryHypergraph (mdsInterpMatrix M i hi) i hi hk).vertexCoverNumber =
      maximalMatchingBound k n i := by
  rw [← MultiHypergraph.matchingNumber_eq_vertexCoverNumber
    (auxRecoveryHypergraph_inc_nonempty _ i hi hk)]
  exact auxRecoveryHypergraph_matchingNumber_eq_maximalMatchingBound hM hk2 hi hk

/-- Outer simplex bound (`S_i(n, k) ⊆ maximalMatchingSimplex k n i`). -/
theorem serviceRateRegion_subset_maximalMatchingSimplex {F : Type*} [Field F] {k n i : ℕ}
    {M : Matrix (Fin k) (Fin (k + n)) F} (hM : IsSystematicMDSMatrix M)
    (hk2 : 2 ≤ k) (hi : i ≤ k) (hk : k ≤ n) :
    TauCeti.serviceRateRegion (mdsInterpMatrix M i hi) (fun _ ↦ 1) ⊆
      maximalMatchingSimplex k n i := by
  intro d hd
  refine ⟨fun j ↦ TauCeti.nonneg_of_mem_serviceRateRegion hd j, ?_⟩
  have hsum := sum_le_auxVertexCoverNumber_of_mem_serviceRateRegion hM hk2 hi hk hd
  rwa [auxRecoveryHypergraph_vertexCoverNumber_eq_maximalMatchingBound hM hk2 hi hk] at hsum

/-- Tightness (minimality) of `maximalMatchingSimplex k n i`: any simplex `{d ≥ 0 | ∑ d ≤ c}`
containing `S_i(n, k)` must satisfy `maximalMatchingBound k n i ≤ c`. -/
theorem maximalMatchingBound_le_of_serviceRateRegion_subset {F : Type*} [Field F] {k n i : ℕ}
    {M : Matrix (Fin k) (Fin (k + n)) F} (hM : IsSystematicMDSMatrix M)
    (hk2 : 2 ≤ k) (hi : i ≤ k) (hk : k ≤ n) {c : ℝ}
    (hsub : TauCeti.serviceRateRegion (mdsInterpMatrix M i hi) (fun _ ↦ 1) ⊆
      {d : Fin k → ℝ | (∀ j, 0 ≤ d j) ∧ ∑ j : Fin k, d j ≤ c}) :
    maximalMatchingBound k n i ≤ c := by
  let G := mdsInterpMatrix M i hi
  obtain ⟨_, w, _, hw, hmsz, _, _⟩ :=
    MultiHypergraph.exists_isFracVertexCover_and_isFracMatching_eq_of_nonempty_inc
      (TauCeti.recoveryHypergraph_inc_nonempty G)
  let d : Fin k → ℝ := TauCeti.serviceRateVec G w
  have hd_mem : d ∈ TauCeti.serviceRateRegion G (fun _ ↦ 1) :=
    TauCeti.mem_serviceRateRegion_one_iff_exists_isFracMatching.mpr ⟨w, hw, rfl⟩
  have hsum_d : ∑ j : Fin k, d j = (TauCeti.recoveryHypergraph G).matchingNumber := by
    rw [TauCeti.sum_serviceRateVec_eq, ← hmsz, MultiHypergraph.matchingSize_def]
    exact Finset.sum_congr (by ext e; simp) fun _ _ ↦ rfl
  rw [← auxRecoveryHypergraph_matchingNumber_eq hM hk2 hi hk,
    auxRecoveryHypergraph_matchingNumber_eq_maximalMatchingBound hM hk2 hi hk] at hsum_d
  exact hsum_d ▸ (hsub hd_mem).2

end MaximalMatchingSimplex

end Papers.arxiv_2504_17244
