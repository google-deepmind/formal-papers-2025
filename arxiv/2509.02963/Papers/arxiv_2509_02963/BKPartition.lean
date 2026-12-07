module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladislav Pokidkin,
   "Combinatorics behind discriminants of polynomial systems", arXiv:2509.02963,
   https://arxiv.org/abs/2509.02963.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_02963.BirkhoffPoset

import Mathlib.Order.Minimal

/-!
# Poset Partitions and BK-Filtrations of Reducible BK-Polymatroids

Formalization of Section 5.2 (`260213.tex`, ll. 940–1006) of Vladislav Pokidkin,
*Combinatorics behind discriminants of polynomial systems* (`arXiv:2509.02963v2`, `260213.tex`
revision dated 2026-02-14).

## Main declarations

- **Modular law and disjointness of irreducible BK-sets**:
  `IsIndep.rk_add_rk_eq_of_isBKSet`, `IsIndep.eq_or_disjoint_of_isIrreducibleSet_isBKSet`,
  `IsIndep.disjoint_of_ne_of_isIrreducibleSet_isBKSet`.
- **BK-filtrations and maximal BK-filtrations**:
  `BKFiltration`, `BKFiltration.IsMaximal`, `BKFiltration.isMaximal_def`,
  `BKFiltration.IsMaximal.length_eq_card_birkhoffPoset`, `exists_maximal_bkFiltration`.
- **BK-partition of a BK-polymatroid**:
  `BKPartition`, `BKPartition.ext`, `BKPartition.biUnion_Iio_eq`, `BKPartition.parts_eq`,
  `existsUnique_bkPartition`, `BKPartition.instUnique`, `BKPartition.parts_nonempty`,
  `BKPartition.step_isBK`.

## Source correspondence

Corresponds to `260213.tex` (Section 5.2, ll. 940–1006):
- Proposition 5.3 & Lemma 5.4 (`260213.tex`, ll. 941–962):
  `IsIndep.rk_add_rk_eq_of_isBKSet`, `IsIndep.eq_or_disjoint_of_isIrreducibleSet_isBKSet`,
  `IsIndep.disjoint_of_ne_of_isIrreducibleSet_isBKSet`.
- Definition 5.5 & Corollary 5.6: `BKFiltration`, `BKFiltration.IsMaximal`,
  `BKFiltration.isMaximal_def`, `BKFiltration.IsMaximal.length_eq_card_birkhoffPoset`,
  `exists_maximal_bkFiltration`.
- Theorem 5.7 (`260213.tex`, ll. 984–1006): `BKPartition`, `BKPartition.ext`,
  `BKPartition.biUnion_Iio_eq`, `BKPartition.parts_eq`, `existsUnique_bkPartition`,
  `BKPartition.instUnique`, `BKPartition.parts_nonempty`, `BKPartition.step_isBK`.

## Formalization Notes
None.
-/

namespace Papers.arxiv_2509_02963

public section

open Set Function Polymatroid

section Section5_2

/-- **Proposition 5.3**: in an independent polymatroid `P`, the rank function satisfies the
modular law `P.rk I + P.rk J = P.rk (I ∪ J) + P.rk (I ∩ J)` on all BK-sets `I, J`. -/
theorem IsIndep.rk_add_rk_eq_of_isBKSet {α : Type*} {P : Polymatroid α} [IsIndep P]
    {I J : Set α} (hI : IsBKSet P I) (hJ : IsBKSet P J) :
    P.rk I + P.rk J = P.rk (I ∪ J) + P.rk (I ∩ J) := by
  have hUnion : IsBKSet P (I ∪ J) := IsIndep.isBKSet_union hI hJ
  have hInter : IsBKSet P (I ∩ J) := IsIndep.isBKSet_inter hI hJ
  have hcard := ncard_union_add_ncard_inter I J
    (P.finite_ground.subset hI.subset_ground) (P.finite_ground.subset hJ.subset_ground)
  have h1 := hI.rk_eq_ncard
  have h2 := hJ.rk_eq_ncard
  have h3 := hUnion.rk_eq_ncard
  have h4 := hInter.rk_eq_ncard
  omega

/-- **Lemma 5.4**: in an independent polymatroid `P`, any two irreducible BK-sets `I` and `J`
are either equal or disjoint. -/
theorem IsIndep.eq_or_disjoint_of_isIrreducibleSet_isBKSet {α : Type*} {P : Polymatroid α}
    [IsIndep P] {I J : Set α}
    (hI : IsIrreducibleSet P I ∧ IsBKSet P I) (hJ : IsIrreducibleSet P J ∧ IsBKSet P J) :
    I = J ∨ Disjoint I J := by
  by_cases hdisj : Disjoint I J
  · exact Or.inr hdisj
  · left
    obtain ⟨x, hxI, hxJ⟩ := not_disjoint_iff.mp hdisj
    have hne : (I ∩ J).Nonempty := ⟨x, hxI, hxJ⟩
    have hInter : IsBKSet P (I ∩ J) := IsIndep.isBKSet_inter hI.2 hJ.2
    have hsubI : I ∩ J = I := by
      rcases ssubset_or_eq_of_subset (inter_subset_left : I ∩ J ⊆ I) with hss | heq
      · exfalso
        have hpos := hI.1.defect_pos hne hss
        have hzero := hInter.defect_eq_zero
        omega
      · exact heq
    have hsubJ : I ∩ J = J := by
      rcases ssubset_or_eq_of_subset (inter_subset_right : I ∩ J ⊆ J) with hss | heq
      · exfalso
        have hpos := hJ.1.defect_pos hne hss
        have hzero := hInter.defect_eq_zero
        omega
      · exact heq
    exact hsubI.symm.trans hsubJ

/-- **Lemma 5.4** (disjointness form): in an independent polymatroid `P`, any two distinct
irreducible BK-sets `I ≠ J` are disjoint. -/
theorem IsIndep.disjoint_of_ne_of_isIrreducibleSet_isBKSet {α : Type*} {P : Polymatroid α}
    [IsIndep P] {I J : Set α} (hI : IsIrreducibleSet P I ∧ IsBKSet P I)
    (hJ : IsIrreducibleSet P J ∧ IsBKSet P J) (hne : I ≠ J) : Disjoint I J :=
  (IsIndep.eq_or_disjoint_of_isIrreducibleSet_isBKSet hI hJ).resolve_left hne

/-- **Definition 5.5**: a BK-filtration of a polymatroid `P` of length `n` is a strictly
increasing chain `∅ = E₀ ⊂ E₁ ⊂ ⋯ ⊂ Eₙ = P.E` such that every successive minor
`P|_{E_{i+1}} / E_i` is a BK-polymatroid. -/
structure BKFiltration {α : Type*} (P : Polymatroid α) where
  /-- The length `n` of the filtration. -/
  n : ℕ
  /-- The strictly increasing chain of ground subsets `E₀ ⊂ E₁ ⊂ ⋯ ⊂ Eₙ`. -/
  ground : Fin (n + 1) → Set α
  /-- Strict monotonicity `i < j → ground i ⊂ ground j`. -/
  strictMono : StrictMono ground
  /-- Initial ground set `E₀ = ∅`. -/
  ground_zero : ground 0 = ∅
  /-- Terminal ground set `Eₙ = P.E`. -/
  ground_last : ground (Fin.last n) = P.E
  /-- Each successive contraction `(P.restrict (ground i.succ)).contract (ground i.castSucc)`
  is a BK-polymatroid. -/
  step_isBK : ∀ i : Fin n, IsBK ((P.restrict (ground i.succ)).contract (ground i.castSucc))

/-- A BK-filtration `F` is maximal if every successive contraction
`(P.restrict (F.ground i.succ)).contract (F.ground i.castSucc)` is irreducible. -/
@[expose] def BKFiltration.IsMaximal {α : Type*} {P : Polymatroid α} (F : BKFiltration P) : Prop :=
  ∀ i : Fin F.n,
    IsIrreducible ((P.restrict (F.ground i.succ)).contract (F.ground i.castSucc))

/-- Unfolded definition of `BKFiltration.IsMaximal`. -/
lemma BKFiltration.isMaximal_def {α : Type*} {P : Polymatroid α} (F : BKFiltration P) :
    F.IsMaximal ↔
      ∀ i : Fin F.n,
        IsIrreducible ((P.restrict (F.ground i.succ)).contract (F.ground i.castSucc)) := by rfl

private lemma BKFiltration.ground_subset {α : Type*} {P : Polymatroid α}
    (F : BKFiltration P) (j : Fin (F.n + 1)) : F.ground j ⊆ P.E :=
  (F.strictMono.monotone (Fin.le_last j)).trans_eq F.ground_last

private lemma BKFiltration.ground_isBKSet {α : Type*} {P : Polymatroid α}
    (F : BKFiltration P) : ∀ (k : ℕ) (hk : k < F.n + 1), IsBKSet P (F.ground ⟨k, hk⟩)
  | 0, _ => by
    have h0 : (⟨0, Nat.zero_lt_succ F.n⟩ : Fin (F.n + 1)) = 0 := rfl
    rw [h0, F.ground_zero]
    exact isBKSet_empty P
  | k + 1, hk => by
    let i : Fin F.n := ⟨k, Nat.lt_of_succ_lt_succ hk⟩
    have hprev : IsBKSet P (F.ground i.castSucc) :=
      F.ground_isBKSet k (Nat.lt_of_succ_lt hk)
    have hsucc_sub : F.ground i.succ ⊆ P.E := F.ground_subset i.succ
    have hstep_sub : F.ground i.castSucc ⊆ F.ground i.succ :=
      (F.strictMono Fin.castSucc_lt_succ).subset
    let Q := P.restrict (F.ground i.succ)
    have hQE : Q.E = F.ground i.succ := inter_eq_self_of_subset_right hsucc_sub
    have hKQ : IsBKSet Q (F.ground i.castSucc) :=
      restrict_isBKSet_iff.mpr ⟨hprev, hstep_sub⟩
    have : IsBK (Q.contract (F.ground i.castSucc)) := F.step_isBK i
    have hconE : IsBKSet (Q.contract (F.ground i.castSucc)) (Q.E \ F.ground i.castSucc) :=
      IsBK.isBKSet_ground
    rw [hKQ.contract_isBKSet_iff Subset.rfl, sdiff_union_of_subset (hQE ▸ hstep_sub),
      hQE] at hconE
    exact (restrict_isBKSet_iff.mp hconE).1

private lemma BKFiltration.IsMaximal.covBy_step {α : Type*} {P : Polymatroid α}
    {F : BKFiltration P} (hF : F.IsMaximal) (i : Fin F.n) :
    (⟨F.ground i.castSucc, F.ground_isBKSet i.1 i.castSucc.2⟩ : BKSet P) ⋖
      ⟨F.ground i.succ, F.ground_isBKSet (i.1 + 1) i.succ.2⟩ := by
  let K : BKSet P := ⟨F.ground i.castSucc, F.ground_isBKSet i.1 i.castSucc.2⟩
  let K' : BKSet P := ⟨F.ground i.succ, F.ground_isBKSet (i.1 + 1) i.succ.2⟩
  have hlt : K < K' := F.strictMono Fin.castSucc_lt_succ
  refine ⟨hlt, fun L hKL hLK' ↦ ?_⟩
  let Q := P.restrict (K' : Set α)
  have hQE : Q.E = (K' : Set α) := inter_eq_self_of_subset_right K'.subset_ground
  have hKQ : IsBKSet Q (K : Set α) := restrict_isBKSet_iff.mpr ⟨K.isBKSet, hlt.le⟩
  have hLQ : IsBKSet Q (L : Set α) := restrict_isBKSet_iff.mpr ⟨L.isBKSet, hLK'.le⟩
  have hsub : (L : Set α) \ (K : Set α) ⊆ Q.E \ (K : Set α) :=
    sdiff_subset_sdiff_left (hQE ▸ hLK'.le)
  have hLcon : IsBKSet (Q.contract (K : Set α)) ((L : Set α) \ (K : Set α)) := by
    rw [hKQ.contract_isBKSet_iff hsub, sdiff_union_of_subset hKL.le]
    exact hLQ
  have hirr := hF i
  have hdef0 : ((P.restrict (F.ground i.succ)).contract (F.ground i.castSucc)).defect
      ((L : Set α) \ (K : Set α)) = 0 := hLcon.defect_eq_zero
  have hne : ((L : Set α) \ (K : Set α)).Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
    exact hKL.ne (SetLike.coe_injective (Subset.antisymm hKL.le hempty))
  have hssub : (L : Set α) \ (K : Set α) ⊂
      ((P.restrict (F.ground i.succ)).contract (F.ground i.castSucc)).E := by
    rw [contract_ground, restrict_ground, inter_eq_self_of_subset_right (F.ground_subset i.succ)]
    refine ⟨sdiff_subset_sdiff_left hLK'.le, fun hsup ↦ ?_⟩
    have heq1 : ((L : Set α) \ (K : Set α)) ∪ (K : Set α) =
        ((K' : Set α) \ (K : Set α)) ∪ (K : Set α) :=
      Subset.antisymm (union_subset_union_left _ (sdiff_subset_sdiff_left hLK'.le))
        (union_subset_union_left _ hsup)
    rw [sdiff_union_of_subset hKL.le, sdiff_union_of_subset hlt.le] at heq1
    exact hLK'.ne (SetLike.coe_injective heq1)
  have hpos := hirr.defect_pos hne hssub
  omega

private lemma lowerSet_ncard_eq_of_covBy {ι : Type*} [PartialOrder ι] [Finite ι]
    {I₁ I₂ : LowerSet ι} (hcov : I₁ ⋖ I₂) :
    (I₂ : Set ι).ncard = (I₁ : Set ι).ncard + 1 := by
  have hdiff : ((I₂ : Set ι) \ (I₁ : Set ι)).Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
    exact hcov.lt.ne (SetLike.coe_injective (Subset.antisymm hcov.lt.le hempty))
  obtain ⟨x, hx⟩ := hdiff
  obtain ⟨m, _, hm⟩ :=
    exists_minimal_le_of_wellFoundedLT (· ∈ (I₂ : Set ι) \ (I₁ : Set ι)) x hx
  have hlow : IsLowerSet (insert m (I₁ : Set ι)) := by
    intro a b hab hb
    rcases mem_insert_iff.mp hb with hbm | hb₁
    · subst hbm
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact mem_insert b _
      · right
        by_contra hb₁
        have hb₂ : b ∈ (I₂ : Set ι) := I₂.lower hlt.le hm.prop.1
        exact hlt.not_ge (hm.le_of_le ⟨hb₂, hb₁⟩ hlt.le)
    · exact mem_insert_of_mem m (I₁.lower hab hb₁)
  let I' : LowerSet ι := ⟨insert m (I₁ : Set ι), hlow⟩
  have hI₁I' : I₁ < I' := by
    refine ⟨subset_insert m _, fun hsub ↦ hm.prop.2 (hsub (mem_insert m _))⟩
  have hI'I₂ : I' ≤ I₂ := insert_subset hm.prop.1 hcov.lt.le
  have heq : I' = I₂ := (hcov.eq_or_eq hI₁I'.le hI'I₂).resolve_left hI₁I'.ne'
  have hcoe : (I₂ : Set ι) = insert m (I₁ : Set ι) := congrArg SetLike.coe heq.symm
  rw [hcoe, ncard_insert_of_notMem hm.prop.2 (toFinite _)]

/-- **Corollary 5.6**: for a BK-polymatroid `P`, the length of any maximal BK-filtration
equals the cardinality of the Birkhoff poset `{J : BKSet P // SupIrred J}`. -/
theorem BKFiltration.IsMaximal.length_eq_card_birkhoffPoset {α : Type*} {P : Polymatroid α}
    [IsBK P] {F : BKFiltration P} (hF : F.IsMaximal) :
    F.n = Nat.card {J : BKSet P // SupIrred J} := by
  obtain ⟨e, _⟩ : ∃ e, BKSet.birkhoffOrderIso P = e := ⟨_, rfl⟩
  have hstep : ∀ (k : ℕ) (hk : k < F.n + 1),
      ((e ⟨F.ground ⟨k, hk⟩, F.ground_isBKSet k hk⟩ :
        LowerSet {J : BKSet P // SupIrred J}) : Set {J : BKSet P // SupIrred J}).ncard = k := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hbot : (⟨F.ground ⟨0, hk⟩, F.ground_isBKSet 0 hk⟩ : BKSet P) = ⊥ :=
        SetLike.coe_injective F.ground_zero
      rw [hbot, e.map_bot, LowerSet.coe_bot, ncard_empty]
    | succ k ih =>
      intro hk
      let i : Fin F.n := ⟨k, Nat.lt_of_succ_lt_succ hk⟩
      have hcov0 := hF.covBy_step i
      have hcov : e ⟨F.ground ⟨k, Nat.lt_of_succ_lt hk⟩,
            F.ground_isBKSet k (Nat.lt_of_succ_lt hk)⟩ ⋖
          e ⟨F.ground ⟨k + 1, hk⟩, F.ground_isBKSet (k + 1) hk⟩ := by
        refine ⟨e.strictMono hcov0.1, fun J h1 h2 ↦ ?_⟩
        have h1' : ⟨F.ground ⟨k, Nat.lt_of_succ_lt hk⟩,
            F.ground_isBKSet k (Nat.lt_of_succ_lt hk)⟩ < e.symm J := by
          simpa only [OrderIso.symm_apply_apply] using e.symm.strictMono h1
        have h2' : e.symm J < ⟨F.ground ⟨k + 1, hk⟩, F.ground_isBKSet (k + 1) hk⟩ := by
          simpa only [OrderIso.symm_apply_apply] using e.symm.strictMono h2
        exact (hcov0.2 h1' h2').elim
      rw [lowerSet_ncard_eq_of_covBy hcov, ih (Nat.lt_of_succ_lt hk)]
  have hlast := hstep F.n (Nat.lt_succ_self F.n)
  have htop : (⟨F.ground ⟨F.n, Nat.lt_succ_self F.n⟩,
      F.ground_isBKSet F.n (Nat.lt_succ_self F.n)⟩ : BKSet P) = ⊤ :=
    SetLike.coe_injective F.ground_last
  rw [htop, e.map_top, LowerSet.coe_top, ncard_univ] at hlast
  exact hlast.symm

private lemma step_isBK_of_lt {α : Type*} {P : Polymatroid α} {K₁ K₂ : BKSet P}
    (hlt : K₁ < K₂) : IsBK ((P.restrict (K₂ : Set α)).contract (K₁ : Set α)) := by
  let Q := P.restrict (K₂ : Set α)
  have : IsBK Q := (restrict_isBK_iff K₂.subset_ground).mpr K₂.isBKSet
  exact IsBK.contract (restrict_isBKSet_iff.mpr ⟨K₁.isBKSet, hlt.le⟩)

private lemma step_isIrreducible_of_covBy {α : Type*} {P : Polymatroid α} {K₁ K₂ : BKSet P}
    (hcov : K₁ ⋖ K₂) : IsIrreducible ((P.restrict (K₂ : Set α)).contract (K₁ : Set α)) := by
  let Q := P.restrict (K₂ : Set α)
  have hQE : Q.E = (K₂ : Set α) := inter_eq_self_of_subset_right K₂.subset_ground
  have hK₁Q : IsBKSet Q (K₁ : Set α) := restrict_isBKSet_iff.mpr ⟨K₁.isBKSet, hcov.lt.le⟩
  have : IsBK Q := (restrict_isBK_iff K₂.subset_ground).mpr K₂.isBKSet
  have : IsBK (Q.contract (K₁ : Set α)) := IsBK.contract hK₁Q
  refine ⟨?_, IsIndep.indep_ground, fun J hJne hJss ↦ ?_⟩
  · rw [contract_ground, hQE]
    by_contra hempty
    rw [not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
    exact hcov.lt.ne (SetLike.coe_injective (Subset.antisymm hcov.lt.le hempty))
  · by_contra hnotpos
    change ¬ 0 < (Q.contract (K₁ : Set α)).defect J at hnotpos
    have hnn : 0 ≤ (Q.contract (K₁ : Set α)).defect J :=
      IsIndep.defect_nonneg (P := Q.contract (K₁ : Set α)) J
    have hJsub : J ⊆ Q.E \ (K₁ : Set α) := by
      have h := hJss.subset
      rwa [contract_ground] at h
    have hJBK : IsBKSet (Q.contract (K₁ : Set α)) J :=
      ⟨IsIndep.isIndepSet_of_subset (P := Q.contract (K₁ : Set α))
        (by simpa [contract_ground] using hJsub), by omega⟩
    have hJUQ : IsBKSet Q (J ∪ (K₁ : Set α)) := (hK₁Q.contract_isBKSet_iff hJsub).mp hJBK
    let L : BKSet P := ⟨J ∪ (K₁ : Set α), (restrict_isBKSet_iff.mp hJUQ).1⟩
    have hcovL : K₁ < L := by
      refine ⟨subset_union_right, fun hsub ↦ ?_⟩
      obtain ⟨x, hxJ⟩ := hJne
      exact (hJsub hxJ).2 (hsub (Or.inl hxJ))
    have hLK₂ : L < K₂ := by
      refine ⟨union_subset (hQE ▸ hJsub.trans sdiff_subset) hcov.lt.le, fun hsub ↦ ?_⟩
      apply hJss.ne
      rw [contract_ground, hQE]
      ext x
      simp only [mem_sdiff]
      refine ⟨fun hxJ ↦ hQE ▸ hJsub hxJ, fun ⟨hxK₂, hxK₁⟩ ↦ ?_⟩
      exact (hsub hxK₂).resolve_right hxK₁
    exact hcov.2 hcovL hLK₂

private lemma exists_covBy_chain_to_top {α : Type*} {P : Polymatroid α} [IsBK P] :
    ∀ (m : ℕ) (K : BKSet P), ({L : BKSet P | K < L} : Set (BKSet P)).ncard ≤ m →
      ∃ (n : ℕ) (g : Fin (n + 1) → BKSet P),
        StrictMono g ∧ g 0 = K ∧ g (Fin.last n) = ⊤ ∧ ∀ i : Fin n, g i.castSucc ⋖ g i.succ
  | 0, K, hm => by
    have hempty : ({L : BKSet P | K < L} : Set (BKSet P)) = ∅ :=
      (ncard_eq_zero (toFinite _)).mp (Nat.eq_zero_of_le_zero hm)
    have hKtop : K = ⊤ := by
      by_contra hne
      have hmem : (⊤ : BKSet P) ∈ ({L : BKSet P | K < L} : Set (BKSet P)) :=
        lt_top_iff_ne_top.mpr hne
      rw [hempty] at hmem
      exact hmem
    subst hKtop
    refine ⟨0, fun _ ↦ ⊤,
      fun i j hij ↦ absurd (Fin.eq_zero i ▸ Fin.eq_zero j ▸ hij) (lt_irrefl 0),
      rfl, rfl, fun i ↦ i.elim0⟩
  | m + 1, K, hm => by
    by_cases hKtop : K = ⊤
    · subst hKtop
      refine ⟨0, fun _ ↦ ⊤,
        fun i j hij ↦ absurd (Fin.eq_zero i ▸ Fin.eq_zero j ▸ hij) (lt_irrefl 0),
        rfl, rfl, fun i ↦ i.elim0⟩
    · obtain ⟨K', _, hK'min⟩ :=
        exists_minimal_le_of_wellFoundedLT (fun L : BKSet P ↦ K < L) ⊤
          (lt_top_iff_ne_top.mpr hKtop)
      have hcov : K ⋖ K' :=
        ⟨hK'min.prop, fun L hKL hLK' ↦ hLK'.not_ge (hK'min.le_of_le hKL hLK'.le)⟩
      have hsub : insert K' {L : BKSet P | K' < L} ⊆ {L : BKSet P | K < L} := by
        rintro L (rfl | hK'L)
        · exact hcov.lt
        · exact hcov.lt.trans hK'L
      have hcard_lt : ({L : BKSet P | K' < L} : Set (BKSet P)).ncard + 1 ≤
          ({L : BKSet P | K < L} : Set (BKSet P)).ncard := by
        rw [← ncard_insert_of_notMem (lt_irrefl K') (toFinite _)]
        exact ncard_le_ncard hsub (toFinite _)
      obtain ⟨n, g, hg_mono, hg0, hglast, hgcov⟩ :=
        exists_covBy_chain_to_top m K' (by omega)
      refine ⟨n + 1, Fin.cons K g, ?_, rfl, ?_, ?_⟩
      · intro i j hij
        induction i using Fin.cases with
        | zero =>
          induction j using Fin.cases with
          | zero => exact (lt_irrefl _ hij).elim
          | succ j =>
            rw [Fin.cons_zero, Fin.cons_succ]
            exact lt_of_lt_of_le (hg0 ▸ hcov.lt) (hg_mono.monotone (Fin.zero_le j))
        | succ i =>
          induction j using Fin.cases with
          | zero => exact (Fin.not_lt.mpr (Fin.zero_le i.succ) hij).elim
          | succ j =>
            rw [Fin.cons_succ, Fin.cons_succ]
            exact hg_mono (Fin.succ_lt_succ_iff.mp hij)
      · exact hglast
      · intro i
        induction i using Fin.cases with
        | zero =>
          rw [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, hg0]
          exact hcov
        | succ i =>
          exact hgcov i

/-- Every BK-polymatroid `P` admits at least one maximal BK-filtration. -/
theorem exists_maximal_bkFiltration {α : Type*} (P : Polymatroid α) [IsBK P] :
    ∃ F : BKFiltration P, F.IsMaximal := by
  obtain ⟨n, g, hg_mono, hg0, hglast, hgcov⟩ :=
    exists_covBy_chain_to_top ({L : BKSet P | (⊥ : BKSet P) < L} : Set (BKSet P)).ncard ⊥ le_rfl
  exact ⟨{
    n := n
    ground := fun i ↦ (g i : Set α)
    strictMono := fun i j hij ↦ hg_mono hij
    ground_zero := by rw [hg0, BKSet.coe_bot]
    ground_last := by rw [hglast, BKSet.coe_top]
    step_isBK := fun i ↦ step_isBK_of_lt (hgcov i).lt },
    fun i ↦ step_isIrreducible_of_covBy (hgcov i)⟩

/-- **Theorem 5.7**: a BK-partition of `P` indexed by the Birkhoff poset
`{J : BKSet P // SupIrred J}` decomposes `P.E` into pairwise disjoint subsets `parts a` such
that principal order ideals recover the join-irreducible BK-sets, every order ideal `I` unions
to a BK-set of `P`, and every principal-ideal quotient
`(P.restrict (⋃ j ≤ a, parts j)).contract (⋃ j < a, parts j)` is irreducible. -/
structure BKPartition {α : Type*} (P : Polymatroid α) [IsIndep P] where
  /-- The partition block `K_a ⊆ P.E` indexed by each join-irreducible BK-set `a`. -/
  parts : {J : BKSet P // SupIrred J} → Set α
  /-- Distinct blocks are pairwise disjoint. -/
  pairwiseDisjoint : Pairwise (Disjoint on parts)
  /-- The blocks cover the ground set `P.E`. -/
  iUnion_eq : (⋃ j, parts j) = P.E
  /-- Each principal order ideal `(a)` unions to the join-irreducible BK-set `a`. -/
  biUnion_Iic_eq : ∀ a : {J : BKSet P // SupIrred J}, (⋃ j ≤ a, parts j) = (a.1 : Set α)
  /-- Every order ideal `I` of the Birkhoff poset unions to a BK-set of `P`. -/
  lowerSet_isBKSet : ∀ I : LowerSet {J : BKSet P // SupIrred J}, IsBKSet P (⋃ j ∈ I, parts j)
  /-- Each principal-ideal quotient `P_{(a)} / K_{(a) \ {a}}` is irreducible. -/
  step_isIrreducible : ∀ a : {J : BKSet P // SupIrred J},
    IsIrreducible ((P.restrict (⋃ j ≤ a, parts j)).contract (⋃ j < a, parts j))

/-- Extensionality for `BKPartition P`. -/
@[ext] theorem BKPartition.ext {α : Type*} {P : Polymatroid α} [IsIndep P]
    {π₁ π₂ : BKPartition P} (h : ∀ a, π₁.parts a = π₂.parts a) : π₁ = π₂ := by
  cases π₁; cases π₂; congr; exact funext h

private lemma coe_finset_sup_bkSet {α : Type*} {P : Polymatroid α} [IsIndep P]
    (S : Finset {J : BKSet P // SupIrred J}) :
    ((S.sup Subtype.val : BKSet P) : Set α) = ⋃ j ∈ S, (j.1 : Set α) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S _ ih =>
    rw [Finset.sup_insert, BKSet.coe_sup, ih, Finset.set_biUnion_insert]

private lemma coe_bkSet_eq_biUnion_le {α : Type*} {P : Polymatroid α} [IsIndep P] (K : BKSet P) :
    (K : Set α) = ⋃ (j : {J : BKSet P // SupIrred J}) (_ : j.1 ≤ K), (j.1 : Set α) := by
  let e := OrderIso.lowerSetSupIrredOfFinite (BKSet P)
  have h1 : K = (e K : Set {J : BKSet P // SupIrred J}).toFinite.toFinset.sup Subtype.val := by
    rw [← OrderIso.lowerSetSupIrredOfFinite_symm_apply]
    exact (e.symm_apply_apply K).symm
  calc
    (K : Set α) =
        (((e K : Set {J : BKSet P // SupIrred J}).toFinite.toFinset.sup Subtype.val :
          BKSet P) : Set α) := congrArg SetLike.coe h1
    _ = ⋃ j ∈ (e K : Set {J : BKSet P // SupIrred J}).toFinite.toFinset, (j.1 : Set α) :=
        coe_finset_sup_bkSet _
    _ = ⋃ (j : {J : BKSet P // SupIrred J}) (_ : j.1 ≤ K), (j.1 : Set α) := by
        ext x
        simp only [e, mem_iUnion, Set.Finite.mem_toFinset, SetLike.mem_coe,
          OrderIso.mem_lowerSetSupIrredOfFinite_iff, exists_prop]

private lemma coe_uniqueCover_eq_biUnion_lt {α : Type*} {P : Polymatroid α} [IsIndep P]
    (a : {J : BKSet P // SupIrred J}) :
    (a.2.uniqueCover : Set α) =
      ⋃ (j : {J : BKSet P // SupIrred J}) (_ : j < a), (j.1 : Set α) := by
  rw [coe_bkSet_eq_biUnion_le]
  ext x; simp only [mem_iUnion, exists_prop]
  exact ⟨fun ⟨j, hj, hx⟩ ↦ ⟨j, a.2.lt_iff_le_uniqueCover.mpr hj, hx⟩,
    fun ⟨j, hj, hx⟩ ↦ ⟨j, a.2.lt_iff_le_uniqueCover.mp hj, hx⟩⟩

private lemma canonicalParts_biUnion_Iic {α : Type*} {P : Polymatroid α} [IsIndep P]
    (a : {J : BKSet P // SupIrred J}) :
    (⋃ j ≤ a, ((j.1 : Set α) \ (j.2.uniqueCover : Set α))) = (a.1 : Set α) := by
  ext x
  simp only [mem_iUnion, mem_sdiff, exists_prop]
  refine ⟨fun ⟨j, hja, hxj, _⟩ ↦ hja hxj, fun hxa ↦ ?_⟩
  obtain ⟨m, _, hm_min⟩ :=
    exists_minimal_le_of_wellFoundedLT
      (fun j : {J : BKSet P // SupIrred J} ↦ x ∈ (j.1 : Set α) ∧ j ≤ a) a ⟨hxa, le_rfl⟩
  refine ⟨m, hm_min.prop.2, hm_min.prop.1, fun hxcov ↦ ?_⟩
  rw [coe_uniqueCover_eq_biUnion_lt] at hxcov
  simp only [mem_iUnion, exists_prop] at hxcov
  obtain ⟨b, hbm, hxb⟩ := hxcov
  exact hbm.not_ge (hm_min.le_of_le ⟨hxb, hbm.le.trans hm_min.prop.2⟩ hbm.le)

private lemma canonicalParts_biUnion_Iio {α : Type*} {P : Polymatroid α} [IsIndep P]
    (a : {J : BKSet P // SupIrred J}) :
    (⋃ j < a, ((j.1 : Set α) \ (j.2.uniqueCover : Set α))) = (a.2.uniqueCover : Set α) := by
  ext x
  simp only [mem_iUnion, mem_sdiff, exists_prop]
  refine ⟨fun ⟨j, hja, hxj, _⟩ ↦ (a.2.lt_iff_le_uniqueCover.mp hja) hxj, fun hxcov ↦ ?_⟩
  rw [coe_uniqueCover_eq_biUnion_lt] at hxcov
  simp only [mem_iUnion, exists_prop] at hxcov
  obtain ⟨j₀, hj₀a, hxj₀⟩ := hxcov
  obtain ⟨m, _, hm_min⟩ :=
    exists_minimal_le_of_wellFoundedLT
      (fun j : {J : BKSet P // SupIrred J} ↦ x ∈ (j.1 : Set α) ∧ j < a) j₀ ⟨hxj₀, hj₀a⟩
  refine ⟨m, hm_min.prop.2, hm_min.prop.1, fun hmcov ↦ ?_⟩
  rw [coe_uniqueCover_eq_biUnion_lt] at hmcov
  simp only [mem_iUnion, exists_prop] at hmcov
  obtain ⟨b, hbm, hxb⟩ := hmcov
  have hbm' : b < m := hbm
  exact hbm'.not_ge (hm_min.le_of_le ⟨hxb, hbm'.trans hm_min.prop.2⟩ hbm'.le)

private noncomputable def canonicalBKPartition {α : Type*} (P : Polymatroid α) [IsBK P] :
    BKPartition P where
  parts a := (a.1 : Set α) \ (a.2.uniqueCover : Set α)
  pairwiseDisjoint := by
    intro a b hab
    change Disjoint ((a.1 : Set α) \ (a.2.uniqueCover : Set α))
      ((b.1 : Set α) \ (b.2.uniqueCover : Set α))
    rw [disjoint_left]
    intro x hxa hxb
    have hxab : x ∈ ((a.1 ⊓ b.1 : BKSet P) : Set α) := ⟨hxa.1, hxb.1⟩
    rw [coe_bkSet_eq_biUnion_le] at hxab
    simp only [mem_iUnion, exists_prop, le_inf_iff] at hxab
    obtain ⟨c, ⟨hca, hcb⟩, hxc⟩ := hxab
    rcases lt_or_eq_of_le (show c ≤ a from hca) with hlt | rfl
    · exact hxa.2 (a.2.lt_iff_le_uniqueCover.mp hlt hxc)
    · rcases lt_or_eq_of_le (show c ≤ b from hcb) with hlt | rfl
      · exact hxb.2 (b.2.lt_iff_le_uniqueCover.mp hlt hxc)
      · exact hab rfl
  iUnion_eq := by
    ext x
    simp only [mem_iUnion, mem_sdiff]
    refine ⟨fun ⟨a, hxa, _⟩ ↦ a.1.subset_ground hxa, fun hxE ↦ ?_⟩
    have hxtop : x ∈ ((⊤ : BKSet P) : Set α) := hxE
    rw [coe_bkSet_eq_biUnion_le] at hxtop
    simp only [mem_iUnion, exists_prop, le_top, true_and] at hxtop
    obtain ⟨a₀, hxa₀⟩ := hxtop
    obtain ⟨a, _, ha_min⟩ :=
      exists_minimal_le_of_wellFoundedLT
        (fun j : {J : BKSet P // SupIrred J} ↦ x ∈ (j.1 : Set α)) a₀ hxa₀
    refine ⟨a, ha_min.prop, fun hxcov ↦ ?_⟩
    rw [coe_uniqueCover_eq_biUnion_lt] at hxcov
    simp only [mem_iUnion, exists_prop] at hxcov
    obtain ⟨b, hba, hxb⟩ := hxcov
    exact hba.not_ge (ha_min.le_of_le hxb hba.le)
  biUnion_Iic_eq := canonicalParts_biUnion_Iic
  lowerSet_isBKSet I := by
    let e := OrderIso.lowerSetSupIrredOfFinite (BKSet P)
    have heq :
        (⋃ j ∈ I, ((j.1 : Set α) \ (j.2.uniqueCover : Set α))) = (e.symm I : Set α) := by
      ext x
      simp only [mem_iUnion, mem_sdiff, exists_prop]
      refine ⟨fun ⟨j, hjI, hxj, _⟩ ↦ ?_, fun hx ↦ ?_⟩
      · have hjle : j.1 ≤ e.symm I := (e.le_symm_apply).mpr fun c hc ↦
          I.lower ((OrderIso.mem_lowerSetSupIrredOfFinite_iff (BKSet P) j.1 c).mp hc) hjI
        exact hjle hxj
      · rw [coe_bkSet_eq_biUnion_le] at hx
        simp only [mem_iUnion, exists_prop] at hx
        obtain ⟨a₀, ha₀_le, hxa₀⟩ := hx
        have ha₀I : a₀ ∈ I := (e.le_symm_apply.mp ha₀_le)
          ((OrderIso.mem_lowerSetSupIrredOfFinite_iff (BKSet P) a₀.1 a₀).mpr le_rfl)
        obtain ⟨a, ha_le, ha_min⟩ :=
          exists_minimal_le_of_wellFoundedLT
            (fun j : {J : BKSet P // SupIrred J} ↦ x ∈ (j.1 : Set α)) a₀ hxa₀
        refine ⟨a, I.lower ha_le ha₀I, ha_min.prop, fun hxcov ↦ ?_⟩
        rw [coe_uniqueCover_eq_biUnion_lt] at hxcov
        simp only [mem_iUnion, exists_prop] at hxcov
        obtain ⟨b, hba, hxb⟩ := hxcov
        exact hba.not_ge (ha_min.le_of_le hxb hba.le)
    rw [heq]
    exact (e.symm I).isBKSet
  step_isIrreducible a := by
    rw [canonicalParts_biUnion_Iic a, canonicalParts_biUnion_Iio a]
    exact step_isIrreducible_of_covBy a.2.uniqueCover_covBy

/-- For any BK-partition `π`, the strict principal ideal `{j | j < a}` unions to the unique
lower cover `a.2.uniqueCover` of `a`. -/
theorem BKPartition.biUnion_Iio_eq {α : Type*} {P : Polymatroid α} [IsIndep P]
    (π : BKPartition P) (a : {J : BKSet P // SupIrred J}) :
    (⋃ j < a, π.parts j) = (a.2.uniqueCover : Set α) := by
  rw [coe_uniqueCover_eq_biUnion_lt]
  ext y
  simp only [mem_iUnion, exists_prop]
  constructor
  · rintro ⟨j, hja, hyj⟩
    have hj_eq := π.biUnion_Iic_eq j
    refine ⟨j, hja, ?_⟩
    rw [← hj_eq]
    exact mem_iUnion₂.mpr ⟨j, le_rfl, hyj⟩
  · rintro ⟨j, hja, hyj⟩
    have hj_eq := π.biUnion_Iic_eq j
    rw [← hj_eq] at hyj
    simp only [mem_iUnion, exists_prop] at hyj
    obtain ⟨i, hij, hyi⟩ := hyj
    exact ⟨i, hij.trans_lt hja, hyi⟩

/-- For any BK-partition `π`, each block `π.parts a` equals
`(a.1 : Set α) \ (a.2.uniqueCover : Set α)`. -/
theorem BKPartition.parts_eq {α : Type*} {P : Polymatroid α} [IsIndep P]
    (π : BKPartition P) (a : {J : BKSet P // SupIrred J}) :
    π.parts a = (a.1 : Set α) \ (a.2.uniqueCover : Set α) := by
  ext x
  rw [← π.biUnion_Iic_eq a, ← π.biUnion_Iio_eq a]
  simp only [mem_iUnion, mem_sdiff, exists_prop]
  refine ⟨fun hxa ↦ ⟨⟨a, le_rfl, hxa⟩, fun ⟨j, hja, hxj⟩ ↦ ?_⟩,
    fun ⟨⟨j, hja, hxj⟩, hnot⟩ ↦ ?_⟩
  · exact (π.pairwiseDisjoint hja.ne).le_bot ⟨hxj, hxa⟩
  · rcases lt_or_eq_of_le hja with hlt | rfl
    · exact (hnot ⟨j, hlt, hxj⟩).elim
    · exact hxj

private lemma eq_canonicalBKPartition {α : Type*} {P : Polymatroid α} [IsBK P]
    (π : BKPartition P) : π = canonicalBKPartition P := by
  ext1 a
  exact π.parts_eq a

/-- **Theorem 5.7**: the ground set of a BK-polymatroid `P` admits a unique BK-partition
indexed by the Birkhoff poset `{J : BKSet P // SupIrred J}`. -/
theorem existsUnique_bkPartition {α : Type*} (P : Polymatroid α) [IsBK P] :
    ∃! _π : BKPartition P, True :=
  ⟨canonicalBKPartition P, trivial, fun π _ ↦ eq_canonicalBKPartition π⟩

/-- Unique instance on `BKPartition P` for a BK-polymatroid `P`. -/
noncomputable instance BKPartition.instUnique {α : Type*} (P : Polymatroid α) [IsBK P] :
    Unique (BKPartition P) where
  default := (existsUnique_bkPartition P).exists.choose
  uniq _ := (existsUnique_bkPartition P).unique trivial
    (existsUnique_bkPartition P).exists.choose_spec

/-- Every block `π.parts a` of a BK-partition is nonempty. -/
theorem BKPartition.parts_nonempty {α : Type*} {P : Polymatroid α} [IsIndep P]
    (π : BKPartition P) (a : {J : BKSet P // SupIrred J}) : (π.parts a).Nonempty := by
  obtain ⟨x, hx⟩ := (π.step_isIrreducible a).nonempty
  rw [contract_ground, restrict_ground] at hx
  obtain ⟨⟨_, hxa⟩, hxlt⟩ := hx
  simp only [mem_iUnion, exists_prop] at hxa
  obtain ⟨j, hja, hxj⟩ := hxa
  rcases lt_or_eq_of_le hja with hlt | rfl
  · exact (hxlt (mem_iUnion₂.mpr ⟨j, hlt, hxj⟩)).elim
  · exact ⟨x, hxj⟩

/-- Each principal-ideal quotient `(P.restrict (⋃ j ≤ a, π.parts j)).contract (⋃ j < a, π.parts j)`
of a BK-partition is a BK-polymatroid. -/
theorem BKPartition.step_isBK {α : Type*} {P : Polymatroid α} [IsBK P]
    (π : BKPartition P) (a : {J : BKSet P // SupIrred J}) :
    IsBK ((P.restrict (⋃ j ≤ a, π.parts j)).contract (⋃ j < a, π.parts j)) := by
  rw [π.biUnion_Iic_eq a]
  have hsub : (⋃ j < a, π.parts j) ⊆ (a.1 : Set α) := by
    rw [← π.biUnion_Iic_eq a]
    exact iUnion₂_mono' fun j hj ↦ ⟨j, hj.le, Subset.rfl⟩
  have hltBK : IsBKSet (P.restrict (a.1 : Set α)) (⋃ j < a, π.parts j) :=
    restrict_isBKSet_iff.mpr ⟨π.lowerSet_isBKSet (LowerSet.Iio a), hsub⟩
  have : IsBK (P.restrict (a.1 : Set α)) := (restrict_isBK_iff a.1.subset_ground).mpr a.1.isBKSet
  exact IsBK.contract hltBK

end Section5_2

end

end Papers.arxiv_2509_02963
