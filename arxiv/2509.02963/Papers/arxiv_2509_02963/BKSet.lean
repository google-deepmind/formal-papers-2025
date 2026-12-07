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

public import Papers.arxiv_2509_02963.Defs
public import PaperLib.Combinatorics.Polymatroid.SubspaceRealization

import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Induced Matroids, Circuits, Bases, BK-Sets, and BK-Contraction

Formalization of Section 1 and Section 4.1 of Vladislav Pokidkin, *Combinatorics behind
discriminants of polynomial systems* (`arXiv:2509.02963v2`, `260213.tex` revision dated 2026-02-14).

This module relates polymatroid independence and dependence to `P.inducedMatroid`, computes defects
of circuits and bases, constructs the finite distributive lattice `BKSet P` for independent
polymatroids and the greatest BK-subset `maxBKInBase P B` in each basis, and proves contraction
compatibility by BK-sets together with the upper-interval order isomorphism on bundled BK-sets.

## Main declarations

- **Section 1.1–1.3 — Induced matroids, circuits, and bases**:
  `isIndep_iff_inducedMatroid_eq_freeOn`, `isIndep_iff_forall_inducedMatroid_isFlat`,
  `IsIndep.inducedMatroidFlatOrderIso`, `IsIndepSet.inducedMatroid_indep`,
  `isIndepSet_iff_inducedMatroid_indep`, `isDepSet_iff_inducedMatroid_dep`,
  `isDep_iff_inducedMatroid_dep`, `inducedMatroid_dep_of_defect_lt_zero`,
  `exists_subset_defect_lt_zero_of_inducedMatroid_dep`,
  `IsEssentialSet.rk_eq_rk_sdiff_singleton`, `IsEssential.rk_eq_rk_sdiff_singleton`,
  `inducedMatroid_defect_lt_zero_of_isCircuit`, `inducedMatroid_isEssentialSet_of_isCircuit`,
  `inducedMatroid_isBKSet_sdiff_singleton_of_isCircuit`,
  `inducedMatroid_defect_eq_neg_one_of_isCircuit`, `existsUnique_isCircuit_subset_insert`,
  `existsUnique_isCircuit_subset_insert'`, `rk_eq_rk_insert_of_inducedMatroid_indep_dep`,
  `defect_eq_defect_insert_sdiff_of_isBase`, `inducedMatroid_defect_nonneg_of_isBase`,
  `inducedMatroid_defect_eq_of_isBase`, `inducedMatroid_rk_eq_of_isBase`.
- **Section 1.4 & Section 4.1 — Distributive lattice, maximal BK-subsets, and BK-contraction**:
  `IsIndepSet.isBKSet_inter`, `IsIndepSet.isBKSet_union`, `IsIndep.isBKSet_inter`,
  `IsIndep.isBKSet_union`, `BKSet.instLattice`, `BKSet.instDistribLattice`, `BKSet.instOrderTop`,
  `BKSet.instBoundedOrder`, `isIndep_restrict_of_isBase`,
  `exists_nonempty_isBKSet_subset_of_isBase`,
  `exists_nonempty_isBKSet_subset_of_isBase_of_forall_rk_pos`, `lemma_1_17_counterexample`,
  `maxBKInBase`, `maxBKInBase_isBKSet`, `isGreatest_maxBKInBase`,
  `existsUnique_maximal_isBKSet_subset_of_isBase`, `IsBKSet.contract_inducedMatroid`,
  `IsIndep.contract`, `IsBK.contract`, `IsIndep.rk_singleton_pos`,
  `IsIndep.contract_rk_singleton_pos`, `IsBKSet.contract_defect_eq_defect_union`,
  `IsBKSet.contract_defect_sdiff_eq_defect`, `lemma_4_2_counterexample`,
  `IsBKSet.contract_isBKSet_iff`, `IsBKSet.contractBKSetOrderIso`.

## Source correspondence

Corresponds to `260213.tex`:
- Theorem 1.1 & Corollary 1.2 (`260213.tex`, ll. 226–254):
  `isIndep_iff_inducedMatroid_eq_freeOn`, `isIndep_iff_forall_inducedMatroid_isFlat`,
  `IsIndep.inducedMatroidFlatOrderIso`, `IsIndepSet.inducedMatroid_indep`,
  `isIndepSet_iff_inducedMatroid_indep`.
- Proposition 1.3 & Corollary 1.4 (`260213.tex`, ll. 256–283):
  `isDepSet_iff_inducedMatroid_dep`, `isDep_iff_inducedMatroid_dep`,
  `inducedMatroid_dep_of_defect_lt_zero`, `exists_subset_defect_lt_zero_of_inducedMatroid_dep`.
- Lemma 1.5, Lemma 1.6, Lemma 1.7, and Corollary 1.8 (`260213.tex`, ll. 287–329):
  `IsEssential.rk_eq_rk_sdiff_singleton`, `IsEssentialSet.rk_eq_rk_sdiff_singleton`,
  `inducedMatroid_defect_lt_zero_of_isCircuit`, `inducedMatroid_isEssentialSet_of_isCircuit`,
  `inducedMatroid_isBKSet_sdiff_singleton_of_isCircuit`,
  `inducedMatroid_defect_eq_neg_one_of_isCircuit`.
- Proposition 1.9, Lemma 1.10, Lemma 1.11, Theorem 1.12, and Corollary 1.13
  (`260213.tex`, ll. 333–385):
  `existsUnique_isCircuit_subset_insert`, `existsUnique_isCircuit_subset_insert'`,
  `rk_eq_rk_insert_of_inducedMatroid_indep_dep`, `defect_eq_defect_insert_sdiff_of_isBase`,
  `inducedMatroid_defect_nonneg_of_isBase`, `inducedMatroid_defect_eq_of_isBase`,
  `inducedMatroid_rk_eq_of_isBase`.
- Lemma 1.14, Corollary 1.15, Remark 1.16 (`260213.tex`, ll. 409–413), Lemma 1.17, and
  Theorem 1.18 (`260213.tex`, ll. 389–437):
  `IsIndepSet.isBKSet_inter`, `IsIndepSet.isBKSet_union`, `IsIndep.isBKSet_inter`,
  `IsIndep.isBKSet_union`, `BKSet.instLattice`, `BKSet.instDistribLattice`, `BKSet.instOrderTop`,
  `BKSet.instBoundedOrder`, `isIndep_restrict_of_isBase`,
  `exists_nonempty_isBKSet_subset_of_isBase`,
  `exists_nonempty_isBKSet_subset_of_isBase_of_forall_rk_pos`, `lemma_1_17_counterexample`,
  `maxBKInBase`, `maxBKInBase_isBKSet`, `isGreatest_maxBKInBase`,
  `existsUnique_maximal_isBKSet_subset_of_isBase`.
- Lemma 4.2, Corollary 4.3, Proposition 4.4, and Remark 4.5 (`260213.tex`, ll. 757–803):
  `IsBKSet.contract_defect_eq_defect_union`, `IsBKSet.contract_defect_sdiff_eq_defect`,
  `lemma_4_2_counterexample`, `IsBKSet.contract_isBKSet_iff`,
  `IsBKSet.contractBKSetOrderIso`, `IsBKSet.contract_inducedMatroid`, `IsIndep.contract`,
  `IsBK.contract`, `IsIndep.rk_singleton_pos`, `IsIndep.contract_rk_singleton_pos`.

## Formalization Notes

Two statement refinements in the compiled source are accompanied by sharp repaired theorems and
realizable subspace counterexamples over `ℚ`:
1. In Lemma 1.17 (`260213.tex`, l. 416), when all circuits of `P.inducedMatroid` are loops
   (`P.rk {e} = 0`), the unique circuit in `insert e B` (`e ∈ P.E \ B`) is `{e}`, giving
   `C \ {e} = ∅`; every basis contains a nonempty BK-subset whenever
   `IsDep (P.delete {e ∈ P.E | P.rk {e} = 0})` (`exists_nonempty_isBKSet_subset_of_isBase`,
   `exists_nonempty_isBKSet_subset_of_isBase_of_forall_rk_pos`, counterexample
   `lemma_1_17_counterexample`), while Theorem 1.18
   (`existsUnique_maximal_isBKSet_subset_of_isBase`) holds unconditionally.
2. In Lemma 4.2 (`260213.tex`, l. 758), for a BK-set `K` and `I ⊆ P.E \ K`,
   `(P.contract K).defect I = P.defect (I ∪ K)` (`IsBKSet.contract_defect_eq_defect_union`, and
   `(P.contract K).defect (J \ K) = P.defect J` for `K ⊆ J ⊆ P.E` in
   `IsBKSet.contract_defect_sdiff_eq_defect`), with counterexample `lemma_4_2_counterexample` to
   `(P.contract K).defect I = P.defect I`.
-/

namespace Papers.arxiv_2509_02963

public section

open Set Function Polymatroid
open scoped Matroid

/-! ### 1. Section 1.1: Independent and Dependent Sets in `P` and `P.inducedMatroid` -/

section Section1_1
variable {α : Type*} {P : Polymatroid α}

/-- A subset `I` is independent in `P` iff `I` is independent in `P.inducedMatroid`. -/
@[simp, grind =] theorem isIndepSet_iff_inducedMatroid_indep {I : Set α} :
    IsIndepSet P I ↔ P.inducedMatroid.Indep I := by rw [isIndepSet_def, inducedMatroid_indep_iff]

/-- Every independent subset of `P` is independent in `P.inducedMatroid`. -/
theorem IsIndepSet.inducedMatroid_indep {I : Set α} (hI : IsIndepSet P I) :
    P.inducedMatroid.Indep I := isIndepSet_iff_inducedMatroid_indep.mp hI

/-- A polymatroid `P` is independent iff `P.inducedMatroid = Matroid.freeOn P.E`. -/
theorem isIndep_iff_inducedMatroid_eq_freeOn (P : Polymatroid α) :
    IsIndep P ↔ P.inducedMatroid = Matroid.freeOn P.E := by
  rw [isIndep_iff, isIndepSet_iff_inducedMatroid_indep, Matroid.ext_iff_indep,
    inducedMatroid_ground, Matroid.freeOn_ground, and_iff_right rfl]
  exact ⟨fun h I hIE ↦ iff_of_true (h.subset hIE) (Matroid.freeOn_indep hIE),
    fun h ↦ (h Subset.rfl).mpr (Matroid.freeOn_indep Subset.rfl)⟩

/-- A polymatroid `P` is independent iff every subset `I ⊆ P.E` is a flat of `P.inducedMatroid`. -/
theorem isIndep_iff_forall_inducedMatroid_isFlat (P : Polymatroid α) :
    IsIndep P ↔ ∀ I ⊆ P.E, P.inducedMatroid.IsFlat I := by
  rw [isIndep_iff_inducedMatroid_eq_freeOn]
  refine ⟨fun hEq I hIE ↦ ?_, fun hFlat ↦ ?_⟩
  · rw [hEq, Matroid.isFlat_iff_closure_eq, Matroid.freeOn_closure_eq,
      inter_eq_self_of_subset_left hIE]
  · rw [← isIndep_iff_inducedMatroid_eq_freeOn, isIndep_iff, isIndepSet_iff_inducedMatroid_indep,
      Matroid.indep_iff_forall_subset_not_isCircuit (by rw [inducedMatroid_ground])]
    intro C hCE hC; obtain ⟨e, heC⟩ := hC.nonempty
    have hecl := hC.mem_closure_sdiff_singleton_of_mem heC
    rw [(hFlat (C \ {e}) (sdiff_subset.trans hCE)).closure] at hecl; exact hecl.2 rfl

/-- When `P` is an independent polymatroid, `P.inducedMatroid.Flat` is order isomorphic to the
Boolean algebra `Set P.E` of all subsets of `P.E`. -/
@[expose] noncomputable def IsIndep.inducedMatroidFlatOrderIso (P : Polymatroid α) [IsIndep P] :
    P.inducedMatroid.Flat ≃o Set P.E where
  toFun F := Subtype.val ⁻¹' (F : Set α)
  invFun S := ⟨Subtype.val '' S,
    (isIndep_iff_forall_inducedMatroid_isFlat P).mp ‹_› _ (Subtype.coe_image_subset P.E S)⟩
  left_inv F := by
    ext x; simp only [Matroid.Flat.mem_mk, mem_image, mem_preimage, SetLike.mem_coe, Subtype.exists,
      exists_and_right, exists_eq_right]
    exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨(inducedMatroid_ground P ▸ F.subset_ground) hx, hx⟩⟩
  right_inv S := preimage_image_eq S Subtype.val_injective
  map_rel_iff' {F₁ F₂} := by
    change Subtype.val ⁻¹' (F₁ : Set α) ⊆ Subtype.val ⁻¹' (F₂ : Set α) ↔ (F₁ : Set α) ⊆ F₂
    exact ⟨fun h x hx ↦ @h ⟨x, (inducedMatroid_ground P ▸ F₁.subset_ground) hx⟩ hx,
      fun h ↦ preimage_mono h⟩

@[simp, grind =] lemma IsIndep.inducedMatroidFlatOrderIso_apply (P : Polymatroid α) [IsIndep P]
    (F : P.inducedMatroid.Flat) :
    IsIndep.inducedMatroidFlatOrderIso P F = Subtype.val ⁻¹' (F : Set α) := rfl

@[simp, grind =] lemma IsIndep.coe_inducedMatroidFlatOrderIso_symm_apply (P : Polymatroid α)
    [IsIndep P] (S : Set P.E) :
    (((IsIndep.inducedMatroidFlatOrderIso P).symm S : P.inducedMatroid.Flat) : Set α) =
      Subtype.val '' S := rfl

/-- A subset `I` is dependent in `P` iff `I` is dependent in `P.inducedMatroid`. -/
@[simp, grind =] theorem isDepSet_iff_inducedMatroid_dep {I : Set α} :
    IsDepSet P I ↔ P.inducedMatroid.Dep I := by rw [isDepSet_def, inducedMatroid_dep_iff]

/-- A polymatroid `P` is dependent iff `P.E` is dependent in `P.inducedMatroid`. -/
theorem isDep_iff_inducedMatroid_dep : IsDep P ↔ P.inducedMatroid.Dep P.E :=
  isDepSet_iff_inducedMatroid_dep

/-- Any ground subset `I ⊆ P.E` of strictly negative defect is dependent in `P.inducedMatroid`. -/
theorem inducedMatroid_dep_of_defect_lt_zero {I : Set α} (hI : I ⊆ P.E) (h : P.defect I < 0) :
    P.inducedMatroid.Dep I := (inducedMatroid_dep_iff P).mpr ⟨hI, I, Subset.rfl, h⟩

/-- Every dependent subset `I` of `P.inducedMatroid` contains a subset `J ⊆ I` of strictly
negative defect. -/
theorem exists_subset_defect_lt_zero_of_inducedMatroid_dep {I : Set α}
    (hI : P.inducedMatroid.Dep I) : ∃ J ⊆ I, P.defect J < 0 :=
  ((inducedMatroid_dep_iff P).mp hI).2

end Section1_1

/-! ### 2. Section 1.2: Essential Sets and Defects of Circuits -/

section Section1_2
variable {α : Type*} {P : Polymatroid α}

/-- Removing any element `e ∈ I` from an essential set `I` of `P` preserves `P.rk I`. -/
theorem IsEssentialSet.rk_eq_rk_sdiff_singleton {I : Set α} (hI : IsEssentialSet P I) {e : α}
    (he : e ∈ I) : P.rk I = P.rk (I \ {e}) := by
  have hlt := hI.defect_lt (sdiff_singleton_ssubset.mpr he)
  have hIE := hI.subset_ground
  have hcard := ncard_sdiff_singleton_add_one he (P.finite_ground.subset hIE)
  have hmono := P.rk_sdiff_le I {e}
  rw [defect_of_subset hIE, defect_of_subset (sdiff_subset.trans hIE)] at hlt; omega

/-- Removing any element `e ∈ P.E` from an essential polymatroid `P` preserves `P.rk P.E`. -/
theorem IsEssential.rk_eq_rk_sdiff_singleton (hP : IsEssential P) {e : α} (he : e ∈ P.E) :
    P.rk P.E = P.rk (P.E \ {e}) := IsEssentialSet.rk_eq_rk_sdiff_singleton hP he

/-- Every circuit `C` of `P.inducedMatroid` has strictly negative defect `P.defect C < 0`. -/
theorem inducedMatroid_defect_lt_zero_of_isCircuit {C : Set α}
    (hC : P.inducedMatroid.IsCircuit C) : P.defect C < 0 := by
  obtain ⟨_, J, hJC, hJlt⟩ := (inducedMatroid_dep_iff P).mp hC.dep
  rcases hJC.eq_or_ssubset with rfl | hJss
  · exact hJlt
  · exact ((isIndepSet_iff_inducedMatroid_indep.mpr (hC.ssubset_indep hJss)).defect_nonneg
      Subset.rfl).not_gt hJlt |>.elim

/-- Every circuit `C` of `P.inducedMatroid` is an essential set of `P`. -/
theorem inducedMatroid_isEssentialSet_of_isCircuit {C : Set α}
    (hC : P.inducedMatroid.IsCircuit C) : IsEssentialSet P C := by
  refine ⟨inducedMatroid_ground P ▸ hC.subset_ground, fun J hJC ↦ ?_⟩
  have := inducedMatroid_defect_lt_zero_of_isCircuit hC
  have := (isIndepSet_iff_inducedMatroid_indep.mpr (hC.ssubset_indep hJC)).defect_nonneg Subset.rfl
  omega

/-- Deleting any `e ∈ C` from a circuit `C` of `P.inducedMatroid` yields a BK-set `C \ {e}`. -/
theorem inducedMatroid_isBKSet_sdiff_singleton_of_isCircuit {C : Set α} {e : α}
    (hC : P.inducedMatroid.IsCircuit C) (he : e ∈ C) : IsBKSet P (C \ {e}) := by
  have hCE : C ⊆ P.E := inducedMatroid_ground P ▸ hC.subset_ground
  have hInd : IsIndepSet P (C \ {e}) :=
    isIndepSet_iff_inducedMatroid_indep.mpr (hC.sdiff_singleton_indep he)
  refine ⟨hInd, ?_⟩
  have hnn := hInd.defect_nonneg Subset.rfl
  have hneg := inducedMatroid_defect_lt_zero_of_isCircuit hC
  have hrk := (inducedMatroid_isEssentialSet_of_isCircuit hC).rk_eq_rk_sdiff_singleton he
  have hcard := ncard_sdiff_singleton_add_one he (P.finite_ground.subset hCE)
  rw [defect_of_subset hCE] at hneg; rw [defect_of_subset hInd.subset_ground] at hnn ⊢; omega

/-- Every circuit `C` of `P.inducedMatroid` has defect `-1`. -/
theorem inducedMatroid_defect_eq_neg_one_of_isCircuit {C : Set α}
    (hC : P.inducedMatroid.IsCircuit C) : P.defect C = -1 := by
  obtain ⟨e, he⟩ := hC.nonempty
  have hCE : C ⊆ P.E := inducedMatroid_ground P ▸ hC.subset_ground
  have hBK := inducedMatroid_isBKSet_sdiff_singleton_of_isCircuit hC he
  have hrk := (inducedMatroid_isEssentialSet_of_isCircuit hC).rk_eq_rk_sdiff_singleton he
  have hcard := ncard_sdiff_singleton_add_one he (P.finite_ground.subset hCE)
  have hd0 := hBK.defect_eq_zero
  rw [defect_of_subset hBK.subset_ground] at hd0; rw [defect_of_subset hCE]; omega

end Section1_2

/-! ### 3. Section 1.3: Defects and Ranks of Bases of `P.inducedMatroid` -/

section Section1_3
variable {α : Type*} {M : Matroid α} {P : Polymatroid α}

/-- If `I` is independent in `M` and `insert e I` is dependent, then there exists a unique circuit
`C ⊆ insert e I` of `M` containing `e`. -/
theorem existsUnique_isCircuit_subset_insert {I : Set α} {e : α}
    (hI : M.Indep I) (hD : M.Dep (insert e I)) :
    ∃! C, C ⊆ insert e I ∧ M.IsCircuit C ∧ e ∈ C := by
  obtain ⟨hecl, heI⟩ := hI.insert_dep_iff.mp hD
  exact ⟨M.fundCircuit e I,
    ⟨M.fundCircuit_subset_insert e I, hI.fundCircuit_isCircuit hecl heI, M.mem_fundCircuit e I⟩,
    fun C ⟨hCs, hC, _⟩ ↦ hC.eq_fundCircuit_of_subset hI hCs⟩

/-- If `I` is independent in `M` and `insert e I` is dependent, then there exists a unique circuit
`C` of `M` contained in `insert e I`. -/
theorem existsUnique_isCircuit_subset_insert' {I : Set α} {e : α}
    (hI : M.Indep I) (hD : M.Dep (insert e I)) :
    ∃! C, C ⊆ insert e I ∧ M.IsCircuit C := by
  obtain ⟨hecl, heI⟩ := hI.insert_dep_iff.mp hD
  exact ⟨M.fundCircuit e I,
    ⟨M.fundCircuit_subset_insert e I, hI.fundCircuit_isCircuit hecl heI⟩,
    fun C ⟨hCs, hC⟩ ↦ hC.eq_fundCircuit_of_subset hI hCs⟩

/-- If `I` is independent in `P.inducedMatroid` and `insert e I` is dependent in
`P.inducedMatroid`, then `P.rk I = P.rk (insert e I)`. -/
theorem rk_eq_rk_insert_of_inducedMatroid_indep_dep {I : Set α} {e : α}
    (hI : P.inducedMatroid.Indep I) (hD : P.inducedMatroid.Dep (insert e I)) :
    P.rk I = P.rk (insert e I) := by
  obtain ⟨C, ⟨hCI, hC, heC⟩, _⟩ := existsUnique_isCircuit_subset_insert hI hD
  have heI : e ∉ I := (hI.insert_dep_iff.mp hD).2
  have hunion : I ∪ C = insert e I :=
    Subset.antisymm (union_subset (subset_insert e I) hCI)
      (insert_subset (Or.inr heC) subset_union_left)
  have hinter : I ∩ C = C \ {e} := by
    ext x; simp only [mem_inter_iff, mem_sdiff, mem_singleton_iff]
    exact ⟨fun ⟨hxI, hxC⟩ ↦ ⟨hxC, fun hxe ↦ heI (hxe ▸ hxI)⟩,
      fun ⟨hxC, hxe⟩ ↦ ⟨(mem_insert_iff.mp (hCI hxC)).resolve_left hxe, hxC⟩⟩
  have hrkC := (inducedMatroid_isEssentialSet_of_isCircuit hC).rk_eq_rk_sdiff_singleton heC
  have hsub := P.rk_submod I C; have hmono := P.rk_mono (subset_insert e I)
  rw [hunion, hinter] at hsub; omega

/-- Single-element basis exchange between bases `B, B'` of `P.inducedMatroid` preserves the
polymatroid defect: `P.defect B = P.defect (insert e' B \ {e})`. -/
theorem defect_eq_defect_insert_sdiff_of_isBase {B B' : Set α} {e e' : α}
    (hB : P.inducedMatroid.IsBase B) (hB' : P.inducedMatroid.IsBase B')
    (he : e ∈ B \ B') (he' : e' ∈ B' \ B)
    (hex : P.inducedMatroid.IsBase (insert e' B \ {e})) :
    P.defect B = P.defect (insert e' B \ {e}) := by
  have hdep : P.inducedMatroid.Dep (insert e' B) :=
    hB.insert_dep ⟨hB'.subset_ground he'.1, he'.2⟩
  have hrk1 := rk_eq_rk_insert_of_inducedMatroid_indep_dep hB.indep hdep
  have hins : insert e (insert e' B \ {e}) = insert e' B := by
    rw [insert_sdiff_singleton, insert_eq_of_mem (mem_insert_of_mem e' he.1)]
  have hrk2 : P.rk (insert e' B \ {e}) = P.rk (insert e' B) :=
    (rk_eq_rk_insert_of_inducedMatroid_indep_dep hex.indep (hins.symm ▸ hdep)).trans
      (congr_arg P.rk hins)
  rw [defect_of_subset (inducedMatroid_ground P ▸ hB.subset_ground),
    defect_of_subset (inducedMatroid_ground P ▸ hex.subset_ground), hrk1, hrk2,
    hB.ncard_eq_ncard_of_isBase hex]

/-- Every basis `B` of `P.inducedMatroid` has non-negative polymatroid defect. -/
theorem inducedMatroid_defect_nonneg_of_isBase {B : Set α} (hB : P.inducedMatroid.IsBase B) :
    0 ≤ P.defect B :=
  (isIndepSet_iff_inducedMatroid_indep.mpr hB.indep).defect_nonneg Subset.rfl

/-- All bases of `P.inducedMatroid` have the same polymatroid defect. -/
theorem inducedMatroid_defect_eq_of_isBase {B B' : Set α}
    (hB : P.inducedMatroid.IsBase B) (hB' : P.inducedMatroid.IsBase B') :
    P.defect B = P.defect B' := by
  suffices ∀ n : ℕ, ∀ B : Set α, P.inducedMatroid.IsBase B → (B \ B').ncard = n →
      P.defect B = P.defect B' from this (B \ B').ncard B hB rfl
  intro n; induction n with
  | zero =>
    intro B hB hcard
    have hfin : (B \ B').Finite :=
      (P.finite_ground.subset (inducedMatroid_ground P ▸ hB.subset_ground)).sdiff
    rw [hB.eq_of_subset_isBase hB' (sdiff_eq_empty.mp ((ncard_eq_zero hfin).mp hcard))]
  | succ n ih =>
    intro B hB hcard
    have hfin : (B \ B').Finite :=
      (P.finite_ground.subset (inducedMatroid_ground P ▸ hB.subset_ground)).sdiff
    obtain ⟨e, he⟩ : (B \ B').Nonempty := nonempty_of_ncard_ne_zero (by omega)
    obtain ⟨e', he', hex₀⟩ := hB.exchange hB' he
    have hne : e' ≠ e := fun h ↦ he.2 (h ▸ he'.1)
    have hex : P.inducedMatroid.IsBase (insert e' B \ {e}) :=
      insert_sdiff_singleton_comm hne B ▸ hex₀
    rw [defect_eq_defect_insert_sdiff_of_isBase hB hB' he he' hex]
    refine ih (insert e' B \ {e}) hex ?_
    have hsdiff : (insert e' B \ {e}) \ B' = (B \ B') \ {e} := by
      ext x; simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
      exact ⟨fun ⟨⟨hx, hxe⟩, hxB'⟩ ↦ ⟨⟨hx.resolve_left (fun h ↦ hxB' (h ▸ he'.1)), hxB'⟩, hxe⟩,
        fun ⟨⟨hxB, hxB'⟩, hxe⟩ ↦ ⟨⟨Or.inr hxB, hxe⟩, hxB'⟩⟩
    have hstep := ncard_sdiff_singleton_add_one he hfin; rw [hsdiff]; omega

/-- All bases of `P.inducedMatroid` have the same polymatroid rank. -/
theorem inducedMatroid_rk_eq_of_isBase {B B' : Set α}
    (hB : P.inducedMatroid.IsBase B) (hB' : P.inducedMatroid.IsBase B') : P.rk B = P.rk B' := by
  have hdef := inducedMatroid_defect_eq_of_isBase hB hB'
  rw [defect_of_subset (inducedMatroid_ground P ▸ hB.subset_ground),
    defect_of_subset (inducedMatroid_ground P ▸ hB'.subset_ground),
    hB.ncard_eq_ncard_of_isBase hB'] at hdef; omega

end Section1_3

/-! ### 4. Section 1.4: Distributive Lattice of BK-Sets and Maximal BK-Subsets in Bases -/

section Section1_4
variable {α : Type*} {P : Polymatroid α}

/-- If `I, J` are BK-sets of `P` with `I ∪ J` independent, then `I ∩ J` is a BK-set of `P`. -/
theorem IsIndepSet.isBKSet_inter {I J : Set α} (hIJ : IsIndepSet P (I ∪ J))
    (hI : IsBKSet P I) (hJ : IsBKSet P J) : IsBKSet P (I ∩ J) := by
  have hInd : IsIndepSet P (I ∩ J) := hI.isIndepSet.subset inter_subset_left
  refine ⟨hInd, ?_⟩
  have hsub := P.defect_inter_add_defect_union_le hI.subset_ground hJ.subset_ground
  have := hInd.defect_nonneg Subset.rfl; have := hIJ.defect_nonneg Subset.rfl
  have := hI.defect_eq_zero; have := hJ.defect_eq_zero; omega

/-- If `I, J` are BK-sets of `P` with `I ∪ J` independent, then `I ∪ J` is a BK-set of `P`. -/
theorem IsIndepSet.isBKSet_union {I J : Set α} (hIJ : IsIndepSet P (I ∪ J))
    (hI : IsBKSet P I) (hJ : IsBKSet P J) : IsBKSet P (I ∪ J) := by
  refine ⟨hIJ, ?_⟩
  have hsub := P.defect_inter_add_defect_union_le hI.subset_ground hJ.subset_ground
  have := (hIJ.isBKSet_inter hI hJ).defect_eq_zero; have := hIJ.defect_nonneg Subset.rfl
  have := hI.defect_eq_zero; have := hJ.defect_eq_zero; omega

/-- In an independent polymatroid `P`, the intersection of two BK-sets is a BK-set. -/
theorem IsIndep.isBKSet_inter [IsIndep P] {I J : Set α}
    (hI : IsBKSet P I) (hJ : IsBKSet P J) : IsBKSet P (I ∩ J) :=
  (IsIndep.isIndepSet_of_subset (union_subset hI.subset_ground hJ.subset_ground)).isBKSet_inter
    hI hJ

/-- In an independent polymatroid `P`, the union of two BK-sets is a BK-set. -/
theorem IsIndep.isBKSet_union [IsIndep P] {I J : Set α}
    (hI : IsBKSet P I) (hJ : IsBKSet P J) : IsBKSet P (I ∪ J) :=
  (IsIndep.isIndepSet_of_subset (union_subset hI.subset_ground hJ.subset_ground)).isBKSet_union
    hI hJ

namespace BKSet

/-- Lattice structure on `BKSet P` for an independent polymatroid `P`. -/
instance instLattice [IsIndep P] : Lattice (BKSet P) where
  sup K₁ K₂ := ⟨(K₁ : Set α) ∪ K₂, IsIndep.isBKSet_union K₁.isBKSet K₂.isBKSet⟩
  le_sup_left _ _ := subset_union_left
  le_sup_right _ _ := subset_union_right
  sup_le _ _ _ := union_subset
  inf K₁ K₂ := ⟨(K₁ : Set α) ∩ K₂, IsIndep.isBKSet_inter K₁.isBKSet K₂.isBKSet⟩
  inf_le_left _ _ := inter_subset_left
  inf_le_right _ _ := inter_subset_right
  le_inf _ _ _ := subset_inter

@[simp, norm_cast] lemma coe_sup [IsIndep P] (K₁ K₂ : BKSet P) :
    ((K₁ ⊔ K₂ : BKSet P) : Set α) = (K₁ : Set α) ∪ K₂ := rfl

@[simp, norm_cast] lemma coe_inf [IsIndep P] (K₁ K₂ : BKSet P) :
    ((K₁ ⊓ K₂ : BKSet P) : Set α) = (K₁ : Set α) ∩ K₂ := rfl

/-- Distributive lattice structure on `BKSet P` for an independent polymatroid `P`. -/
instance instDistribLattice [IsIndep P] : DistribLattice (BKSet P) :=
  { BKSet.instLattice with
    le_sup_inf := fun K₁ K₂ K₃ ↦ (union_inter_distrib_left (K₁ : Set α) K₂ K₃).symm.subset }

/-- Top element `⊤ = P.E` of `BKSet P` for a BK-polymatroid `P`. -/
instance instOrderTop [IsBK P] : OrderTop (BKSet P) where
  top := ⟨P.E, IsBK.isBKSet_ground⟩
  le_top K := K.subset_ground

/-- Bounded order structure on `BKSet P` for a BK-polymatroid `P`. -/
instance instBoundedOrder [IsBK P] : BoundedOrder (BKSet P) :=
  { BKSet.instOrderTop, BKSet.instOrderBot with }

@[simp, norm_cast] lemma coe_top [IsBK P] : ((⊤ : BKSet P) : Set α) = P.E := rfl

end BKSet

/-- For any basis `B` of `P.inducedMatroid`, the restriction `P.restrict B` is an independent
polymatroid (so `BKSet (P.restrict B)` carries the finite distributive lattice structure
`BKSet.instDistribLattice`). -/
theorem isIndep_restrict_of_isBase {B : Set α} (hB : P.inducedMatroid.IsBase B) :
    IsIndep (P.restrict B) :=
  (restrict_isIndep_iff (inducedMatroid_ground P ▸ hB.subset_ground)).mpr
    (isIndepSet_iff_inducedMatroid_indep.mpr hB.indep)

/-- If `P` remains dependent after deleting all ground elements of rank zero, then every basis `B`
of `P.inducedMatroid` contains a nonempty BK-set of `P`. -/
theorem exists_nonempty_isBKSet_subset_of_isBase
    (hDep : IsDep (P.delete {e ∈ P.E | P.rk {e} = 0}))
    {B : Set α} (hB : P.inducedMatroid.IsBase B) : ∃ K ⊆ B, K.Nonempty ∧ IsBKSet P K := by
  let L₀ : Set α := {e ∈ P.E | P.rk {e} = 0}
  have hBE : B ⊆ P.E := inducedMatroid_ground P ▸ hB.subset_ground
  have hBdisj : Disjoint B L₀ := disjoint_left.mpr fun x hxB hxL ↦
    ((P.inducedMatroid_isLoop_iff).mpr ((P.isLoop_def x).mpr hxL)).dep.not_indep
      (hB.indep.subset (singleton_subset_iff.mpr hxB))
  have hQdep : (P.inducedMatroid ＼ L₀).Dep (P.E \ L₀) := by
    have hd := (isDep_iff_inducedMatroid_dep (P := P.delete L₀)).mp hDep
    rwa [P.delete_inducedMatroid L₀, P.delete_ground L₀] at hd
  have hnot_sub : ¬ P.E \ L₀ ⊆ B := fun hsub ↦
    hQdep.not_indep (Subset.antisymm hsub (subset_sdiff.mpr ⟨hBE, hBdisj⟩) ▸
      Matroid.delete_indep_iff.mpr ⟨hB.indep, hBdisj⟩)
  obtain ⟨e, heEL, heB⟩ := not_subset.mp hnot_sub
  obtain ⟨C, ⟨hCeB, hC, heC⟩, _⟩ := existsUnique_isCircuit_subset_insert hB.indep
    (hB.insert_dep ⟨by rw [inducedMatroid_ground]; exact heEL.1, heB⟩)
  refine ⟨C \ {e}, fun x hx ↦ (mem_insert_iff.mp (hCeB hx.1)).resolve_left hx.2, ?_,
    inducedMatroid_isBKSet_sdiff_singleton_of_isCircuit hC heC⟩
  by_contra hempty
  have hCeq : C = {e} := Subset.antisymm
    (fun x hx ↦ by_contra fun hxe ↦
      notMem_empty x (not_nonempty_iff_eq_empty.mp hempty ▸ ⟨hx, hxe⟩))
    (singleton_subset_iff.mpr heC)
  exact heEL.2 ⟨heEL.1,
    ((P.inducedMatroid_isLoop_iff).mp (Matroid.singleton_dep.mp (hCeq ▸ hC.dep))).rk_eq⟩

/-- In a dependent polymatroid `P` whose ground elements all have positive singleton rank, every
basis `B` of `P.inducedMatroid` contains a nonempty BK-set of `P`. -/
theorem exists_nonempty_isBKSet_subset_of_isBase_of_forall_rk_pos
    (hDep : IsDep P) (hPos : ∀ e ∈ P.E, 0 < P.rk {e})
    {B : Set α} (hB : P.inducedMatroid.IsBase B) : ∃ K ⊆ B, K.Nonempty ∧ IsBKSet P K := by
  have hempty : {e ∈ P.E | P.rk {e} = 0} = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun e ⟨heE, hrk0⟩ ↦ (hPos e heE).ne' hrk0
  exact exists_nonempty_isBKSet_subset_of_isBase (by rwa [hempty, delete_empty]) hB

private def loopPlaneFamily : Fin 2 → Submodule ℚ (Fin 2 → ℚ) | 0 => ⊥ | 1 => ⊤

/-- Realizable subspace counterexample on `Fin 2 → ℚ` (`L 0 = ⊥`, `L 1 = ⊤`) showing that a
dependent polymatroid with a loop can have a nonempty basis `B = {1}` of `P.inducedMatroid` whose
only BK-subset is `∅`. -/
theorem lemma_1_17_counterexample :
    ∃ (L : Fin 2 → Submodule ℚ (Fin 2 → ℚ))
      (hL : ∀ i ∈ (Set.univ : Set (Fin 2)), FiniteDimensional ℚ (L i)),
      let P := Polymatroid.ofSubspaces Set.univ Set.finite_univ L hL
      IsDep P ∧ ∃ B, P.inducedMatroid.IsBase B ∧ ∀ K ⊆ B, IsBKSet P K → K = ∅ := by
  refine ⟨loopPlaneFamily, fun _ _ ↦ inferInstance, ?_⟩
  let hL : ∀ i ∈ (Set.univ : Set (Fin 2)), FiniteDimensional ℚ (loopPlaneFamily i) :=
    fun _ _ ↦ inferInstance
  let P := Polymatroid.ofSubspaces Set.univ Set.finite_univ loopPlaneFamily hL
  have hPE : P.E = Set.univ := ofSubspaces_ground _ _ _ _
  have hrk0 : P.rk {(0 : Fin 2)} = 0 := by
    rw [ofSubspaces_rk_of_subset Set.finite_univ loopPlaneFamily hL (subset_univ _), iSup_singleton]
    exact finrank_bot ℚ (Fin 2 → ℚ)
  have hrk1 : P.rk {(1 : Fin 2)} = 2 := by
    rw [ofSubspaces_rk_of_subset Set.finite_univ loopPlaneFamily hL (subset_univ _), iSup_singleton]
    change Module.finrank ℚ ↥(⊤ : Submodule ℚ (Fin 2 → ℚ)) = 2
    rw [finrank_top, Module.finrank_fin_fun]
  have hdef0 : P.defect {(0 : Fin 2)} = -1 := by
    rw [defect_of_subset (by rw [hPE]; exact subset_univ _), hrk0, ncard_singleton]; rfl
  have hdef1 : P.defect {(1 : Fin 2)} = 1 := by
    rw [defect_of_subset (by rw [hPE]; exact subset_univ _), hrk1, ncard_singleton]; rfl
  have hInd1 : P.inducedMatroid.Indep ({(1 : Fin 2)} : Set (Fin 2)) := by
    rw [← isIndepSet_iff_inducedMatroid_indep, isIndepSet_def]
    refine ⟨by rw [hPE]; exact subset_univ _, fun J hJ ↦ ?_⟩
    rcases subset_singleton_iff_eq.mp hJ with rfl | rfl <;> [simp; omega]
  have hBase1 : P.inducedMatroid.IsBase ({(1 : Fin 2)} : Set (Fin 2)) := by
    rw [Matroid.isBase_iff_maximal_indep, maximal_subset_iff]
    refine ⟨hInd1, fun J hJ h1J ↦ Subset.antisymm h1J fun x hxJ ↦ ?_⟩
    fin_cases x
    · exfalso; dsimp at hxJ
      have := (isIndepSet_iff_inducedMatroid_indep.mpr hJ).defect_nonneg
        (singleton_subset_iff.mpr hxJ); omega
    · exact mem_singleton 1
  refine ⟨(isDep_def P).mpr ⟨Subset.rfl, {0}, by rw [hPE]; exact subset_univ _, by omega⟩,
    {1}, hBase1, fun K hK1 hKBK ↦ ?_⟩
  rcases subset_singleton_iff_eq.mp hK1 with rfl | rfl
  · rfl
  · have : P.defect {(1 : Fin 2)} = 0 := hKBK.defect_eq_zero; omega

/-- The union `⋃₀ {K | K ⊆ B ∧ IsBKSet P K}` of all BK-sets of `P` contained in `B`. -/
@[expose] noncomputable def maxBKInBase (P : Polymatroid α) (B : Set α) : Set α :=
  ⋃₀ {K | K ⊆ B ∧ IsBKSet P K}

/-- Unfolded definition of `maxBKInBase`. -/
lemma maxBKInBase_def (P : Polymatroid α) (B : Set α) :
    maxBKInBase P B = ⋃₀ {K | K ⊆ B ∧ IsBKSet P K} := rfl

lemma maxBKInBase_subset (P : Polymatroid α) (B : Set α) : maxBKInBase P B ⊆ B :=
  sUnion_subset fun _ h ↦ h.1

lemma subset_maxBKInBase_of_isBKSet {B K : Set α} (hKB : K ⊆ B) (hK : IsBKSet P K) :
    K ⊆ maxBKInBase P B := subset_sUnion_of_mem ⟨hKB, hK⟩

/-- For any independent set `B` of `P.inducedMatroid`, `maxBKInBase P B` is a BK-set of `P`. -/
theorem maxBKInBase_isBKSet {B : Set α} (hB : P.inducedMatroid.Indep B) :
    IsBKSet P (maxBKInBase P B) := by
  classical
  have hBInd : IsIndepSet P B := isIndepSet_iff_inducedMatroid_indep.mpr hB
  let S : Set (Set α) := {K | K ⊆ B ∧ IsBKSet P K}
  have hSfin : S.Finite :=
    (P.finite_ground.subset hBInd.subset_ground).finite_subsets.subset fun _ h ↦ h.1
  suffices ∀ T : Set (Set α), T.Finite → T ⊆ S → IsBKSet P (⋃₀ T) from this S hSfin Subset.rfl
  intro T hTfin; induction T, hTfin using Set.Finite.induction_on with
  | empty => intro _; simp
  | @insert K₀ T _ _ ih =>
    intro hTS
    have hK₀ : K₀ ∈ S := hTS (mem_insert K₀ T)
    have hTsub : T ⊆ S := (subset_insert K₀ T).trans hTS
    rw [sUnion_insert]
    exact (hBInd.subset (union_subset hK₀.1 (sUnion_subset fun _ hK ↦ (hTsub hK).1))).isBKSet_union
      hK₀.2 (ih hTsub)

/-- For any independent set `B` of `P.inducedMatroid`, `maxBKInBase P B` is the greatest BK-set of
`P` contained in `B`. -/
theorem isGreatest_maxBKInBase {B : Set α} (hB : P.inducedMatroid.Indep B) :
    IsGreatest {K | K ⊆ B ∧ IsBKSet P K} (maxBKInBase P B) :=
  ⟨⟨maxBKInBase_subset P B, maxBKInBase_isBKSet hB⟩,
    fun _ h ↦ subset_maxBKInBase_of_isBKSet h.1 h.2⟩

/-- Every basis `B` of `P.inducedMatroid` contains a unique inclusion-maximal BK-set of `P`. -/
theorem existsUnique_maximal_isBKSet_subset_of_isBase {B : Set α}
    (hB : P.inducedMatroid.IsBase B) : ∃! K, Maximal (fun J ↦ J ⊆ B ∧ IsBKSet P J) K := by
  have hg := isGreatest_maxBKInBase hB.indep
  exact ⟨maxBKInBase P B, ⟨hg.1, fun J hJ _ ↦ hg.2 hJ⟩,
    fun K hK ↦ Subset.antisymm (hg.2 hK.prop) (hK.2 hg.1 (hg.2 hK.prop))⟩

end Section1_4

/-! ### 5. Section 4.1: Polymatroid Contraction by a BK-Set -/

section Section4_1
variable {α : Type*} {P : Polymatroid α}

/-- Contracting `P` by a BK-set `K` commutes with `inducedMatroid`:
`(P.contract K).inducedMatroid = P.inducedMatroid ／ K`. -/
theorem IsBKSet.contract_inducedMatroid {K : Set α} (hK : IsBKSet P K) :
    (P.contract K).inducedMatroid = P.inducedMatroid ／ K :=
  P.contract_inducedMatroid_of_rk_eq hK.subset_ground
    (hK.isIndepSet.inducedMatroid_indep.rk_eq_ncard.trans hK.rk_eq_ncard.symm)

/-- Contracting an independent polymatroid `P` by any BK-set `K` yields an independent
polymatroid. -/
theorem IsIndep.contract [IsIndep P] {K : Set α} (hK : IsBKSet P K) : IsIndep (P.contract K) := by
  rw [isIndep_iff_forall_defect_nonneg, contract_ground]; intro J hJ
  rw [P.contract_defect_of_subset hK.subset_ground hJ, hK.defect_eq_zero, sub_zero]
  exact IsIndep.defect_nonneg (J ∪ K)

/-- Contracting a BK-polymatroid `P` by any BK-set `K` yields a BK-polymatroid. -/
theorem IsBK.contract [IsBK P] {K : Set α} (hK : IsBKSet P K) : IsBK (P.contract K) :=
  { toIsIndep := IsIndep.contract hK
    defect_ground := by
      rw [contract_ground, P.contract_defect_sdiff hK.subset_ground Subset.rfl,
        IsBK.defect_ground, hK.defect_eq_zero, sub_self] }

/-- In an independent polymatroid `P`, every ground element `e ∈ P.E` has positive singleton
rank `0 < P.rk {e}`. -/
theorem IsIndep.rk_singleton_pos [IsIndep P] {e : α} (he : e ∈ P.E) : 0 < P.rk {e} := by
  have h := (IsIndep.isIndepSet_of_subset (singleton_subset_iff.mpr he)).ncard_le_rk
  rw [ncard_singleton] at h
  omega

/-- Contracting an independent polymatroid `P` by a BK-set `K` leaves no elements of zero rank:
every `e ∈ (P.contract K).E` satisfies `0 < (P.contract K).rk {e}`. -/
theorem IsIndep.contract_rk_singleton_pos [IsIndep P] {K : Set α} (hK : IsBKSet P K)
    {e : α} (he : e ∈ (P.contract K).E) : 0 < (P.contract K).rk {e} :=
  let _ : IsIndep (P.contract K) := IsIndep.contract hK
  IsIndep.rk_singleton_pos he

/-- For a BK-set `K` of `P` and `I ⊆ P.E \ K`, `(P.contract K).defect I = P.defect (I ∪ K)`. -/
theorem IsBKSet.contract_defect_eq_defect_union {K I : Set α} (hK : IsBKSet P K)
    (hI : I ⊆ P.E \ K) : (P.contract K).defect I = P.defect (I ∪ K) := by
  rw [P.contract_defect_of_subset hK.subset_ground hI, hK.defect_eq_zero, sub_zero]

/-- For a BK-set `K` of `P` and `K ⊆ J ⊆ P.E`, `(P.contract K).defect (J \ K) = P.defect J`. -/
theorem IsBKSet.contract_defect_sdiff_eq_defect {K J : Set α} (hK : IsBKSet P K)
    (hKJ : K ⊆ J) (hJE : J ⊆ P.E) : (P.contract K).defect (J \ K) = P.defect J := by
  rw [P.contract_defect_sdiff hKJ hJE, hK.defect_eq_zero, sub_zero]

private def ratVec3 (i : Fin 3) : Fin 3 → ℚ := Pi.single i 1
private def bkContractionCounterexampleFamily : Fin 3 → Submodule ℚ (Fin 3 → ℚ)
  | 0 => Submodule.span ℚ {ratVec3 0}
  | 1 => Submodule.span ℚ {ratVec3 0, ratVec3 1}
  | 2 => Submodule.span ℚ {ratVec3 1, ratVec3 2}

private lemma finrank_span_ratVec3_zero_one :
    Module.finrank ℚ ↥(Submodule.span ℚ {ratVec3 0, ratVec3 1}) = 2 := by
  have hli : LinearIndependent ℚ ![ratVec3 0, ratVec3 1] :=
    Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
      fin_cases i <;> [simpa [ratVec3, Fin.sum_univ_two] using congr_fun hg 0;
        simpa [ratVec3, Fin.sum_univ_two] using congr_fun hg 1]
  have hrange : ({ratVec3 0, ratVec3 1} : Set (Fin 3 → ℚ)) = range ![ratVec3 0, ratVec3 1] := by
    ext x; simp only [mem_insert_iff, mem_singleton_iff, mem_range, Fin.exists_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]; tauto
  rw [hrange, finrank_span_eq_card hli, Fintype.card_fin]

/-- Realizable BK-polymatroid counterexample on `Fin 3 → ℚ` showing that for a BK-set `K = {0}`
and `I = {1} ⊆ P.E \ K`, `(P.contract K).defect I = 0 ≠ 1 = P.defect I`. -/
theorem lemma_4_2_counterexample :
    ∃ (L : Fin 3 → Submodule ℚ (Fin 3 → ℚ))
      (hL : ∀ i ∈ (Set.univ : Set (Fin 3)), FiniteDimensional ℚ (L i)),
      let P := Polymatroid.ofSubspaces Set.univ Set.finite_univ L hL
      IsBK P ∧ ∃ K I, IsBKSet P K ∧ I ⊆ P.E \ K ∧ (P.contract K).defect I ≠ P.defect I := by
  refine ⟨bkContractionCounterexampleFamily, fun _ _ ↦ inferInstance, ?_⟩
  let hL : ∀ i ∈ (Set.univ : Set (Fin 3)),
      FiniteDimensional ℚ (bkContractionCounterexampleFamily i) := fun _ _ ↦ inferInstance
  let P := Polymatroid.ofSubspaces Set.univ Set.finite_univ bkContractionCounterexampleFamily hL
  have hPE : P.E = Set.univ := ofSubspaces_ground _ _ _ _
  have hv_mem : ∀ i : ↥(Set.univ : Set (Fin 3)),
      ratVec3 i.val ∈ bkContractionCounterexampleFamily i.val := by
    rintro ⟨i, _⟩; fin_cases i
    · exact Submodule.subset_span (mem_singleton _)
    · exact Submodule.subset_span (mem_insert_of_mem _ (mem_singleton _))
    · exact Submodule.subset_span (mem_insert_of_mem _ (mem_singleton _))
  have hv_li : LinearIndependent ℚ (fun i : ↥(Set.univ : Set (Fin 3)) ↦ ratVec3 i.val) := by
    have hfun : (fun i : ↥(Set.univ : Set (Fin 3)) ↦ ratVec3 i.val) =
        (Pi.basisFun ℚ (Fin 3)) ∘ Subtype.val :=
      funext fun i ↦ (Pi.basisFun_apply ℚ (Fin 3) i.val).symm
    rw [hfun]
    exact (Pi.basisFun ℚ (Fin 3)).linearIndependent.comp Subtype.val Subtype.val_injective
  have hPInd : IsIndep P := by
    rw [isIndep_iff, isIndepSet_iff_inducedMatroid_indep, hPE,
      ofSubspaces_inducedMatroid_indep_iff_exists_linearIndependent Set.finite_univ
        bkContractionCounterexampleFamily hL Subset.rfl]
    exact ⟨_, hv_mem, hv_li⟩
  have hsup_univ : (⨆ i ∈ (Set.univ : Set (Fin 3)), bkContractionCounterexampleFamily i) = ⊤ := by
    rw [eq_top_iff, ← (Pi.basisFun ℚ (Fin 3)).span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩; rw [Pi.basisFun_apply]
    exact Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem trivial (hv_mem ⟨i, trivial⟩))
  have hrk_univ : P.rk Set.univ = 3 := by
    rw [ofSubspaces_rk_of_subset Set.finite_univ bkContractionCounterexampleFamily hL Subset.rfl,
      hsup_univ, finrank_top, Module.finrank_fin_fun]
  have hPBK : IsBK P :=
    { toIsIndep := hPInd
      defect_ground := by
        rw [hPE, defect_of_subset (by rw [hPE]), hrk_univ, ncard_univ, Nat.card_fin]; rfl }
  have hrk0 : P.rk {(0 : Fin 3)} = 1 := by
    rw [ofSubspaces_rk_of_subset Set.finite_univ bkContractionCounterexampleFamily hL
      (subset_univ _), iSup_singleton]
    exact finrank_span_singleton (by intro h; simpa [ratVec3] using congr_fun h 0)
  have hrk1 : P.rk {(1 : Fin 3)} = 2 := by
    rw [ofSubspaces_rk_of_subset Set.finite_univ bkContractionCounterexampleFamily hL
      (subset_univ _), iSup_singleton]; exact finrank_span_ratVec3_zero_one
  have hsup_10 : (⨆ i ∈ ({(1 : Fin 3)} ∪ {0} : Set (Fin 3)), bkContractionCounterexampleFamily i) =
      Submodule.span ℚ {ratVec3 0, ratVec3 1} := by
    refine le_antisymm (iSup₂_le fun i hi ↦ ?_)
      (le_iSup₂_of_le 1 (Or.inl (mem_singleton 1)) le_rfl)
    rcases hi with rfl | rfl
    · exact le_rfl
    · exact Submodule.span_mono (singleton_subset_iff.mpr (mem_insert _ _))
  have hrk10 : P.rk ({(1 : Fin 3)} ∪ {0}) = 2 := by
    rw [ofSubspaces_rk_of_subset Set.finite_univ bkContractionCounterexampleFamily hL
      (subset_univ _), hsup_10]; exact finrank_span_ratVec3_zero_one
  have hK : IsBKSet P {(0 : Fin 3)} :=
    ⟨hPInd.isIndepSet_of_subset (by rw [hPE]; exact subset_univ _), by
      rw [defect_of_subset (by rw [hPE]; exact subset_univ _), hrk0, ncard_singleton]; rfl⟩
  have hIsub : ({(1 : Fin 3)} : Set (Fin 3)) ⊆ P.E \ {0} := by
    rw [hPE, singleton_subset_iff]; exact ⟨trivial, by decide⟩
  refine ⟨hPBK, {0}, {1}, hK, hIsub, ?_⟩
  rw [hK.contract_defect_eq_defect_union hIsub,
    defect_of_subset (by rw [hPE]; exact subset_univ _), hrk10,
    defect_of_subset (by rw [hPE]; exact subset_univ _), hrk1,
    singleton_union, ncard_pair (by decide), ncard_singleton]; omega

/-- For a BK-set `K` of `P` and `I ⊆ P.E \ K`, `I` is a BK-set of `P.contract K` iff `I ∪ K` is a
BK-set of `P`. -/
theorem IsBKSet.contract_isBKSet_iff {K I : Set α} (hK : IsBKSet P K) (hI : I ⊆ P.E \ K) :
    IsBKSet (P.contract K) I ↔ IsBKSet P (I ∪ K) := by
  have hdisj : Disjoint I K := disjoint_sdiff_left.mono_left hI
  rw [isBKSet_def, isBKSet_def, isIndepSet_iff_inducedMatroid_indep,
    isIndepSet_iff_inducedMatroid_indep, hK.contract_inducedMatroid,
    hK.isIndepSet.inducedMatroid_indep.contract_indep_iff, and_iff_right hdisj,
    hK.contract_defect_eq_defect_union hI]

/-- Order isomorphism between the bundled BK-sets of `P.contract K` and the bundled BK-sets of `P`
containing `⟨K, hK⟩`. -/
@[expose] def IsBKSet.contractBKSetOrderIso {K : Set α} (hK : IsBKSet P K) :
    BKSet (P.contract K) ≃o {L : BKSet P // (⟨K, hK⟩ : BKSet P) ≤ L} where
  toFun I := ⟨⟨(I : Set α) ∪ K,
    (hK.contract_isBKSet_iff (contract_ground P K ▸ I.subset_ground)).mp I.isBKSet⟩,
    subset_union_right⟩
  invFun L := ⟨(L.1 : Set α) \ K, by
    have hsub : (L.1 : Set α) \ K ⊆ P.E \ K := sdiff_subset_sdiff_left L.1.subset_ground
    have hKL : K ⊆ (L.1 : Set α) := L.2
    rw [hK.contract_isBKSet_iff hsub, sdiff_union_of_subset hKL]; exact L.1.isBKSet⟩
  left_inv I := by
    have hdisj : Disjoint (I : Set α) K :=
      disjoint_sdiff_left.mono_left (contract_ground P K ▸ I.subset_ground)
    ext x; simp only [BKSet.mem_mk, mem_sdiff]
    exact ⟨fun ⟨hx, hxK⟩ ↦ hx.resolve_right hxK,
      fun hxI ↦ ⟨Or.inl hxI, fun hxK ↦ hdisj.le_bot ⟨hxI, hxK⟩⟩⟩
  right_inv L := by
    have hKL : K ⊆ (L.1 : Set α) := L.2
    ext x; change x ∈ (L.1 : Set α) \ K ∪ K ↔ x ∈ (L.1 : Set α); rw [sdiff_union_of_subset hKL]
  map_rel_iff' {I₁ I₂} := by
    change (I₁ : Set α) ∪ K ⊆ (I₂ : Set α) ∪ K ↔ (I₁ : Set α) ⊆ I₂
    have hdisj : Disjoint (I₁ : Set α) K :=
      disjoint_sdiff_left.mono_left (contract_ground P K ▸ I₁.subset_ground)
    exact ⟨fun h x hx₁ ↦ (h (Or.inl hx₁)).resolve_right fun hxK ↦ hdisj.le_bot ⟨hx₁, hxK⟩,
      fun h ↦ union_subset_union_left K h⟩

@[simp] lemma IsBKSet.coe_contractBKSetOrderIso_apply {K : Set α} (hK : IsBKSet P K)
    (I : BKSet (P.contract K)) :
    (((hK.contractBKSetOrderIso I :
      {L : BKSet P // (⟨K, hK⟩ : BKSet P) ≤ L}) : BKSet P) : Set α) = (I : Set α) ∪ K := rfl

@[simp] lemma IsBKSet.coe_contractBKSetOrderIso_symm_apply {K : Set α} (hK : IsBKSet P K)
    (L : {L : BKSet P // (⟨K, hK⟩ : BKSet P) ≤ L}) :
    ((hK.contractBKSetOrderIso.symm L : BKSet (P.contract K)) : Set α) = (L.1 : Set α) \ K := rfl

end Section4_1

end

end Papers.arxiv_2509_02963
