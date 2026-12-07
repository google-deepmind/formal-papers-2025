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

public import Papers.arxiv_2509_02963.BKSet

import PaperLib.Combinatorics.Polymatroid.SubspaceRealization
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Cycles of the Induced Matroid, Essential Sets, and Rank Formulas

Formalization of Sections 2 and 3 of Vladislav Pokidkin, *Combinatorics behind discriminants of
polynomial systems* (`arXiv:2509.02963v2`, `260213.tex` revision dated 2026-02-14).

This module establishes the defect and BK-set properties of circuits and cycles in
`P.inducedMatroid`, proves that bases of cyclic polymatroids are BK-sets and that maximal
BK-subsets across all bases have equal cardinality, proves the equivalence of essential and cyclic
subsets and the equality of polymatroid and induced-matroid closures on cycles, characterizes the
unique minimal-defect subset, and proves the cyclic-core rank formula and polymatroid rank-plateau
theorem.

## Main declarations

- **Section 2.1 — Bases of cycles**:
  `defect_union_isCircuit_lt`, `lemma_2_1_counterexample`,
  `defect_sUnion_isCircuit_lt_zero`, `inducedMatroid_defect_lt_zero_of_isCyclic`,
  `inducedMatroid_isEssentialSet_of_isCyclic`, `isCyclic_sUnion_isBKSet_iff`,
  `exists_sUnion_isBKSet_of_isCyclic_of_forall_rk_pos`, `lemma_2_4_counterexample`,
  `inducedMatroid_isBKSet_of_isCyclic_isBase`, `inducedMatroid_isBKSet_of_isCyclic_isBasis`,
  `exists_isColoop_of_isBase_defect_pos`, `maxBKInBase_sdiff_cyclicCore_eq`,
  `maxBKInBase_ncard_eq_of_isBase`.
- **Section 2.2 — Cyclic is equivalent to essential**:
  `IsEssentialSet.inducedMatroid_rk_eq`, `IsEssential.inducedMatroid_rk_eq`,
  `isColoop_iff_forall_mem_isBase`, `isColoop_iff_forall_notMem_isCircuit`,
  `isColoop_iff_rk_sdiff_singleton_add_one`, `IsEssential.not_isColoop`,
  `isEssentialSet_iff_inducedMatroid_isCyclic`, `isEssential_iff_inducedMatroid_isCyclic`,
  `inducedMatroid_rk_eq_of_isCyclic`, `inducedMatroid_isGreatest_closure`,
  `closure_eq_inducedMatroid_closure_of_isCyclic`.
- **Section 2.3 — Maximal essential subset**:
  `IsMinimalDefectSet`, `existsUnique_isMinimalDefectSet`, `maxEssential_tfae`.
- **Section 3 — Polymatroid and induced matroid ranks**:
  `inducedMatroid_rk_eq_sInf_cyclicFlat`, `isGreatest_cyclicCore_isCyclic`,
  `inducedMatroid_rk_eq_rk_cyclicCore_add_ncard`,
  `inducedMatroid_rk_cast_int_eq_ncard_add_defect_cyclicCore`, `cyclicCore_closure_rk_eq`,
  `rk_isBase_eq_rk_ground`, `rk_eq_rk_ground_of_isBase_subset`,
  `inducedMatroid_rk_ground_eq_iff_forall_isBase_isBKSet`,
  `inducedMatroid_rk_ground_eq_iff_isBase_isBKSet`.

## Source correspondence

Corresponds to `260213.tex`:
- Lemma 2.1, Corollary 2.2, Corollary 2.3, Lemma 2.4, Theorem 2.5, Corollary 2.6, and
  Corollary 2.7 (`260213.tex`, ll. 442–532):
  `defect_union_isCircuit_lt`, `lemma_2_1_counterexample`,
  `defect_sUnion_isCircuit_lt_zero`, `inducedMatroid_defect_lt_zero_of_isCyclic`,
  `inducedMatroid_isEssentialSet_of_isCyclic`, `isCyclic_sUnion_isBKSet_iff`,
  `exists_sUnion_isBKSet_of_isCyclic_of_forall_rk_pos`, `lemma_2_4_counterexample`,
  `inducedMatroid_isBKSet_of_isCyclic_isBase`, `inducedMatroid_isBKSet_of_isCyclic_isBasis`,
  `exists_isColoop_of_isBase_defect_pos`, `maxBKInBase_sdiff_cyclicCore_eq`,
  `maxBKInBase_ncard_eq_of_isBase`.
- Proposition 2.8, Proposition 2.9, Lemma 2.10, Theorem 2.11, Corollary 2.12, Definition 2.13,
  and Corollary 2.14 (`260213.tex`, ll. 535–614):
  `IsEssentialSet.inducedMatroid_rk_eq`, `IsEssential.inducedMatroid_rk_eq`,
  `isColoop_iff_forall_mem_isBase`, `isColoop_iff_forall_notMem_isCircuit`,
  `isColoop_iff_rk_sdiff_singleton_add_one`, `IsEssential.not_isColoop`,
  `isEssentialSet_iff_inducedMatroid_isCyclic`, `isEssential_iff_inducedMatroid_isCyclic`,
  `inducedMatroid_rk_eq_of_isCyclic`, `inducedMatroid_isGreatest_closure`,
  `closure_eq_inducedMatroid_closure_of_isCyclic`.
- Proposition 2.15 and Theorem 2.16 (`260213.tex`, ll. 617–650):
  `IsMinimalDefectSet`, `existsUnique_isMinimalDefectSet`, `maxEssential_tfae`.
- Theorem 3.1, Proposition 3.2, Remark 3.3, Theorem 3.4, and Corollary 3.5
  (`260213.tex`, ll. 661–745):
  `inducedMatroid_rk_eq_sInf_cyclicFlat`, `isGreatest_cyclicCore_isCyclic`,
  `inducedMatroid_rk_eq_rk_cyclicCore_add_ncard`,
  `inducedMatroid_rk_cast_int_eq_ncard_add_defect_cyclicCore`, `cyclicCore_closure_rk_eq`,
  `rk_isBase_eq_rk_ground`, `rk_eq_rk_ground_of_isBase_subset`,
  `inducedMatroid_rk_ground_eq_iff_forall_isBase_isBKSet`,
  `inducedMatroid_rk_ground_eq_iff_isBase_isBKSet`.

## Formalization Notes

Two statement refinements in Section 2.1 of the compiled source are accompanied by sharp repaired
theorems and realizable subspace counterexamples over `ℚ`:
1. In Lemma 2.1 (`260213.tex`, l. 443), the statement writes `δ(I ∪ C) < δ(C)` whereas the proof
   computes `δ(I ∪ C) < δ(I)` (`defect_union_isCircuit_lt`, with loopless counterexample
   `lemma_2_1_counterexample` on `Fin 3 → ℚ`).
2. In Lemma 2.4 (`260213.tex`, l. 470), a cycle `I` of `P.inducedMatroid` is a union of BK-sets
   iff `I` contains no loops (`∀ e ∈ I, 0 < P.rk {e}`, proved in `isCyclic_sUnion_isBKSet_iff`,
   with counterexample `lemma_2_4_counterexample` on `Fin 1 → ℚ`). Theorem 2.5 and all
   subsequent results hold unconditionally even with loops.
-/

namespace Papers.arxiv_2509_02963

public section

open Set Function Polymatroid
open scoped Matroid

/-! ### 1. Section 2.1: Defects of Circuits and Cycles -/

section Section2_1
variable {α : Type*} {P : Polymatroid α}

/-- Adjoining a circuit `C` of `P.inducedMatroid` not contained in `I ⊆ P.E` strictly decreases
the polymatroid defect: `P.defect (I ∪ C) < P.defect I`. -/
theorem defect_union_isCircuit_lt {I C : Set α} (hI : I ⊆ P.E)
    (hC : P.inducedMatroid.IsCircuit C) (hnot : ¬ C ⊆ I) :
    P.defect (I ∪ C) < P.defect I := by
  have hCE : C ⊆ P.E := inducedMatroid_ground P ▸ hC.subset_ground
  have hinter_ss : I ∩ C ⊂ C :=
    ssubset_iff_subset_ne.mpr ⟨inter_subset_right, fun h ↦ hnot (h ▸ inter_subset_left)⟩
  have hInd : IsIndepSet P (I ∩ C) :=
    isIndepSet_iff_inducedMatroid_indep.mpr (hC.ssubset_indep hinter_ss)
  have hnn : 0 ≤ P.defect (I ∩ C) := hInd.defect_nonneg Subset.rfl
  have hCdef : P.defect C = -1 := inducedMatroid_defect_eq_neg_one_of_isCircuit hC
  have hsub := P.defect_inter_add_defect_union_le hI hCE
  omega

private def eVec3 (i : Fin 3) : Fin 3 → ℚ := Pi.single i 1
private def circuitUnionCounterexampleFamily : Fin 3 → Submodule ℚ (Fin 3 → ℚ)
  | 0 => Submodule.span ℚ {eVec3 0}
  | 1 => Submodule.span ℚ {eVec3 0}
  | 2 => ⊤

/-- Loopless realizable subspace counterexample on `Fin 3 → ℚ` showing that for `I = {2}` and the
circuit `C = {0, 1}` (`¬ C ⊆ I`), `P.defect (I ∪ C) = 0 > -1 = P.defect C` (while
`P.defect (I ∪ C) = 0 < 2 = P.defect I`). -/
theorem lemma_2_1_counterexample :
    ∃ (L : Fin 3 → Submodule ℚ (Fin 3 → ℚ))
      (hL : ∀ i ∈ (Set.univ : Set (Fin 3)), FiniteDimensional ℚ (L i)),
      let P := Polymatroid.ofSubspaces Set.univ Set.finite_univ L hL
      (∀ e ∈ P.E, 0 < P.rk {e}) ∧
        ∃ I C, I ⊆ P.E ∧ P.inducedMatroid.IsCircuit C ∧ ¬ C ⊆ I ∧
          ¬ P.defect (I ∪ C) < P.defect C := by
  refine ⟨circuitUnionCounterexampleFamily, fun _ _ ↦ inferInstance, ?_⟩
  let hL : ∀ i ∈ (Set.univ : Set (Fin 3)),
      FiniteDimensional ℚ (circuitUnionCounterexampleFamily i) := fun _ _ ↦ inferInstance
  let P := Polymatroid.ofSubspaces Set.univ Set.finite_univ circuitUnionCounterexampleFamily hL
  have hPE : P.E = Set.univ := ofSubspaces_ground _ _ _ _
  have hv0 : eVec3 0 ≠ 0 := fun h ↦ by simpa [eVec3] using congr_fun h 0
  have hrk0 : P.rk {(0 : Fin 3)} = 1 := by
    rw [ofSubspaces_rk_of_subset Set.finite_univ circuitUnionCounterexampleFamily hL
      (subset_univ _), iSup_singleton]
    exact finrank_span_singleton hv0
  have hrk1 : P.rk {(1 : Fin 3)} = 1 := by
    rw [ofSubspaces_rk_of_subset Set.finite_univ circuitUnionCounterexampleFamily hL
      (subset_univ _), iSup_singleton]
    exact finrank_span_singleton hv0
  have hrk2 : P.rk {(2 : Fin 3)} = 3 := by
    rw [ofSubspaces_rk_of_subset Set.finite_univ circuitUnionCounterexampleFamily hL
      (subset_univ _), iSup_singleton]
    change Module.finrank ℚ ↥(⊤ : Submodule ℚ (Fin 3 → ℚ)) = 3
    rw [finrank_top, Module.finrank_fin_fun]
  have hsup01 : (⨆ i ∈ ({(0 : Fin 3), 1} : Set (Fin 3)),
      circuitUnionCounterexampleFamily i) = Submodule.span ℚ {eVec3 0} := by
    refine le_antisymm (iSup₂_le fun i hi ↦ ?_)
      (le_iSup₂_of_le 0 (mem_insert 0 _) le_rfl)
    rcases hi with rfl | rfl <;> exact le_rfl
  have hrk01 : P.rk ({(0 : Fin 3), 1} : Set (Fin 3)) = 1 := by
    rw [ofSubspaces_rk_of_subset Set.finite_univ circuitUnionCounterexampleFamily hL
      (subset_univ _), hsup01]
    exact finrank_span_singleton hv0
  have hsup_univ : (⨆ i ∈ (Set.univ : Set (Fin 3)), circuitUnionCounterexampleFamily i) = ⊤ :=
    le_antisymm le_top (le_iSup₂_of_le (2 : Fin 3) trivial le_rfl)
  have hrk_univ : P.rk Set.univ = 3 := by
    rw [ofSubspaces_rk_of_subset Set.finite_univ circuitUnionCounterexampleFamily hL Subset.rfl,
      hsup_univ, finrank_top, Module.finrank_fin_fun]
  have hC : P.inducedMatroid.IsCircuit ({(0 : Fin 3), 1} : Set (Fin 3)) := by
    rw [Matroid.isCircuit_iff_dep_forall_sdiff_singleton_indep]
    refine ⟨inducedMatroid_dep_of_defect_lt_zero (by rw [hPE]; exact subset_univ _) ?_,
      fun x hx ↦ ?_⟩
    · rw [defect_of_subset (by rw [hPE]; exact subset_univ _), hrk01, ncard_pair (by decide)]
      omega
    · rcases hx with rfl | rfl
      · have hs : ({(0 : Fin 3), 1} : Set (Fin 3)) \ {0} = {1} := pair_sdiff_left (by decide)
        rw [hs, ← isIndepSet_iff_inducedMatroid_indep, isIndepSet_def]
        refine ⟨by rw [hPE]; exact subset_univ _, fun J hJ ↦ ?_⟩
        rcases subset_singleton_iff_eq.mp hJ with rfl | rfl
        · simp
        · rw [defect_of_subset (by rw [hPE]; exact subset_univ _), hrk1, ncard_singleton]; omega
      · have hs : ({(0 : Fin 3), 1} : Set (Fin 3)) \ {1} = {0} := pair_sdiff_right (by decide)
        rw [hs, ← isIndepSet_iff_inducedMatroid_indep, isIndepSet_def]
        refine ⟨by rw [hPE]; exact subset_univ _, fun J hJ ↦ ?_⟩
        rcases subset_singleton_iff_eq.mp hJ with rfl | rfl
        · simp
        · rw [defect_of_subset (by rw [hPE]; exact subset_univ _), hrk0, ncard_singleton]; omega
  refine ⟨fun e _ ↦ ?_, {2}, {0, 1}, by rw [hPE]; exact subset_univ _,
    hC, fun h ↦ by simpa using h (mem_insert 0 _), ?_⟩
  · fin_cases e
    · change 0 < P.rk {0}; rw [hrk0]; exact Nat.zero_lt_one
    · change 0 < P.rk {1}; rw [hrk1]; exact Nat.zero_lt_one
    · change 0 < P.rk {2}; rw [hrk2]; exact by omega
  have hunion : ({(2 : Fin 3)} ∪ {0, 1} : Set (Fin 3)) = Set.univ := by
    ext x; fin_cases x <;> simp
  rw [hunion, defect_of_subset (by rw [hPE]), hrk_univ, ncard_univ, Nat.card_fin,
    inducedMatroid_defect_eq_neg_one_of_isCircuit hC]
  omega

/-- Every nonempty union of circuits of `P.inducedMatroid` has strictly negative defect. -/
theorem defect_sUnion_isCircuit_lt_zero {S : Set (Set α)} (hSne : S.Nonempty)
    (hS : ∀ C ∈ S, P.inducedMatroid.IsCircuit C) : P.defect (⋃₀ S) < 0 := by
  have hSfin : S.Finite := by
    refine P.finite_ground.finite_subsets.subset fun C hC ↦ ?_
    exact inducedMatroid_ground P ▸ (hS C hC).subset_ground
  induction S, hSfin using Set.Finite.induction_on with
  | empty => exact (not_nonempty_empty hSne).elim
  | @insert C₀ S _ _ ih =>
    rw [sUnion_insert]
    rcases S.eq_empty_or_nonempty with rfl | hS'ne
    · rw [sUnion_empty, union_empty]
      exact inducedMatroid_defect_lt_zero_of_isCircuit (hS C₀ (mem_insert C₀ ∅))
    · have hC₀ := hS C₀ (mem_insert C₀ S)
      have hS' : ∀ C ∈ S, P.inducedMatroid.IsCircuit C := fun C hC ↦ hS C (mem_insert_of_mem C₀ hC)
      by_cases hsub : C₀ ⊆ ⋃₀ S
      · rw [union_eq_self_of_subset_left hsub]; exact ih hS'ne hS'
      · have hlt := defect_union_isCircuit_lt (I := ⋃₀ S)
          (sUnion_subset fun C hC ↦ inducedMatroid_ground P ▸ (hS' C hC).subset_ground) hC₀ hsub
        rw [union_comm]; exact hlt.trans (ih hS'ne hS')

/-- Every nonempty cyclic subset of `P.inducedMatroid` has strictly negative defect. -/
theorem inducedMatroid_defect_lt_zero_of_isCyclic {I : Set α}
    (hI : P.inducedMatroid.IsCyclic I) (hIne : I.Nonempty) : P.defect I < 0 := by
  rw [← hI.cyclicCore_eq, Matroid.cyclicCore_def] at hIne ⊢
  refine defect_sUnion_isCircuit_lt_zero ?_ fun _ h ↦ h.1
  obtain ⟨e, he⟩ := hIne
  obtain ⟨C, hCI, _⟩ := he
  exact ⟨C, hCI⟩

/-- Every cyclic subset of `P.inducedMatroid` is an essential set of `P`. -/
theorem inducedMatroid_isEssentialSet_of_isCyclic {I : Set α}
    (hI : P.inducedMatroid.IsCyclic I) : IsEssentialSet P I := by
  have hIE : I ⊆ P.E := inducedMatroid_ground P ▸ hI.subset_ground
  have hIfin : I.Finite := P.finite_ground.subset hIE
  suffices h : ∀ n : ℕ, ∀ K ⊆ I, (I \ K).ncard = n → K ≠ I → P.defect I < P.defect K from
    ⟨hIE, fun J hJI ↦ h (I \ J).ncard J hJI.subset rfl hJI.ne⟩
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro K hKI hcard hne
    have hne_ncard : (I \ K).ncard ≠ 0 := fun h0 ↦ hne (eq_of_subset_of_ncard_le hKI
      (by have := ncard_sdiff_add_ncard_of_subset hKI hIfin; omega) hIfin)
    obtain ⟨e, heI, heK⟩ : (I \ K).Nonempty := nonempty_of_ncard_ne_zero hne_ncard
    have heCore : e ∈ P.inducedMatroid.cyclicCore I := hI.cyclicCore_eq.symm ▸ heI
    obtain ⟨C, hC, hCI, heC⟩ := Matroid.mem_cyclicCore_iff.mp heCore
    have hnot : ¬ C ⊆ K := fun hCK ↦ heK (hCK heC)
    have hlt := defect_union_isCircuit_lt (hKI.trans hIE) hC hnot
    have hKCI : K ∪ C ⊆ I := union_subset hKI hCI
    by_cases hEq : K ∪ C = I
    · rwa [hEq] at hlt
    · have hss : I \ (K ∪ C) ⊂ I \ K := by
        refine ssubset_iff_subset_ne.mpr ⟨sdiff_subset_sdiff_right subset_union_left, fun h ↦ ?_⟩
        have heMem : e ∈ I \ (K ∪ C) := h ▸ ⟨heI, heK⟩
        exact heMem.2 (Or.inr heC)
      have hcard_lt : (I \ (K ∪ C)).ncard < (I \ K).ncard :=
        ncard_lt_ncard hss hIfin.sdiff
      exact (ih (I \ (K ∪ C)).ncard (hcard ▸ hcard_lt) (K ∪ C) hKCI rfl hEq).trans hlt

/-- A cyclic subset `I` of `P.inducedMatroid` is a union of BK-sets of `P` if and only if every
element of `I` has strictly positive singleton rank (`0 < P.rk {e}`). -/
theorem isCyclic_sUnion_isBKSet_iff {I : Set α} (hI : P.inducedMatroid.IsCyclic I) :
    (∃ S : Set (Set α), (∀ K ∈ S, IsBKSet P K) ∧ ⋃₀ S = I) ↔ ∀ e ∈ I, 0 < P.rk {e} := by
  refine ⟨fun ⟨S, hS, hEq⟩ e heI ↦ ?_, fun hpos ↦ ?_⟩
  · obtain ⟨K, hKS, heK⟩ := hEq ▸ heI
    by_contra hle
    have hrk0 : P.rk {e} = 0 := Nat.eq_zero_of_not_pos hle
    have hd := (hS K hKS).isIndepSet.defect_nonneg (singleton_subset_iff.mpr heK)
    rw [defect_of_subset ((singleton_subset_iff.mpr heK).trans (hS K hKS).subset_ground),
      hrk0, ncard_singleton] at hd
    omega
  · refine ⟨{K | K ⊆ I ∧ IsBKSet P K}, fun _ h ↦ h.2,
      Subset.antisymm (sUnion_subset fun _ h ↦ h.1) fun e heI ↦ ?_⟩
    have heCore : e ∈ P.inducedMatroid.cyclicCore I := hI.cyclicCore_eq.symm ▸ heI
    obtain ⟨C, hC, hCI, heC⟩ := Matroid.mem_cyclicCore_iff.mp heCore
    have hCne_single : C ≠ {e} := by
      intro hEq
      have hrk0 : P.rk {e} = 0 :=
        ((P.inducedMatroid_isLoop_iff).mp (Matroid.singleton_dep.mp (hEq ▸ hC.dep))).rk_eq
      exact (hpos e heI).ne' hrk0
    obtain ⟨x, hxC, hxe⟩ : ∃ x ∈ C, x ≠ e := by
      by_contra hall; push Not at hall
      exact hCne_single (Subset.antisymm (fun x hx ↦ mem_singleton_iff.mpr (hall x hx))
        (singleton_subset_iff.mpr heC))
    exact ⟨C \ {x}, ⟨sdiff_subset.trans hCI,
      inducedMatroid_isBKSet_sdiff_singleton_of_isCircuit hC hxC⟩, heC, hxe.symm⟩

/-- Every loopless cyclic subset `I` of `P.inducedMatroid` is a union of BK-sets of `P`. -/
theorem exists_sUnion_isBKSet_of_isCyclic_of_forall_rk_pos {I : Set α}
    (hI : P.inducedMatroid.IsCyclic I) (hpos : ∀ e ∈ I, 0 < P.rk {e}) :
    ∃ S : Set (Set α), (∀ K ∈ S, IsBKSet P K) ∧ ⋃₀ S = I :=
  (isCyclic_sUnion_isBKSet_iff hI).mpr hpos

private def singleLoopFamily : Fin 1 → Submodule ℚ (Fin 1 → ℚ) | 0 => ⊥

/-- Realizable subspace counterexample on `Fin 1 → ℚ` (`L 0 = ⊥`) showing that a loop circuit
`I = {0}` is cyclic in `P.inducedMatroid` (`IsDep P`) yet is not a union of BK-sets of `P`. -/
theorem lemma_2_4_counterexample :
    ∃ (L : Fin 1 → Submodule ℚ (Fin 1 → ℚ))
      (hL : ∀ i ∈ (Set.univ : Set (Fin 1)), FiniteDimensional ℚ (L i)),
      let P := Polymatroid.ofSubspaces Set.univ Set.finite_univ L hL
      IsDep P ∧ P.inducedMatroid.IsCyclic P.E ∧
        ¬ ∃ S : Set (Set (Fin 1)), (∀ K ∈ S, IsBKSet P K) ∧ ⋃₀ S = P.E := by
  refine ⟨singleLoopFamily, fun _ _ ↦ inferInstance, ?_⟩
  let hL : ∀ i ∈ (Set.univ : Set (Fin 1)), FiniteDimensional ℚ (singleLoopFamily i) :=
    fun _ _ ↦ inferInstance
  let P := Polymatroid.ofSubspaces Set.univ Set.finite_univ singleLoopFamily hL
  have hPE : P.E = Set.univ := ofSubspaces_ground _ _ _ _
  have hrk0 : P.rk {(0 : Fin 1)} = 0 := by
    rw [ofSubspaces_rk_of_subset Set.finite_univ singleLoopFamily hL (subset_univ _),
      iSup_singleton]
    exact finrank_bot ℚ (Fin 1 → ℚ)
  have hloop : P.inducedMatroid.IsLoop (0 : Fin 1) :=
    (P.inducedMatroid_isLoop_iff).mpr ((P.isLoop_def 0).mpr ⟨by rw [hPE]; trivial, hrk0⟩)
  have hCyc : P.inducedMatroid.IsCyclic P.E := by
    have huniv : (Set.univ : Set (Fin 1)) = {(0 : Fin 1)} := by ext x; fin_cases x; simp
    rw [hPE, huniv]; exact hloop.isCircuit.isCyclic
  refine ⟨(isDep_def P).mpr ⟨Subset.rfl, {0}, by rw [hPE]; exact subset_univ _, ?_⟩, hCyc, ?_⟩
  · rw [defect_of_subset (by rw [hPE]; exact subset_univ _), hrk0, ncard_singleton]; omega
  · rw [isCyclic_sUnion_isBKSet_iff hCyc]; push Not
    exact ⟨0, by rw [hPE]; trivial, hrk0.le⟩

/-! ### 2. Rank Plateau and Essential Rank Identity -/

/-- Every basis `B` of `P.inducedMatroid` has the same polymatroid rank as `P.E`. -/
theorem rk_isBase_eq_rk_ground {B : Set α} (hB : P.inducedMatroid.IsBase B) :
    P.rk B = P.rk P.E := by
  have hBE : B ⊆ P.E := inducedMatroid_ground P ▸ hB.subset_ground
  have hfin : (P.E \ B).Finite := P.finite_ground.sdiff
  suffices h : ∀ S : Set α, S.Finite → S ⊆ P.E \ B → P.rk (B ∪ S) = P.rk B by
    have heq := h (P.E \ B) hfin Subset.rfl
    rw [union_sdiff_cancel hBE] at heq; exact heq.symm
  intro S hSfin; induction S, hSfin using Set.Finite.induction_on with
  | empty => intro _; rw [union_empty]
  | @insert e S _ _ ih =>
    intro hsub
    have heEB : e ∈ P.E \ B := hsub (mem_insert e S)
    have hSsub : S ⊆ P.E \ B := (subset_insert e S).trans hsub
    have hrk_e : P.rk (insert e B) = P.rk B :=
      (rk_eq_rk_insert_of_inducedMatroid_indep_dep hB.indep
        (hB.insert_dep ⟨by rw [inducedMatroid_ground]; exact heEB.1, heEB.2⟩)).symm
    have hsubmod := P.rk_submod (insert e B) (B ∪ S)
    have hunion : insert e B ∪ (B ∪ S) = B ∪ insert e S := by
      ext x; simp only [mem_union, mem_insert_iff]; tauto
    have hinter_le : P.rk B ≤ P.rk (insert e B ∩ (B ∪ S)) :=
      P.rk_mono (subset_inter (subset_insert e B) subset_union_left)
    have hmono : P.rk B ≤ P.rk (B ∪ insert e S) :=
      P.rk_mono subset_union_left
    rw [hunion, hrk_e, ih hSsub] at hsubmod; omega

/-- Every subset `X ⊆ P.E` containing a basis `B` of `P.inducedMatroid` satisfies
`P.rk X = P.rk P.E`. -/
theorem rk_eq_rk_ground_of_isBase_subset {B X : Set α} (hB : P.inducedMatroid.IsBase B)
    (hBX : B ⊆ X) (hXE : X ⊆ P.E) : P.rk X = P.rk P.E :=
  le_antisymm (P.rk_mono hXE) ((rk_isBase_eq_rk_ground hB).symm.trans_le (P.rk_mono hBX))

/-- For an essential polymatroid `P`, `P.inducedMatroid.rk P.E = P.rk P.E`. -/
theorem IsEssential.inducedMatroid_rk_eq (hP : IsEssential P) :
    P.inducedMatroid.rk P.E = P.rk P.E := by
  obtain ⟨A, hAE, hAeq⟩ := P.exists_subset_inducedMatroid_rk_eq Subset.rfl
  rcases hAE.eq_or_ssubset with rfl | hAss
  · simpa using hAeq
  · have hlt := hP.defect_lt hAss
    have hcard := ncard_sdiff_add_ncard_of_subset hAss.subset P.finite_ground
    have hle := P.inducedMatroid_rk_le_rk P.E
    rw [defect_of_subset Subset.rfl, defect_of_subset hAss.subset] at hlt; omega

/-- For any essential set `I` of `P`, `P.inducedMatroid.rk I = P.rk I`. -/
theorem IsEssentialSet.inducedMatroid_rk_eq {I : Set α} (hI : IsEssentialSet P I) :
    P.inducedMatroid.rk I = P.rk I := by
  have hEss : IsEssential (P.restrict I) := (restrict_isEssential_iff hI.subset_ground).mpr hI
  have h1 := hEss.inducedMatroid_rk_eq
  rw [P.restrict_inducedMatroid_of_subset hI.subset_ground, restrict_ground,
    inter_eq_self_of_subset_right hI.subset_ground,
    Matroid.restrict_rk_eq P.inducedMatroid Subset.rfl,
    P.restrict_rk_of_subset (by rw [inter_eq_self_of_subset_right hI.subset_ground])] at h1
  exact h1

/-! ### 3. Bases of Cyclic Polymatroids and Coloop Structure -/

/-- In a cyclic polymatroid `P` (`P.inducedMatroid.IsCyclic P.E`), every basis of `P.inducedMatroid`
is a BK-set of `P`. -/
theorem inducedMatroid_isBKSet_of_isCyclic_isBase (hCyc : P.inducedMatroid.IsCyclic P.E)
    {B : Set α} (hB : P.inducedMatroid.IsBase B) : IsBKSet P B := by
  have hBE : B ⊆ P.E := inducedMatroid_ground P ▸ hB.subset_ground
  have hrkEss := (inducedMatroid_isEssentialSet_of_isCyclic hCyc).inducedMatroid_rk_eq
  have hrkB := rk_isBase_eq_rk_ground hB
  have hcard : B.ncard = P.inducedMatroid.rk P.E :=
    hB.indep.rk_eq_ncard.symm.trans
      (by rw [← inducedMatroid_ground P, ← Matroid.IsBase.closure_eq hB, Matroid.rk_closure_eq])
  refine ⟨isIndepSet_iff_inducedMatroid_indep.mpr hB.indep, ?_⟩
  rw [defect_of_subset hBE]; omega

/-- For any cyclic subset `I` of `P.inducedMatroid`, every basis `B` of `I` in `P.inducedMatroid`
is a BK-set of `P`. -/
theorem inducedMatroid_isBKSet_of_isCyclic_isBasis {I B : Set α}
    (hI : P.inducedMatroid.IsCyclic I) (hB : P.inducedMatroid.IsBasis B I) : IsBKSet P B := by
  have hIE : I ⊆ P.E := inducedMatroid_ground P ▸ hI.subset_ground
  have hCycR : (P.restrict I).inducedMatroid.IsCyclic (P.restrict I).E := by
    rw [P.restrict_inducedMatroid_of_subset hIE, restrict_ground,
      inter_eq_self_of_subset_right hIE]
    refine ⟨Subset.rfl, Subset.antisymm (Matroid.cyclicCore_subset _ _) fun e heI ↦ ?_⟩
    obtain ⟨C, hC, hCI, heC⟩ := Matroid.mem_cyclicCore_iff.mp (hI.cyclicCore_eq.symm ▸ heI)
    exact Matroid.mem_cyclicCore_iff.mpr
      ⟨C, (Matroid.restrict_isCircuit_iff (inducedMatroid_ground P ▸ hIE)).mpr ⟨hC, hCI⟩,
        hCI, heC⟩
  have hBaseR : (P.restrict I).inducedMatroid.IsBase B := by
    rw [P.restrict_inducedMatroid_of_subset hIE]
    exact hB.isBase_restrict
  exact (restrict_isBKSet_iff.mp (inducedMatroid_isBKSet_of_isCyclic_isBase hCycR hBaseR)).1

/-- If a basis `B` of `P.inducedMatroid` has strictly positive defect, then `P.inducedMatroid`
contains at least one coloop. -/
theorem exists_isColoop_of_isBase_defect_pos {B : Set α} (hB : P.inducedMatroid.IsBase B)
    (hpos : 0 < P.defect B) : ∃ e, P.inducedMatroid.IsColoop e := by
  by_contra hno; push Not at hno
  have hco : P.inducedMatroid.coloops = ∅ := eq_empty_iff_forall_notMem.mpr hno
  have hCyc : P.inducedMatroid.IsCyclic P.E := by
    refine ⟨inducedMatroid_ground P ▸ Subset.rfl, ?_⟩
    have h := P.inducedMatroid.cyclicCore_ground
    rw [inducedMatroid_ground, hco, sdiff_empty] at h; exact h
  exact hpos.ne' (inducedMatroid_isBKSet_of_isCyclic_isBase hCyc hB).defect_eq_zero

private lemma isBase_restrict_sdiff_of_subset_coloops {M : Matroid α} [M.Finite]
    {S B : Set α} (hS : S ⊆ M.coloops) (hB : M.IsBase B) :
    (M ↾ (M.E \ S)).IsBase (B \ S) := by
  have hSE : S ⊆ M.E := hS.trans M.coloops_subset_ground
  have hSB : S ⊆ B := fun e he ↦ hB.mem_of_isColoop (hS he)
  have hdual := M.dual_rk_add_rank hSE
  have hS0 : M✶.rk S = 0 :=
    Nat.eq_zero_of_le_zero ((M✶.rk_mono hS).trans_eq
      (by rw [← M.dual_loops, Matroid.loops, M✶.rk_closure_eq, M✶.rk_empty]))
  rw [hS0, zero_add] at hdual
  have hcard : (B \ S).ncard + S.ncard = B.ncard :=
    ncard_sdiff_add_ncard_of_subset hSB (M.set_finite B hB.subset_ground)
  have hBrk : B.ncard = M.rank := hB.ncard_eq_rank
  have hInd : (M ↾ (M.E \ S)).Indep (B \ S) :=
    Matroid.restrict_indep_iff.mpr
      ⟨hB.indep.subset sdiff_subset, sdiff_subset_sdiff_left hB.subset_ground⟩
  refine hInd.isBase_of_maximal fun J hJ hsub ↦ ?_
  obtain ⟨hJInd, hJE⟩ := Matroid.restrict_indep_iff.mp hJ
  have hJrk : J.ncard ≤ M.rk (M.E \ S) := by
    rw [← hJInd.rk_eq_ncard]; exact M.rk_mono hJE
  exact eq_of_subset_of_ncard_le hsub (by omega) hJInd.finite

private lemma isBasis_of_isBase_restrict {M : Matroid α} {E' B : Set α} (hE' : E' ⊆ M.E)
    (hB : (M ↾ E').IsBase B) : M.IsBasis B E' := by
  obtain ⟨hBInd, hBE'⟩ := Matroid.restrict_indep_iff.mp hB.indep
  refine hBInd.isBasis_of_maximal_subset hBE' fun J hJ hBJ hJE' ↦ ?_
  exact (hB.eq_of_subset_indep (Matroid.restrict_indep_iff.mpr ⟨hJ, hJE'⟩) hBJ).symm.subset

private lemma cyclicCore_ground_eq_sdiff_coloops (P : Polymatroid α) :
    P.inducedMatroid.cyclicCore P.E = P.E \ P.inducedMatroid.coloops := by
  rw [← inducedMatroid_ground P, P.inducedMatroid.cyclicCore_ground, inducedMatroid_ground]

private lemma cyclicCore_ground_subset (P : Polymatroid α) :
    P.inducedMatroid.cyclicCore P.E ⊆ P.E :=
  inducedMatroid_ground P ▸ P.inducedMatroid.cyclicCore_subset_ground P.E

private lemma dual_rk_coloops_eq_zero (P : Polymatroid α) :
    P.inducedMatroid✶.rk P.inducedMatroid.coloops = 0 :=
  Nat.eq_zero_of_le_zero ((P.inducedMatroid✶.rk_mono Subset.rfl).trans_eq
    (by rw [← P.inducedMatroid.dual_loops, Matroid.loops, P.inducedMatroid✶.rk_closure_eq,
      P.inducedMatroid✶.rk_empty]))

/-- Across all bases `B` of `P.inducedMatroid`, the coloop part `maxBKInBase P B \ cyclicCore P.E`
of the unique maximal BK-subset in `B` is invariant. -/
theorem maxBKInBase_sdiff_cyclicCore_eq {B₁ B₂ : Set α}
    (hB₁ : P.inducedMatroid.IsBase B₁) (hB₂ : P.inducedMatroid.IsBase B₂) :
    maxBKInBase P B₁ \ P.inducedMatroid.cyclicCore P.E =
      maxBKInBase P B₂ \ P.inducedMatroid.cyclicCore P.E := by
  let E' := P.inducedMatroid.cyclicCore P.E
  have hE'_eq : E' = P.E \ P.inducedMatroid.coloops := cyclicCore_ground_eq_sdiff_coloops P
  have hE'_sub : E' ⊆ P.E := cyclicCore_ground_subset P
  have hE'_cyc : P.inducedMatroid.IsCyclic E' := P.inducedMatroid.isCyclic_cyclicCore P.E
  suffices h : ∀ {B B' : Set α}, P.inducedMatroid.IsBase B → P.inducedMatroid.IsBase B' →
      maxBKInBase P B \ E' ⊆ maxBKInBase P B' \ E' from
    Subset.antisymm (h hB₁ hB₂) (h hB₂ hB₁)
  intro B B' hB hB'
  have hBE : B ⊆ P.E := inducedMatroid_ground P ▸ hB.subset_ground
  have hB'E : B' ⊆ P.E := inducedMatroid_ground P ▸ hB'.subset_ground
  let J := maxBKInBase P B \ E'
  have hJ_co : J ⊆ P.inducedMatroid.coloops := by
    intro e ⟨heB, heE'⟩
    have heE : e ∈ P.E :=
      (maxBKInBase_isBKSet hB.indep).subset_ground heB
    by_contra hnco; exact heE' (hE'_eq ▸ ⟨heE, hnco⟩)
  have hJ_B' : J ⊆ B' := fun e he ↦ hB'.mem_of_isColoop (hJ_co he)
  have hBaseB : (P.inducedMatroid ↾ E').IsBase (B ∩ E') := by
    have h1 := isBase_restrict_sdiff_of_subset_coloops Subset.rfl hB
    have hB_eq : B \ P.inducedMatroid.coloops = B ∩ E' := by
      ext x; simp only [hE'_eq, mem_sdiff, mem_inter_iff]
      exact ⟨fun ⟨hxB, hx⟩ ↦ ⟨hxB, hBE hxB, hx⟩, fun ⟨hxB, _, hx⟩ ↦ ⟨hxB, hx⟩⟩
    rwa [inducedMatroid_ground, ← hE'_eq, hB_eq] at h1
  have hBaseB' : (P.inducedMatroid ↾ E').IsBase (B' ∩ E') := by
    have h1 := isBase_restrict_sdiff_of_subset_coloops Subset.rfl hB'
    have hB'_eq : B' \ P.inducedMatroid.coloops = B' ∩ E' := by
      ext x; simp only [hE'_eq, mem_sdiff, mem_inter_iff]
      exact ⟨fun ⟨hxB, hx⟩ ↦ ⟨hxB, hB'E hxB, hx⟩, fun ⟨hxB, _, hx⟩ ↦ ⟨hxB, hx⟩⟩
    rwa [inducedMatroid_ground, ← hE'_eq, hB'_eq] at h1
  let Q := P.restrict (E' ∪ J)
  have hQ_sub : E' ∪ J ⊆ P.E := union_subset hE'_sub (hJ_co.trans
    (inducedMatroid_ground P ▸ P.inducedMatroid.coloops_subset_ground))
  have hQ_ind : Q.inducedMatroid = P.inducedMatroid ↾ (E' ∪ J) :=
    P.restrict_inducedMatroid_of_subset hQ_sub
  have hBE'_BK : IsBKSet P (B ∩ E') :=
    inducedMatroid_isBKSet_of_isCyclic_isBasis hE'_cyc
      (isBasis_of_isBase_restrict (inducedMatroid_ground P ▸ hE'_sub) hBaseB)
  have hB'E'_BK : IsBKSet P (B' ∩ E') :=
    inducedMatroid_isBKSet_of_isCyclic_isBasis hE'_cyc
      (isBasis_of_isBase_restrict (inducedMatroid_ground P ▸ hE'_sub) hBaseB')
  have hMax_sub : maxBKInBase P B ⊆ (B ∩ E') ∪ J := fun e he ↦
    (em (e ∈ E')).elim (fun heE' ↦ Or.inl ⟨maxBKInBase_subset P B he, heE'⟩)
      fun heE' ↦ Or.inr ⟨he, heE'⟩
  have hMax_eq : (B ∩ E') ∪ J = maxBKInBase P B :=
    Subset.antisymm (union_subset (subset_maxBKInBase_of_isBKSet inter_subset_left hBE'_BK)
      sdiff_subset) hMax_sub
  have hBaseQ₁ : Q.inducedMatroid.IsBase ((B ∩ E') ∪ J) := by
    rw [hQ_ind]
    have hInd₁ : (P.inducedMatroid ↾ (E' ∪ J)).Indep ((B ∩ E') ∪ J) :=
      Matroid.restrict_indep_iff.mpr ⟨by
        rw [hMax_eq]; exact (maxBKInBase_isBKSet hB.indep).isIndepSet.inducedMatroid_indep,
        union_subset (inter_subset_right.trans subset_union_left) subset_union_right⟩
    refine hInd₁.isBase_of_maximal fun K hK hsub ↦ ?_
    obtain ⟨hKInd, hKEJ⟩ := Matroid.restrict_indep_iff.mp hK
    have hKE'_ind : (P.inducedMatroid ↾ E').Indep (K ∩ E') :=
      Matroid.restrict_indep_iff.mpr ⟨hKInd.subset inter_subset_left, inter_subset_right⟩
    have hKE'_eq : K ∩ E' = B ∩ E' :=
      (hBaseB.eq_of_subset_indep hKE'_ind (subset_inter (subset_union_left.trans hsub)
        inter_subset_right)).symm
    refine Subset.antisymm hsub fun e heK ↦ (em (e ∈ E')).elim
      (fun heE' ↦ Or.inl (hKE'_eq ▸ (⟨heK, heE'⟩ : e ∈ K ∩ E')))
      (fun heE' ↦ Or.inr ((hKEJ heK).resolve_left heE'))
  have hBaseQ₂ : Q.inducedMatroid.IsBase ((B' ∩ E') ∪ J) := by
    rw [hQ_ind]
    have hInd₂ : (P.inducedMatroid ↾ (E' ∪ J)).Indep ((B' ∩ E') ∪ J) :=
      Matroid.restrict_indep_iff.mpr
        ⟨hB'.indep.subset (union_subset inter_subset_left hJ_B'),
          union_subset (inter_subset_right.trans subset_union_left) subset_union_right⟩
    refine hInd₂.isBase_of_maximal fun K hK hsub ↦ ?_
    obtain ⟨hKInd, hKEJ⟩ := Matroid.restrict_indep_iff.mp hK
    have hKE'_ind : (P.inducedMatroid ↾ E').Indep (K ∩ E') :=
      Matroid.restrict_indep_iff.mpr ⟨hKInd.subset inter_subset_left, inter_subset_right⟩
    have hKE'_eq : K ∩ E' = B' ∩ E' :=
      (hBaseB'.eq_of_subset_indep hKE'_ind (subset_inter (subset_union_left.trans hsub)
        inter_subset_right)).symm
    refine Subset.antisymm hsub fun e heK ↦ (em (e ∈ E')).elim
      (fun heE' ↦ Or.inl (hKE'_eq ▸ (⟨heK, heE'⟩ : e ∈ K ∩ E')))
      (fun heE' ↦ Or.inr ((hKEJ heK).resolve_left heE'))
  have hQ_BK₁ : IsBKSet Q ((B ∩ E') ∪ J) :=
    restrict_isBKSet_iff.mpr ⟨hMax_eq ▸ maxBKInBase_isBKSet hB.indep,
      union_subset (inter_subset_right.trans subset_union_left) subset_union_right⟩
  have hdef_eq := inducedMatroid_defect_eq_of_isBase hBaseQ₁ hBaseQ₂
  have hQ_BK₂ : IsBKSet P ((B' ∩ E') ∪ J) := by
    have hInd2 : IsIndepSet Q ((B' ∩ E') ∪ J) :=
      isIndepSet_iff_inducedMatroid_indep.mpr hBaseQ₂.indep
    exact (restrict_isBKSet_iff.mp ⟨hInd2, hdef_eq.symm.trans hQ_BK₁.defect_eq_zero⟩).1
  have hJ_sub_max : J ⊆ maxBKInBase P B' :=
    subset_union_right.trans (subset_maxBKInBase_of_isBKSet
      (union_subset inter_subset_left hJ_B') hQ_BK₂)
  exact subset_sdiff.mpr ⟨hJ_sub_max, disjoint_sdiff_left⟩

/-- In any polymatroid `P`, the unique maximal BK-subsets inside any two bases of `P.inducedMatroid`
have the same cardinality. -/
theorem maxBKInBase_ncard_eq_of_isBase {B₁ B₂ : Set α}
    (hB₁ : P.inducedMatroid.IsBase B₁) (hB₂ : P.inducedMatroid.IsBase B₂) :
    (maxBKInBase P B₁).ncard = (maxBKInBase P B₂).ncard := by
  let E' := P.inducedMatroid.cyclicCore P.E
  have hE'_eq : E' = P.E \ P.inducedMatroid.coloops := cyclicCore_ground_eq_sdiff_coloops P
  have hE'_sub : E' ⊆ P.E := cyclicCore_ground_subset P
  have hE'_cyc : P.inducedMatroid.IsCyclic E' := P.inducedMatroid.isCyclic_cyclicCore P.E
  have hB₁E : B₁ ⊆ P.E := inducedMatroid_ground P ▸ hB₁.subset_ground
  have hB₂E : B₂ ⊆ P.E := inducedMatroid_ground P ▸ hB₂.subset_ground
  have hBaseB₁ : (P.inducedMatroid ↾ E').IsBase (B₁ ∩ E') := by
    have h1 := isBase_restrict_sdiff_of_subset_coloops Subset.rfl hB₁
    have hB₁_eq : B₁ \ P.inducedMatroid.coloops = B₁ ∩ E' := by
      ext x; simp only [hE'_eq, mem_sdiff, mem_inter_iff]
      exact ⟨fun ⟨hxB, hx⟩ ↦ ⟨hxB, hB₁E hxB, hx⟩, fun ⟨hxB, _, hx⟩ ↦ ⟨hxB, hx⟩⟩
    rwa [inducedMatroid_ground, ← hE'_eq, hB₁_eq] at h1
  have hBaseB₂ : (P.inducedMatroid ↾ E').IsBase (B₂ ∩ E') := by
    have h1 := isBase_restrict_sdiff_of_subset_coloops Subset.rfl hB₂
    have hB₂_eq : B₂ \ P.inducedMatroid.coloops = B₂ ∩ E' := by
      ext x; simp only [hE'_eq, mem_sdiff, mem_inter_iff]
      exact ⟨fun ⟨hxB, hx⟩ ↦ ⟨hxB, hB₂E hxB, hx⟩, fun ⟨hxB, _, hx⟩ ↦ ⟨hxB, hx⟩⟩
    rwa [inducedMatroid_ground, ← hE'_eq, hB₂_eq] at h1
  have h1_eq : (B₁ ∩ E') ∪ (maxBKInBase P B₁ \ E') = maxBKInBase P B₁ :=
    Subset.antisymm (union_subset (subset_maxBKInBase_of_isBKSet inter_subset_left
      (inducedMatroid_isBKSet_of_isCyclic_isBasis hE'_cyc
        (isBasis_of_isBase_restrict (inducedMatroid_ground P ▸ hE'_sub) hBaseB₁))) sdiff_subset)
      fun e he ↦ (em (e ∈ E')).elim (fun he' ↦ Or.inl ⟨maxBKInBase_subset P B₁ he, he'⟩)
        fun he' ↦ Or.inr ⟨he, he'⟩
  have h2_eq : (B₂ ∩ E') ∪ (maxBKInBase P B₂ \ E') = maxBKInBase P B₂ :=
    Subset.antisymm (union_subset (subset_maxBKInBase_of_isBKSet inter_subset_left
      (inducedMatroid_isBKSet_of_isCyclic_isBasis hE'_cyc
        (isBasis_of_isBase_restrict (inducedMatroid_ground P ▸ hE'_sub) hBaseB₂))) sdiff_subset)
      fun e he ↦ (em (e ∈ E')).elim (fun he' ↦ Or.inl ⟨maxBKInBase_subset P B₂ he, he'⟩)
        fun he' ↦ Or.inr ⟨he, he'⟩
  have hfin₁ : (B₁ ∩ E').Finite := (P.finite_ground.subset hB₁E).inter_of_left E'
  have hfin₂ : (B₂ ∩ E').Finite := (P.finite_ground.subset hB₂E).inter_of_left E'
  have hfinJ : (maxBKInBase P B₁ \ E').Finite :=
    (P.finite_ground.subset (maxBKInBase_isBKSet hB₁.indep).subset_ground).sdiff
  rw [← h1_eq, ← h2_eq,
    ncard_union_eq (disjoint_sdiff_right.mono_left inter_subset_right) hfin₁ hfinJ,
    ← maxBKInBase_sdiff_cyclicCore_eq hB₁ hB₂,
    ncard_union_eq (disjoint_sdiff_right.mono_left inter_subset_right) hfin₂ hfinJ,
    hBaseB₁.ncard_eq_ncard_of_isBase hBaseB₂]

end Section2_1

/-! ### 2. Section 2.2: Equivalence of Essential and Cyclic Sets -/

section Section2_2
variable {α : Type*} {M : Matroid α} {P : Polymatroid α}

/-- An element `e` of a matroid `M` is a coloop iff `e` belongs to every basis of `M`. -/
theorem isColoop_iff_forall_mem_isBase {e : α} : M.IsColoop e ↔ ∀ ⦃B⦄, M.IsBase B → e ∈ B :=
  M.isColoop_iff_forall_mem_isBase

/-- An element `e ∈ M.E` of a matroid `M` is a coloop iff `e` belongs to no circuit of `M`. -/
theorem isColoop_iff_forall_notMem_isCircuit {e : α} (he : e ∈ M.E) :
    M.IsColoop e ↔ ∀ ⦃C⦄, M.IsCircuit C → e ∉ C :=
  M.isColoop_iff_forall_notMem_isCircuit he

/-- In a finite matroid `M`, an element `e ∈ M.E` is a coloop iff
`M.rk (M.E \ {e}) + 1 = M.rk M.E`. -/
theorem isColoop_iff_rk_sdiff_singleton_add_one [M.Finite] {e : α} (he : e ∈ M.E) :
    M.IsColoop e ↔ M.rk (M.E \ {e}) + 1 = M.rk M.E := by
  have hdual := M.dual_rk_add_rank (singleton_subset_iff.mpr he)
  rw [ncard_singleton, ← M.rk_ground] at hdual
  refine ⟨fun hco ↦ ?_, fun hrk ↦ ?_⟩
  · have hloop : M✶.IsLoop e := hco.dual_isLoop
    have hrk0 : M✶.rk {e} = 0 :=
      Nat.eq_zero_of_le_zero ((M✶.rk_mono (singleton_subset_iff.mpr hloop)).trans_eq
        (by rw [Matroid.loops, M✶.rk_closure_eq, M✶.rk_empty]))
    omega
  · by_contra hnco
    have hnloop : M✶.IsNonloop e :=
      ⟨fun hloop ↦ hnco (M.dual_dual ▸ hloop.dual_isColoop), he⟩
    have hrk1 : M✶.rk {e} = 1 := hnloop.indep.rk_eq_ncard.trans (ncard_singleton e)
    omega

/-- An essential polymatroid contains no coloops in its induced matroid. -/
theorem IsEssential.not_isColoop (hEss : IsEssential P) (e : α) :
    ¬ P.inducedMatroid.IsColoop e := by
  intro heCo
  have heE : e ∈ P.E := inducedMatroid_ground P ▸ heCo.mem_ground
  let E' := P.inducedMatroid.cyclicCore P.E
  have hE'_eq : E' = P.E \ P.inducedMatroid.coloops := cyclicCore_ground_eq_sdiff_coloops P
  have hE'_sub : E' ⊆ P.E := cyclicCore_ground_subset P
  have hE'_ss : E' ⊂ P.E :=
    ssubset_iff_subset_ne.mpr ⟨hE'_sub, fun hEq ↦ by
      have : e ∈ P.E \ P.inducedMatroid.coloops := hE'_eq ▸ (hEq ▸ heE)
      exact this.2 heCo⟩
  have hdual := P.inducedMatroid.dual_rk_add_rank P.inducedMatroid.coloops_subset_ground
  rw [dual_rk_coloops_eq_zero P, zero_add, ← P.inducedMatroid.rk_ground, inducedMatroid_ground,
    ← inducedMatroid_ground P, ← P.inducedMatroid.cyclicCore_ground, inducedMatroid_ground] at hdual
  have hrkE' : P.inducedMatroid.rk E' = P.rk E' :=
    (inducedMatroid_isEssentialSet_of_isCyclic (P.inducedMatroid.isCyclic_cyclicCore P.E)
      ).inducedMatroid_rk_eq
  have hrkE : P.inducedMatroid.rk P.E ≤ P.rk P.E := P.inducedMatroid_rk_le_rk P.E
  have hcard := ncard_sdiff_add_ncard_of_subset hE'_sub P.finite_ground
  have hlt := hEss.defect_lt hE'_ss
  rw [defect_of_subset Subset.rfl, defect_of_subset hE'_sub] at hlt
  change P.inducedMatroid.rk P.E = P.inducedMatroid.rk E' + P.inducedMatroid.coloops.ncard at hdual
  have hco_eq : P.E \ E' = P.inducedMatroid.coloops := by
    rw [hE'_eq, sdiff_sdiff_cancel_left (inducedMatroid_ground P ▸
      P.inducedMatroid.coloops_subset_ground)]
  rw [hco_eq] at hcard; omega

/-- A subset `I` is an essential set of `P` if and only if `I` is cyclic in `P.inducedMatroid`. -/
theorem isEssentialSet_iff_inducedMatroid_isCyclic {I : Set α} :
    IsEssentialSet P I ↔ P.inducedMatroid.IsCyclic I := by
  refine ⟨fun hI ↦ ?_, inducedMatroid_isEssentialSet_of_isCyclic⟩
  have hIE : I ⊆ P.E := hI.subset_ground
  have hEssR : IsEssential (P.restrict I) := (restrict_isEssential_iff hIE).mpr hI
  have hPE_I : (P.restrict I).E = I := by
    rw [restrict_ground, inter_eq_self_of_subset_right hIE]
  have hCycR : (P.restrict I).inducedMatroid.IsCyclic (P.restrict I).E := by
    refine ⟨by simp, Subset.antisymm (Matroid.cyclicCore_subset _ _) fun e he ↦ ?_⟩
    have hnco : ¬ (P.restrict I).inducedMatroid.IsColoop e := hEssR.not_isColoop e
    have hEq := (P.restrict I).inducedMatroid.cyclicCore_ground
    rw [inducedMatroid_ground] at hEq
    have heSdiff : e ∈ (P.restrict I).E \ (P.restrict I).inducedMatroid.coloops :=
      ⟨he, hnco⟩
    rwa [← hEq] at heSdiff
  rw [P.restrict_inducedMatroid_of_subset hIE, hPE_I] at hCycR
  refine ⟨(inducedMatroid_ground P).symm ▸ hIE,
    Subset.antisymm (P.inducedMatroid.cyclicCore_subset I) fun e heI ↦ ?_⟩
  obtain ⟨C, hCR, hCI, heC⟩ := Matroid.mem_cyclicCore_iff.mp (hCycR.cyclicCore_eq.symm ▸ heI)
  exact Matroid.mem_cyclicCore_iff.mpr
    ⟨C, ((Matroid.restrict_isCircuit_iff (inducedMatroid_ground P ▸ hIE)).mp hCR).1, hCI, heC⟩

/-- A polymatroid `P` is essential if and only if `P.E` is cyclic in `P.inducedMatroid`. -/
theorem isEssential_iff_inducedMatroid_isCyclic (P : Polymatroid α) :
    IsEssential P ↔ P.inducedMatroid.IsCyclic P.E :=
  isEssentialSet_iff_inducedMatroid_isCyclic

/-- For every cyclic subset `I` of `P.inducedMatroid`, `P.inducedMatroid.rk I = P.rk I`. -/
theorem inducedMatroid_rk_eq_of_isCyclic {I : Set α} (hI : P.inducedMatroid.IsCyclic I) :
    P.inducedMatroid.rk I = P.rk I :=
  (inducedMatroid_isEssentialSet_of_isCyclic hI).inducedMatroid_rk_eq

/-- The induced-matroid closure `P.inducedMatroid.closure I` of `I ⊆ P.E` is the greatest subset
`J ⊆ P.E` containing `I` of equal induced-matroid rank. -/
theorem inducedMatroid_isGreatest_closure {I : Set α} (hI : I ⊆ P.E) :
    IsGreatest {J | I ⊆ J ∧ J ⊆ P.E ∧ P.inducedMatroid.rk J = P.inducedMatroid.rk I}
      (P.inducedMatroid.closure I) := by
  simpa only [inducedMatroid_ground] using
    P.inducedMatroid.isGreatest_closure_of_finite (inducedMatroid_ground P ▸ hI)

/-- For every cyclic subset `I` of `P.inducedMatroid`, the polymatroid closure `P.closure I`
coincides with the induced-matroid closure `P.inducedMatroid.closure I`. -/
theorem closure_eq_inducedMatroid_closure_of_isCyclic {I : Set α}
    (hI : P.inducedMatroid.IsCyclic I) :
    P.closure I = P.inducedMatroid.closure I := by
  have hIE : I ⊆ P.E := inducedMatroid_ground P ▸ hI.subset_ground
  have hrkI : P.inducedMatroid.rk I = P.rk I := inducedMatroid_rk_eq_of_isCyclic hI
  refine Subset.antisymm ?_ ?_
  · refine (inducedMatroid_isGreatest_closure hIE).2
      ⟨P.subset_closure_of_subset hIE, P.closure_subset_ground I, le_antisymm ?_ ?_⟩
    · exact (P.inducedMatroid_rk_le_rk _).trans_eq ((P.rk_closure I).trans hrkI.symm)
    · exact P.inducedMatroid.rk_mono (P.subset_closure_of_subset hIE)
  · obtain ⟨B, hB⟩ := P.inducedMatroid.exists_isBasis I
    have hB_BK : IsBKSet P B := inducedMatroid_isBKSet_of_isCyclic_isBasis hI hB
    have hrkBI : P.rk B = P.rk I := by
      calc P.rk B = B.ncard := hB_BK.rk_eq_ncard
        _ = P.inducedMatroid.rk I := (Matroid.IsBasis.rk_eq_ncard hB).symm
        _ = P.rk I := hrkI
    intro e hecl
    by_cases heI : e ∈ I
    · exact P.subset_closure_of_subset hIE heI
    · have heB : e ∉ B := fun h ↦ heI (hB.subset h)
      have heBcl : e ∈ P.inducedMatroid.closure B := hB.closure_eq_closure ▸ hecl
      have hdep : P.inducedMatroid.Dep (insert e B) := hB.indep.insert_dep_iff.mpr ⟨heBcl, heB⟩
      have hrk_eB : P.rk (insert e B) = P.rk B :=
        (rk_eq_rk_insert_of_inducedMatroid_indep_dep hB.indep hdep).symm
      have hsubmod := P.rk_submod I (insert e B)
      have hunion : I ∪ insert e B = insert e I := by
        ext x; simp only [mem_union, mem_insert_iff]
        exact ⟨fun h ↦ h.elim Or.inr fun h' ↦ h'.elim Or.inl (fun hxB ↦ Or.inr (hB.subset hxB)),
          fun h ↦ h.elim (fun hx ↦ Or.inr (Or.inl hx)) Or.inl⟩
      have hinter_le : P.rk I ≤ P.rk (I ∩ insert e B) :=
        hrkBI ▸ P.rk_mono (subset_inter hB.subset (subset_insert e B))
      have hmono : P.rk I ≤ P.rk (insert e I) := P.rk_mono (subset_insert e I)
      rw [hunion, hrk_eB, hrkBI] at hsubmod
      exact ⟨(inducedMatroid_ground P ▸ P.inducedMatroid.closure_subset_ground I) hecl, by omega⟩

end Section2_2

/-! ### 3. Section 2.3: Unique Minimal-Defect Subset -/

section Section2_3
variable {α : Type*} {P : Polymatroid α}

/-- A subset `I ⊆ P.E` has minimal defect and is minimal by inclusion if `P.defect I ≤ P.defect K`
for all `K ⊆ P.E` and `P.defect I < P.defect J` for all proper subsets `J ⊂ I`. -/
@[expose] def IsMinimalDefectSet (P : Polymatroid α) (I : Set α) : Prop :=
  I ⊆ P.E ∧ (∀ K ⊆ P.E, P.defect I ≤ P.defect K) ∧ ∀ J, J ⊂ I → P.defect I < P.defect J

/-- Unfolded definition of `IsMinimalDefectSet`. -/
lemma isMinimalDefectSet_def (P : Polymatroid α) (I : Set α) :
    IsMinimalDefectSet P I ↔
      I ⊆ P.E ∧ (∀ K ⊆ P.E, P.defect I ≤ P.defect K) ∧ ∀ J, J ⊂ I → P.defect I < P.defect J :=
  Iff.rfl

lemma IsMinimalDefectSet.subset_ground {I : Set α} (h : IsMinimalDefectSet P I) : I ⊆ P.E := h.1

lemma IsMinimalDefectSet.defect_le {I K : Set α} (h : IsMinimalDefectSet P I) (hK : K ⊆ P.E) :
    P.defect I ≤ P.defect K := h.2.1 K hK

lemma IsMinimalDefectSet.isEssentialSet {I : Set α} (h : IsMinimalDefectSet P I) :
    IsEssentialSet P I := ⟨h.1, h.2.2⟩

/-- Every polymatroid `P` contains a unique subset `I ⊆ P.E` of minimal defect that is minimal by
inclusion. -/
theorem existsUnique_isMinimalDefectSet (P : Polymatroid α) :
    ∃! I, IsMinimalDefectSet P I := by
  classical
  let S : Finset (Finset α) := P.finite_ground.toFinset.powerset
  have hmemS : ∀ {K : Finset α}, (K : Set α) ⊆ P.E ↔ K ∈ S := fun {K} ↦ by
    simp only [S, Finset.mem_powerset]
    exact ⟨fun h x hx ↦ P.finite_ground.mem_toFinset.mpr (h (Finset.mem_coe.mpr hx)),
      fun h x hx ↦ P.finite_ground.mem_toFinset.mp (h (Finset.mem_coe.mp hx))⟩
  have hSne : S.Nonempty := ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
  obtain ⟨I₀, hI₀S, hI₀min⟩ := S.exists_min_image (fun K : Finset α ↦ P.defect (K : Set α)) hSne
  let M : Set (Set α) := {I | I ⊆ P.E ∧ ∀ K ⊆ P.E, P.defect I ≤ P.defect K}
  have hMfin : M.Finite := P.finite_ground.finite_subsets.subset fun _ h ↦ h.1
  have hMne : M.Nonempty := by
    have hI₀sub : (I₀ : Set α) ⊆ P.E := fun x hx ↦
      P.finite_ground.mem_toFinset.mp (Finset.mem_powerset.mp hI₀S (Finset.mem_coe.mp hx))
    refine ⟨(I₀ : Set α), ⟨hI₀sub, fun K hK ↦ ?_⟩⟩
    have hKfin : K.Finite := P.finite_ground.subset hK
    have h := hI₀min hKfin.toFinset (Finset.mem_powerset.mpr fun x hx ↦
      P.finite_ground.mem_toFinset.mpr (hK (hKfin.mem_toFinset.mp hx)))
    simpa only [Set.Finite.coe_toFinset] using h
  obtain ⟨I, hIM, hImin⟩ := hMfin.exists_minimalFor id M hMne
  refine ⟨I, ⟨hIM.1, hIM.2, fun J hJI ↦ ?_⟩, fun J hJ ↦ ?_⟩
  · have hJE : J ⊆ P.E := hJI.subset.trans hIM.1
    by_contra hle
    have hJM : J ∈ M := ⟨hJE, fun K hK ↦ (not_lt.mp hle).trans (hIM.2 K hK)⟩
    exact hJI.ne (Subset.antisymm hJI.subset (hImin hJM hJI.subset))
  · by_contra hJI
    have hdef : P.defect I = P.defect J :=
      le_antisymm (hIM.2 J hJ.1) (hJ.2.1 I hIM.1)
    have hlt_inter : P.defect I < P.defect (I ∩ J) := by
      by_cases hIJ : I ⊆ J
      · rw [inter_eq_left.mpr hIJ]
        calc P.defect I = P.defect J := hdef
          _ < P.defect I := hJ.2.2 I (ssubset_iff_subset_ne.mpr ⟨hIJ, Ne.symm hJI⟩)
      · by_contra hle
        exact hIJ (Subset.trans (hImin ⟨inter_subset_left.trans hIM.1,
          fun K hK ↦ (not_lt.mp hle).trans (hIM.2 K hK)⟩ inter_subset_left) inter_subset_right)
    have hsubmod := P.defect_inter_add_defect_union_le hIM.1 hJ.1
    have hle_union := hIM.2 (I ∪ J) (union_subset hIM.1 hJ.1)
    omega

/-- In any polymatroid `P`, the following are equivalent for a subset `I`:
(a) `I` is maximal essential; (b) `I` is maximal cyclic in `P.inducedMatroid`;
(c) `I` has minimal defect and is minimal by inclusion. -/
theorem maxEssential_tfae (P : Polymatroid α) (I : Set α) :
    List.TFAE [Maximal (IsEssentialSet P) I, Maximal (P.inducedMatroid.IsCyclic) I,
      IsMinimalDefectSet P I] := by
  let E' := P.inducedMatroid.cyclicCore P.E
  have hE'_eq : E' = P.E \ P.inducedMatroid.coloops := cyclicCore_ground_eq_sdiff_coloops P
  have hE'_sub : E' ⊆ P.E := cyclicCore_ground_subset P
  have hE'_cyc : P.inducedMatroid.IsCyclic E' := P.inducedMatroid.isCyclic_cyclicCore P.E
  have hE'_min : IsMinimalDefectSet P E' := by
    refine ⟨hE'_sub, fun K hK ↦ ?_, (inducedMatroid_isEssentialSet_of_isCyclic hE'_cyc).2⟩
    have hdual := P.inducedMatroid.dual_rk_add_rank P.inducedMatroid.coloops_subset_ground
    rw [dual_rk_coloops_eq_zero P, zero_add, ← P.inducedMatroid.rk_ground, inducedMatroid_ground,
      ← inducedMatroid_ground P, ← P.inducedMatroid.cyclicCore_ground,
      inducedMatroid_ground] at hdual
    change P.inducedMatroid.rk P.E = P.inducedMatroid.rk E' + P.inducedMatroid.coloops.ncard
      at hdual
    have hrkE' : P.inducedMatroid.rk E' = P.rk E' := inducedMatroid_rk_eq_of_isCyclic hE'_cyc
    have hle := P.inducedMatroid_rk_le Subset.rfl hK
    have hcard₁ := ncard_sdiff_add_ncard_of_subset hE'_sub P.finite_ground
    have hcard₂ := ncard_sdiff_add_ncard_of_subset hK P.finite_ground
    have hco_eq : P.E \ E' = P.inducedMatroid.coloops := by
      rw [hE'_eq, sdiff_sdiff_cancel_left (inducedMatroid_ground P ▸
        P.inducedMatroid.coloops_subset_ground)]
    rw [hco_eq] at hcard₁
    rw [defect_of_subset hE'_sub, defect_of_subset hK]; omega
  tfae_have 1 ↔ 2 := by
    simp only [Maximal, isEssentialSet_iff_inducedMatroid_isCyclic]
  tfae_have 2 → 3 := fun hMax ↦ by
    have hsub : I ⊆ E' := by
      have h := P.inducedMatroid.cyclicCore_mono
        (inducedMatroid_ground P ▸ hMax.prop.subset_ground)
      rwa [hMax.prop.cyclicCore_eq] at h
    have hEq : I = E' := Subset.antisymm hsub (hMax.2 hE'_cyc hsub)
    rwa [hEq]
  tfae_have 3 → 2 := fun hMin ↦ by
    obtain ⟨_, _, huniq⟩ := existsUnique_isMinimalDefectSet P
    rw [(huniq I hMin).trans (huniq E' hE'_min).symm]
    refine ⟨hE'_cyc, fun J hJ hE'J ↦ ?_⟩
    have h := P.inducedMatroid.cyclicCore_mono (inducedMatroid_ground P ▸ hJ.subset_ground)
    rwa [hJ.cyclicCore_eq] at h
  tfae_finish

end Section2_3

/-! ### 4. Section 3: Rank Formulas for `P` and `P.inducedMatroid` -/

section Section3
variable {α : Type*} {P : Polymatroid α}

/-- Sims–Bonin–de Mier cyclic-flat rank formula for `P.inducedMatroid`: for every `I ⊆ P.E`,
`P.inducedMatroid.rk I = sInf {n | ∃ Z : P.inducedMatroid.CyclicFlat,
  n = P.inducedMatroid.rk Z + (I \ Z).ncard}`. -/
theorem inducedMatroid_rk_eq_sInf_cyclicFlat (P : Polymatroid α) {I : Set α} (hI : I ⊆ P.E) :
    P.inducedMatroid.rk I =
      sInf {n | ∃ Z : P.inducedMatroid.CyclicFlat,
        n = P.inducedMatroid.rk (Z : Set α) + (I \ (Z : Set α)).ncard} :=
  P.inducedMatroid.rk_eq_sInf_cyclicFlat (inducedMatroid_ground P ▸ hI)

/-- `P.inducedMatroid.cyclicCore I` is the greatest cyclic subset of `P.inducedMatroid` contained
in `I`. -/
theorem isGreatest_cyclicCore_isCyclic (I : Set α) :
    IsGreatest {J | J ⊆ I ∧ P.inducedMatroid.IsCyclic J} (P.inducedMatroid.cyclicCore I) :=
  ⟨⟨P.inducedMatroid.cyclicCore_subset I, P.inducedMatroid.isCyclic_cyclicCore I⟩,
    fun _ ⟨hJI, hJCyc⟩ ↦ hJCyc.cyclicCore_eq ▸ P.inducedMatroid.cyclicCore_mono hJI⟩

/-- Rank formula linking `P.inducedMatroid` and `P`: for every `I ⊆ P.E`, with
`I' = P.inducedMatroid.cyclicCore I`, `P.inducedMatroid.rk I = P.rk I' + (I \ I').ncard`. -/
theorem inducedMatroid_rk_eq_rk_cyclicCore_add_ncard {I : Set α} (hI : I ⊆ P.E) :
    P.inducedMatroid.rk I =
      P.rk (P.inducedMatroid.cyclicCore I) + (I \ P.inducedMatroid.cyclicCore I).ncard := by
  let Q := P.restrict I
  have hQ_ind : Q.inducedMatroid = P.inducedMatroid ↾ I :=
    P.restrict_inducedMatroid_of_subset hI
  have hQE : Q.E = I := by rw [restrict_ground, inter_eq_self_of_subset_right hI]
  have hcore_eq : Q.inducedMatroid.cyclicCore Q.E = P.inducedMatroid.cyclicCore I := by
    rw [hQ_ind, hQE]
    ext e; simp only [Matroid.mem_cyclicCore_iff]
    refine ⟨fun ⟨C, hCR, hCI, heC⟩ ↦
        ⟨C, ((Matroid.restrict_isCircuit_iff (inducedMatroid_ground P ▸ hI)).mp hCR).1, hCI, heC⟩,
      fun ⟨C, hC, hCI, heC⟩ ↦
        ⟨C, (Matroid.restrict_isCircuit_iff
          (inducedMatroid_ground P ▸ hI)).mpr ⟨hC, hCI⟩, hCI, heC⟩⟩
  have hQ_E' : Q.inducedMatroid.cyclicCore Q.E =
      Q.E \ Q.inducedMatroid.coloops := by
    rw [← inducedMatroid_ground Q, Q.inducedMatroid.cyclicCore_ground, inducedMatroid_ground]
  have hdual := Q.inducedMatroid.dual_rk_add_rank Q.inducedMatroid.coloops_subset_ground
  rw [dual_rk_coloops_eq_zero Q, zero_add, ← Q.inducedMatroid.rk_ground, inducedMatroid_ground,
    ← hQ_E', hcore_eq] at hdual
  have hrk_core : P.inducedMatroid.rk (P.inducedMatroid.cyclicCore I) =
      P.rk (P.inducedMatroid.cyclicCore I) :=
    inducedMatroid_rk_eq_of_isCyclic (P.inducedMatroid.isCyclic_cyclicCore I)
  have hQ_rkI : Q.inducedMatroid.rk Q.E = P.inducedMatroid.rk I := by
    rw [hQ_ind, hQE, Matroid.restrict_rk_eq P.inducedMatroid Subset.rfl]
  have hQ_rkcore : Q.inducedMatroid.rk (P.inducedMatroid.cyclicCore I) =
      P.inducedMatroid.rk (P.inducedMatroid.cyclicCore I) := by
    rw [hQ_ind, Matroid.restrict_rk_eq P.inducedMatroid (P.inducedMatroid.cyclicCore_subset I)]
  rw [hQ_rkI, hQ_rkcore, hrk_core] at hdual
  have hQ_co : Q.inducedMatroid.coloops = I \ P.inducedMatroid.cyclicCore I := by
    calc Q.inducedMatroid.coloops
      _ = Q.E \ (Q.E \ Q.inducedMatroid.coloops) :=
          (sdiff_sdiff_cancel_left (inducedMatroid_ground Q ▸
            Q.inducedMatroid.coloops_subset_ground)).symm
      _ = Q.E \ Q.inducedMatroid.cyclicCore Q.E := by rw [← hQ_E']
      _ = I \ P.inducedMatroid.cyclicCore I := by rw [← hcore_eq, hQE]
  rwa [hQ_co] at hdual

/-- Integer defect form of the induced-matroid rank formula: for `I ⊆ P.E`,
`(P.inducedMatroid.rk I : ℤ) = (I.ncard : ℤ) + P.defect (P.inducedMatroid.cyclicCore I)`. -/
theorem inducedMatroid_rk_cast_int_eq_ncard_add_defect_cyclicCore {I : Set α} (hI : I ⊆ P.E) :
    (P.inducedMatroid.rk I : ℤ) =
      (I.ncard : ℤ) + P.defect (P.inducedMatroid.cyclicCore I) := by
  have hrk := inducedMatroid_rk_eq_rk_cyclicCore_add_ncard hI
  have hcore_sub : P.inducedMatroid.cyclicCore I ⊆ I := P.inducedMatroid.cyclicCore_subset I
  have hcard := ncard_sdiff_add_ncard_of_subset hcore_sub (P.finite_ground.subset hI)
  rw [defect_of_subset (hcore_sub.trans hI)]; omega

/-- Coherence of the cyclic-core rank formula with the Sims–Bonin–de Mier cyclic-flat formula:
for `I' = P.inducedMatroid.cyclicCore I`, `Z = P.inducedMatroid.closure I'` is a cyclic flat of
`P.inducedMatroid` satisfying `P.inducedMatroid.rk Z = P.rk Z = P.rk I'`. -/
theorem cyclicCore_closure_rk_eq (I : Set α) :
    let I' := P.inducedMatroid.cyclicCore I
    let Z := P.inducedMatroid.closure I'
    P.inducedMatroid.IsCyclicFlat Z ∧ P.closure I' = Z ∧
      P.inducedMatroid.rk Z = P.rk Z ∧ P.rk Z = P.rk I' := by
  intro I' Z
  have hI'cyc : P.inducedMatroid.IsCyclic I' := P.inducedMatroid.isCyclic_cyclicCore I
  have hZcyc : P.inducedMatroid.IsCyclic Z := hI'cyc.closure
  have hcl : P.closure I' = Z := closure_eq_inducedMatroid_closure_of_isCyclic hI'cyc
  refine ⟨⟨P.inducedMatroid.isFlat_closure I', hZcyc⟩, hcl,
    inducedMatroid_rk_eq_of_isCyclic hZcyc, ?_⟩
  rw [← hcl, P.rk_closure]

/-- The polymatroid rank of `P.E` equals the induced-matroid rank of `P.E` if and only if every
basis of `P.inducedMatroid` is a BK-set of `P`. -/
theorem inducedMatroid_rk_ground_eq_iff_forall_isBase_isBKSet (P : Polymatroid α) :
    P.inducedMatroid.rk P.E = P.rk P.E ↔ ∀ B, P.inducedMatroid.IsBase B → IsBKSet P B := by
  refine ⟨fun hrk B hB ↦ ?_, fun hall ↦ ?_⟩
  · have hBE : B ⊆ P.E := inducedMatroid_ground P ▸ hB.subset_ground
    have hcard : B.ncard = P.inducedMatroid.rk P.E :=
      hB.indep.rk_eq_ncard.symm.trans
        (by rw [← inducedMatroid_ground P, ← Matroid.IsBase.closure_eq hB, Matroid.rk_closure_eq])
    refine ⟨isIndepSet_iff_inducedMatroid_indep.mpr hB.indep, ?_⟩
    rw [defect_of_subset hBE, rk_isBase_eq_rk_ground hB, hcard, hrk]; omega
  · obtain ⟨B, hB⟩ := P.inducedMatroid.exists_isBase
    have hBK := hall B hB
    have hcard : B.ncard = P.inducedMatroid.rk P.E :=
      hB.indep.rk_eq_ncard.symm.trans
        (by rw [← inducedMatroid_ground P, ← Matroid.IsBase.closure_eq hB, Matroid.rk_closure_eq])
    rw [← hcard, ← hBK.rk_eq_ncard, rk_isBase_eq_rk_ground hB]

/-- For any basis `B` of `P.inducedMatroid`, `P.inducedMatroid.rk P.E = P.rk P.E` if and only if
`B` is a BK-set of `P`. -/
theorem inducedMatroid_rk_ground_eq_iff_isBase_isBKSet {B : Set α}
    (hB : P.inducedMatroid.IsBase B) :
    P.inducedMatroid.rk P.E = P.rk P.E ↔ IsBKSet P B := by
  rw [inducedMatroid_rk_ground_eq_iff_forall_isBase_isBKSet]
  refine ⟨fun h ↦ h B hB, fun hBK B' hB' ↦ ?_⟩
  have hBE' : B' ⊆ P.E := inducedMatroid_ground P ▸ hB'.subset_ground
  refine ⟨isIndepSet_iff_inducedMatroid_indep.mpr hB'.indep, ?_⟩
  have hdef : P.defect B' = P.defect B := inducedMatroid_defect_eq_of_isBase hB' hB
  rw [hdef]; exact hBK.defect_eq_zero

end Section3

end

end Papers.arxiv_2509_02963
