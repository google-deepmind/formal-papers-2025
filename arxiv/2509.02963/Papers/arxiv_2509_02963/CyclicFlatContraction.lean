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

public import Papers.arxiv_2509_02963.CyclesAndRanks
public import PaperLib.Combinatorics.Polymatroid.SubspaceRealization

import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Polymatroid Contraction by a Cyclic Flat

Formalization of Section 4.2 of Vladislav Pokidkin, *Combinatorics behind discriminants of
polynomial systems* (`arXiv:2509.02963v2`, `260213.tex` revision dated 2026-02-14).

This module establishes the defect formulas for polymatroid contraction by a cyclic flat of the
induced matroid, the cyclic-core formula in a contraction, the commutativity of polymatroid
contraction by a cyclic flat with `Polymatroid.inducedMatroid`, the order isomorphism between the
cyclic flats of `P.contract F` and the cyclic flats of `P.inducedMatroid` containing `F`, the
independence of the contraction by the maximal cyclic flat `P.inducedMatroid.cyclicCore P.E`,
realizable subspace counterexamples over `ℚ` accompanying two statement refinements in Section 4.2,
and a realizable non-cyclic-flat witness for Remark 4.11.

## Main declarations

- **Defect of a contraction by a cyclic flat**:
  `IsCyclicFlat.contract_defect_eq_defect_union`, `contract_defect_sdiff_eq`,
  `lemma_4_7_counterexample`.
- **Cyclic core in a contraction**:
  `IsCyclicFlat.contract_cyclicCore_eq`, `IsCyclicFlat.contract_inducedMatroid_cyclicCore_eq`.
- **Commutativity of cyclic-flat contraction with the induced matroid**:
  `IsCyclicFlat.contract_inducedMatroid_rk`, `IsCyclicFlat.contract_inducedMatroid`,
  `remark_4_11_non_cyclic_flat_witness`.
- **Cyclic flats in a contraction**:
  `IsCyclicFlat.contract_isCyclic_sdiff`, `IsCyclicFlat.contract_isCyclicFlat_sdiff_of_subset`,
  `IsCyclicFlat.contract_isCyclicFlat_closure_sdiff`, `IsCyclicFlat.contractCyclicFlatOrderIso`,
  `IsCyclicFlat.coe_contractCyclicFlatOrderIso_apply`,
  `IsCyclicFlat.coe_contractCyclicFlatOrderIso_symm_apply`,
  `IsCyclicFlat.contract_rk_sdiff_eq_contract_inducedMatroid_rk`,
  `IsCyclicFlat.contract_rk_eq_contract_inducedMatroid_rk_of_cyclicFlat`,
  `lemma_4_8_counterexample`.
- **Contraction by the maximal cyclic flat**:
  `IsCyclicFlat.contract_restrict_cyclicCore`, `inducedMatroid_contract_cyclicCore_eq_freeOn`.

## Source correspondence

Corresponds to `260213.tex` (Section 4.2, ll. 806–905):
- Lemma 4.7 (`260213.tex`, l. 816):
  `IsCyclicFlat.contract_defect_eq_defect_union`, `contract_defect_sdiff_eq`,
  `lemma_4_7_counterexample`.
- Lemma 4.8 (`260213.tex`, l. 821):
  `IsCyclicFlat.contract_isCyclic_sdiff`, `IsCyclicFlat.contract_isCyclicFlat_sdiff_of_subset`,
  `IsCyclicFlat.contract_isCyclicFlat_closure_sdiff`, `IsCyclicFlat.contractCyclicFlatOrderIso`,
  `IsCyclicFlat.contract_rk_sdiff_eq_contract_inducedMatroid_rk`,
  `IsCyclicFlat.contract_rk_eq_contract_inducedMatroid_rk_of_cyclicFlat`,
  `lemma_4_8_counterexample`.
- Proposition 4.9 (`260213.tex`, l. 846):
  `IsCyclicFlat.contract_cyclicCore_eq`, `IsCyclicFlat.contract_inducedMatroid_cyclicCore_eq`.
- Theorem 4.10 (`260213.tex`, l. 863):
  `IsCyclicFlat.contract_inducedMatroid_rk`, `IsCyclicFlat.contract_inducedMatroid`.
- Remark 4.11 (non-cyclic flats, `260213.tex`, l. 889):
  `remark_4_11_non_cyclic_flat_witness`.
- Corollary 4.12 (`260213.tex`, l. 894):
  `IsCyclicFlat.contract_restrict_cyclicCore`, `inducedMatroid_contract_cyclicCore_eq_freeOn`.

## Formalization Notes

Two statement refinements in Section 4.2 of the compiled source are accompanied by sharp repaired
theorems and realizable subspace counterexamples over `ℚ`:
1. In Lemma 4.7 (`260213.tex`, l. 816), the stated formula `δ_F(I) = δ(I) - δ(F)` omits the union
   with `F`; the exact identity for `I ⊆ P.E \ F` is
   `(P.contract F).defect I = P.defect (I ∪ F) - P.defect F` (`lemma_4_7_counterexample`).
2. In Lemma 4.8 (`260213.tex`, l. 821), contracting a cyclic flat `Z` by a cyclic flat `F` yields
   a cyclic flat `Z \ F` of `P.contract F` when `F ⊆ Z`, and more generally
   `P.inducedMatroid.closure (Z ∪ F) \ F` for arbitrary cyclic flats `Z, F`, whereas `Z \ F` need
   not be flat in `(P.contract F).inducedMatroid` when `F ⊈ Z` (`lemma_4_8_counterexample`).
In addition, `remark_4_11_non_cyclic_flat_witness` confirms Remark 4.11 (l. 889) by exhibiting a
non-cyclic flat `F` for which `(P.contract F).inducedMatroid ≠ P.inducedMatroid ／ F`.
-/

namespace Papers.arxiv_2509_02963

public section

open Set Function Polymatroid
open scoped Matroid

section Section4_2
variable {α : Type*} {P : Polymatroid α}

private lemma matroid_restrict_cyclicCore_eq {M : Matroid α} {X : Set α} (hX : X ⊆ M.E) :
    (M ↾ X).cyclicCore X = M.cyclicCore X := by
  ext e
  simp only [Matroid.mem_cyclicCore_iff]
  refine ⟨fun ⟨C, hCR, hCX, heC⟩ ↦
      ⟨C, ((Matroid.restrict_isCircuit_iff hX).mp hCR).1, hCX, heC⟩,
    fun ⟨C, hC, hCX, heC⟩ ↦
      ⟨C, (Matroid.restrict_isCircuit_iff hX).mpr ⟨hC, hCX⟩, hCX, heC⟩⟩

/-! ### 1. Defect of a Contraction by a Cyclic Flat -/

/-- For a cyclic flat `F` of `P.inducedMatroid` and `I ⊆ P.E \ F`, the defect in `P.contract F`
satisfies `(P.contract F).defect I = P.defect (I ∪ F) - P.defect F`. -/
theorem IsCyclicFlat.contract_defect_eq_defect_union {F I : Set α}
    (hF : P.inducedMatroid.IsCyclicFlat F) (hI : I ⊆ P.E \ F) :
    (P.contract F).defect I = P.defect (I ∪ F) - P.defect F :=
  P.contract_defect_of_subset (inducedMatroid_ground P ▸ hF.subset_ground) hI

/-- For subsets `F ⊆ J ⊆ P.E`, the defect in `P.contract F` satisfies
`(P.contract F).defect (J \ F) = P.defect J - P.defect F`. -/
theorem contract_defect_sdiff_eq {F J : Set α} (hFJ : F ⊆ J) (hJE : J ⊆ P.E) :
    (P.contract F).defect (J \ F) = P.defect J - P.defect F :=
  P.contract_defect_sdiff hFJ hJE

private def rat3Vec (i : Fin 3) : Fin 3 → ℚ := Pi.single i 1

private def defectContractionFamily : Fin 3 → Submodule ℚ (Fin 3 → ℚ)
  | 0 => Submodule.span ℚ {rat3Vec 0}
  | 1 => Submodule.span ℚ {rat3Vec 0}
  | 2 => Submodule.span ℚ {rat3Vec 1}

private lemma finrank_span_rat3Vec (i : Fin 3) :
    Module.finrank ℚ ↥(Submodule.span ℚ {rat3Vec i}) = 1 :=
  finrank_span_singleton fun h ↦ by simpa [rat3Vec] using congr_fun h i

private lemma linearIndependent_rat3Vec_pair {i j : Fin 3} (hij : i ≠ j) :
    LinearIndependent ℚ ![rat3Vec i, rat3Vec j] :=
  Fintype.linearIndependent_iff.mpr fun g hg k ↦ by
    fin_cases k
    · simpa [rat3Vec, Fin.sum_univ_two, hij.symm] using congr_fun hg i
    · simpa [rat3Vec, Fin.sum_univ_two, hij] using congr_fun hg j

private lemma finrank_span_rat3Vec_pair {i j : Fin 3} (hij : i ≠ j) :
    Module.finrank ℚ ↥(Submodule.span ℚ {rat3Vec i, rat3Vec j}) = 2 := by
  have hrange : ({rat3Vec i, rat3Vec j} : Set (Fin 3 → ℚ)) = range ![rat3Vec i, rat3Vec j] := by
    ext x; simp only [mem_insert_iff, mem_singleton_iff, mem_range, Fin.exists_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]; tauto
  rw [hrange, finrank_span_eq_card (linearIndependent_rat3Vec_pair hij), Fintype.card_fin]

/-- Realizable polymatroid counterexample on `Fin 3 → ℚ` showing that for the cyclic flat
`F = {0, 1}` of `P.inducedMatroid` and `I = {2} ⊆ P.E \ F`,
`(P.contract F).defect I = 0 ≠ 1 = P.defect I - P.defect F`. -/
theorem lemma_4_7_counterexample :
    ∃ (L : Fin 3 → Submodule ℚ (Fin 3 → ℚ))
      (hL : ∀ i ∈ (Set.univ : Set (Fin 3)), FiniteDimensional ℚ (L i)),
      let P := Polymatroid.ofSubspaces Set.univ Set.finite_univ L hL
      ∃ F I, P.inducedMatroid.IsCyclicFlat F ∧ I ⊆ P.E \ F ∧
        (P.contract F).defect I ≠ P.defect I - P.defect F := by
  refine ⟨defectContractionFamily, fun _ _ ↦ inferInstance, ?_⟩
  let hL : ∀ i ∈ (Set.univ : Set (Fin 3)),
      FiniteDimensional ℚ (defectContractionFamily i) := fun _ _ ↦ inferInstance
  let P := Polymatroid.ofSubspaces Set.univ Set.finite_univ defectContractionFamily hL
  have hPE : P.E = Set.univ := ofSubspaces_ground _ _ _ _
  have hsup01 : (⨆ i ∈ ({(0 : Fin 3), 1} : Set (Fin 3)), defectContractionFamily i) =
      Submodule.span ℚ {rat3Vec 0} := by
    refine le_antisymm (iSup₂_le fun i hi ↦ ?_)
      (le_iSup₂_of_le (0 : Fin 3) (mem_insert _ _) le_rfl)
    rcases hi with rfl | rfl <;> exact le_rfl
  have hrk01 : P.rk {(0 : Fin 3), 1} = 1 := by
    rw [ofSubspaces_rk_of_subset Set.finite_univ defectContractionFamily hL (subset_univ _),
      hsup01]
    exact finrank_span_rat3Vec 0
  have hrk0 : P.rk {(0 : Fin 3)} = 1 := by
    rw [ofSubspaces_rk_of_subset Set.finite_univ defectContractionFamily hL (subset_univ _),
      iSup_singleton]
    exact finrank_span_rat3Vec 0
  have hrk1 : P.rk {(1 : Fin 3)} = 1 := by
    rw [ofSubspaces_rk_of_subset Set.finite_univ defectContractionFamily hL (subset_univ _),
      iSup_singleton]
    exact finrank_span_rat3Vec 0
  have hrk2 : P.rk {(2 : Fin 3)} = 1 := by
    rw [ofSubspaces_rk_of_subset Set.finite_univ defectContractionFamily hL (subset_univ _),
      iSup_singleton]
    exact finrank_span_rat3Vec 1
  have hsup_all : (⨆ i ∈ ({(2 : Fin 3)} ∪ {0, 1} : Set (Fin 3)), defectContractionFamily i) =
      Submodule.span ℚ {rat3Vec 0, rat3Vec 1} := by
    refine le_antisymm (iSup₂_le fun i hi ↦ ?_) ?_
    · rcases hi with rfl | rfl | rfl
      · exact Submodule.span_mono (singleton_subset_iff.mpr (mem_insert_of_mem _ (mem_singleton _)))
      · exact Submodule.span_mono (singleton_subset_iff.mpr (mem_insert _ _))
      · exact Submodule.span_mono (singleton_subset_iff.mpr (mem_insert _ _))
    · rw [Submodule.span_le]
      rintro _ (rfl | rfl)
      · exact Submodule.mem_iSup_of_mem (0 : Fin 3) <|
          Submodule.mem_iSup_of_mem (Or.inr (mem_insert _ _))
            (Submodule.subset_span (mem_singleton _))
      · exact Submodule.mem_iSup_of_mem (2 : Fin 3) <|
          Submodule.mem_iSup_of_mem (Or.inl (mem_singleton _))
            (Submodule.subset_span (mem_singleton _))
  have hrk_all : P.rk ({(2 : Fin 3)} ∪ {0, 1}) = 2 := by
    rw [ofSubspaces_rk_of_subset Set.finite_univ defectContractionFamily hL (subset_univ _),
      hsup_all]
    exact finrank_span_rat3Vec_pair (by decide)
  have h01_circ : P.inducedMatroid.IsCircuit {(0 : Fin 3), 1} := by
    rw [Matroid.isCircuit_iff_dep_forall_sdiff_singleton_indep]
    refine ⟨(inducedMatroid_dep_iff P).mpr ⟨by rw [hPE]; exact subset_univ _, {(0 : Fin 3), 1},
      Subset.rfl, ?_⟩, fun x hx ↦ ?_⟩
    · rw [defect_of_subset (by rw [hPE]; exact subset_univ _), hrk01,
        ncard_pair (by decide)]; omega
    · rcases mem_insert_iff.mp hx with rfl | hx1
      · rw [pair_sdiff_left (by decide), inducedMatroid_indep_iff]
        refine ⟨by rw [hPE]; exact subset_univ _, fun J hJ ↦ ?_⟩
        rcases subset_singleton_iff_eq.mp hJ with rfl | rfl
        · simp
        · rw [defect_of_subset (by rw [hPE]; exact subset_univ _), hrk1, ncard_singleton]; omega
      · rw [mem_singleton_iff.mp hx1, pair_sdiff_right (by decide), inducedMatroid_indep_iff]
        refine ⟨by rw [hPE]; exact subset_univ _, fun J hJ ↦ ?_⟩
        rcases subset_singleton_iff_eq.mp hJ with rfl | rfl
        · simp
        · rw [defect_of_subset (by rw [hPE]; exact subset_univ _), hrk0, ncard_singleton]; omega
  have hF_flat : P.inducedMatroid.IsFlat {(0 : Fin 3), 1} := by
    rw [Matroid.isFlat_iff_closure_eq]
    refine Subset.antisymm (fun x hx ↦ ?_)
      (P.inducedMatroid.subset_closure _ (by rw [inducedMatroid_ground, hPE]; exact subset_univ _))
    fin_cases x
    · exact mem_insert _ _
    · exact mem_insert_of_mem _ (mem_singleton _)
    · exfalso
      have h02_ind : P.inducedMatroid.Indep {(0 : Fin 3), 2} := by
        rw [ofSubspaces_inducedMatroid_indep_iff_exists_linearIndependent Set.finite_univ
          defectContractionFamily hL (subset_univ _)]
        let w : ↥({(0 : Fin 3), 2} : Set (Fin 3)) → (Fin 3 → ℚ) := fun j ↦
          if j.val = 0 then rat3Vec 0 else rat3Vec 1
        let e : Fin 2 ≃ ↥({(0 : Fin 3), 2} : Set (Fin 3)) :=
          { toFun := fun k ↦ if k = 0 then ⟨0, mem_insert _ _⟩
              else ⟨2, mem_insert_of_mem _ (mem_singleton _)⟩
            invFun := fun j ↦ if j.val = 0 then 0 else 1
            left_inv := fun k ↦ by fin_cases k <;> rfl
            right_inv := fun ⟨j, hj⟩ ↦ by rcases hj with rfl | rfl <;> rfl }
        refine ⟨w, fun j ↦ ?_, ?_⟩
        · rcases j with ⟨j, hj⟩; rcases hj with rfl | rfl <;>
            simp [w, defectContractionFamily]
        · rw [← linearIndependent_equiv e]
          have hfun : (fun i : Fin 2 ↦ w (e i)) = ![rat3Vec 0, rat3Vec 1] := by
            ext i; fin_cases i <;> rfl
          change LinearIndependent ℚ (fun i : Fin 2 ↦ w (e i))
          rw [hfun]
          exact linearIndependent_rat3Vec_pair (by decide)
      have hrk_ins : P.inducedMatroid.rk (insert (2 : Fin 3) {(0 : Fin 3), 1}) =
          P.inducedMatroid.rk {(0 : Fin 3), 1} :=
        (Matroid.mem_closure_iff_rk_insert_eq
          (P.inducedMatroid.isRkFinite_set _) (by rw [inducedMatroid_ground, hPE]; trivial)).mp hx
      have hle1 : P.inducedMatroid.rk {(0 : Fin 3), 1} ≤ 1 :=
        (P.inducedMatroid_rk_le_rk _).trans_eq hrk01
      have hge2 : 2 ≤ P.inducedMatroid.rk (insert (2 : Fin 3) {(0 : Fin 3), 1}) := by
        calc 2 = ({(0 : Fin 3), 2} : Set (Fin 3)).ncard := (ncard_pair (by decide)).symm
          _ = P.inducedMatroid.rk {(0 : Fin 3), 2} := h02_ind.rk_eq_ncard.symm
          _ ≤ P.inducedMatroid.rk (insert (2 : Fin 3) {(0 : Fin 3), 1}) :=
            P.inducedMatroid.rk_mono (by
              intro y hy; simp only [mem_insert_iff, mem_singleton_iff] at hy ⊢; tauto)
      rw [hrk_ins] at hge2; omega
  have hF : P.inducedMatroid.IsCyclicFlat {(0 : Fin 3), 1} := ⟨hF_flat, h01_circ.isCyclic⟩
  have hI : ({(2 : Fin 3)} : Set (Fin 3)) ⊆ P.E \ {(0 : Fin 3), 1} := by
    rw [hPE, singleton_subset_iff]; simp
  refine ⟨{(0 : Fin 3), 1}, {2}, hF, hI, ?_⟩
  rw [IsCyclicFlat.contract_defect_eq_defect_union hF hI,
    defect_of_subset (by rw [hPE]; exact subset_univ _), hrk_all,
    defect_of_subset (by rw [hPE]; exact subset_univ _), hrk01,
    defect_of_subset (by rw [hPE]; exact subset_univ _), hrk2]
  have hc1 : ({(2 : Fin 3)} ∪ {0, 1} : Set (Fin 3)).ncard = 3 := by
    have heq : ({(2 : Fin 3)} ∪ {0, 1} : Set (Fin 3)) = Set.univ := by
      ext x; fin_cases x <;> simp
    rw [heq, ncard_univ, Nat.card_fin]
  rw [hc1, ncard_pair (by decide), ncard_singleton]; omega

/-! ### 2. Cyclic Core and Induced Matroid of a Cyclic-Flat Contraction -/

/-- For a cyclic flat `F` of `P.inducedMatroid` and `I ⊆ P.E \ F`, the cyclic core of `I` in
`P.inducedMatroid ／ F` equals `P.inducedMatroid.cyclicCore (I ∪ F) \ F`. -/
theorem IsCyclicFlat.contract_cyclicCore_eq {F I : Set α}
    (hF : P.inducedMatroid.IsCyclicFlat F) (hI : I ⊆ P.E \ F) :
    (P.inducedMatroid ／ F).cyclicCore I = P.inducedMatroid.cyclicCore (I ∪ F) \ F := by
  have hFE : F ⊆ P.inducedMatroid.E := hF.subset_ground
  have hIE : I ⊆ (P.inducedMatroid ／ F).E := by rwa [Matroid.contract_ground, inducedMatroid_ground]
  have hIFE : I ∪ F ⊆ P.inducedMatroid.E :=
    union_subset (inducedMatroid_ground P ▸ hI.trans sdiff_subset) hFE
  rw [← matroid_restrict_cyclicCore_eq hIE, ← matroid_restrict_cyclicCore_eq hIFE]
  exact Matroid.contract_restrict_cyclicCore hFE (inducedMatroid_ground P ▸ hI)

/-- Contraction of `P` by a cyclic flat `F` of `P.inducedMatroid` commutes with `inducedMatroid`:
`(P.contract F).inducedMatroid = P.inducedMatroid ／ F`. -/
theorem IsCyclicFlat.contract_inducedMatroid {F : Set α}
    (hF : P.inducedMatroid.IsCyclicFlat F) :
    (P.contract F).inducedMatroid = P.inducedMatroid ／ F :=
  P.contract_inducedMatroid_of_rk_eq (inducedMatroid_ground P ▸ hF.subset_ground)
    (inducedMatroid_rk_eq_of_isCyclic hF.isCyclic)

/-- For a cyclic flat `F` of `P.inducedMatroid` and any `I : Set α`, the induced-matroid rank in
`P.contract F` equals the contracted matroid rank `(P.inducedMatroid ／ F).rk I`. -/
theorem IsCyclicFlat.contract_inducedMatroid_rk {F : Set α}
    (hF : P.inducedMatroid.IsCyclicFlat F) (I : Set α) :
    (P.contract F).inducedMatroid.rk I = (P.inducedMatroid ／ F).rk I := by
  rw [IsCyclicFlat.contract_inducedMatroid hF]

/-- For a cyclic flat `F` of `P.inducedMatroid` and `I ⊆ P.E \ F`, the cyclic core of `I` in
`(P.contract F).inducedMatroid` equals `P.inducedMatroid.cyclicCore (I ∪ F) \ F`. -/
theorem IsCyclicFlat.contract_inducedMatroid_cyclicCore_eq {F I : Set α}
    (hF : P.inducedMatroid.IsCyclicFlat F) (hI : I ⊆ P.E \ F) :
    (P.contract F).inducedMatroid.cyclicCore I = P.inducedMatroid.cyclicCore (I ∪ F) \ F := by
  rw [IsCyclicFlat.contract_inducedMatroid hF]
  exact IsCyclicFlat.contract_cyclicCore_eq hF hI

/-! ### 3. Cyclic Flats in a Cyclic-Flat Contraction -/

/-- If `F` is a cyclic flat and `Z` is a cyclic set of `P.inducedMatroid` containing `F`, then
`Z \ F` is cyclic in `(P.contract F).inducedMatroid`. -/
theorem IsCyclicFlat.contract_isCyclic_sdiff {F Z : Set α}
    (hF : P.inducedMatroid.IsCyclicFlat F) (hZ : P.inducedMatroid.IsCyclic Z) (hFZ : F ⊆ Z) :
    (P.contract F).inducedMatroid.IsCyclic (Z \ F) := by
  rw [IsCyclicFlat.contract_inducedMatroid hF, Matroid.isCyclic_def]
  have hZF : Z \ F ⊆ P.E \ F := sdiff_subset_sdiff_left (inducedMatroid_ground P ▸ hZ.subset_ground)
  refine ⟨by rwa [Matroid.contract_ground, inducedMatroid_ground], ?_⟩
  rw [IsCyclicFlat.contract_cyclicCore_eq hF hZF, sdiff_union_of_subset hFZ, hZ.cyclicCore_eq]

/-- If `F` and `Z` are cyclic flats of `P.inducedMatroid` with `F ⊆ Z`, then `Z \ F` is a cyclic
flat of `(P.contract F).inducedMatroid`. -/
theorem IsCyclicFlat.contract_isCyclicFlat_sdiff_of_subset {F Z : Set α}
    (hF : P.inducedMatroid.IsCyclicFlat F) (hZ : P.inducedMatroid.IsCyclicFlat Z) (hFZ : F ⊆ Z) :
    (P.contract F).inducedMatroid.IsCyclicFlat (Z \ F) := by
  refine ⟨?_, IsCyclicFlat.contract_isCyclic_sdiff hF hZ.isCyclic hFZ⟩
  rw [IsCyclicFlat.contract_inducedMatroid hF, Matroid.isFlat_iff_closure_eq,
    Matroid.contract_closure_eq, sdiff_union_of_subset hFZ, hZ.isFlat.closure]

/-- For arbitrary cyclic flats `F` and `Z` of `P.inducedMatroid`,
`P.inducedMatroid.closure (Z ∪ F) \ F` is a cyclic flat of `(P.contract F).inducedMatroid`. -/
theorem IsCyclicFlat.contract_isCyclicFlat_closure_sdiff {F Z : Set α}
    (hF : P.inducedMatroid.IsCyclicFlat F) (hZ : P.inducedMatroid.IsCyclicFlat Z) :
    (P.contract F).inducedMatroid.IsCyclicFlat (P.inducedMatroid.closure (Z ∪ F) \ F) := by
  have hZF_flat : P.inducedMatroid.IsFlat (P.inducedMatroid.closure (Z ∪ F)) :=
    P.inducedMatroid.isFlat_closure (Z ∪ F)
  have hZF_cyc : P.inducedMatroid.IsCyclic (P.inducedMatroid.closure (Z ∪ F)) :=
    (hZ.isCyclic.union hF.isCyclic).closure
  have hF_sub : F ⊆ P.inducedMatroid.closure (Z ∪ F) :=
    subset_union_right.trans
      (P.inducedMatroid.subset_closure _ (union_subset hZ.subset_ground hF.subset_ground))
  exact IsCyclicFlat.contract_isCyclicFlat_sdiff_of_subset hF ⟨hZF_flat, hZF_cyc⟩ hF_sub

/-- Order isomorphism between the bundled cyclic flats of `(P.contract F).inducedMatroid` and the
bundled cyclic flats of `P.inducedMatroid` containing `F`. -/
@[expose] noncomputable def IsCyclicFlat.contractCyclicFlatOrderIso {F : Set α}
    (hF : P.inducedMatroid.IsCyclicFlat F) :
    (P.contract F).inducedMatroid.CyclicFlat ≃o
      {Z : P.inducedMatroid.CyclicFlat // F ⊆ (Z : Set α)} where
  toFun Y :=
    have hY_cf : (P.inducedMatroid ／ F).IsCyclicFlat (Y : Set α) := by
      rw [← IsCyclicFlat.contract_inducedMatroid hF]; exact Y.isCyclicFlat
    have hYF_sub : (Y : Set α) ∪ F ⊆ P.inducedMatroid.E :=
      union_subset (hY_cf.subset_ground.trans sdiff_subset) hF.subset_ground
    ⟨⟨(Y : Set α) ∪ F, ⟨by
        rw [Matroid.isFlat_iff_closure_eq]
        have hcl : (P.inducedMatroid ／ F).closure (Y : Set α) = (Y : Set α) :=
          hY_cf.isFlat.closure
        rw [Matroid.contract_closure_eq] at hcl
        have hF_cl : F ⊆ P.inducedMatroid.closure ((Y : Set α) ∪ F) :=
          subset_union_right.trans (P.inducedMatroid.subset_closure _ hYF_sub)
        rw [← hcl, sdiff_union_of_subset hF_cl, P.inducedMatroid.closure_closure],
      by
        rw [Matroid.isCyclic_def]
        refine ⟨hYF_sub, Subset.antisymm (P.inducedMatroid.cyclicCore_subset _) fun e he ↦ ?_⟩
        rcases he with heY | heF
        · have hY_cyc : (P.inducedMatroid ／ F).cyclicCore (Y : Set α) = (Y : Set α) :=
            hY_cf.isCyclic.cyclicCore_eq
          have hY_sub : (Y : Set α) ⊆ P.E \ F := by
            have h := hY_cf.subset_ground
            rwa [Matroid.contract_ground, inducedMatroid_ground] at h
          rw [IsCyclicFlat.contract_cyclicCore_eq hF hY_sub] at hY_cyc
          exact (hY_cyc.symm ▸ heY).1
        · rw [← hF.isCyclic.cyclicCore_eq] at heF
          exact P.inducedMatroid.cyclicCore_mono subset_union_right heF⟩⟩,
      subset_union_right⟩
  invFun Z := ⟨(Z.1 : Set α) \ F,
    IsCyclicFlat.contract_isCyclicFlat_sdiff_of_subset hF Z.1.isCyclicFlat Z.2⟩
  left_inv Y := by
    have hYsub : (Y : Set α) ⊆ P.E \ F := by
      have h := Y.subset_ground
      rwa [inducedMatroid_ground, contract_ground] at h
    have hdisj : Disjoint (Y : Set α) F := disjoint_sdiff_left.mono_left hYsub
    ext x; simp only [Matroid.CyclicFlat.mem_mk, mem_sdiff]
    exact ⟨fun ⟨hx, hxF⟩ ↦ hx.resolve_right hxF,
      fun hxY ↦ ⟨Or.inl hxY, fun hxF ↦ hdisj.le_bot ⟨hxY, hxF⟩⟩⟩
  right_inv Z := by
    ext x; change x ∈ (Z.1 : Set α) \ F ∪ F ↔ x ∈ (Z.1 : Set α); rw [sdiff_union_of_subset Z.2]
  map_rel_iff' {Y₁ Y₂} := by
    change (Y₁ : Set α) ∪ F ⊆ (Y₂ : Set α) ∪ F ↔ (Y₁ : Set α) ⊆ (Y₂ : Set α)
    have hY₁sub : (Y₁ : Set α) ⊆ P.E \ F := by
      have h := Y₁.subset_ground
      rwa [inducedMatroid_ground, contract_ground] at h
    have hdisj : Disjoint (Y₁ : Set α) F := disjoint_sdiff_left.mono_left hY₁sub
    exact ⟨fun h x hx₁ ↦ (h (Or.inl hx₁)).resolve_right fun hxF ↦ hdisj.le_bot ⟨hx₁, hxF⟩,
      fun h ↦ union_subset_union_left F h⟩

/-- Underlying set of `IsCyclicFlat.contractCyclicFlatOrderIso hF Y`. -/
@[simp] lemma IsCyclicFlat.coe_contractCyclicFlatOrderIso_apply {F : Set α}
    (hF : P.inducedMatroid.IsCyclicFlat F) (Y : (P.contract F).inducedMatroid.CyclicFlat) :
    (((IsCyclicFlat.contractCyclicFlatOrderIso hF Y :
      {Z : P.inducedMatroid.CyclicFlat // F ⊆ (Z : Set α)}) :
      P.inducedMatroid.CyclicFlat) : Set α) = (Y : Set α) ∪ F := rfl

/-- Underlying set of `(IsCyclicFlat.contractCyclicFlatOrderIso hF).symm Z`. -/
@[simp] lemma IsCyclicFlat.coe_contractCyclicFlatOrderIso_symm_apply {F : Set α}
    (hF : P.inducedMatroid.IsCyclicFlat F)
    (Z : {Z : P.inducedMatroid.CyclicFlat // F ⊆ (Z : Set α)}) :
    (((IsCyclicFlat.contractCyclicFlatOrderIso hF).symm Z :
      (P.contract F).inducedMatroid.CyclicFlat) : Set α) = (Z.1 : Set α) \ F := rfl

/-- For cyclic flats `F` and `Z` of `P.inducedMatroid`, the polymatroid rank `(P.contract F).rk`
agrees with the contracted matroid rank `(P.inducedMatroid ／ F).rk` on `Z \ F` (both equal
`P.rk (Z ∪ F) - P.rk F = P.inducedMatroid.rk (Z ∪ F) - P.inducedMatroid.rk F`). -/
theorem IsCyclicFlat.contract_rk_sdiff_eq_contract_inducedMatroid_rk {F Z : Set α}
    (hF : P.inducedMatroid.IsCyclicFlat F) (hZ : P.inducedMatroid.IsCyclicFlat Z) :
    (P.contract F).rk (Z \ F) = (P.inducedMatroid ／ F).rk (Z \ F) := by
  have hadd : (P.inducedMatroid ／ F).rk (Z \ F) + P.inducedMatroid.rk F =
      P.inducedMatroid.rk ((Z \ F) ∪ F) :=
    P.inducedMatroid.contract_rk_add_rk
      (P.inducedMatroid.isRkFinite_set F) (P.inducedMatroid.isRkFinite_set (Z \ F))
  rw [sdiff_union_self] at hadd
  calc (P.contract F).rk (Z \ F)
    _ = P.rk ((Z \ F) ∪ F) - P.rk F := P.contract_rk F (Z \ F)
    _ = P.rk (Z ∪ F) - P.rk F := by rw [sdiff_union_self]
    _ = P.inducedMatroid.rk (Z ∪ F) - P.inducedMatroid.rk F := by
      rw [inducedMatroid_rk_eq_of_isCyclic (hZ.isCyclic.union hF.isCyclic),
        inducedMatroid_rk_eq_of_isCyclic hF.isCyclic]
    _ = (P.inducedMatroid ／ F).rk (Z \ F) := by omega

/-- For a cyclic flat `F` of `P.inducedMatroid` and any cyclic flat `Y` of
`(P.contract F).inducedMatroid`, the polymatroid rank `(P.contract F).rk (Y : Set α)` equals the
contracted matroid rank `(P.inducedMatroid ／ F).rk (Y : Set α)`. -/
theorem IsCyclicFlat.contract_rk_eq_contract_inducedMatroid_rk_of_cyclicFlat {F : Set α}
    (hF : P.inducedMatroid.IsCyclicFlat F) (Y : (P.contract F).inducedMatroid.CyclicFlat) :
    (P.contract F).rk (Y : Set α) = (P.inducedMatroid ／ F).rk (Y : Set α) := by
  rw [← inducedMatroid_rk_eq_of_isCyclic Y.isCyclic, IsCyclicFlat.contract_inducedMatroid_rk hF]

private def k4Vec : Fin 6 → (Fin 3 → ℚ)
  | 0 => rat3Vec 0
  | 1 => rat3Vec 1
  | 2 => rat3Vec 0 + rat3Vec 1
  | 3 => rat3Vec 2
  | 4 => rat3Vec 0 + rat3Vec 2
  | 5 => rat3Vec 1 + rat3Vec 2

private def k4EdgeFamily (i : Fin 6) : Submodule ℚ (Fin 3 → ℚ) :=
  Submodule.span ℚ {k4Vec i}

private lemma span_rat3Vec_add_le {i j : Fin 3} :
    Submodule.span ℚ {rat3Vec i + rat3Vec j} ≤ Submodule.span ℚ {rat3Vec i, rat3Vec j} := by
  rw [Submodule.span_singleton_le_iff_mem]
  exact Submodule.add_mem _ (Submodule.subset_span (mem_insert _ _))
    (Submodule.subset_span (mem_insert_of_mem _ (mem_singleton _)))

private lemma finrank_span_rat3Vec_triple :
    Module.finrank ℚ ↥(Submodule.span ℚ {rat3Vec 0, rat3Vec 1, rat3Vec 2}) = 3 := by
  have htop : Submodule.span ℚ {rat3Vec 0, rat3Vec 1, rat3Vec 2} = ⊤ := by
    rw [eq_top_iff, ← (Pi.basisFun ℚ (Fin 3)).span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩; rw [Pi.basisFun_apply]
    fin_cases i
    · exact Submodule.subset_span (mem_insert _ _)
    · exact Submodule.subset_span (mem_insert_of_mem _ (mem_insert _ _))
    · exact Submodule.subset_span (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _)))
  rw [htop, finrank_top, Module.finrank_fin_fun]

private lemma linearIndependent_rat3Vec_triple (v : Fin 3 → (Fin 3 → ℚ))
    (h0 : v 0 = rat3Vec 0)
    (h12 : (v 1 = rat3Vec 1 ∨ v 1 = rat3Vec 0 + rat3Vec 1) ∧
      (v 2 = rat3Vec 2 ∨ v 2 = rat3Vec 0 + rat3Vec 2 ∨ v 2 = rat3Vec 1 + rat3Vec 2) ∨
      v 1 = rat3Vec 2 ∧ v 2 = rat3Vec 1 + rat3Vec 2) :
    LinearIndependent ℚ v := by
  refine Fintype.linearIndependent_iff.mpr fun g hg k ↦ ?_
  have hc0 : g 0 • v 0 0 + g 1 • v 1 0 + g 2 • v 2 0 = 0 := by
    simpa [Fin.sum_univ_three] using congr_fun hg 0
  have hc1 : g 0 • v 0 1 + g 1 • v 1 1 + g 2 • v 2 1 = 0 := by
    simpa [Fin.sum_univ_three] using congr_fun hg 1
  have hc2 : g 0 • v 0 2 + g 1 • v 1 2 + g 2 • v 2 2 = 0 := by
    simpa [Fin.sum_univ_three] using congr_fun hg 2
  rcases h12 with ⟨h1 | h1, h2 | h2 | h2⟩ | ⟨h1, h2⟩ <;>
    (rw [h0, h1, h2] at hc0 hc1 hc2; simp [rat3Vec] at hc0 hc1 hc2
     fin_cases k <;> dsimp <;> linarith)

private lemma k4_pair_linearIndependent (a b : Fin 6)
    (hcase : a = 0 ∧ b = 1 ∨ a = 0 ∧ b = 2 ∨ a = 1 ∧ b = 2 ∨
      a = 0 ∧ b = 3 ∨ a = 0 ∧ b = 4 ∨ a = 3 ∧ b = 4) :
    LinearIndependent ℚ ![k4Vec a, k4Vec b] := by
  refine Fintype.linearIndependent_iff.mpr fun g hg k ↦ ?_
  have hc0 : g 0 • k4Vec a 0 + g 1 • k4Vec b 0 = 0 := by
    simpa [Fin.sum_univ_two] using congr_fun hg 0
  have hc1 : g 0 • k4Vec a 1 + g 1 • k4Vec b 1 = 0 := by
    simpa [Fin.sum_univ_two] using congr_fun hg 1
  have hc2 : g 0 • k4Vec a 2 + g 1 • k4Vec b 2 = 0 := by
    simpa [Fin.sum_univ_two] using congr_fun hg 2
  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    (simp [k4Vec, rat3Vec] at hc0 hc1 hc2; fin_cases k <;> dsimp <;> linarith)

private lemma k4_indep_of_equiv {S : Set (Fin 6)} {n : ℕ} (e : Fin n ≃ ↥S)
    (hli : LinearIndependent ℚ fun i : Fin n ↦ k4Vec (e i).val) :
    (Polymatroid.ofSubspaces Set.univ Set.finite_univ k4EdgeFamily
      (fun _ _ ↦ inferInstance)).inducedMatroid.Indep S := by
  rw [ofSubspaces_inducedMatroid_indep_iff_exists_linearIndependent Set.finite_univ
    k4EdgeFamily (fun _ _ ↦ inferInstance) (subset_univ _)]
  refine ⟨fun j ↦ k4Vec j.val, fun j ↦ Submodule.subset_span (mem_singleton _), ?_⟩
  rw [← linearIndependent_equiv e]
  exact hli

/-- Realizable `M(K₄)` polymatroid counterexample on `Fin 3 → ℚ` showing that for two non-nested
cyclic flats `F = {0, 1, 2}` and `Z = {0, 3, 4}` (`F ⊈ Z`), `Z \ F = {3, 4}` is not a flat (hence
not a cyclic flat) of `(P.contract F).inducedMatroid`. -/
theorem lemma_4_8_counterexample :
    ∃ (L : Fin 6 → Submodule ℚ (Fin 3 → ℚ))
      (hL : ∀ i ∈ (Set.univ : Set (Fin 6)), FiniteDimensional ℚ (L i)),
      let P := Polymatroid.ofSubspaces Set.univ Set.finite_univ L hL
      ∃ F Z, P.inducedMatroid.IsCyclicFlat F ∧ P.inducedMatroid.IsCyclicFlat Z ∧
        ¬ (P.contract F).inducedMatroid.IsCyclicFlat (Z \ F) := by
  refine ⟨k4EdgeFamily, fun _ _ ↦ inferInstance, ?_⟩
  let hL : ∀ i ∈ (Set.univ : Set (Fin 6)),
      FiniteDimensional ℚ (k4EdgeFamily i) := fun _ _ ↦ inferInstance
  let P := Polymatroid.ofSubspaces Set.univ Set.finite_univ k4EdgeFamily hL
  have hPE : P.E = Set.univ := ofSubspaces_ground _ _ _ _
  let F : Set (Fin 6) := {0, 1, 2}
  let Z : Set (Fin 6) := {0, 3, 4}
  have hsupF : (⨆ i ∈ F, k4EdgeFamily i) = Submodule.span ℚ {rat3Vec 0, rat3Vec 1} := by
    refine le_antisymm (iSup₂_le fun i hi ↦ ?_) ?_
    · rcases hi with rfl | rfl | rfl
      · exact Submodule.span_mono (singleton_subset_iff.mpr (mem_insert _ _))
      · exact Submodule.span_mono (singleton_subset_iff.mpr (mem_insert_of_mem _ (mem_singleton _)))
      · exact span_rat3Vec_add_le
    · rw [Submodule.span_le]
      rintro _ (rfl | rfl)
      · exact Submodule.mem_iSup_of_mem (0 : Fin 6) <|
          Submodule.mem_iSup_of_mem (mem_insert _ _) (Submodule.subset_span (mem_singleton _))
      · exact Submodule.mem_iSup_of_mem (1 : Fin 6) <|
          Submodule.mem_iSup_of_mem (mem_insert_of_mem _ (mem_insert _ _))
            (Submodule.subset_span (mem_singleton _))
  have hrkF : P.rk F = 2 := by
    rw [ofSubspaces_rk_of_subset Set.finite_univ k4EdgeFamily hL (subset_univ _), hsupF]
    exact finrank_span_rat3Vec_pair (by decide)
  have hsupZ : (⨆ i ∈ Z, k4EdgeFamily i) = Submodule.span ℚ {rat3Vec 0, rat3Vec 2} := by
    refine le_antisymm (iSup₂_le fun i hi ↦ ?_) ?_
    · rcases hi with rfl | rfl | rfl
      · exact Submodule.span_mono (singleton_subset_iff.mpr (mem_insert _ _))
      · exact Submodule.span_mono (singleton_subset_iff.mpr (mem_insert_of_mem _ (mem_singleton _)))
      · exact span_rat3Vec_add_le
    · rw [Submodule.span_le]
      rintro _ (rfl | rfl)
      · exact Submodule.mem_iSup_of_mem (0 : Fin 6) <|
          Submodule.mem_iSup_of_mem (mem_insert _ _) (Submodule.subset_span (mem_singleton _))
      · exact Submodule.mem_iSup_of_mem (3 : Fin 6) <|
          Submodule.mem_iSup_of_mem (mem_insert_of_mem _ (mem_insert _ _))
            (Submodule.subset_span (mem_singleton _))
  have hrkZ : P.rk Z = 2 := by
    rw [ofSubspaces_rk_of_subset Set.finite_univ k4EdgeFamily hL (subset_univ _), hsupZ]
    exact finrank_span_rat3Vec_pair (by decide)
  have hrk_univ : P.rk Set.univ = 3 := by
    rw [ofSubspaces_rk_of_subset Set.finite_univ k4EdgeFamily hL Subset.rfl]
    refine le_antisymm ?_ ?_
    · have hle : (⨆ i ∈ (Set.univ : Set (Fin 6)), k4EdgeFamily i) ≤
          Submodule.span ℚ {rat3Vec 0, rat3Vec 1, rat3Vec 2} := by
        refine iSup₂_le fun i _ ↦ ?_
        fin_cases i
        · exact Submodule.span_mono (singleton_subset_iff.mpr (mem_insert _ _))
        · exact Submodule.span_mono
            (singleton_subset_iff.mpr (mem_insert_of_mem _ (mem_insert _ _)))
        · exact span_rat3Vec_add_le.trans (Submodule.span_mono fun x hx ↦ by
            simp only [mem_insert_iff, mem_singleton_iff] at hx ⊢; tauto)
        · exact Submodule.span_mono
            (singleton_subset_iff.mpr (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _))))
        · exact span_rat3Vec_add_le.trans (Submodule.span_mono fun x hx ↦ by
            simp only [mem_insert_iff, mem_singleton_iff] at hx ⊢; tauto)
        · exact span_rat3Vec_add_le.trans (Submodule.span_mono fun x hx ↦ by
            simp only [mem_insert_iff, mem_singleton_iff] at hx ⊢; tauto)
      exact (LinearMap.finrank_le_finrank_of_injective (Submodule.inclusion_injective hle)).trans_eq
        finrank_span_rat3Vec_triple
    · have hge : Submodule.span ℚ {rat3Vec 0, rat3Vec 1, rat3Vec 2} ≤
          ⨆ i ∈ (Set.univ : Set (Fin 6)), k4EdgeFamily i := by
        rw [Submodule.span_le]
        rintro _ (rfl | rfl | rfl)
        · exact Submodule.mem_iSup_of_mem (0 : Fin 6) <|
            Submodule.mem_iSup_of_mem trivial (Submodule.subset_span (mem_singleton _))
        · exact Submodule.mem_iSup_of_mem (1 : Fin 6) <|
            Submodule.mem_iSup_of_mem trivial (Submodule.subset_span (mem_singleton _))
        · exact Submodule.mem_iSup_of_mem (3 : Fin 6) <|
            Submodule.mem_iSup_of_mem trivial (Submodule.subset_span (mem_singleton _))
      exact finrank_span_rat3Vec_triple.symm.trans_le
        (LinearMap.finrank_le_finrank_of_injective (Submodule.inclusion_injective hge))
  have hF_indep_pair : ∀ a b : Fin 6, a ≠ b →
      (a = 0 ∧ b = 1 ∨ a = 0 ∧ b = 2 ∨ a = 1 ∧ b = 2 ∨
       a = 0 ∧ b = 3 ∨ a = 0 ∧ b = 4 ∨ a = 3 ∧ b = 4) →
      P.inducedMatroid.Indep {a, b} := by
    intro a b hab hcase
    let e : Fin 2 ≃ ↥({a, b} : Set (Fin 6)) :=
      { toFun := fun k ↦ if k = 0 then ⟨a, mem_insert _ _⟩
          else ⟨b, mem_insert_of_mem _ (mem_singleton _)⟩
        invFun := fun j ↦ if j.val = a then 0 else 1
        left_inv := fun k ↦ by fin_cases k <;> simp [hab.symm]
        right_inv := fun ⟨j, hj⟩ ↦ by
          rcases mem_insert_iff.mp hj with hja | hjb
          · subst hja; simp
          · rw [mem_singleton_iff] at hjb; subst hjb; simp [hab.symm] }
    refine k4_indep_of_equiv e ?_
    have hfun : (fun i : Fin 2 ↦ k4Vec (e i).val) = ![k4Vec a, k4Vec b] := by
      ext i; fin_cases i <;> rfl
    rw [hfun]
    exact k4_pair_linearIndependent a b hcase
  have hF_circ : P.inducedMatroid.IsCircuit F := by
    rw [Matroid.isCircuit_iff_dep_forall_sdiff_singleton_indep]
    refine ⟨(inducedMatroid_dep_iff P).mpr ⟨by rw [hPE]; exact subset_univ _, F, Subset.rfl, ?_⟩,
      fun x hx ↦ ?_⟩
    · have hc : F.ncard = 3 := by
        rw [show F = ({0, 1, 2} : Set (Fin 6)) from rfl, ncard_insert_of_notMem (by decide),
          ncard_pair (by decide)]
      rw [defect_of_subset (by rw [hPE]; exact subset_univ _), hrkF, hc]; omega
    · rcases hx with rfl | rfl | rfl
      · have hs : F \ {0} = {(1 : Fin 6), 2} := by ext y; fin_cases y <;> simp [F]
        rw [hs]; exact hF_indep_pair 1 2 (by decide) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      · have hs : F \ {1} = {(0 : Fin 6), 2} := by ext y; fin_cases y <;> simp [F]
        rw [hs]; exact hF_indep_pair 0 2 (by decide) (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · have hs : F \ {2} = {(0 : Fin 6), 1} := by ext y; fin_cases y <;> simp [F]
        rw [hs]; exact hF_indep_pair 0 1 (by decide) (Or.inl ⟨rfl, rfl⟩)
  have hZ_circ : P.inducedMatroid.IsCircuit Z := by
    rw [Matroid.isCircuit_iff_dep_forall_sdiff_singleton_indep]
    refine ⟨(inducedMatroid_dep_iff P).mpr ⟨by rw [hPE]; exact subset_univ _, Z, Subset.rfl, ?_⟩,
      fun x hx ↦ ?_⟩
    · have hc : Z.ncard = 3 := by
        rw [show Z = ({0, 3, 4} : Set (Fin 6)) from rfl, ncard_insert_of_notMem (by decide),
          ncard_pair (by decide)]
      rw [defect_of_subset (by rw [hPE]; exact subset_univ _), hrkZ, hc]; omega
    · rcases hx with rfl | rfl | rfl
      · have hs : Z \ {0} = {(3 : Fin 6), 4} := by ext y; fin_cases y <;> simp [Z]
        rw [hs]; exact hF_indep_pair 3 4 (by decide)
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))
      · have hs : Z \ {3} = {(0 : Fin 6), 4} := by ext y; fin_cases y <;> simp [Z]
        rw [hs]; exact hF_indep_pair 0 4 (by decide)
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
      · have hs : Z \ {4} = {(0 : Fin 6), 3} := by ext y; fin_cases y <;> simp [Z]
        rw [hs]; exact hF_indep_pair 0 3 (by decide)
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  have hF_flat : P.inducedMatroid.IsFlat F := by
    rw [Matroid.isFlat_iff_closure_eq]
    refine Subset.antisymm (fun x hx ↦ ?_)
      (P.inducedMatroid.subset_closure _ (by rw [inducedMatroid_ground, hPE]; exact subset_univ _))
    have hnot_mem : ∀ z ∈ ({(3 : Fin 6), 4, 5} : Set (Fin 6)),
        z ∉ P.inducedMatroid.closure F := by
      intro z hz hmem
      have hrk_ins : P.inducedMatroid.rk (insert z F) = P.inducedMatroid.rk F :=
        (Matroid.mem_closure_iff_rk_insert_eq
          (P.inducedMatroid.isRkFinite_set _) (by rw [inducedMatroid_ground, hPE]; trivial)).mp hmem
      have hle2 : P.inducedMatroid.rk F ≤ 2 := (P.inducedMatroid_rk_le_rk _).trans_eq hrkF
      have hz0 : z ≠ 0 := by rcases hz with rfl | rfl | rfl <;> decide
      have hz1 : z ≠ 1 := by rcases hz with rfl | rfl | rfl <;> decide
      let e : Fin 3 ≃ ↥(({0, 1} ∪ {z} : Set (Fin 6))) :=
        { toFun := fun k ↦ match k with
            | 0 => ⟨0, Or.inl (mem_insert _ _)⟩
            | 1 => ⟨1, Or.inl (mem_insert_of_mem _ (mem_singleton _))⟩
            | 2 => ⟨z, Or.inr (mem_singleton _)⟩
          invFun := fun j ↦ if j.val = 0 then 0 else if j.val = 1 then 1 else 2
          left_inv := fun k ↦ by fin_cases k <;> simp [hz0, hz1]
          right_inv := fun ⟨j, hj⟩ ↦ by
            rcases hj with (h0 | h1) | hz'
            · subst h0; rfl
            · rw [mem_singleton_iff] at h1; subst h1; rfl
            · rw [mem_singleton_iff] at hz'; subst hz'; simp [hz0, hz1] }
      have h3_ind : P.inducedMatroid.Indep ({0, 1} ∪ {z}) :=
        k4_indep_of_equiv e (linearIndependent_rat3Vec_triple
          (fun i : Fin 3 ↦ k4Vec (e i).val) rfl
          (Or.inl ⟨Or.inl rfl, by rcases hz with rfl | rfl | rfl <;> simp [e, k4Vec]⟩))
      have hge3 : 3 ≤ P.inducedMatroid.rk (insert z F) := by
        have hc3 : ({0, 1} ∪ {z} : Set (Fin 6)).ncard = 3 := by
          have heq : ({0, 1} ∪ {z} : Set (Fin 6)) = insert z {0, 1} := by
            ext y; simp only [mem_union, mem_insert_iff, mem_singleton_iff]; tauto
          rw [heq, ncard_insert_of_notMem (by simp [hz0, hz1]), ncard_pair (by decide)]
        calc 3 = ({0, 1} ∪ {z} : Set (Fin 6)).ncard := hc3.symm
          _ = P.inducedMatroid.rk ({0, 1} ∪ {z}) := h3_ind.rk_eq_ncard.symm
          _ ≤ P.inducedMatroid.rk (insert z F) := P.inducedMatroid.rk_mono (by
            intro y hy; simp only [F, mem_union, mem_insert_iff, mem_singleton_iff] at hy ⊢; tauto)
      omega
    fin_cases x <;> simp only [F, mem_insert_iff, mem_singleton_iff]
    · trivial
    · trivial
    · trivial
    · exact absurd hx (hnot_mem 3 (mem_insert _ _))
    · exact absurd hx (hnot_mem 4 (mem_insert_of_mem _ (mem_insert _ _)))
    · exact absurd hx (hnot_mem 5 (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _))))
  have hZ_flat : P.inducedMatroid.IsFlat Z := by
    rw [Matroid.isFlat_iff_closure_eq]
    refine Subset.antisymm (fun x hx ↦ ?_)
      (P.inducedMatroid.subset_closure _ (by rw [inducedMatroid_ground, hPE]; exact subset_univ _))
    fin_cases x <;> simp only [Z, mem_insert_iff, mem_singleton_iff]
    · trivial
    · exfalso
      have hrk_ins : P.inducedMatroid.rk (insert (1 : Fin 6) Z) = P.inducedMatroid.rk Z :=
        (Matroid.mem_closure_iff_rk_insert_eq
          (P.inducedMatroid.isRkFinite_set _) (by rw [inducedMatroid_ground, hPE]; trivial)).mp hx
      have hle2 : P.inducedMatroid.rk Z ≤ 2 := (P.inducedMatroid_rk_le_rk _).trans_eq hrkZ
      let e : Fin 3 ≃ ↥(({0, 1, 3} : Set (Fin 6))) :=
        { toFun := fun k ↦ match k with
            | 0 => ⟨0, mem_insert _ _⟩
            | 1 => ⟨1, mem_insert_of_mem _ (mem_insert _ _)⟩
            | 2 => ⟨3, mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _))⟩
          invFun := fun j ↦ if j.val = 0 then 0 else if j.val = 1 then 1 else 2
          left_inv := fun k ↦ by fin_cases k <;> rfl
          right_inv := fun ⟨j, hj⟩ ↦ by rcases hj with rfl | rfl | rfl <;> rfl }
      have h3_ind : P.inducedMatroid.Indep ({0, 1, 3} : Set (Fin 6)) :=
        k4_indep_of_equiv e (linearIndependent_rat3Vec_triple
          (fun i : Fin 3 ↦ k4Vec (e i).val) rfl (Or.inl ⟨Or.inl rfl, Or.inl rfl⟩))
      have hge3 : 3 ≤ P.inducedMatroid.rk (insert (1 : Fin 6) Z) := by
        have hc3 : ({0, 1, 3} : Set (Fin 6)).ncard = 3 := by
          rw [ncard_insert_of_notMem (by decide), ncard_pair (by decide)]
        calc 3 = ({0, 1, 3} : Set (Fin 6)).ncard := hc3.symm
          _ = P.inducedMatroid.rk ({0, 1, 3} : Set (Fin 6)) := h3_ind.rk_eq_ncard.symm
          _ ≤ P.inducedMatroid.rk (insert (1 : Fin 6) Z) := P.inducedMatroid.rk_mono (by
            intro y hy; simp only [Z, mem_insert_iff, mem_singleton_iff] at hy ⊢; tauto)
      omega
    · exfalso
      have hrk_ins : P.inducedMatroid.rk (insert (2 : Fin 6) Z) = P.inducedMatroid.rk Z :=
        (Matroid.mem_closure_iff_rk_insert_eq
          (P.inducedMatroid.isRkFinite_set _) (by rw [inducedMatroid_ground, hPE]; trivial)).mp hx
      have hle2 : P.inducedMatroid.rk Z ≤ 2 := (P.inducedMatroid_rk_le_rk _).trans_eq hrkZ
      let e : Fin 3 ≃ ↥(({0, 2, 3} : Set (Fin 6))) :=
        { toFun := fun k ↦ match k with
            | 0 => ⟨0, mem_insert _ _⟩
            | 1 => ⟨2, mem_insert_of_mem _ (mem_insert _ _)⟩
            | 2 => ⟨3, mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _))⟩
          invFun := fun j ↦ if j.val = 0 then 0 else if j.val = 2 then 1 else 2
          left_inv := fun k ↦ by fin_cases k <;> rfl
          right_inv := fun ⟨j, hj⟩ ↦ by rcases hj with rfl | rfl | rfl <;> rfl }
      have h3_ind : P.inducedMatroid.Indep ({0, 2, 3} : Set (Fin 6)) :=
        k4_indep_of_equiv e (linearIndependent_rat3Vec_triple
          (fun i : Fin 3 ↦ k4Vec (e i).val) rfl (Or.inl ⟨Or.inr rfl, Or.inl rfl⟩))
      have hge3 : 3 ≤ P.inducedMatroid.rk (insert (2 : Fin 6) Z) := by
        have hc3 : ({0, 2, 3} : Set (Fin 6)).ncard = 3 := by
          rw [ncard_insert_of_notMem (by decide), ncard_pair (by decide)]
        calc 3 = ({0, 2, 3} : Set (Fin 6)).ncard := hc3.symm
          _ = P.inducedMatroid.rk ({0, 2, 3} : Set (Fin 6)) := h3_ind.rk_eq_ncard.symm
          _ ≤ P.inducedMatroid.rk (insert (2 : Fin 6) Z) := P.inducedMatroid.rk_mono (by
            intro y hy; simp only [Z, mem_insert_iff, mem_singleton_iff] at hy ⊢; tauto)
      omega
    · trivial
    · trivial
    · exfalso
      have hrk_ins : P.inducedMatroid.rk (insert (5 : Fin 6) Z) = P.inducedMatroid.rk Z :=
        (Matroid.mem_closure_iff_rk_insert_eq
          (P.inducedMatroid.isRkFinite_set _) (by rw [inducedMatroid_ground, hPE]; trivial)).mp hx
      have hle2 : P.inducedMatroid.rk Z ≤ 2 := (P.inducedMatroid_rk_le_rk _).trans_eq hrkZ
      let e : Fin 3 ≃ ↥(({0, 3, 5} : Set (Fin 6))) :=
        { toFun := fun k ↦ match k with
            | 0 => ⟨0, mem_insert _ _⟩
            | 1 => ⟨3, mem_insert_of_mem _ (mem_insert _ _)⟩
            | 2 => ⟨5, mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _))⟩
          invFun := fun j ↦ if j.val = 0 then 0 else if j.val = 3 then 1 else 2
          left_inv := fun k ↦ by fin_cases k <;> rfl
          right_inv := fun ⟨j, hj⟩ ↦ by rcases hj with rfl | rfl | rfl <;> rfl }
      have h3_ind : P.inducedMatroid.Indep ({0, 3, 5} : Set (Fin 6)) :=
        k4_indep_of_equiv e (linearIndependent_rat3Vec_triple
          (fun i : Fin 3 ↦ k4Vec (e i).val) rfl (Or.inr ⟨rfl, rfl⟩))
      have hge3 : 3 ≤ P.inducedMatroid.rk (insert (5 : Fin 6) Z) := by
        have hc3 : ({0, 3, 5} : Set (Fin 6)).ncard = 3 := by
          rw [ncard_insert_of_notMem (by decide), ncard_pair (by decide)]
        calc 3 = ({0, 3, 5} : Set (Fin 6)).ncard := hc3.symm
          _ = P.inducedMatroid.rk ({0, 3, 5} : Set (Fin 6)) := h3_ind.rk_eq_ncard.symm
          _ ≤ P.inducedMatroid.rk (insert (5 : Fin 6) Z) := P.inducedMatroid.rk_mono (by
            intro y hy; simp only [Z, mem_insert_iff, mem_singleton_iff] at hy ⊢; tauto)
      omega
  refine ⟨F, Z, ⟨hF_flat, hF_circ.isCyclic⟩, ⟨hZ_flat, hZ_circ.isCyclic⟩, fun hCF ↦ ?_⟩
  have hZF_eq : Z \ F = {(3 : Fin 6), 4} := by ext x; fin_cases x <;> simp [F, Z]
  have hcl : (P.contract F).inducedMatroid.closure (Z \ F) = Z \ F := hCF.isFlat.closure
  have hrk_all : P.rk (insert (5 : Fin 6) (Z \ F) ∪ F) = 3 := by
    have huniv : insert (5 : Fin 6) (Z \ F) ∪ F = Set.univ := by
      ext x; fin_cases x <;> simp [F, Z]
    rw [huniv, hrk_univ]
  have hrk_con_le : (P.contract F).inducedMatroid.rk (insert (5 : Fin 6) (Z \ F)) ≤ 1 := by
    calc (P.contract F).inducedMatroid.rk (insert (5 : Fin 6) (Z \ F))
      _ ≤ (P.contract F).rk (insert (5 : Fin 6) (Z \ F)) := (P.contract F).inducedMatroid_rk_le_rk _
      _ = P.rk (insert (5 : Fin 6) (Z \ F) ∪ F) - P.rk F := P.contract_rk F _
      _ = 1 := by rw [hrk_all, hrkF]
  have h3_ind_con : (P.contract F).inducedMatroid.Indep {(3 : Fin 6)} := by
    rw [inducedMatroid_indep_iff, contract_ground]
    refine ⟨by rw [hPE, singleton_subset_iff]; simp [F], fun J hJ ↦ ?_⟩
    rcases subset_singleton_iff_eq.mp hJ with rfl | rfl
    · simp
    · rw [P.contract_defect_of_subset (by rw [hPE]; exact subset_univ _)
        (by rw [hPE, singleton_subset_iff]; simp [F]),
        defect_of_subset (by rw [hPE]; exact subset_univ _),
        defect_of_subset (by rw [hPE]; exact subset_univ _), hrkF]
      have hunion3 : ({(3 : Fin 6)} ∪ F : Set (Fin 6)) = {0, 1, 2, 3} := by
        ext x; fin_cases x <;> simp [F]
      have h0_mem : (0 : Fin 6) ∈ ({(3 : Fin 6)} ∪ F : Set (Fin 6)) :=
        Or.inr (mem_insert _ _)
      have h1_mem : (1 : Fin 6) ∈ ({(3 : Fin 6)} ∪ F : Set (Fin 6)) :=
        Or.inr (mem_insert_of_mem _ (mem_insert _ _))
      have h2_mem : (2 : Fin 6) ∈ ({(3 : Fin 6)} ∪ F : Set (Fin 6)) :=
        Or.inr (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _)))
      have h3_mem : (3 : Fin 6) ∈ ({(3 : Fin 6)} ∪ F : Set (Fin 6)) :=
        Or.inl (mem_singleton _)
      have hrk3F : P.rk ({(3 : Fin 6)} ∪ F) = 3 := by
        refine le_antisymm ((P.rk_mono (subset_univ _)).trans_eq hrk_univ) ?_
        calc 3 = P.rk Set.univ := hrk_univ.symm
          _ ≤ P.rk ({(3 : Fin 6)} ∪ F) := by
            rw [ofSubspaces_rk_of_subset Set.finite_univ k4EdgeFamily hL Subset.rfl,
              ofSubspaces_rk_of_subset Set.finite_univ k4EdgeFamily hL (subset_univ _)]
            refine LinearMap.finrank_le_finrank_of_injective (Submodule.inclusion_injective ?_)
            refine iSup₂_le fun i _ ↦ ?_
            fin_cases i
            · exact le_iSup₂_of_le (0 : Fin 6) h0_mem le_rfl
            · exact le_iSup₂_of_le (1 : Fin 6) h1_mem le_rfl
            · exact le_iSup₂_of_le (2 : Fin 6) h2_mem le_rfl
            · exact le_iSup₂_of_le (3 : Fin 6) h3_mem le_rfl
            · refine span_rat3Vec_add_le.trans (Submodule.span_le.mpr fun x hx ↦ ?_)
              rcases hx with rfl | rfl
              · exact Submodule.mem_iSup_of_mem (0 : Fin 6)
                  (Submodule.mem_iSup_of_mem h0_mem (Submodule.subset_span (mem_singleton _)))
              · exact Submodule.mem_iSup_of_mem (3 : Fin 6)
                  (Submodule.mem_iSup_of_mem h3_mem (Submodule.subset_span (mem_singleton _)))
            · refine span_rat3Vec_add_le.trans (Submodule.span_le.mpr fun x hx ↦ ?_)
              rcases hx with rfl | rfl
              · exact Submodule.mem_iSup_of_mem (1 : Fin 6)
                  (Submodule.mem_iSup_of_mem h1_mem (Submodule.subset_span (mem_singleton _)))
              · exact Submodule.mem_iSup_of_mem (3 : Fin 6)
                  (Submodule.mem_iSup_of_mem h3_mem (Submodule.subset_span (mem_singleton _)))
      have hc4 : ({(3 : Fin 6)} ∪ F : Set (Fin 6)).ncard = 4 := by
        rw [hunion3, ncard_insert_of_notMem (by decide), ncard_insert_of_notMem (by decide),
          ncard_pair (by decide)]
      have hc3 : F.ncard = 3 := by
        rw [show F = ({0, 1, 2} : Set (Fin 6)) from rfl, ncard_insert_of_notMem (by decide),
          ncard_pair (by decide)]
      rw [hrk3F, hc4, hc3]; omega
  have hrk_con_ge : 1 ≤ (P.contract F).inducedMatroid.rk (Z \ F) := by
    calc 1 = ({(3 : Fin 6)} : Set (Fin 6)).ncard := (ncard_singleton _).symm
      _ = (P.contract F).inducedMatroid.rk {(3 : Fin 6)} := h3_ind_con.rk_eq_ncard.symm
      _ ≤ (P.contract F).inducedMatroid.rk (Z \ F) :=
        (P.contract F).inducedMatroid.rk_mono
          (by rw [hZF_eq]; exact singleton_subset_iff.mpr (mem_insert _ _))
  have hrk_con_eq : (P.contract F).inducedMatroid.rk (insert (5 : Fin 6) (Z \ F)) =
      (P.contract F).inducedMatroid.rk (Z \ F) :=
    le_antisymm (hrk_con_le.trans hrk_con_ge)
      ((P.contract F).inducedMatroid.rk_mono (subset_insert _ _))
  have h5_mem : (5 : Fin 6) ∈ (P.contract F).inducedMatroid.closure (Z \ F) :=
    (Matroid.mem_closure_iff_rk_insert_eq ((P.contract F).inducedMatroid.isRkFinite_set _)
      (by rw [inducedMatroid_ground, contract_ground, hPE]; simp [F])).mpr hrk_con_eq
  rw [hcl, hZF_eq] at h5_mem
  simp at h5_mem

/-! ### 4. Necessity of Cyclicity and Contraction by the Maximal Cyclic Flat -/

private def rat2Vec (i : Fin 2) : Fin 2 → ℚ := Pi.single i 1

private def nonCyclicFlatFamily : Fin 2 → Submodule ℚ (Fin 2 → ℚ)
  | 0 => ⊤
  | 1 => Submodule.span ℚ {rat2Vec 0}

/-- Realizable polymatroid witness on `Fin 2 → ℚ` for Remark 4.11, exhibiting a non-cyclic flat
`F = {0}` of `P.inducedMatroid` for which `(P.contract F).inducedMatroid ≠ P.inducedMatroid ／ F`. -/
theorem remark_4_11_non_cyclic_flat_witness :
    ∃ (L : Fin 2 → Submodule ℚ (Fin 2 → ℚ))
      (hL : ∀ i ∈ (Set.univ : Set (Fin 2)), FiniteDimensional ℚ (L i)),
      let P := Polymatroid.ofSubspaces Set.univ Set.finite_univ L hL
      ∃ F, P.inducedMatroid.IsFlat F ∧ ¬ P.inducedMatroid.IsCyclic F ∧
        (P.contract F).inducedMatroid ≠ P.inducedMatroid ／ F := by
  refine ⟨nonCyclicFlatFamily, fun _ _ ↦ inferInstance, ?_⟩
  let hL : ∀ i ∈ (Set.univ : Set (Fin 2)),
      FiniteDimensional ℚ (nonCyclicFlatFamily i) := fun _ _ ↦ inferInstance
  let P := Polymatroid.ofSubspaces Set.univ Set.finite_univ nonCyclicFlatFamily hL
  have hPE : P.E = Set.univ := ofSubspaces_ground _ _ _ _
  have hrk0 : P.rk {(0 : Fin 2)} = 2 := by
    rw [ofSubspaces_rk_of_subset Set.finite_univ nonCyclicFlatFamily hL (subset_univ _),
      iSup_singleton]
    change Module.finrank ℚ ↥(⊤ : Submodule ℚ (Fin 2 → ℚ)) = 2
    rw [finrank_top, Module.finrank_fin_fun]
  have hrk1 : P.rk {(1 : Fin 2)} = 1 := by
    rw [ofSubspaces_rk_of_subset Set.finite_univ nonCyclicFlatFamily hL (subset_univ _),
      iSup_singleton]
    exact finrank_span_singleton fun h ↦ by simpa [rat2Vec] using congr_fun h 0
  have hrk_univ : P.rk Set.univ = 2 := by
    rw [ofSubspaces_rk_of_subset Set.finite_univ nonCyclicFlatFamily hL Subset.rfl]
    have htop : (⨆ i ∈ (Set.univ : Set (Fin 2)), nonCyclicFlatFamily i) = ⊤ :=
      le_antisymm le_top (le_iSup₂_of_le (0 : Fin 2) trivial le_rfl)
    rw [htop, finrank_top, Module.finrank_fin_fun]
  have hInd_univ : P.inducedMatroid.Indep Set.univ := by
    rw [inducedMatroid_indep_iff]
    refine ⟨by rw [hPE], fun J _ ↦ ?_⟩
    have huniv2 : (Set.univ : Set (Fin 2)) = {0, 1} := by ext x; fin_cases x <;> simp
    have hJsub : J ⊆ {(0 : Fin 2), 1} := huniv2 ▸ subset_univ J
    rcases subset_insert_iff.mp hJsub with hJ1 | hJ1
    · rcases subset_singleton_iff_eq.mp hJ1 with rfl | rfl
      · simp
      · rw [defect_of_subset (by rw [hPE]; exact subset_univ _), hrk1, ncard_singleton]; omega
    · have hJeq : J = {(0 : Fin 2), 1} ∨ J = {0} := by
        rcases subset_singleton_iff_eq.mp hJ1.2 with h | h
        · right; ext x; simp only [mem_singleton_iff]; constructor
          · intro hx; by_contra hx0; have : x ∈ J \ {0} := ⟨hx, hx0⟩; rw [h] at this; exact this
          · rintro rfl; exact hJ1.1
        · left; ext x; simp only [mem_insert_iff, mem_singleton_iff]; constructor
          · intro hx; by_cases hx0 : x = 0; · exact Or.inl hx0
            · have : x ∈ J \ {0} := ⟨hx, hx0⟩
              rw [h] at this; exact Or.inr (mem_singleton_iff.mp this)
          · rintro (rfl | rfl)
            · exact hJ1.1
            · have : (1 : Fin 2) ∈ J \ {0} := h ▸ mem_singleton 1; exact this.1
      rcases hJeq with rfl | rfl
      · rw [← huniv2, defect_of_subset (by rw [hPE]), hrk_univ, ncard_univ, Nat.card_fin]; omega
      · rw [defect_of_subset (by rw [hPE]; exact subset_univ _), hrk0, ncard_singleton]; omega
  refine ⟨{(0 : Fin 2)}, ?_, ?_, fun hEq ↦ ?_⟩
  · rw [Matroid.isFlat_iff_closure_eq]
    refine Subset.antisymm (fun x hx ↦ ?_)
      (P.inducedMatroid.subset_closure _ (by rw [inducedMatroid_ground, hPE]; exact subset_univ _))
    fin_cases x
    · exact mem_singleton 0
    · exfalso
      have hrk_ins : P.inducedMatroid.rk (insert (1 : Fin 2) {(0 : Fin 2)}) =
          P.inducedMatroid.rk {(0 : Fin 2)} :=
        (Matroid.mem_closure_iff_rk_insert_eq
          (P.inducedMatroid.isRkFinite_set _) (by rw [inducedMatroid_ground, hPE]; trivial)).mp hx
      have h1 : P.inducedMatroid.rk {(0 : Fin 2)} = 1 :=
        (hInd_univ.subset (subset_univ _)).rk_eq_ncard.trans (ncard_singleton _)
      have huniv2 : insert (1 : Fin 2) {(0 : Fin 2)} = Set.univ := by ext y; fin_cases y <;> simp
      have h2 : P.inducedMatroid.rk (insert (1 : Fin 2) {(0 : Fin 2)}) = 2 := by
        rw [huniv2]; exact hInd_univ.rk_eq_ncard.trans (by rw [ncard_univ, Nat.card_fin])
      omega
  · intro hCyc
    obtain ⟨C, hC, hC0, _⟩ :=
      Matroid.mem_cyclicCore_iff.mp (hCyc.cyclicCore_eq.symm ▸ mem_singleton (0 : Fin 2))
    exact hC.not_indep (hInd_univ.subset (hC0.trans (subset_univ _)))
  · have hrk_con1 : (P.contract {(0 : Fin 2)}).inducedMatroid.rk {(1 : Fin 2)} = 0 := by
      apply Nat.eq_zero_of_le_zero
      calc (P.contract {(0 : Fin 2)}).inducedMatroid.rk {(1 : Fin 2)}
        _ ≤ (P.contract {(0 : Fin 2)}).rk {(1 : Fin 2)} :=
          (P.contract {(0 : Fin 2)}).inducedMatroid_rk_le_rk _
        _ = P.rk ({(1 : Fin 2)} ∪ {0}) - P.rk {(0 : Fin 2)} := P.contract_rk _ _
        _ = 0 := by
          have huniv2 : ({(1 : Fin 2)} ∪ {0} : Set (Fin 2)) = Set.univ := by
            ext x; fin_cases x <;> simp
          rw [huniv2, hrk_univ, hrk0]
    have hrk_mat1 : (P.inducedMatroid ／ {(0 : Fin 2)}).rk {(1 : Fin 2)} = 1 := by
      have hadd := P.inducedMatroid.contract_rk_add_rk
        (P.inducedMatroid.isRkFinite_set {(0 : Fin 2)})
        (P.inducedMatroid.isRkFinite_set {(1 : Fin 2)})
      have huniv2 : ({(1 : Fin 2)} ∪ {0} : Set (Fin 2)) = Set.univ := by
        ext x; fin_cases x <;> simp
      have h1 : P.inducedMatroid.rk {(0 : Fin 2)} = 1 :=
        (hInd_univ.subset (subset_univ _)).rk_eq_ncard.trans (ncard_singleton _)
      have h2 : P.inducedMatroid.rk ({(1 : Fin 2)} ∪ {0}) = 2 := by
        rw [huniv2]; exact hInd_univ.rk_eq_ncard.trans (by rw [ncard_univ, Nat.card_fin])
      omega
    have hrk_eq := congr_arg (fun M : Matroid (Fin 2) ↦ M.rk {(1 : Fin 2)}) hEq
    rw [hrk_con1, hrk_mat1] at hrk_eq
    exact absurd hrk_eq (by decide)

/-- Contracting any polymatroid `P` by the maximal cyclic flat
`E' = P.inducedMatroid.cyclicCore P.E` commutes with `inducedMatroid` and yields an independent
polymatroid. -/
theorem IsCyclicFlat.contract_restrict_cyclicCore (P : Polymatroid α) :
    let E' := P.inducedMatroid.cyclicCore P.E
    P.inducedMatroid.IsCyclicFlat E' ∧
      (P.contract E').inducedMatroid = P.inducedMatroid ／ E' ∧
      IsIndep (P.contract E') := by
  intro E'
  have hE'_cf : P.inducedMatroid.IsCyclicFlat E' :=
    ⟨(inducedMatroid_ground P ▸ P.inducedMatroid.ground_isFlat).cyclicCore,
      P.inducedMatroid.isCyclic_cyclicCore P.E⟩
  refine ⟨hE'_cf, IsCyclicFlat.contract_inducedMatroid hE'_cf, ?_⟩
  rw [isIndep_iff_forall_defect_nonneg, contract_ground]
  intro J hJ
  rw [IsCyclicFlat.contract_defect_eq_defect_union hE'_cf hJ]
  have hmax : Maximal P.inducedMatroid.IsCyclic (P.inducedMatroid.cyclicCore P.E) :=
    ⟨P.inducedMatroid.isCyclic_cyclicCore P.E,
      fun K hK _ ↦ hK.cyclicCore_eq ▸
        P.inducedMatroid.cyclicCore_mono (inducedMatroid_ground P ▸ hK.subset_ground)⟩
  have hmin : IsMinimalDefectSet P (P.inducedMatroid.cyclicCore P.E) :=
    ((maxEssential_tfae P (P.inducedMatroid.cyclicCore P.E)).out 2 3).mp hmax
  have hle := hmin.defect_le (union_subset (hJ.trans sdiff_subset)
    (inducedMatroid_ground P ▸ P.inducedMatroid.cyclicCore_subset_ground P.E))
  change P.defect E' ≤ P.defect (J ∪ E') at hle
  omega

/-- The induced matroid of `P.contract (P.inducedMatroid.cyclicCore P.E)` is the free matroid
`Matroid.freeOn (P.E \ P.inducedMatroid.cyclicCore P.E)`. -/
theorem inducedMatroid_contract_cyclicCore_eq_freeOn (P : Polymatroid α) :
    (P.contract (P.inducedMatroid.cyclicCore P.E)).inducedMatroid =
      Matroid.freeOn (P.E \ P.inducedMatroid.cyclicCore P.E) := by
  have hInd : IsIndep (P.contract (P.inducedMatroid.cyclicCore P.E)) :=
    (IsCyclicFlat.contract_restrict_cyclicCore P).2.2
  refine Matroid.ext_indep (by simp) fun I hI ↦ ?_
  rw [inducedMatroid_ground, contract_ground] at hI
  rw [← isIndepSet_iff_inducedMatroid_indep, Matroid.freeOn_indep_iff]
  exact ⟨fun _ ↦ hI, fun h ↦ hInd.isIndepSet_of_subset (by rwa [contract_ground])⟩

end Section4_2

end

end Papers.arxiv_2509_02963
