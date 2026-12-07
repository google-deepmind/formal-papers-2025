module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim L. Alderson, "When Arcs Extend
   Uniquely: A Higher-Dimensional Generalization of Barlotti's Result", arXiv:2511.06193,
   https://arxiv.org/abs/2511.06193, DOI: https://doi.org/10.1007/s10623-026-01807-z. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Design.ProjectiveArc.Basic
public import PaperLib.InformationTheory.Coding.SingletonBound
public import Mathlib.FieldTheory.Finite.GaloisField

import Papers.arxiv_2511_06193.HigherDimExtension
import Papers.arxiv_2511_06193.PlanarAndLongArcs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import TauCeti.InformationTheory.Coding.GeneratorParityCheck

/-!
# Linear-Code Interpretation of Higher-Dimensional Barlotti Arc Bounds

Formalizes "Interpretation in Terms of Linear Codes" (lines 198–260) of Tim L. Alderson, *"When
Arcs Extend Uniquely: A Higher-Dimensional Generalization of Barlotti's Result"*
(`arXiv:2511.06193v1`), under standard Lean axioms:
* `Papers.arxiv_2511_06193.IsNondegenerateCode`, `Papers.arxiv_2511_06193.IsLinearCodeOf`,
  `Papers.arxiv_2511_06193.IsProjectiveCodeMultiset`,
  `Papers.arxiv_2511_06193.IsProjectivePointMultiset`: Definition 1 and code/arc bridges.
* `Papers.arxiv_2511_06193.dualMinDist_toLinearCode_eq_sInf`,
  `Papers.arxiv_2511_06193.singletonDefect`, `Papers.arxiv_2511_06193.IsAMDSCode`,
  `Papers.arxiv_2511_06193.IsAMDSMultiset`: Equation (2), Singleton defect, `MDS`, and `A^sMDS`.
* `Papers.arxiv_2511_06193.cor_long_is_projective_multiset`,
  `Papers.arxiv_2511_06193.cor_long_is_projective_code`,
  `Papers.arxiv_2511_06193.cor_length_maximal_bound_code`,
  `Papers.arxiv_2511_06193.cor_length_maximal_bound_multiset`,
  `Papers.arxiv_2511_06193.cor_unique_extension_amds_multiset`,
  `Papers.arxiv_2511_06193.cor_unique_extension_amds_code`: Corollaries 2–4 and witnesses.
-/

public section
namespace Papers.arxiv_2511_06193
open scoped LinearAlgebra.Projectivization
open Function Matrix Projectivization PaperLib.Projectivization TauCeti

private lemma le_hammingMinDist_linear {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]
    {C : LinearCode F ι} (hC : C ≠ ⊥) {d : ℕ} :
    d ≤ (C : Set (ι → F)).hammingMinDist ↔ ∀ x ∈ C, x ≠ 0 → d ≤ hammingNorm x := by
  simpa using Set.le_hammingMinDist_iff_hammingNorm (E := C.toAddSubgroup)
    (fun h ↦ hC (Submodule.toAddSubgroup_injective h)) (d := d)
private lemma exists_hammingNorm_linear {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]
    {C : LinearCode F ι} (hC : C ≠ ⊥) :
    ∃ x ∈ C, x ≠ 0 ∧ hammingNorm x = (C : Set (ι → F)).hammingMinDist := by
  simpa using Set.exists_hammingNorm_eq_hammingMinDist (E := C.toAddSubgroup)
    (fun h ↦ hC (Submodule.toAddSubgroup_injective h))

/-! ### Non-degenerate `[n, k, d]_q` linear codes and Euclidean dual parameters -/
/-- A linear code `C : LinearCode F ι` is *non-degenerate* if no coordinate vanishes on `C`. -/
def IsNondegenerateCode {F ι : Type*} [DivisionRing F] (C : LinearCode F ι) : Prop :=
  ∀ i : ι, ∃ x ∈ C, x i ≠ 0
@[simp, grind =] theorem isNondegenerateCode_iff {F ι : Type*} [DivisionRing F]
    {C : LinearCode F ι} : IsNondegenerateCode C ↔ ∀ i : ι, ∃ x ∈ C, x i ≠ 0 := by rfl
theorem IsNondegenerateCode.reindex {F ι κ : Type*} [Field F] {C : LinearCode F ι}
    (hC : IsNondegenerateCode C) (e : κ ≃ ι) : IsNondegenerateCode (TauCeti.reindex C e) := by
  rw [isNondegenerateCode_iff] at hC ⊢; exact fun j ↦ let ⟨x, hx, hxj⟩ := hC (e j)
    ⟨x ∘ e, TauCeti.mem_reindex.mpr ⟨x, hx, fun _ ↦ rfl⟩, hxj⟩

section LinearCodeParameters
variable {F : Type*} [Field F] [DecidableEq F] {n k d : ℕ}
/-- `IsLinearCodeOf C k d` records a nonzero `[n, k, d]_q` code `C : LinearCode F (Fin n)`. -/
def IsLinearCodeOf (C : LinearCode F (Fin n)) (k d : ℕ) : Prop :=
  C ≠ ⊥ ∧ Module.finrank F C = k ∧ (C : Set (Fin n → F)).hammingMinDist = d
@[simp, grind =] theorem isLinearCodeOf_iff {C : LinearCode F (Fin n)} : IsLinearCodeOf C k d ↔
    C ≠ ⊥ ∧ Module.finrank F C = k ∧ (C : Set (Fin n → F)).hammingMinDist = d := by rfl
private lemma isLinearCodeOf_bounds {C : LinearCode F (Fin n)} (hC : IsLinearCodeOf C k d) :
    1 ≤ k ∧ k ≤ n ∧ 1 ≤ d ∧ d ≤ n := by
  obtain ⟨hne, hfk, hdist⟩ := isLinearCodeOf_iff.mp hC
  obtain ⟨x, -, hx0, hwt⟩ := exists_hammingNorm_linear hne
  exact ⟨hfk ▸ Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hne),
    hfk ▸ by simpa [Module.finrank_fin_fun] using C.finrank_le,
    hdist ▸ hwt ▸ Nat.succ_le_of_lt (hammingNorm_pos_iff.mpr hx0),
    hdist ▸ by simpa using Set.hammingMinDist_le_card (C := (C : Set (Fin n → F)))⟩
/-- The Euclidean dual `C.euclideanDual` of an `[n, k, d]_q` linear code has dimension `n - k`. -/
theorem IsLinearCodeOf.finrank_euclideanDual {C : LinearCode F (Fin n)}
    (hC : IsLinearCodeOf C k d) : Module.finrank F C.euclideanDual = n - k := by
  have h := Submodule.finrank_add_finrank_euclideanDual C
  rw [(isLinearCodeOf_iff.mp hC).2.1, Fintype.card_fin] at h; omega
/-- When `k < n`, `C.euclideanDual` is an `[n, n - k, d^\perp]_q` linear code. -/
theorem IsLinearCodeOf.isLinearCodeOf_euclideanDual {C : LinearCode F (Fin n)}
    (hC : IsLinearCodeOf C k d) (hkn : k < n) :
    IsLinearCodeOf C.euclideanDual (n - k) (C.euclideanDual : Set (Fin n → F)).hammingMinDist := by
  rw [isLinearCodeOf_iff]; have hfd := hC.finrank_euclideanDual
  exact ⟨fun hbot ↦ by rw [hbot, finrank_bot] at hfd; omega, hfd, rfl⟩
end LinearCodeParameters

/-! ### Definition 1: Projective `[n, k, d]_q` multisets and linear-code correspondence -/
section ProjectiveMultisetCorrespondence
variable {F : Type*} [Field F] {k n d : ℕ} [Fintype (ℙ F (Fin k → F))]
/-- **Definition 1 ("projective `[n, k, d]_q` system")**: a multiset `G` in `PG(k - 1, q)` of
size `n` (`1 ≤ d ≤ n`) whose maximum hyperplane multiplicity equals `n - d`. -/
def IsProjectiveCodeMultiset (G : PointMultiset F (Fin k → F)) (n d : ℕ) : Prop :=
  1 ≤ d ∧ d ≤ n ∧ G.card = n ∧
    (∀ H, IsProjectiveHyperplane H → G.evalSubspace H.submodule ≤ n - d) ∧
    ∃ H, IsProjectiveHyperplane H ∧ G.evalSubspace H.submodule = n - d
@[simp, grind =] theorem isProjectiveCodeMultiset_iff {G : PointMultiset F (Fin k → F)} :
    IsProjectiveCodeMultiset G n d ↔ 1 ≤ d ∧ d ≤ n ∧ G.card = n ∧
      (∀ H, IsProjectiveHyperplane H → G.evalSubspace H.submodule ≤ n - d) ∧
      ∃ H, IsProjectiveHyperplane H ∧ G.evalSubspace H.submodule = n - d := by rfl
/-- Equivalence of Definition 1 with `n - d = max { |G ∩ H| | H hyperplane in PG(k - 1, q) }`. -/
theorem isProjectiveCodeMultiset_iff_sSup (hk : 1 ≤ k) (hd1 : 1 ≤ d) (hdn : d ≤ n)
    {G : PointMultiset F (Fin k → F)} (hcard : G.card = n) : IsProjectiveCodeMultiset G n d ↔
      sSup {m : ℕ | ∃ H, IsProjectiveHyperplane H ∧ G.evalSubspace H.submodule = m} = n - d := by
  obtain ⟨W, -, hW⟩ := exists_submodule_le_finrank_eq (U := (⊥ : Submodule F (Fin k → F)))
    (d := k - 1) (by simp) (by rw [Module.finrank_fin_fun]; omega)
  let S := {m : ℕ | ∃ H, IsProjectiveHyperplane H ∧ G.evalSubspace H.submodule = m}
  have hne : S.Nonempty := ⟨_, W.projectivization, by
    rw [isProjectiveHyperplane_iff, Subspace.submodule.apply_symm_apply, Module.finrank_fin_fun]
    omega, rfl⟩
  have hbdd : BddAbove S := ⟨G.card, by rintro _ ⟨H, -, rfl⟩; exact G.evalSubspace_le_card _⟩
  rw [isProjectiveCodeMultiset_iff]
  refine ⟨fun ⟨_, _, _, hle, H, hH, hHeq⟩ ↦ le_antisymm
      (csSup_le hne (by rintro _ ⟨H', hH', rfl⟩; exact hle H' hH')) (le_csSup hbdd ⟨H, hH, hHeq⟩),
    fun hsup ↦ ⟨hd1, hdn, hcard, fun H hH ↦ hsup ▸ le_csSup hbdd ⟨H, hH, rfl⟩,
      let ⟨H, hH, hHeq⟩ := Nat.sSup_mem hne hbdd; ⟨H, hH, hHeq.trans hsup⟩⟩⟩
/-- Every projective `[n, k, d]_q` multiset spans the ambient space (`G.IsSpanning`). -/
theorem IsProjectiveCodeMultiset.isSpanning {G : PointMultiset F (Fin k → F)}
    (hG : IsProjectiveCodeMultiset G n d) : G.IsSpanning := by
  obtain ⟨_, _, _, hle, -⟩ := isProjectiveCodeMultiset_iff.mp hG
  rw [PointMultiset.isSpanning_iff]; intro W hW
  have hWle := hle W.projectivization
    (by rwa [isProjectiveHyperplane_iff, Subspace.submodule.apply_symm_apply])
  rw [Subspace.submodule.apply_symm_apply] at hWle; omega
/-- Forward correspondence on `G.Coord` (`1 ≤ k`): `G.toLinearCode` has parameters `[n, k, d]_q`. -/
theorem IsProjectiveCodeMultiset.toLinearCode_props [DecidableEq F] (hk : 1 ≤ k)
    {G : PointMultiset F (Fin k → F)} (hG : IsProjectiveCodeMultiset G n d) :
    IsNondegenerateCode G.toLinearCode ∧ G.toLinearCode ≠ ⊥ ∧ Module.finrank F G.toLinearCode = k ∧
      (G.toLinearCode : Set (G.Coord → F)).hammingMinDist = d := by
  have hspan := hG.isSpanning
  obtain ⟨_, _, hcard, hle, H, hH, hHeq⟩ := isProjectiveCodeMultiset_iff.mp hG
  have hfin : Module.finrank F G.toLinearCode = k := G.finrank_toLinearCode hspan
  have hne_bot : G.toLinearCode ≠ ⊥ := fun hb ↦ by rw [hb, finrank_bot] at hfin; omega
  refine ⟨isNondegenerateCode_iff.mpr G.exists_apply_ne_zero_of_coord, hne_bot, hfin, le_antisymm
    (by obtain ⟨a, ha0, haH⟩ := exists_orthHyperplane_eq
          (by simpa [Module.finrank_fin_fun] using isProjectiveHyperplane_iff.mp hH)
        have hwt : hammingNorm (G.evalLinearMap a) = d := by
          rw [G.hammingNorm_evalLinearMap a, haH, hcard, hHeq]; omega
        exact hwt ▸ Set.hammingMinDist_le_hammingNorm G.toLinearCode.zero_mem ⟨a, rfl⟩ fun h0 ↦
          ha0 (G.isSpanning_iff_injective_evalLinearMap.mp hspan (by simpa using h0)))
    (by rw [le_hammingMinDist_linear hne_bot, G.forall_le_hammingNorm_toLinearCode_iff hspan d]
        intro W hW; have hWle := hle W.projectivization (by
          rwa [isProjectiveHyperplane_iff, Subspace.submodule.apply_symm_apply,
            Module.finrank_fin_fun])
        rw [Subspace.submodule.apply_symm_apply] at hWle; omega)⟩
/-- Forward correspondence on `Fin n`: reindexing `G.toFinLinearCode` gives `[n, k, d]_q`. -/
theorem IsProjectiveCodeMultiset.isLinearCodeOf_reindex_toFinLinearCode [DecidableEq F]
    (hk : 1 ≤ k) {G : PointMultiset F (Fin k → F)} (hG : IsProjectiveCodeMultiset G n d)
    (e : Fin n ≃ Fin G.card) : IsNondegenerateCode (TauCeti.reindex G.toFinLinearCode e) ∧
      IsLinearCodeOf (TauCeti.reindex G.toFinLinearCode e) k d := by
  obtain ⟨hnd, -, hfin, hdist⟩ := hG.toLinearCode_props hk
  have hfin_re : Module.finrank F (TauCeti.reindex G.toFinLinearCode e) = k := by
    rw [finrank_reindex, PointMultiset.toFinLinearCode_def, finrank_reindex, hfin]
  exact ⟨PointMultiset.toFinLinearCode_def G ▸
      (hnd.reindex (Fintype.equivFinOfCardEq G.card_coord).symm).reindex e,
    isLinearCodeOf_iff.mpr ⟨fun hb ↦ by rw [hb, finrank_bot] at hfin_re; omega, hfin_re, by
      rw [hammingMinDist_reindex, PointMultiset.toFinLinearCode_def, hammingMinDist_reindex,
        hdist]⟩⟩
private lemma isMonomialEquivalent_generatedBy_toLinearCode {m : ℕ}
    {M : Matrix (Fin k) (Fin m) F} (hcol : ∀ j : Fin m, M.col j ≠ 0) :
    IsMonomialEquivalent M.generatedBy (multisetOfCols M).toLinearCode ∧
      (multisetOfCols M).card = m := by
  classical
  set G := multisetOfCols M
  let fiber : ℙ F (Fin k → F) → Finset (Fin m) := fun P ↦
    Finset.univ.filter fun j ↦ ∃ h : M.col j ≠ 0, Projectivization.mk F (M.col j) h = P
  let ef : ∀ P, fiber P ≃ Fin (G P) := fun P ↦
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; rfl)
  let σ : Fin m ≃ G.Coord :=
    { toFun := fun j ↦ ⟨Projectivization.mk F (M.col j) (hcol j), ef _ ⟨j, by simp [fiber, hcol j]⟩⟩
      invFun := fun x ↦ ((ef x.1).symm x.2).1, left_inv := fun _ ↦ by simp
      right_inv := fun ⟨P, idx⟩ ↦ by
        set j : Fin m := ((ef P).symm idx).1
        obtain ⟨_, hmk⟩ := (Finset.mem_filter.mp ((ef P).symm idx).2).2
        exact (fun (Q : ℙ F (Fin k → F)) (h : Q = P) (hm : j ∈ fiber Q) ↦
          show (⟨Q, ef Q ⟨j, hm⟩⟩ : G.Coord) = ⟨P, idx⟩ by subst h; simp [j]) _ hmk _ }
  choose u hu using fun j : Fin m ↦ Projectivization.exists_smul_eq_mk_rep F (M.col j) (hcol j)
  have hmon_apply : ∀ a : Fin k → F, monomialEquiv u σ (a ᵥ* M) = G.evalLinearMap a := fun a ↦ by
    ext x; obtain ⟨j, rfl⟩ := σ.surjective x
    rw [monomialEquiv_apply, Equiv.symm_apply_apply, PointMultiset.evalLinearMap_apply]
    have huj : (u j : F) • M.col j = (σ j).1.rep := hu j; rw [← huj]
    change (u j : F) * (a ⬝ᵥ M.col j) = a ⬝ᵥ ((u j : F) • M.col j)
    rw [dotProduct_smul, smul_eq_mul]
  exact ⟨isMonomialEquivalent_iff.mpr ⟨u, σ, Submodule.ext fun w ↦ by
      rw [Submodule.mem_map, PointMultiset.mem_toLinearCode]; simp_rw [Matrix.mem_generatedBy_iff]
      exact ⟨by rintro ⟨_, ⟨a, rfl⟩, rfl⟩; exact ⟨a, (hmon_apply a).symm⟩,
        by rintro ⟨a, rfl⟩; exact ⟨a ᵥ* M, ⟨a, rfl⟩, hmon_apply a⟩⟩⟩,
    by rw [← G.card_coord, ← Fintype.card_congr σ, Fintype.card_fin]⟩
omit [Fintype (ℙ F (Fin k → F))] in
private lemma col_ne_zero_of_isNondegenerateCode {m : ℕ} {C : LinearCode F (Fin m)}
    (hnd : IsNondegenerateCode C) {M : Matrix (Fin k) (Fin m) F} (hM : M.generatedBy = C)
    (j : Fin m) : M.col j ≠ 0 := fun hj0 ↦ by
  obtain ⟨c, hc, hcj⟩ := isNondegenerateCode_iff.mp hnd j
  obtain ⟨a, rfl⟩ := Matrix.mem_generatedBy_iff.mp (hM.symm ▸ hc)
  exact hcj (by change a ⬝ᵥ M.col j = 0; rw [hj0, dotProduct_zero])
/-- Converse correspondence for any generator matrix `M` of a non-degenerate `[n, k, d]_q` code. -/
theorem isProjectiveCodeMultiset_multisetOfCols_of_isGeneratorMatrix [DecidableEq F]
    {C : LinearCode F (Fin n)} (hnd : IsNondegenerateCode C) (hC : IsLinearCodeOf C k d)
    {M : Matrix (Fin k) (Fin n) F} (hM : C.IsGeneratorMatrix M) :
    IsProjectiveCodeMultiset (multisetOfCols M) n d ∧
      IsMonomialEquivalent C (multisetOfCols M).toLinearCode := by
  obtain ⟨_, hfk, hCdist⟩ := isLinearCodeOf_iff.mp hC
  obtain ⟨_, _, hd1, hdn⟩ := isLinearCodeOf_bounds hC
  have hMgen : M.generatedBy = C := (LinearCode.isGeneratorMatrix_def C M).mp hM
  obtain ⟨hmon₀, hcard⟩ := isMonomialEquivalent_generatedBy_toLinearCode
    (col_ne_zero_of_isNondegenerateCode hnd hMgen)
  have hmon : IsMonomialEquivalent C (multisetOfCols M).toLinearCode := hMgen ▸ hmon₀
  set G := multisetOfCols M
  have hspan : G.IsSpanning := G.isSpanning_iff_injective_evalLinearMap.mpr <| by
    have hrn := G.evalLinearMap.finrank_range_add_finrank_ker
    rw [← PointMultiset.toLinearCode_def, ← hmon.finrank_eq, hfk, Module.finrank_fin_fun] at hrn
    exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))
  have hdist : (G.toLinearCode : Set (G.Coord → F)).hammingMinDist = d :=
    hmon.hammingMinDist_eq.symm.trans hCdist
  have hG_ne_bot : G.toLinearCode ≠ ⊥ := fun hb ↦ by
    have h := hmon.finrank_eq; rw [hfk, hb, finrank_bot] at h; omega
  have hall := (G.forall_le_hammingNorm_toLinearCode_iff hspan d).mp
    ((le_hammingMinDist_linear hG_ne_bot).mp (le_of_eq hdist.symm))
  obtain ⟨w, ⟨a, rfl⟩, hw0, hwwt⟩ := exists_hammingNorm_linear hG_ne_bot
  refine ⟨isProjectiveCodeMultiset_iff.mpr ⟨hd1, hdn, hcard, fun H hH ↦ ?_,
    ⟨(orthHyperplane a).projectivization, ?_, ?_⟩⟩, hmon⟩
  · have := hall H.submodule
      (by simpa [Module.finrank_fin_fun] using isProjectiveHyperplane_iff.mp hH)
    omega
  · rw [isProjectiveHyperplane_iff, Subspace.submodule.apply_symm_apply, Module.finrank_fin_fun]
    exact finrank_orthHyperplane_add_one (fun h0 ↦ hw0 (by simp [h0]))
  · rw [Subspace.submodule.apply_symm_apply]
    have hadd := G.hammingNorm_evalLinearMap_add a; rw [hwwt, hdist, hcard] at hadd; omega
/-- Every non-degenerate `[n, k, d]_q` code admits a full-rank generator matrix with projective
`[n, k, d]_q` column multiset monomially equivalent to `C`. -/
theorem exists_generatorMatrix_isProjectiveCodeMultiset [DecidableEq F] {C : LinearCode F (Fin n)}
    (hnd : IsNondegenerateCode C) (hC : IsLinearCodeOf C k d) :
    ∃ M : Matrix (Fin k) (Fin n) F, C.IsGeneratorMatrix M ∧ LinearIndependent F M.row ∧
      IsProjectiveCodeMultiset (multisetOfCols M) n d ∧
      IsMonomialEquivalent C (multisetOfCols M).toLinearCode := by
  let b := Module.finBasisOfFinrankEq F C (isLinearCodeOf_iff.mp hC).2.1
  have hM := LinearCode.isGeneratorMatrix_of_basis b
  obtain ⟨hproj, hmon⟩ := isProjectiveCodeMultiset_multisetOfCols_of_isGeneratorMatrix hnd hC hM
  exact ⟨_, hM, LinearCode.linearIndependent_row_of_basis b, hproj, hmon⟩
end ProjectiveMultisetCorrespondence

/-- A point multiset `G` is *projective* if all point multiplicities are at most `1`. -/
def IsProjectivePointMultiset {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    [Fintype (ℙ F V)] (G : PointMultiset F V) : Prop := G.maxMult ≤ 1
@[simp, grind =] theorem isProjectivePointMultiset_iff {F V : Type*} [DivisionRing F]
    [AddCommGroup V] [Module F V] [Fintype (ℙ F V)] {G : PointMultiset F V} :
    IsProjectivePointMultiset G ↔ G.maxMult ≤ 1 := by rfl
theorem isProjectivePointMultiset_iff_exists_set {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] [Fintype (ℙ F V)] {G : PointMultiset F V} :
    IsProjectivePointMultiset G ↔ ∃ K : Set (ℙ F V), G = pointMultisetOfSet K := by
  rw [isProjectivePointMultiset_iff, eq_pointMultisetOfSet_iff_maxMult_le_one]

/-! ### Equation (2): Dual minimum distance from minimal dependent circuits -/
section DualMinDist
variable {F : Type*} [Field F] {k : ℕ}
private noncomputable abbrev coordSpan {G : PointMultiset F (Fin k → F)} (Q : Finset G.Coord) :
    Submodule F (Fin k → F) := Submodule.span F ((fun x : G.Coord ↦ x.1.rep) '' (Q : Set G.Coord))
private lemma coordSpan_eq_span_range {G : PointMultiset F (Fin k → F)} (S : Finset G.Coord) :
    coordSpan S = Submodule.span F (Set.range fun x : S ↦ x.1.1.rep) := by
  rw [coordSpan]; congr 1; ext; simp
private lemma finrank_coordSpan_le_card {G : PointMultiset F (Fin k → F)} (S : Finset G.Coord) :
    Module.finrank F (coordSpan S) ≤ S.card := by
  classical
  rw [coordSpan_eq_span_range]; exact (finrank_span_le_card _).trans (by
    simpa using Finset.card_image_le (s := S.attach) (f := fun x : S ↦ x.1.1.rep))
private lemma isParityCheckMatrix_euclideanDual_toLinearCode [Fintype (ℙ F (Fin k → F))]
    (G : PointMultiset F (Fin k → F)) : LinearCode.IsParityCheckMatrix G.toLinearCode.euclideanDual
      (Matrix.of fun (i : Fin k) (x : G.Coord) ↦ x.1.rep i) := by
  rw [← LinearCode.isGeneratorMatrix_iff_isParityCheckMatrix_euclideanDual,
    LinearCode.isGeneratorMatrix_def]; ext w
  rw [Matrix.mem_generatedBy_iff, PointMultiset.mem_toLinearCode]
  exact exists_congr fun a ↦ by simp [funext_iff, vecMul, dotProduct]
private lemma euclideanDual_toLinearCode_ne_bot [Fintype (ℙ F (Fin k → F))]
    {G : PointMultiset F (Fin k → F)} (hspan : G.IsSpanning) (hk : k < G.card) :
    G.toLinearCode.euclideanDual ≠ ⊥ := by
  have hsum := Submodule.finrank_add_finrank_euclideanDual G.toLinearCode
  rw [G.finrank_toLinearCode hspan, G.card_coord] at hsum
  exact fun hb ↦ by rw [hb, finrank_bot] at hsum; omega
/-- **Equation (2)**: for any spanning multiset `G` in `PG(k - 1, q)` with `k < G.card`, `d^\perp`
equals the minimum size of a submultiset `Q` with `|Q| - dim ⟨Q⟩ = 1` (and that set is nonempty). -/
theorem dualMinDist_toLinearCode_eq_sInf [DecidableEq F] [Fintype (ℙ F (Fin k → F))]
    {G : PointMultiset F (Fin k → F)} (hspan : G.IsSpanning) (hk : k < G.card) :
    {m : ℕ | ∃ Q : Finset G.Coord, Q.card = m ∧
        Module.finrank F (Submodule.span F ((fun x : G.Coord ↦ x.1.rep) '' ↑Q)) + 1 =
          Q.card}.Nonempty ∧
      (G.toLinearCode.euclideanDual : Set (G.Coord → F)).hammingMinDist =
        sInf {m : ℕ | ∃ Q : Finset G.Coord, Q.card = m ∧
          Module.finrank F (Submodule.span F ((fun x : G.Coord ↦ x.1.rep) '' ↑Q)) + 1 =
            Q.card} := by
  classical
  have hdual_ne := euclideanDual_toLinearCode_ne_bot hspan hk
  have hPCM := isParityCheckMatrix_euclideanDual_toLinearCode G
  set dDual := (G.toLinearCode.euclideanDual : Set (G.Coord → F)).hammingMinDist
  obtain ⟨y, hy, hy0, hywt⟩ := exists_hammingNorm_linear hdual_ne
  have hd_pos : 1 ≤ dDual := show 1 ≤
    (G.toLinearCode.euclideanDual : Set (G.Coord → F)).hammingMinDist from
      hywt ▸ Nat.succ_le_of_lt (hammingNorm_pos_iff.mpr hy0)
  have hmin := (LinearCode.le_hammingMinDist_iff_linearIndependent_col_finset hdual_ne hPCM
    hd_pos).mp (le_refl dDual)
  obtain ⟨Q₀, hQ₀_le, hQ₀_dep⟩ := (LinearCode.exists_ne_zero_mem_and_hammingNorm_le_iff_finset
    hPCM dDual).mp ⟨y, hy, hy0, le_of_eq hywt⟩
  have hQ₀_eq : Q₀.card = dDual := le_antisymm hQ₀_le (not_lt.mp fun hlt ↦ hQ₀_dep (hmin Q₀ hlt))
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (show 0 < Q₀.card by omega)
  have hT_li : LinearIndependent F (fun x : Q₀.erase x₀ ↦ x.1.1.rep) :=
    hmin (Q₀.erase x₀) (by rw [Finset.card_erase_of_mem hx₀, hQ₀_eq]; omega)
  have hT_dim : Module.finrank F (coordSpan (Q₀.erase x₀)) = dDual - 1 := by
    rw [coordSpan_eq_span_range, finrank_span_eq_card hT_li, Fintype.card_coe,
      Finset.card_erase_of_mem hx₀, hQ₀_eq]
  have hle_dim : dDual - 1 ≤ Module.finrank F (coordSpan Q₀) := hT_dim ▸ Submodule.finrank_mono
    (Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr (Finset.erase_subset x₀ Q₀))))
  have hdim_le := finrank_coordSpan_le_card Q₀
  have hdim_ne : Module.finrank F (coordSpan Q₀) ≠ Q₀.card := fun heq ↦ by
    change ¬ LinearIndependent F (fun x : Q₀ ↦ x.1.1.rep) at hQ₀_dep
    rw [coordSpan_eq_span_range] at heq; exact hQ₀_dep
      (linearIndependent_iff_card_eq_finrank_span.mpr (by simpa [Set.finrank] using heq.symm))
  have hmem : dDual ∈ {m : ℕ | ∃ Q : Finset G.Coord,
      Q.card = m ∧ Module.finrank F (coordSpan Q) + 1 = Q.card} := ⟨Q₀, hQ₀_eq, by omega⟩
  refine ⟨⟨dDual, hmem⟩, le_antisymm (le_csInf ⟨dDual, hmem⟩ ?_) (Nat.sInf_le hmem)⟩
  rintro m ⟨Q, rfl, hQ_dim⟩; by_contra hlt; push Not at hlt
  have hfr : Module.finrank F (coordSpan Q) = Q.card := by
    have hli : LinearIndependent F (fun x : Q ↦ x.1.1.rep) := hmin Q hlt
    rw [coordSpan_eq_span_range, finrank_span_eq_card hli, Fintype.card_coe]
  change Module.finrank F (coordSpan Q) + 1 = Q.card at hQ_dim; omega
private lemma evalSubspace_ge_card_of_forall_submodule_le [Fintype (ℙ F (Fin k → F))]
    {G : PointMultiset F (Fin k → F)} (Q : Finset G.Coord)
    {W : Submodule F (Fin k → F)} (hQW : ∀ x ∈ Q, x.1.submodule ≤ W) :
    Q.card ≤ G.evalSubspace W := by
  classical
  rw [PointMultiset.evalSubspace_def, show (∑ P : ℙ F (Fin k → F),
      if P.submodule ≤ W then G P else 0) =
      (Finset.univ.filter fun x : G.Coord ↦ x.1.submodule ≤ W).card from by
    rw [Finset.card_filter, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun P _ ↦ ?_; by_cases hP : P.submodule ≤ W <;> simp [hP]]
  exact Finset.card_le_card fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ x, hQW x hx⟩
end DualMinDist

/-! ### Singleton bound, Singleton defect, `MDS`, and `A^sMDS` codes and multisets -/
section SingletonDefectAndAMDS
variable {F : Type*} [Field F] {n k d s : ℕ}
/-- **Singleton defect** `S(G) = n + 1 - k - d` of an `[n, k, d]_q` code. -/
def singletonDefect (n k d : ℕ) : ℕ := n + 1 - k - d
theorem singletonDefect_def : singletonDefect = fun n k d ↦ n + 1 - k - d := by rfl
@[simp, grind =] theorem singletonDefect_apply (n k d : ℕ) :
    singletonDefect n k d = n + 1 - k - d := by rfl
section CodeAMDS
variable [DecidableEq F]
/-- **Singleton bound** for `[n, k, d]_q` linear codes: `k + d ≤ n + 1` and `k - 1 ≤ n - d`. -/
theorem IsLinearCodeOf.singleton_bound {C : LinearCode F (Fin n)} (hC : IsLinearCodeOf C k d) :
    k + d ≤ n + 1 ∧ k - 1 ≤ n - d := by
  obtain ⟨hne, hfk, hdist⟩ := isLinearCodeOf_iff.mp hC
  obtain ⟨hk1, _, _, hdn⟩ := isLinearCodeOf_bounds hC
  have h := finrank_add_hammingMinDist_le_card_add_one hne
  rw [hfk, hdist, Fintype.card_fin] at h; exact ⟨h, by omega⟩
/-- `IsAMDSCode C k d s` records an `A^sMDS` `[n, k, d]_q` code (`k + d + s = n + 1`). -/
def IsAMDSCode (C : LinearCode F (Fin n)) (k d s : ℕ) : Prop :=
  IsLinearCodeOf C k d ∧ k + d + s = n + 1
@[simp, grind =] theorem isAMDSCode_iff {C : LinearCode F (Fin n)} :
    IsAMDSCode C k d s ↔ IsLinearCodeOf C k d ∧ k + d + s = n + 1 := by rfl
theorem isAMDSCode_iff_singletonDefect_eq {C : LinearCode F (Fin n)} :
    IsAMDSCode C k d s ↔ IsLinearCodeOf C k d ∧ singletonDefect n k d = s := by
  rw [isAMDSCode_iff, singletonDefect_apply]
  exact ⟨fun ⟨hC, _⟩ ↦ ⟨hC, by omega⟩, fun ⟨hC, _⟩ ↦ ⟨hC, by have := hC.singleton_bound.1; omega⟩⟩
theorem IsAMDSCode.singletonDefect_eq {C : LinearCode F (Fin n)} (hC : IsAMDSCode C k d s) :
    singletonDefect n k d = s := (isAMDSCode_iff_singletonDefect_eq.mp hC).2
theorem isAMDSCode_zero_iff_isMDS {C : LinearCode F (Fin n)} :
    IsAMDSCode C k d 0 ↔ IsLinearCodeOf C k d ∧ IsMDS C := by
  rw [isAMDSCode_iff, isMDS_def, isLinearCodeOf_iff, Fintype.card_fin]
  exact ⟨fun ⟨h, _⟩ ↦ ⟨h, h.1, by omega⟩, fun ⟨h, _, _⟩ ↦ ⟨h, by omega⟩⟩
/-- An `A^sMDS` `[n, k, d]_q` code `C` is *length-maximal* if `n = (s + 1)(q + 1) + k - 2`. -/
def IsLengthMaximalAMDSCode (C : LinearCode F (Fin n)) (k d s : ℕ) : Prop :=
  IsAMDSCode C k d s ∧ n = (s + 1) * (Nat.card F + 1) + k - 2
@[simp, grind =] theorem isLengthMaximalAMDSCode_iff {C : LinearCode F (Fin n)} :
    IsLengthMaximalAMDSCode C k d s ↔
      IsAMDSCode C k d s ∧ n = (s + 1) * (Nat.card F + 1) + k - 2 := by rfl
end CodeAMDS
section MultisetAMDS
variable [Fintype (ℙ F (Fin k → F))]
/-- **Singleton bound** for projective `[n, k, d]_q` multisets (`1 ≤ k`). -/
theorem IsProjectiveCodeMultiset.singleton_bound (hk : 1 ≤ k) {G : PointMultiset F (Fin k → F)}
    (hG : IsProjectiveCodeMultiset G n d) : k + d ≤ n + 1 ∧ k - 1 ≤ n - d := by
  classical exact (hG.isLinearCodeOf_reindex_toFinLinearCode hk
    (Fin.castOrderIso (isProjectiveCodeMultiset_iff.mp hG).2.2.1.symm).toEquiv).2.singleton_bound
/-- Bridge between projective `[n, k, d]_q` multisets and `(n, n - d)`-multi-arcs. -/
theorem isProjectiveCodeMultiset_iff_isProjectiveMultiArc (hk : 1 ≤ k) (hdn : d ≤ n)
    {G : PointMultiset F (Fin k → F)} :
    IsProjectiveCodeMultiset G n d ↔ IsProjectiveMultiArc G n (n - d) := by
  rw [isProjectiveCodeMultiset_iff, isProjectiveMultiArc_iff, Module.finrank_fin_fun]
  exact ⟨fun hG ↦ ⟨((isProjectiveCodeMultiset_iff.mpr hG).singleton_bound hk).2,
      by omega, hG.2.2.1, hG.2.2.2⟩, fun ⟨_, hlt, hc, hh⟩ ↦ ⟨by omega, hdn, hc, hh⟩⟩
/-- Bridge between projective `[n, k, d]_q` set-multisets and `(n, n - d)`-arcs. -/
theorem isProjectiveCodeMultiset_pointMultisetOfSet_iff (hk : 1 ≤ k) (hdn : d ≤ n)
    {K : Set (ℙ F (Fin k → F))} :
    IsProjectiveCodeMultiset (pointMultisetOfSet K) n d ↔ IsProjectiveArc K n (n - d) :=
  (isProjectiveCodeMultiset_iff_isProjectiveMultiArc hk hdn).trans
    isProjectiveMultiArc_pointMultisetOfSet_iff
/-- `IsAMDSMultiset G n d s` records an `A^sMDS` `[n, k, d]_q` multiset in `PG(k - 1, q)`. -/
def IsAMDSMultiset (G : PointMultiset F (Fin k → F)) (n d s : ℕ) : Prop :=
  IsProjectiveCodeMultiset G n d ∧ k + d + s = n + 1
@[simp, grind =] theorem isAMDSMultiset_iff {G : PointMultiset F (Fin k → F)} :
    IsAMDSMultiset G n d s ↔ IsProjectiveCodeMultiset G n d ∧ k + d + s = n + 1 := by rfl
theorem isAMDSMultiset_iff_singletonDefect_eq (hk : 1 ≤ k) {G : PointMultiset F (Fin k → F)} :
    IsAMDSMultiset G n d s ↔ IsProjectiveCodeMultiset G n d ∧ singletonDefect n k d = s := by
  rw [isAMDSMultiset_iff, singletonDefect_apply]; exact ⟨fun ⟨hG, _⟩ ↦ ⟨hG, by omega⟩,
    fun ⟨hG, _⟩ ↦ ⟨hG, by have := (hG.singleton_bound hk).1; omega⟩⟩
theorem isAMDSMultiset_iff_isProjectiveMultiArc (hk : 1 ≤ k) {G : PointMultiset F (Fin k → F)} :
    IsAMDSMultiset G n d s ↔ IsProjectiveMultiArc G n (k + s - 1) ∧ k + d + s = n + 1 := by
  rw [isAMDSMultiset_iff]; refine ⟨fun ⟨hG, hds⟩ ↦ ?_, fun ⟨hM, hds⟩ ↦ ?_⟩
  · exact ⟨(show n - d = k + s - 1 by omega) ▸ (isProjectiveCodeMultiset_iff_isProjectiveMultiArc
      hk (isProjectiveCodeMultiset_iff.mp hG).2.1).mp hG, hds⟩
  · have hlt := (isProjectiveMultiArc_iff.mp hM).2.1
    exact ⟨(isProjectiveCodeMultiset_iff_isProjectiveMultiArc hk (by omega)).mpr
      ((show k + s - 1 = n - d by omega) ▸ hM), hds⟩
/-- A *length-maximal* `A^sMDS` multiset in `PG(k - 1, q)` has length `(s + 1)(q + 1) + k - 2`. -/
def IsLengthMaximalAMDSMultiset (G : PointMultiset F (Fin k → F)) (d s : ℕ) : Prop :=
  IsAMDSMultiset G ((s + 1) * (Nat.card F + 1) + k - 2) d s
@[simp, grind =] theorem isLengthMaximalAMDSMultiset_iff {G : PointMultiset F (Fin k → F)} :
    IsLengthMaximalAMDSMultiset G d s ↔
      IsAMDSMultiset G ((s + 1) * (Nat.card F + 1) + k - 2) d s := by rfl
end MultisetAMDS
end SingletonDefectAndAMDS

/-! ### Active-coordinate reduction, Corollaries 2 & 3, and `k = 2` counterexample -/
section FiniteFieldBounds
variable {F : Type*} [Field F] [Finite F] {n k d s : ℕ}
private lemma exists_active_amds_bound_of_two_le [DecidableEq F] (hk : 2 ≤ k)
    {C : LinearCode F (Fin n)} (hC : IsAMDSCode C k d s) :
    ∃ z : ℕ, z ≤ n ∧ z ≤ s ∧ (z = 0 ↔ IsNondegenerateCode C) ∧
      n - z ≤ (s - z + 1) * (Nat.card F + 1) + k - 2 := by
  classical
  cases nonempty_fintype (ℙ F (Fin k → F))
  obtain ⟨⟨hCd_ne, hCd_fk, hCd_dist⟩, hds⟩ := isAMDSCode_iff.mp hC
  let A : Set (Fin n) := {i : Fin n | ∃ x ∈ C, x i ≠ 0}; let z := Aᶜ.ncard
  have hz_add : A.ncard + z = n := by simpa [z] using Set.ncard_add_ncard_compl A
  have hz_zero_iff : z = 0 ↔ IsNondegenerateCode C := by
    rw [Set.ncard_eq_zero (s := Aᶜ), Set.compl_empty_iff, Set.eq_univ_iff_forall,
      isNondegenerateCode_iff]; rfl
  let C' : LinearCode F A := TauCeti.puncture C A
  have hinj : ∀ x ∈ C, (∀ j : A, x j = 0) → x = 0 := fun x hx h0 ↦ funext fun i ↦
    if hi : i ∈ A then h0 ⟨i, hi⟩ else Classical.byContradiction fun hxi ↦ hi ⟨x, hx, hxi⟩
  have hfin_C' : Module.finrank F C' = k := (TauCeti.finrank_puncture_eq C A hinj).trans hCd_fk
  have hwt_eq : ∀ x ∈ C, hammingNorm (fun j : A ↦ x j) = hammingNorm x := fun x hx ↦
    Finset.card_bij (fun (j : A) _ ↦ j.1) (fun _ hj ↦ by simpa using (Finset.mem_filter.mp hj).2)
      (fun _ _ _ _ h ↦ Subtype.ext h) fun i hi ↦
        let hxi : x i ≠ 0 := (Finset.mem_filter.mp hi).2; ⟨⟨i, ⟨x, hx, hxi⟩⟩, by simp [hxi], rfl⟩
  have hC'_ne_bot : C' ≠ ⊥ := fun hb ↦ by rw [hb, finrank_bot] at hfin_C'; omega
  have hdist_C' : (C' : Set (A → F)).hammingMinDist = d := le_antisymm
    (by obtain ⟨x, hx, hx0, hxwt⟩ := exists_hammingNorm_linear hCd_ne
        exact ((hwt_eq x hx).trans (hxwt.trans hCd_dist)) ▸ Set.hammingMinDist_le_hammingNorm
          C'.zero_mem (TauCeti.mem_puncture.mpr ⟨x, hx, fun _ ↦ rfl⟩)
          fun h0 ↦ hx0 (hinj x hx fun j ↦ congrFun h0 j))
    (by rw [le_hammingMinDist_linear hC'_ne_bot]; intro y hy hy0
        obtain ⟨x, hx, hxy⟩ := TauCeti.mem_puncture.mp hy
        have hy_eq : y = fun j : A ↦ x j := funext fun j ↦ (hxy j).symm; subst hy_eq
        rw [hwt_eq x hx, ← hCd_dist]
        exact Set.hammingMinDist_le_hammingNorm C.zero_mem hx fun h0 ↦ hy0 (by subst h0; rfl))
  have hcard_A : Fintype.card A = n - z := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]; omega
  let e : Fin (n - z) ≃ A := (Fintype.equivFinOfCardEq hcard_A).symm
  have hnd_C' : IsNondegenerateCode C' := isNondegenerateCode_iff.mpr fun j ↦
    let ⟨x, hx, hxj⟩ := j.2; ⟨fun a : A ↦ x a, TauCeti.mem_puncture.mpr ⟨x, hx, fun _ ↦ rfl⟩, hxj⟩
  have hfin_C'' : Module.finrank F (TauCeti.reindex C' e) = k :=
    (finrank_reindex C' e).trans hfin_C'
  have hC'' : IsLinearCodeOf (TauCeti.reindex C' e) k d := isLinearCodeOf_iff.mpr
    ⟨fun hb ↦ by rw [hb, finrank_bot] at hfin_C''; omega, hfin_C'',
      (hammingMinDist_reindex C' e).trans hdist_C'⟩
  have hsb'' := hC''.singleton_bound.1
  obtain ⟨M, -, -, hG_proj, -⟩ :=
    exists_generatorMatrix_isProjectiveCodeMultiset (hnd_C'.reindex e) hC''
  exact ⟨z, by omega, by omega, hz_zero_iff, card_le_maximal_arc_bound_of_isProjectiveMultiArc hk
    ((isAMDSMultiset_iff_isProjectiveMultiArc (by omega)).mp
      (isAMDSMultiset_iff.mpr ⟨hG_proj, by omega⟩)).1⟩
/-- Automatic non-degeneracy of long `A^sMDS` codes (`2 ≤ k`, `n > s(q + 1) + k - 1`). -/
theorem IsAMDSCode.isNondegenerateCode_of_gt [DecidableEq F] (hk : 2 ≤ k)
    {C : LinearCode F (Fin n)} (hC : IsAMDSCode C k d s)
    (hn : s * (Nat.card F + 1) + k - 1 < n) : IsNondegenerateCode C := by
  obtain ⟨z, hz_n, hz_s, hz_iff, hbound⟩ := exists_active_amds_bound_of_two_le hk hC
  refine hz_iff.mp (by_contra fun hz0 ↦ ?_); have hq2 : 2 ≤ Nat.card F := Finite.one_lt_card
  obtain ⟨t, rfl⟩ : ∃ t, s = z + t := ⟨s - z, (Nat.add_sub_of_le hz_s).symm⟩
  obtain ⟨z', rfl⟩ : ∃ z', z = z' + 1 := ⟨z - 1, (Nat.sub_add_cancel (Nat.pos_of_ne_zero hz0)).symm⟩
  rw [Nat.add_sub_cancel_left] at hbound
  have : (t + 1) * (Nat.card F + 1) + (z' + 1) ≤ (z' + 1 + t) * (Nat.card F + 1) + 1 := by nlinarith
  omega
/-- **Corollary 2 (multiset form)**: for `3 ≤ k` and `n > s(q + 1) + k - 1`, any `A^sMDS`
`[n, k, d]_q` multiset `G` has `< k`-independent columns, `d^\perp ≥ k` (`k < n`), and is a set. -/
theorem cor_long_is_projective_multiset [Fintype (ℙ F (Fin k → F))] (hk : 3 ≤ k)
    {G : PointMultiset F (Fin k → F)} (hG : IsAMDSMultiset G n d s)
    (hn : s * (Nat.card F + 1) + k - 1 < n) :
    (∀ Q : Finset G.Coord, Q.card < k → LinearIndependent F (fun x : Q ↦ x.1.1.rep)) ∧
      (∀ [DecidableEq F], k < n → G.toLinearCode.euclideanDual ≠ ⊥ ∧
        k ≤ (G.toLinearCode.euclideanDual : Set (G.Coord → F)).hammingMinDist) ∧
      IsProjectivePointMultiset G := by
  have hM := ((isAMDSMultiset_iff_isProjectiveMultiArc (by omega)).mp hG).1
  have hcard : G.card = n := (isProjectiveMultiArc_iff.mp hM).2.2.1
  have hli : ∀ Q : Finset G.Coord, Q.card < k → LinearIndependent F (fun x : Q ↦ x.1.1.rep) :=
    fun Q hQ ↦ by
      classical
      by_contra hdep; have hU_le := finrank_coordSpan_le_card Q
      have hU_ne : Module.finrank F (coordSpan Q) ≠ Q.card := by
        rw [coordSpan_eq_span_range]; exact fun heq ↦ hdep
          (linearIndependent_iff_card_eq_finrank_span.mpr (by simpa [Set.finrank] using heq.symm))
      have hQe : Q.card ≤ G.evalSubspace (coordSpan Q) :=
        evalSubspace_ge_card_of_forall_submodule_le Q
          fun x hx ↦ (rep_mem_iff_submodule_le _ _).mp (Submodule.subset_span ⟨x, hx, rfl⟩)
      have := evalSubspace_le_finrank_of_isProjectiveMultiArc_of_gt hk hM hn
        (U := coordSpan Q) (by omega); omega
  refine ⟨hli, fun [DecidableEq F] hkn ↦ ?_,
    isProjectivePointMultiset_iff.mpr (lem_long_implies_projective_and_cap hk hM hn).2⟩
  have hdual_ne := euclideanDual_toLinearCode_ne_bot (isAMDSMultiset_iff.mp hG).1.isSpanning
    (hcard ▸ hkn)
  exact ⟨hdual_ne, (LinearCode.le_hammingMinDist_iff_linearIndependent_col_finset hdual_ne
    (isParityCheckMatrix_euclideanDual_toLinearCode G) (by omega)).mpr hli⟩
/-- **Corollary 2 (linear-code form)**: for `3 ≤ k` and `n > s(q + 1) + k - 1`, any `A^sMDS`
`[n, k, d]_q` code `C` is non-degenerate, has `d^\perp ≥ k` (`k < n`), and is projective. -/
theorem cor_long_is_projective_code [DecidableEq F] (hk : 3 ≤ k) {C : LinearCode F (Fin n)}
    (hC : IsAMDSCode C k d s) (hn : s * (Nat.card F + 1) + k - 1 < n) :
    IsNondegenerateCode C ∧
      (k < n → C.euclideanDual ≠ ⊥ ∧ k ≤ (C.euclideanDual : Set (Fin n → F)).hammingMinDist) ∧
      ∀ [Fintype (ℙ F (Fin k → F))] (M : Matrix (Fin k) (Fin n) F), C.IsGeneratorMatrix M →
        IsAMDSMultiset (multisetOfCols M) n d s ∧ IsProjectivePointMultiset (multisetOfCols M) := by
  have hnd := hC.isNondegenerateCode_of_gt (by omega) hn; obtain ⟨hCd, hds⟩ := isAMDSCode_iff.mp hC
  refine ⟨hnd, fun hkn ↦ ?_, fun [Fintype (ℙ F (Fin k → F))] M hM ↦ ?_⟩
  · cases nonempty_fintype (ℙ F (Fin k → F))
    obtain ⟨M, -, -, hG_proj, hmon⟩ := exists_generatorMatrix_isProjectiveCodeMultiset hnd hCd
    obtain ⟨_, hd_G⟩ := (cor_long_is_projective_multiset hk
      (isAMDSMultiset_iff.mpr ⟨hG_proj, hds⟩) hn).2.1 hkn
    have hd_eq := hmon.euclideanDual.hammingMinDist_eq
    exact ⟨(isLinearCodeOf_iff.mp (hCd.isLinearCodeOf_euclideanDual hkn)).1, by omega⟩
  · have hG : IsAMDSMultiset (multisetOfCols M) n d s := isAMDSMultiset_iff.mpr
      ⟨(isProjectiveCodeMultiset_multisetOfCols_of_isGeneratorMatrix hnd hCd hM).1, hds⟩
    exact ⟨hG, (cor_long_is_projective_multiset hk hG hn).2.2⟩
/-- **Corollary 3 (linear-code form)**: any `A^sMDS` `[n, k, d]_q` code (`3 ≤ k`) satisfies
`n ≤ (s + 1)(q + 1) + k - 2`. -/
theorem cor_length_maximal_bound_code [DecidableEq F] (hk : 3 ≤ k) {C : LinearCode F (Fin n)}
    (hC : IsAMDSCode C k d s) : n ≤ (s + 1) * (Nat.card F + 1) + k - 2 := by
  obtain ⟨z, hz_n, hz_s, -, hbound⟩ := exists_active_amds_bound_of_two_le (by omega) hC
  have hq2 : 2 ≤ Nat.card F := Finite.one_lt_card
  obtain ⟨t, rfl⟩ : ∃ t, s = z + t := ⟨s - z, (Nat.add_sub_of_le hz_s).symm⟩
  rw [Nat.add_sub_cancel_left] at hbound
  have : (t + 1) * (Nat.card F + 1) + z ≤ (z + t + 1) * (Nat.card F + 1) := by nlinarith
  omega
/-- **Corollary 3 (multiset form)**: any `A^sMDS` `[n, k, d]_q` multiset (`3 ≤ k`) satisfies
`n ≤ (s + 1)(q + 1) + k - 2`. -/
theorem cor_length_maximal_bound_multiset [Fintype (ℙ F (Fin k → F))] (hk : 3 ≤ k)
    {G : PointMultiset F (Fin k → F)} (hG : IsAMDSMultiset G n d s) :
    n ≤ (s + 1) * (Nat.card F + 1) + k - 2 :=
  card_le_maximal_arc_bound_of_isProjectiveMultiArc (by omega)
    ((isAMDSMultiset_iff_isProjectiveMultiArc (by omega)).mp hG).1
/-- Bridge between length-maximal `A^sMDS` set-multisets and `IsMaximalProjectiveArc` (`1 ≤ k`). -/
theorem isLengthMaximalAMDSMultiset_pointMultisetOfSet_iff [Fintype (ℙ F (Fin k → F))]
    (hk : 1 ≤ k) {K : Set (ℙ F (Fin k → F))} :
    IsLengthMaximalAMDSMultiset (pointMultisetOfSet K) d s ↔
      IsMaximalProjectiveArc F K s ∧ k + d + s = (s + 1) * (Nat.card F + 1) + k - 1 := by
  have : 2 ≤ (s + 1) * (Nat.card F + 1) + k := by
    have : 2 ≤ Nat.card F := Finite.one_lt_card; nlinarith
  rw [isLengthMaximalAMDSMultiset_iff, isAMDSMultiset_iff_isProjectiveMultiArc hk,
    isProjectiveMultiArc_pointMultisetOfSet_iff, isMaximalProjectiveArc_iff,
    show ((s + 1) * (Nat.card F + 1) + k - 2) + 1 = (s + 1) * (Nat.card F + 1) + k - 1 by omega]
end FiniteFieldBounds

/-! ### Corollary 4: Unique extension of `A^sMDS` codes and `GF(8)` non-vacuity witness -/
private def snocCol {F : Type*} {n k : ℕ} (M : Matrix (Fin k) (Fin n) F) (v : Fin k → F) :
    Matrix (Fin k) (Fin (n + 1)) F := Matrix.of fun r j ↦ Fin.lastCases (v r) (M r) j
private lemma map_generatedBy_snocCol {F : Type*} [Field F] {n k : ℕ}
    (M : Matrix (Fin k) (Fin n) F) (v : Fin k → F) :
    (snocCol M v).generatedBy.map (LinearMap.funLeft F F Fin.castSucc) = M.generatedBy := by
  ext w; simp only [Submodule.mem_map, Matrix.mem_generatedBy_iff]
  refine ⟨fun ⟨_, ⟨a, rfl⟩, hw⟩ ↦ ⟨a, ?_⟩, fun ⟨a, hw⟩ ↦ ⟨a ᵥ* snocCol M v, ⟨a, rfl⟩, ?_⟩⟩
  · subst hw; ext j; simp [snocCol, vecMul, dotProduct]
  · subst hw; ext j; simp [snocCol, vecMul, dotProduct]
private lemma multisetOfCols_snocCol {F : Type*} [Field F] {n k : ℕ}
    (M : Matrix (Fin k) (Fin n) F) {v : Fin k → F} (hv : v ≠ 0) : multisetOfCols (snocCol M v) =
      multisetOfCols M + pointMultisetOfSet {Projectivization.mk F v hv} := by
  classical
  ext P; rw [Pi.add_apply, multisetOfCols_def, multisetOfCols_def, pointMultisetOfSet_apply]
  have hc : ∀ i : Fin n, (snocCol M v).col i.castSucc = M.col i :=
    fun i ↦ funext fun r ↦ by simp [snocCol]
  have hl : (snocCol M v).col (Fin.last n) = v := funext fun r ↦ by simp [snocCol]
  simp only [Finset.card_filter, Fin.sum_univ_castSucc, hc, hl]
  by_cases hP : Projectivization.mk F v hv = P <;> [subst hP; skip] <;>
    simp [add_comm, Ne.symm, *]
private lemma eq_add_pointMultisetOfSet_singleton_of_le_of_card_eq {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] [Fintype (ℙ F V)] {G G' : PointMultiset F V} (hle : G ≤ G')
    (hcard : G'.card = G.card + 1) : ∃ Y : ℙ F V, G' = G + pointMultisetOfSet {Y} := by
  classical
  let D : PointMultiset F V := fun P ↦ G' P - G P
  have hadd : ∀ P, G P + D P = G' P := fun P ↦ Nat.add_sub_of_le (hle P)
  have hD_sum : ∑ P : ℙ F V, D P = 1 := by
    have hs := Finset.sum_congr (s₁ := (Finset.univ : Finset (ℙ F V))) rfl fun P _ ↦ hadd P
    rw [Finset.sum_add_distrib, ← PointMultiset.card_eq_sum G,
      ← PointMultiset.card_eq_sum G', hcard] at hs; omega
  obtain ⟨Y, -, hDY0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ P : ℙ F V, D P ≠ 0)
  have hDY_le := (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ Y)).trans
    hD_sum.le
  have hs := Finset.add_sum_erase Finset.univ D (Finset.mem_univ Y)
  refine ⟨Y, funext fun P ↦ ?_⟩; rw [← hadd P, Pi.add_apply, pointMultisetOfSet_apply]
  by_cases hPY : P = Y; · subst hPY; simp [show D P = 1 by omega]
  · have hP0 := (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_erase.mpr ⟨hPY, Finset.mem_univ P⟩)).trans (by omega : ∑ Q ∈ _, D Q ≤ 0)
    simp [hPY, show D P = 0 by omega]

section Corollary4
variable {F : Type*} [Field F] [Finite F] {n k d s : ℕ}
/-- **Corollary 4 (projective-multiset form)**: any `A^sMDS` `[n, k, d]_q` multiset `G` in
`PG(k - 1, q)` with `3 ≤ k`, `0 < s < q - 2`, `(s + 2) ∣ q`, and `n = (s + 1)(q + 1) + k - 3` is
projective and extends uniquely to a length-maximal `A^sMDS` multiset. -/
theorem cor_unique_extension_amds_multiset [Fintype (ℙ F (Fin k → F))] (hk : 3 ≤ k)
    (hs_pos : 0 < s) (hs_lt : s < Nat.card F - 2) (hdvd : (s + 2) ∣ Nat.card F)
    (hn : n = (s + 1) * (Nat.card F + 1) + k - 3) {G : PointMultiset F (Fin k → F)}
    (hG : IsAMDSMultiset G n d s) :
    IsProjectivePointMultiset G ∧
      (∃! K : Set (ℙ F (Fin k → F)), G = pointMultisetOfSet K ∧ IsProjectiveArc K n (k + s - 1)) ∧
      (∃! X : ℙ F (Fin k → F),
        IsLengthMaximalAMDSMultiset (G + pointMultisetOfSet {X}) (d + 1) s) ∧
      (∃! G' : PointMultiset F (Fin k → F), G ≤ G' ∧ IsLengthMaximalAMDSMultiset G' (d + 1) s) ∧
      ∃! G' : PointMultiset F (Fin k → F),
        G ≤ G' ∧ ∃ d' : ℕ, IsLengthMaximalAMDSMultiset G' d' s := by
  classical
  have hq2 : 2 ≤ Nat.card F := Finite.one_lt_card
  have hgt : s * (Nat.card F + 1) + k - 1 < n := by rw [hn, Nat.add_one_mul]; omega
  obtain ⟨hM, hds⟩ := (isAMDSMultiset_iff_isProjectiveMultiArc (by omega)).mp hG
  obtain ⟨K, ⟨hGK, hK⟩, -⟩ := exists_set_eq_of_isProjectiveMultiArc_of_gt hk hM hgt
  obtain ⟨-, X, ⟨hXK, -, -, hX_max, hX_uniq⟩, -⟩ := lem_main_result hk hs_pos hs_lt hdvd (hn ▸ hK)
  have hadd : ∀ {Y : ℙ F (Fin k → F)}, Y ∉ K →
      pointMultisetOfSet K + pointMultisetOfSet {Y} = pointMultisetOfSet (insert Y K) :=
    fun {Y} hYK ↦ funext fun P ↦ by
      by_cases hPY : P = Y <;> by_cases hPK : P ∈ K <;> simp [pointMultisetOfSet_apply, *]
  have hX_ext : IsLengthMaximalAMDSMultiset (G + pointMultisetOfSet {X}) (d + 1) s := by
    rw [hGK, hadd hXK, isLengthMaximalAMDSMultiset_pointMultisetOfSet_iff (by omega)]
    exact ⟨hX_max, by rw [Nat.add_one_mul] at hn ⊢; omega⟩
  have hG'_uniq : ∀ (G' : PointMultiset F (Fin k → F)) {d' : ℕ},
      G ≤ G' → IsLengthMaximalAMDSMultiset G' d' s →
        d' = d + 1 ∧ ∃ Y : ℙ F (Fin k → F), Y = X ∧ G' = G + pointMultisetOfSet {Y} := by
    intro G' d' hle hG'; rw [isLengthMaximalAMDSMultiset_iff] at hG'
    obtain ⟨hG'_cm, hds'⟩ := isAMDSMultiset_iff.mp hG'
    obtain ⟨Y, rfl⟩ := eq_add_pointMultisetOfSet_singleton_of_le_of_card_eq hle (by
      rw [(isProjectiveCodeMultiset_iff.mp hG'_cm).2.2.1, (isProjectiveMultiArc_iff.mp hM).2.2.1,
        hn, Nat.add_one_mul]; omega)
    have hG'_proj := (cor_long_is_projective_multiset hk hG' (by rw [Nat.add_one_mul]; omega)).2.2
    have hYK : Y ∉ K := fun hYm ↦ by
      have hY1 := (PointMultiset.maxMult_le_iff.mp (isProjectivePointMultiset_iff.mp hG'_proj)) Y
      rw [hGK, Pi.add_apply, pointMultisetOfSet_apply, pointMultisetOfSet_apply] at hY1
      simp [hYm] at hY1
    rw [hGK, hadd hYK, isLengthMaximalAMDSMultiset_iff.symm,
      isLengthMaximalAMDSMultiset_pointMultisetOfSet_iff (by omega)] at hG'
    have hYX : Y = X :=
      ((hX_uniq (insert Y K) (Set.subset_insert Y K) hG'.1) ▸ Set.mem_insert Y K).resolve_right
        hYK
    exact ⟨by rw [Nat.add_one_mul] at hn hds'; omega, Y, hYX, rfl⟩
  refine ⟨(cor_long_is_projective_multiset hk hG hgt).2.2,
    exists_set_eq_of_isProjectiveMultiArc_of_gt hk hM hgt,
    ⟨X, hX_ext, fun Y hY ↦ by
      obtain ⟨-, Z, rfl, hYZ⟩ := hG'_uniq _ (fun P ↦ Nat.le_add_right _ _) hY
      exact Set.singleton_injective <| pointMultisetOfSet_injective <|
        funext fun P ↦ Nat.add_left_cancel (congrFun hYZ P)⟩,
    ⟨G + pointMultisetOfSet {X}, ⟨fun P ↦ Nat.le_add_right _ _, hX_ext⟩,
      by rintro G' ⟨hle, hG'⟩; obtain ⟨-, _, rfl, rfl⟩ := hG'_uniq G' hle hG'; rfl⟩,
    ⟨G + pointMultisetOfSet {X}, ⟨fun P ↦ Nat.le_add_right _ _, d + 1, hX_ext⟩,
      by rintro G' ⟨hle, _, hG'⟩; obtain ⟨-, _, rfl, rfl⟩ := hG'_uniq G' hle hG'; rfl⟩⟩

/-- **Corollary 4 (linear-code form)**: any `A^sMDS` `[n, k, d]_q` code `C` (`3 ≤ k`,
`0 < s < q - 2`, `(s + 2) ∣ q`, `n = (s + 1)(q + 1) + k - 3`) is non-degenerate and extends
uniquely (both via coordinate puncturing up to monomial equivalence and via every generator
matrix's projective multiset) to a length-maximal `A^sMDS` `[n + 1, k, d + 1]_q` code. -/
theorem cor_unique_extension_amds_code [DecidableEq F] (hk : 3 ≤ k) (hs_pos : 0 < s)
    (hs_lt : s < Nat.card F - 2) (hdvd : (s + 2) ∣ Nat.card F)
    (hn : n = (s + 1) * (Nat.card F + 1) + k - 3) {C : LinearCode F (Fin n)}
    (hC : IsAMDSCode C k d s) :
    IsNondegenerateCode C ∧
      (∃ C₀ : LinearCode F (Fin (n + 1)),
        C₀.map (LinearMap.funLeft F F Fin.castSucc) = C ∧
          IsLengthMaximalAMDSCode C₀ k (d + 1) s ∧
          ∀ (C' : LinearCode F (Fin (n + 1))) {d' : ℕ},
            C'.map (LinearMap.funLeft F F Fin.castSucc) = C → IsLengthMaximalAMDSCode C' k d' s →
              d' = d + 1 ∧ IsMonomialEquivalent C' C₀) ∧
      ∀ [Fintype (ℙ F (Fin k → F))] (M : Matrix (Fin k) (Fin n) F), C.IsGeneratorMatrix M →
        IsAMDSMultiset (multisetOfCols M) n d s ∧ IsProjectivePointMultiset (multisetOfCols M) ∧
          ∃! G' : PointMultiset F (Fin k → F),
            multisetOfCols M ≤ G' ∧ ∃ d' : ℕ, IsLengthMaximalAMDSMultiset G' d' s := by
  have hq2 : 2 ≤ Nat.card F := Finite.one_lt_card
  have hnd := hC.isNondegenerateCode_of_gt (by omega) (by rw [hn, Nat.add_one_mul]; omega)
  obtain ⟨hCd, hds⟩ := isAMDSCode_iff.mp hC
  refine ⟨hnd, ?_, fun [Fintype (ℙ F (Fin k → F))] M hM ↦ ?_⟩
  · cases nonempty_fintype (ℙ F (Fin k → F))
    obtain ⟨M, hM, -, hG_proj, -⟩ := exists_generatorMatrix_isProjectiveCodeMultiset hnd hCd
    have hMgen : M.generatedBy = C := (LinearCode.isGeneratorMatrix_def C M).mp hM
    obtain ⟨-, -, ⟨X, hX_ext, -⟩, -, hG'_u⟩ := cor_unique_extension_amds_multiset hk hs_pos hs_lt
      hdvd hn (isAMDSMultiset_iff.mpr ⟨hG_proj, hds⟩)
    set M₀ := snocCol M X.rep; set C₀ := M₀.generatedBy
    have hGM₀ : multisetOfCols M₀ = multisetOfCols M + pointMultisetOfSet {X} := by
      simpa using multisetOfCols_snocCol M X.rep_ne_zero
    obtain ⟨hmon₀, -⟩ := isMonomialEquivalent_generatedBy_toLinearCode (M := M₀) <| Fin.lastCases
      (show (snocCol M X.rep).col (Fin.last n) ≠ 0 from fun h0 ↦ X.rep_ne_zero
        (funext fun r ↦ by simpa [snocCol] using congrFun h0 r))
      (fun i ↦ show (snocCol M X.rep).col i.castSucc ≠ 0 from fun h0 ↦
        col_ne_zero_of_isNondegenerateCode hnd hMgen i
          (funext fun r ↦ by simpa [snocCol] using congrFun h0 r))
    obtain ⟨_, -, hfk₀, hdist₀⟩ := (isAMDSMultiset_iff.mp
      (isLengthMaximalAMDSMultiset_iff.mp hX_ext)).1.toLinearCode_props (by omega)
    have hfk_C₀ : Module.finrank F C₀ = k := hmon₀.finrank_eq.trans (hGM₀ ▸ hfk₀)
    refine ⟨C₀, (map_generatedBy_snocCol M X.rep).trans hMgen, isLengthMaximalAMDSCode_iff.mpr
      ⟨isAMDSCode_iff.mpr ⟨isLinearCodeOf_iff.mpr ⟨fun hb ↦ by
        rw [hb, finrank_bot] at hfk_C₀; omega, hfk_C₀,
        hmon₀.hammingMinDist_eq.trans (hGM₀ ▸ hdist₀)⟩, by omega⟩,
        by rw [Nat.add_one_mul] at hn ⊢; omega⟩, fun C' d' hmap' hC' ↦ ?_⟩
    choose c' hc'_mem hc'_res using fun r : Fin k ↦ Submodule.mem_map.mp <| show M.row r ∈ _ by
      rw [hmap', ← hMgen, Matrix.mem_generatedBy_iff]
      exact ⟨fun i ↦ if i = r then 1 else 0, by ext j; simp [vecMul, dotProduct]⟩
    set M' := snocCol M fun r ↦ c' r (Fin.last n)
    have hM'_le : M'.generatedBy ≤ C' := fun _ hw ↦ by
      obtain ⟨a, rfl⟩ := Matrix.mem_generatedBy_iff.mp hw
      have hmul : a ᵥ* M' = ∑ r : Fin k, a r • c' r := funext fun j ↦ Fin.lastCases
        (by simp [M', snocCol, vecMul, dotProduct]) (fun i ↦ by
          have hr : ∀ r, M r i = c' r i.castSucc := fun r ↦ (congrFun (hc'_res r) i).symm
          simp [M', snocCol, vecMul, dotProduct, hr]) j
      exact hmul ▸ C'.sum_mem fun r _ ↦ C'.smul_mem (a r) (hc'_mem r)
    obtain ⟨⟨hCd', hds'⟩, hn'⟩ := isLengthMaximalAMDSCode_iff.mp hC'
    have hM'_eq : M'.generatedBy = C' := Submodule.eq_of_le_of_finrank_eq hM'_le <| le_antisymm
      (Submodule.finrank_mono hM'_le) <| by
        have hf := Submodule.finrank_map_le (LinearMap.funLeft F F Fin.castSucc) M'.generatedBy
        rw [(map_generatedBy_snocCol M _).trans hMgen, (isLinearCodeOf_iff.mp hCd).2.1] at hf
        exact (isLinearCodeOf_iff.mp hCd').2.1.trans_le hf
    have hnd' := (isLengthMaximalAMDSCode_iff.mp hC').1.isNondegenerateCode_of_gt (by omega)
      (by rw [hn', Nat.add_one_mul]; omega)
    have hv' : (fun r ↦ c' r (Fin.last n)) ≠ 0 := fun h0 ↦
      col_ne_zero_of_isNondegenerateCode hnd' hM'_eq (Fin.last n)
        (funext fun r ↦ by simpa [M', snocCol] using congrFun h0 r)
    obtain ⟨hG'_cm, hmon'⟩ := isProjectiveCodeMultiset_multisetOfCols_of_isGeneratorMatrix hnd' hCd'
      ((LinearCode.isGeneratorMatrix_def C' M').mpr hM'_eq)
    have hGM'_eq : multisetOfCols M' = multisetOfCols M + pointMultisetOfSet {X} :=
      hG'_u.unique ⟨multisetOfCols_snocCol M hv' ▸ fun P ↦ Nat.le_add_right _ _, d',
        isLengthMaximalAMDSMultiset_iff.mpr (isAMDSMultiset_iff.mpr ⟨hn' ▸ hG'_cm, hn' ▸ hds'⟩)⟩
        ⟨fun P ↦ Nat.le_add_right _ _, d + 1, hX_ext⟩
    exact ⟨by omega, hmon'.trans (hGM'_eq ▸ hGM₀ ▸ hmon₀.symm)⟩
  · have hG : IsAMDSMultiset (multisetOfCols M) n d s := isAMDSMultiset_iff.mpr
      ⟨(isProjectiveCodeMultiset_multisetOfCols_of_isGeneratorMatrix hnd hCd hM).1, hds⟩
    obtain ⟨hp, -, -, -, hG'⟩ := cor_unique_extension_amds_multiset hk hs_pos hs_lt hdvd hn hG
    exact ⟨hG, hp, hG'⟩
end Corollary4

/-- **Dimension-`2` counterexample to projectivity in Corollary 2**: over `ZMod 2` (`k = 2, n = 5,
d = 3, s = 1`), an `A^1MDS` `[5, 2, 3]_2` multiset satisfies `n > s(q + 1) + k - 1` and
`k ≤ d^\perp`, yet is not projective. -/
theorem counterexample_cor_long_is_projective_dim_two :
    ∃ (_ : Fintype (ℙ (ZMod 2) (Fin 2 → ZMod 2)))
      (G : PointMultiset (ZMod 2) (Fin 2 → ZMod 2)),
      IsAMDSMultiset G 5 3 1 ∧ 1 * (Nat.card (ZMod 2) + 1) + 2 - 1 < 5 ∧
        G.toLinearCode.euclideanDual ≠ ⊥ ∧
        2 ≤ (G.toLinearCode.euclideanDual : Set (G.Coord → ZMod 2)).hammingMinDist ∧
        ¬ IsProjectivePointMultiset G := by
  classical
  cases nonempty_fintype (ℙ (ZMod 2) (Fin 2 → ZMod 2))
  have hv₀ : (![1, 0] : Fin 2 → ZMod 2) ≠ 0 := by decide
  have hv₁ : (![0, 1] : Fin 2 → ZMod 2) ≠ 0 := by decide
  let P₀ := Projectivization.mk (ZMod 2) ![1, 0] hv₀
  let P₁ := Projectivization.mk (ZMod 2) ![0, 1] hv₁
  have h01 : P₀ ≠ P₁ := fun h ↦ by
    simpa using congrFun ((rep_eq_of_mk_eq_zmod_two hv₀ rfl).symm.trans
      ((congrArg Projectivization.rep h).trans (rep_eq_of_mk_eq_zmod_two hv₁ rfl))) 0
  let G : PointMultiset (ZMod 2) _ := subspaceIndicator ⊤ + pointMultisetOfSet {P₀, P₁}
  have hG_card : G.card = 5 := by
    rw [PointMultiset.card_def, PointMultiset.evalSubspace_add, ← PointMultiset.card_def,
      ← PointMultiset.card_def, card_subspaceIndicator_zmod_two, finrank_top,
      Module.finrank_fin_fun, card_pointMultisetOfSet, Set.ncard_pair h01]; decide
  have hG_hyp : ∀ H : Projectivization.Subspace (ZMod 2) (Fin 2 → ZMod 2),
      IsProjectiveHyperplane H → G.evalSubspace H.submodule ≤ 2 := fun H hH ↦ by
    have hHdim : Module.finrank (ZMod 2) H.submodule = 1 := by
      have := isProjectiveHyperplane_iff.mp hH; rw [Module.finrank_fin_fun] at this; omega
    have hle : (pointMultisetOfSet {P₀, P₁}).evalSubspace H.submodule ≤
        (subspaceIndicator ⊤).evalSubspace H.submodule := by
      rw [PointMultiset.evalSubspace_def, PointMultiset.evalSubspace_def]
      exact Finset.sum_le_sum fun P _ ↦ by
        split_ifs <;> [simpa using pointMultisetOfSet_le_one {P₀, P₁} P; exact Nat.zero_le _]
    rw [PointMultiset.evalSubspace_add]; rw [evalSubspace_subspaceIndicator_zmod_two, inf_top_eq,
      hHdim] at hle ⊢; omega
  have hH₀_hyp : IsProjectiveHyperplane P₀.submodule.projectivization := by
    rw [isProjectiveHyperplane_iff, Subspace.submodule.apply_symm_apply, P₀.finrank_submodule,
      Module.finrank_fin_fun]
  have hG_amds : IsAMDSMultiset G 5 3 1 := isAMDSMultiset_iff.mpr
    ⟨isProjectiveCodeMultiset_iff.mpr ⟨by omega, by omega, hG_card, hG_hyp,
      ⟨P₀.submodule.projectivization, hH₀_hyp, le_antisymm (hG_hyp _ hH₀_hyp) <| by
        rw [Subspace.submodule.apply_symm_apply, PointMultiset.evalSubspace_add,
          evalSubspace_subspaceIndicator_zmod_two, inf_top_eq, P₀.finrank_submodule,
          evalSubspace_pointMultisetOfSet]
        have := (Set.ncard_pos (Set.toFinite ({P₀, P₁} ∩ (P₀.submodule.projectivization :
          Set _)))).mpr ⟨P₀, Or.inl rfl,
          (Submodule.mem_projectivization_iff_submodule_le _ _).mpr le_rfl⟩; omega⟩⟩, by omega⟩
  have hdual_ne := euclideanDual_toLinearCode_ne_bot (isAMDSMultiset_iff.mp hG_amds).1.isSpanning
    (by rw [hG_card]; omega)
  exact ⟨inferInstance, G, hG_amds, by rw [Nat.card_zmod]; omega, hdual_ne,
    (LinearCode.two_le_hammingMinDist_iff_col_ne_zero hdual_ne
      (isParityCheckMatrix_euclideanDual_toLinearCode G)).mpr fun x ↦ x.1.rep_ne_zero, fun hp ↦ by
      have hP₀ := (PointMultiset.maxMult_le_iff.mp (isProjectivePointMultiset_iff.mp hp)) P₀
      simp [G, pointMultisetOfSet_apply] at hP₀⟩

/-- **Intended-domain non-vacuity witness over `GF(8)`**: for `F = GaloisField 2 3` (`q = 8,
k = 3, s = 2, n = 27, d = 23`), there exists a projective `[27, 3, 23]_8` `A^2MDS` multiset
jointly satisfying all hypotheses of Corollary 4. -/
theorem exists_intended_domain_amds_extension_gf8 :
    ∃ (_ : Fintype (ℙ (GaloisField 2 3) (Fin 3 → GaloisField 2 3)))
      (G : PointMultiset (GaloisField 2 3) (Fin 3 → GaloisField 2 3)),
      (3 : ℕ) ≤ 3 ∧ 0 < 2 ∧ 2 < Nat.card (GaloisField 2 3) - 2 ∧
        (2 + 2) ∣ Nat.card (GaloisField 2 3) ∧
        27 = (2 + 1) * (Nat.card (GaloisField 2 3) + 1) + 3 - 3 ∧
        IsAMDSMultiset G 27 23 2 ∧ IsProjectivePointMultiset G := by
  classical
  cases nonempty_fintype (ℙ (GaloisField 2 3) (Fin 3 → GaloisField 2 3))
  have hq : Nat.card (GaloisField 2 3) = 8 := GaloisField.card 2 3 (by decide : 3 ≠ 0)
  obtain ⟨K, h3, h0, hlt, hdvd, hK⟩ := exists_intended_domain_arc_gf8
  rw [hq] at hK; exact ⟨inferInstance, pointMultisetOfSet K, h3, h0, hlt, hdvd, by omega,
    (isAMDSMultiset_iff_isProjectiveMultiArc (by omega)).mpr ⟨hK.toIsProjectiveMultiArc, rfl⟩,
    isProjectivePointMultiset_iff.mpr (maxMult_pointMultisetOfSet_le_one _)⟩
end Papers.arxiv_2511_06193
