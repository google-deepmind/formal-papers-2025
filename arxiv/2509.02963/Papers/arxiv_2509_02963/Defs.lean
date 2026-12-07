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

public import PaperLib.Combinatorics.Polymatroid.InducedMatroid

/-!
# Core Definitions: Essential, Independent, Dependent, Irreducible, and BK-Sets

Formalization of the core combinatorial predicates, polymatroid classes, restriction bridges, and
bundled BK-set lattice carrier from the Introduction (`260213.tex`, ll. 132–150) of Vladislav
Pokidkin, *Combinatorics behind discriminants of polynomial systems* (`arXiv:2509.02963v2`,
`260213.tex` revision dated 2026-02-14).

## Main declarations

- **Subset predicates and polymatroid classes**: `IsEssentialSet`, `IsEssential`, `IsIndepSet`,
  `IsIndep`, `IsDepSet`, `IsDep`, `IsIrreducibleSet`, `IsIrreducible`, `IsBKSet`, `IsBK`.
- **Restriction bridges**: `restrict_isEssentialSet_iff`, `restrict_isEssential_iff`,
  `restrict_isIndepSet_iff`, `restrict_isIndep_iff`, `restrict_isDepSet_iff`,
  `restrict_isDep_iff`, `restrict_isIrreducibleSet_iff`, `restrict_isIrreducible_iff`,
  `restrict_isBKSet_iff`, `restrict_isBK_iff`.
- **Bundled BK-set carrier**: `BKSet` with `SetLike`, `PartialOrder`, `ext`, `Finite`,
  `OrderBot`, and `Inhabited` instances.

## Source correspondence

Corresponds to `260213.tex` (Introduction, ll. 132–150):
- Essential subsets and polymatroids: `IsEssentialSet`, `IsEssential`, `restrict_isEssential_iff`.
- Independent/dependent subsets and polymatroids: `IsIndepSet`, `IsIndep`, `IsDepSet`, `IsDep`,
  `restrict_isIndep_iff`, `restrict_isDep_iff`.
- Irreducible subsets and polymatroids: `IsIrreducibleSet`, `IsIrreducible`,
  `restrict_isIrreducible_iff`.
- BK-sets and BK-polymatroids: `IsBKSet`, `IsBK`, `BKSet`, `restrict_isBKSet_iff`,
  `restrict_isBK_iff`.

## Formalization Notes
None.
-/

namespace Papers.arxiv_2509_02963

public section

open Set Function Polymatroid
open scoped Matroid

section CoreDefs
variable {α : Type*} {P : Polymatroid α}

/-- A subset `I ⊆ P.E` is essential in `P` if `P.defect I < P.defect J` for every `J ⊂ I`. -/
@[expose] def IsEssentialSet (P : Polymatroid α) (I : Set α) : Prop :=
  I ⊆ P.E ∧ ∀ J, J ⊂ I → P.defect I < P.defect J

/-- Unfolded definition of `IsEssentialSet`. -/
lemma isEssentialSet_def (P : Polymatroid α) (I : Set α) :
    IsEssentialSet P I ↔ I ⊆ P.E ∧ ∀ J, J ⊂ I → P.defect I < P.defect J := Iff.rfl

lemma IsEssentialSet.subset_ground {I : Set α} (h : IsEssentialSet P I) : I ⊆ P.E := h.1

lemma IsEssentialSet.defect_lt {I J : Set α} (h : IsEssentialSet P I) (hJ : J ⊂ I) :
    P.defect I < P.defect J := h.2 J hJ

@[simp] lemma isEssentialSet_empty (P : Polymatroid α) : IsEssentialSet P ∅ :=
  ⟨empty_subset _, fun _ h ↦ (h.ne (subset_empty_iff.mp h.subset)).elim⟩

/-- A polymatroid `P` is essential if its ground set `P.E` is essential in `P`. -/
@[expose] def IsEssential (P : Polymatroid α) : Prop := IsEssentialSet P P.E

/-- Unfolded definition of `IsEssential`. -/
lemma isEssential_def (P : Polymatroid α) : IsEssential P ↔ IsEssentialSet P P.E := Iff.rfl

lemma isEssential_iff (P : Polymatroid α) :
    IsEssential P ↔ ∀ J, J ⊂ P.E → P.defect P.E < P.defect J :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨Subset.rfl, h⟩⟩

/-- A subset `I ⊆ P.E` is independent in `P` if `0 ≤ P.defect J` for every `J ⊆ I`. -/
@[expose] def IsIndepSet (P : Polymatroid α) (I : Set α) : Prop :=
  I ⊆ P.E ∧ ∀ J ⊆ I, 0 ≤ P.defect J

/-- Unfolded definition of `IsIndepSet`. -/
lemma isIndepSet_def (P : Polymatroid α) (I : Set α) :
    IsIndepSet P I ↔ I ⊆ P.E ∧ ∀ J ⊆ I, 0 ≤ P.defect J := Iff.rfl

lemma IsIndepSet.subset_ground {I : Set α} (h : IsIndepSet P I) : I ⊆ P.E := h.1

lemma IsIndepSet.defect_nonneg {I J : Set α} (h : IsIndepSet P I) (hJ : J ⊆ I) :
    0 ≤ P.defect J := h.2 J hJ

lemma IsIndepSet.ncard_le_rk {I : Set α} (h : IsIndepSet P I) : I.ncard ≤ P.rk I := by
  have h0 := h.defect_nonneg Subset.rfl
  rw [defect_of_subset h.subset_ground] at h0; omega

/-- The empty set is independent in every polymatroid `P`. -/
lemma isIndepSet_empty (P : Polymatroid α) : IsIndepSet P ∅ :=
  ⟨empty_subset _, fun J hJ ↦ by rw [subset_empty_iff.mp hJ, defect_empty]⟩

lemma IsIndepSet.subset {I J : Set α} (hI : IsIndepSet P I) (hJI : J ⊆ I) : IsIndepSet P J :=
  ⟨hJI.trans hI.1, fun K hKJ ↦ hI.2 K (hKJ.trans hJI)⟩

/-- A polymatroid `P` is independent if `P.E` is an independent set of `P`. -/
class IsIndep (P : Polymatroid α) : Prop where
  /-- The ground set `P.E` is an independent set of `P`. -/
  indep_ground : IsIndepSet P P.E

lemma isIndep_iff (P : Polymatroid α) : IsIndep P ↔ IsIndepSet P P.E :=
  ⟨fun h ↦ h.indep_ground, fun h ↦ ⟨h⟩⟩

lemma isIndep_iff_forall_defect_nonneg (P : Polymatroid α) :
    IsIndep P ↔ ∀ J ⊆ P.E, 0 ≤ P.defect J := by
  rw [isIndep_iff, isIndepSet_def, and_iff_right Subset.rfl]

lemma IsIndep.isIndepSet_of_subset [IsIndep P] {I : Set α} (hI : I ⊆ P.E) : IsIndepSet P I :=
  IsIndep.indep_ground.subset hI

lemma IsIndep.defect_nonneg [IsIndep P] (X : Set α) : 0 ≤ P.defect X := by
  rw [← P.defect_inter_ground X]
  exact IsIndep.indep_ground.defect_nonneg inter_subset_right

/-- A subset `I ⊆ P.E` is dependent in `P` if some `J ⊆ I` satisfies `P.defect J < 0`. -/
@[expose] def IsDepSet (P : Polymatroid α) (I : Set α) : Prop :=
  I ⊆ P.E ∧ ∃ J ⊆ I, P.defect J < 0

/-- Unfolded definition of `IsDepSet`. -/
lemma isDepSet_def (P : Polymatroid α) (I : Set α) :
    IsDepSet P I ↔ I ⊆ P.E ∧ ∃ J ⊆ I, P.defect J < 0 := Iff.rfl

lemma IsDepSet.subset_ground {I : Set α} (h : IsDepSet P I) : I ⊆ P.E := h.1

lemma isDepSet_iff_not_isIndepSet {I : Set α} (hI : I ⊆ P.E) :
    IsDepSet P I ↔ ¬ IsIndepSet P I := by
  rw [isDepSet_def, isIndepSet_def, and_iff_right hI, and_iff_right hI]; push Not; rfl

/-- A polymatroid `P` is dependent if its ground set `P.E` is dependent in `P`. -/
@[expose] def IsDep (P : Polymatroid α) : Prop := IsDepSet P P.E

/-- Unfolded definition of `IsDep`. -/
lemma isDep_def (P : Polymatroid α) : IsDep P ↔ IsDepSet P P.E := Iff.rfl

lemma isDep_iff_not_isIndep (P : Polymatroid α) : IsDep P ↔ ¬ IsIndep P := by
  rw [isDep_def, isIndep_iff, isDepSet_iff_not_isIndepSet Subset.rfl]

/-- A subset `I ⊆ P.E` is irreducible in `P` if `I` is nonempty, independent, and every nonempty
proper subset `J ⊂ I` has strictly positive defect `0 < P.defect J`. -/
@[expose] def IsIrreducibleSet (P : Polymatroid α) (I : Set α) : Prop :=
  I.Nonempty ∧ IsIndepSet P I ∧ ∀ J, J.Nonempty → J ⊂ I → 0 < P.defect J

/-- Unfolded definition of `IsIrreducibleSet`. -/
lemma isIrreducibleSet_def (P : Polymatroid α) (I : Set α) :
    IsIrreducibleSet P I ↔
      I.Nonempty ∧ IsIndepSet P I ∧ ∀ J, J.Nonempty → J ⊂ I → 0 < P.defect J := Iff.rfl

lemma IsIrreducibleSet.nonempty {I : Set α} (h : IsIrreducibleSet P I) : I.Nonempty := h.1

lemma IsIrreducibleSet.isIndepSet {I : Set α} (h : IsIrreducibleSet P I) : IsIndepSet P I := h.2.1

lemma IsIrreducibleSet.subset_ground {I : Set α} (h : IsIrreducibleSet P I) : I ⊆ P.E :=
  h.isIndepSet.subset_ground

lemma IsIrreducibleSet.defect_pos {I J : Set α} (h : IsIrreducibleSet P I)
    (hJne : J.Nonempty) (hJI : J ⊂ I) : 0 < P.defect J := h.2.2 J hJne hJI

/-- A polymatroid `P` is irreducible if `P.E` is an irreducible set of `P`. -/
@[expose] def IsIrreducible (P : Polymatroid α) : Prop := IsIrreducibleSet P P.E

/-- Unfolded definition of `IsIrreducible`. -/
lemma isIrreducible_def (P : Polymatroid α) : IsIrreducible P ↔ IsIrreducibleSet P P.E := Iff.rfl

/-- A subset `K ⊆ P.E` is a BK-set of `P` if `K` is independent in `P` and `P.defect K = 0`. -/
@[expose] def IsBKSet (P : Polymatroid α) (K : Set α) : Prop := IsIndepSet P K ∧ P.defect K = 0

/-- Unfolded definition of `IsBKSet`. -/
lemma isBKSet_def (P : Polymatroid α) (K : Set α) :
    IsBKSet P K ↔ IsIndepSet P K ∧ P.defect K = 0 := Iff.rfl

@[simp] lemma isBKSet_empty (P : Polymatroid α) : IsBKSet P ∅ :=
  ⟨isIndepSet_empty P, P.defect_empty⟩

lemma IsBKSet.isIndepSet {K : Set α} (h : IsBKSet P K) : IsIndepSet P K := h.1

lemma IsBKSet.subset_ground {K : Set α} (h : IsBKSet P K) : K ⊆ P.E := h.1.subset_ground

lemma IsBKSet.defect_eq_zero {K : Set α} (h : IsBKSet P K) : P.defect K = 0 := h.2

lemma IsBKSet.rk_eq_ncard {K : Set α} (h : IsBKSet P K) : P.rk K = K.ncard := by
  have hd := h.defect_eq_zero; rw [defect_of_subset h.subset_ground] at hd; omega

lemma IsIndep.isBKSet_iff_defect_eq_zero [IsIndep P] {K : Set α} (hK : K ⊆ P.E) :
    IsBKSet P K ↔ P.defect K = 0 :=
  ⟨IsBKSet.defect_eq_zero, fun h ↦ ⟨IsIndep.isIndepSet_of_subset hK, h⟩⟩

/-- A polymatroid `P` is a BK-polymatroid if `P` is independent and `P.defect P.E = 0`. -/
class IsBK (P : Polymatroid α) : Prop extends IsIndep P where
  /-- The ground set `P.E` has zero defect. -/
  defect_ground : P.defect P.E = 0

lemma isBK_iff (P : Polymatroid α) : IsBK P ↔ IsBKSet P P.E :=
  ⟨fun h ↦ ⟨h.indep_ground, h.defect_ground⟩,
    fun h ↦ { indep_ground := h.1, defect_ground := h.2 }⟩

lemma IsBK.isBKSet_ground [IsBK P] : IsBKSet P P.E := ⟨IsIndep.indep_ground, IsBK.defect_ground⟩

lemma IsBK.r_eq_ncard [IsBK P] : P.r = P.E.ncard := by
  rw [r_def]; exact IsBK.isBKSet_ground.rk_eq_ncard

/-- The empty polymatroid `Polymatroid.emptyOn α` is a BK-polymatroid. -/
instance instIsBKEmpty (α : Type*) : IsBK (Polymatroid.emptyOn α) :=
  (isBK_iff _).mpr (by simp [isBKSet_def, isIndepSet_empty])

/-- Restricting any polymatroid `P` to `∅` produces a BK-polymatroid. -/
instance instIsBKRestrictEmpty (P : Polymatroid α) : IsBK (P.restrict ∅) :=
  (isBK_iff _).mpr (by simp [isBKSet_def, isIndepSet_empty])

lemma restrict_isEssentialSet_iff {R I : Set α} :
    IsEssentialSet (P.restrict R) I ↔ IsEssentialSet P I ∧ I ⊆ R := by
  rw [isEssentialSet_def, isEssentialSet_def, restrict_ground, subset_inter_iff]
  refine ⟨fun ⟨⟨hIE, hIR⟩, hlt⟩ ↦ ⟨⟨hIE, fun J hJI ↦ ?_⟩, hIR⟩,
    fun ⟨⟨hIE, hlt⟩, hIR⟩ ↦ ⟨⟨hIE, hIR⟩, fun J hJI ↦ ?_⟩⟩
  · have hsub := subset_inter hIE hIR
    simpa only [restrict_defect_of_subset hsub,
      restrict_defect_of_subset (hJI.subset.trans hsub)] using hlt J hJI
  · have hsub := subset_inter hIE hIR
    rw [restrict_defect_of_subset hsub, restrict_defect_of_subset (hJI.subset.trans hsub)]
    exact hlt J hJI

/-- For `R ⊆ P.E`, `P.restrict R` is essential iff `R` is an essential set of `P`. -/
theorem restrict_isEssential_iff {R : Set α} (hR : R ⊆ P.E) :
    IsEssential (P.restrict R) ↔ IsEssentialSet P R := by
  rw [isEssential_def, restrict_isEssentialSet_iff, restrict_ground,
    inter_eq_self_of_subset_right hR, and_iff_left Subset.rfl]

lemma restrict_isIndepSet_iff {R I : Set α} :
    IsIndepSet (P.restrict R) I ↔ IsIndepSet P I ∧ I ⊆ R := by
  rw [isIndepSet_def, isIndepSet_def, restrict_ground, subset_inter_iff]
  refine ⟨fun ⟨⟨hIE, hIR⟩, hnn⟩ ↦ ⟨⟨hIE, fun J hJI ↦ ?_⟩, hIR⟩,
    fun ⟨⟨hIE, hnn⟩, hIR⟩ ↦ ⟨⟨hIE, hIR⟩, fun J hJI ↦ ?_⟩⟩
  · simpa only [restrict_defect_of_subset (hJI.trans (subset_inter hIE hIR))] using hnn J hJI
  · rw [restrict_defect_of_subset (hJI.trans (subset_inter hIE hIR))]; exact hnn J hJI

/-- For `R ⊆ P.E`, `P.restrict R` is independent iff `R` is an independent set of `P`. -/
theorem restrict_isIndep_iff {R : Set α} (hR : R ⊆ P.E) :
    IsIndep (P.restrict R) ↔ IsIndepSet P R := by
  rw [isIndep_iff, restrict_isIndepSet_iff, restrict_ground,
    inter_eq_self_of_subset_right hR, and_iff_left Subset.rfl]

lemma restrict_isDepSet_iff {R I : Set α} :
    IsDepSet (P.restrict R) I ↔ IsDepSet P I ∧ I ⊆ R := by
  rw [isDepSet_def, isDepSet_def, restrict_ground, subset_inter_iff]
  refine ⟨fun ⟨⟨hIE, hIR⟩, J, hJI, hlt⟩ ↦ ⟨⟨hIE, J, hJI, ?_⟩, hIR⟩,
    fun ⟨⟨hIE, J, hJI, hlt⟩, hIR⟩ ↦ ⟨⟨hIE, hIR⟩, J, hJI, ?_⟩⟩
  · rwa [restrict_defect_of_subset (hJI.trans (subset_inter hIE hIR))] at hlt
  · rw [restrict_defect_of_subset (hJI.trans (subset_inter hIE hIR))]; exact hlt

/-- For `R ⊆ P.E`, `P.restrict R` is dependent iff `R` is a dependent set of `P`. -/
theorem restrict_isDep_iff {R : Set α} (hR : R ⊆ P.E) :
    IsDep (P.restrict R) ↔ IsDepSet P R := by
  rw [isDep_def, restrict_isDepSet_iff, restrict_ground,
    inter_eq_self_of_subset_right hR, and_iff_left Subset.rfl]

lemma restrict_isIrreducibleSet_iff {R I : Set α} :
    IsIrreducibleSet (P.restrict R) I ↔ IsIrreducibleSet P I ∧ I ⊆ R := by
  rw [isIrreducibleSet_def, isIrreducibleSet_def, restrict_isIndepSet_iff]
  refine ⟨fun ⟨hne, ⟨hInd, hIR⟩, hpos⟩ ↦ ⟨⟨hne, hInd, fun J hJne hJI ↦ ?_⟩, hIR⟩,
    fun ⟨⟨hne, hInd, hpos⟩, hIR⟩ ↦ ⟨hne, ⟨hInd, hIR⟩, fun J hJne hJI ↦ ?_⟩⟩
  · simpa only [restrict_defect_of_subset
      (hJI.subset.trans (subset_inter hInd.subset_ground hIR))] using hpos J hJne hJI
  · rw [restrict_defect_of_subset (hJI.subset.trans (subset_inter hInd.subset_ground hIR))]
    exact hpos J hJne hJI

/-- For `R ⊆ P.E`, `P.restrict R` is irreducible iff `R` is an irreducible set of `P`. -/
theorem restrict_isIrreducible_iff {R : Set α} (hR : R ⊆ P.E) :
    IsIrreducible (P.restrict R) ↔ IsIrreducibleSet P R := by
  rw [isIrreducible_def, restrict_isIrreducibleSet_iff, restrict_ground,
    inter_eq_self_of_subset_right hR, and_iff_left Subset.rfl]

/-- BK-sets of `P.restrict R` are precisely the BK-sets of `P` contained in `R`. -/
theorem restrict_isBKSet_iff {R K : Set α} :
    IsBKSet (P.restrict R) K ↔ IsBKSet P K ∧ K ⊆ R := by
  rw [isBKSet_def, isBKSet_def, restrict_isIndepSet_iff]
  refine ⟨fun ⟨⟨hInd, hKR⟩, hd⟩ ↦ ⟨⟨hInd, ?_⟩, hKR⟩,
    fun ⟨⟨hInd, hd⟩, hKR⟩ ↦ ⟨⟨hInd, hKR⟩, ?_⟩⟩
  · rwa [restrict_defect_of_subset (subset_inter hInd.subset_ground hKR)] at hd
  · rw [restrict_defect_of_subset (subset_inter hInd.subset_ground hKR)]; exact hd

/-- For `R ⊆ P.E`, `P.restrict R` is a BK-polymatroid iff `R` is a BK-set of `P`. -/
theorem restrict_isBK_iff {R : Set α} (hR : R ⊆ P.E) :
    IsBK (P.restrict R) ↔ IsBKSet P R := by
  rw [isBK_iff, restrict_isBKSet_iff, restrict_ground,
    inter_eq_self_of_subset_right hR, and_iff_left Subset.rfl]

/-- A bundled BK-set of a polymatroid `P`: an independent ground subset `K ⊆ P.E` of zero defect. -/
structure BKSet (P : Polymatroid α) where
  /-- The underlying subset of `P.E`. -/
  carrier : Set α
  /-- Proof that `carrier` is a BK-set of `P`. -/
  isBKSet : IsBKSet P carrier

namespace BKSet

/-- `SetLike` structure on `BKSet P` by inclusion in `Set α`. -/
instance instSetLike : SetLike (BKSet P) α where
  coe := BKSet.carrier
  coe_injective K₁ K₂ h := by cases K₁; cases K₂; congr

/-- Partial order on `BKSet P` ordered by set inclusion. -/
instance instPartialOrder : PartialOrder (BKSet P) := .ofSetLike (BKSet P)

@[simp, grind =] lemma mem_carrier {K : BKSet P} {e : α} :
    e ∈ K.carrier ↔ e ∈ (K : Set α) := Iff.rfl

@[simp, norm_cast] lemma coe_mk (K : Set α) (hK : IsBKSet P K) :
    ((⟨K, hK⟩ : BKSet P) : Set α) = K := rfl

@[simp, grind =] lemma mem_mk {K : Set α} {hK : IsBKSet P K} {e : α} :
    e ∈ (⟨K, hK⟩ : BKSet P) ↔ e ∈ K := Iff.rfl

/-- Extensionality for bundled BK-sets of `P`. -/
@[ext] theorem ext {K₁ K₂ : BKSet P} (h : ∀ e, e ∈ K₁ ↔ e ∈ K₂) : K₁ = K₂ := SetLike.ext h

lemma coe_isBKSet (K : BKSet P) : IsBKSet P (K : Set α) := K.isBKSet

lemma subset_ground (K : BKSet P) : (K : Set α) ⊆ P.E := K.isBKSet.subset_ground

lemma coe_isIndepSet (K : BKSet P) : IsIndepSet P (K : Set α) := K.isBKSet.isIndepSet

lemma defect_coe (K : BKSet P) : P.defect (K : Set α) = 0 := K.isBKSet.defect_eq_zero

lemma rk_coe (K : BKSet P) : P.rk (K : Set α) = (K : Set α).ncard := K.isBKSet.rk_eq_ncard

/-- Every polymatroid `P` has only finitely many BK-sets. -/
instance instFinite (P : Polymatroid α) : Finite (BKSet P) :=
  let _ : Finite {S : Set α | S ⊆ P.E} := P.finite_ground.finite_subsets.to_subtype
  Finite.of_injective (fun K : BKSet P ↦ (⟨K, K.subset_ground⟩ : {S : Set α | S ⊆ P.E}))
    fun _ _ h ↦ SetLike.coe_injective (Subtype.mk.inj h)

/-- Bottom element `⊥ = ∅` of `BKSet P`. -/
instance instOrderBot : OrderBot (BKSet P) where
  bot := ⟨∅, isBKSet_empty P⟩
  bot_le _ := empty_subset _

/-- `BKSet P` is inhabited by `⊥` (`∅`). -/
instance instInhabited : Inhabited (BKSet P) := ⟨⊥⟩

@[simp, norm_cast] lemma coe_bot : ((⊥ : BKSet P) : Set α) = ∅ := rfl

end BKSet

end CoreDefs

end

end Papers.arxiv_2509_02963
