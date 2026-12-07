module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro González Nevado, "Order
   Structures around Evolution Algebras", arXiv:2505.01444v1, https://arxiv.org/abs/2505.01444.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2505_01444.Preliminaries
public import Papers.arxiv_2505_01444.ExtensionSubstructures
public import Papers.arxiv_2505_01444.BrsetOrder
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Evolution Ideal Lattices, Generation Over/Below, and Cuts of Unicity

This module formalizes the evolution-ideal evlattice theory, definable lattices over and below a
subset, Zorn's theorem, cuts of unicity, and uniqueness criteria for extrema from Section 3 of
Alejandro González Nevado's *Order Structures around Evolution Algebras* (`arXiv:2505.01444v1`).

## Main declarations

- **Evolution ideals and generation over/below**: `TwoSidedIdeal`, `evlattid`, `evido`, `minEvid`,
  `evidb`, `maxEvid`, `unique_minEvid_eq_sInf`, `unique_maxEvid_eq_biUnion`,
  `evidb_eq_empty_of_zero_not_mem`, `IsInfSemilatticedForEvId`, `IsSupSemilatticedForEvId`,
  `IsLatticedForEvId`, `not_forall_existsUnique_maxEvid_without_zero_mem`, and 1D diagonal
  witnesses.
- **Evlattice structure for evolution and arbitrary algebras**: `evinfSet`, `evsupSet`, `evinfPair`,
  `evsupPair`, `isEvLattice_evlattid`, `evlattid_isEvLatticeSet`, the 3D commutative
  counterexample `peaAlg` (`not_isEvolutionAlgebra_peaAlg`, `minEvid_pea_empty`), and the sharp
  repaired arbitrary-algebra theorem `isEvLattice_evlattid_of_bounded`.
- **Definable lattices over/below `S`, Zorn, and cuts of unicity**: `OverEvid`, `BelowEvid`,
  `exists_maximal_overEvid`, `exists_maximal_belowEvid`, `IsCutOfOverUnicity`,
  `IsCutOfBelowUnicity`, `over_unicity_extrema`, `below_unicity_extrema`,
  `over_unicity_extrema_of_unique_max`, `over_unicity_empty_of_not_subset_unique_max`,
  `over_unicity_of_exists_le_inf`, `below_unicity_of_exists_sup_le`, and joint non-vacuity
  witnesses on `OfMatrix (diagMatrix (Fin 2) ℚ)`.

## Source correspondence

- `main.tex`, Section 3 (lines 495–646):
  - Arbitrary-algebra evolution ideals, `Evido`, `MinEvid`, `Evidb`, `MaxEvid`, and latticed
    algebras (lines 495–543).
  - Evlattice structure for evolution algebras and arbitrary algebras (lines 547–561).
  - Definable lattices over/below `S`, Zorn's theorem, cuts of unicity, uniqueness theorems,
    unique maximal evolution ideal remark, and finite-dimensional restatement (lines 577–646).

## Formalization notes

- In `arXiv:2505.01444v1` (line 528), the definition of a supremum-semilatticed algebra quantifies
  over all subsets `S ⊆ A` without requiring `0 ∈ S`. For `S = ∅` (or any `S` omitting `0`),
  `Evidb(S) = ∅` and `MaxEvid(S) = ∅` (`evidb_eq_empty_of_zero_not_mem`,
  `not_forall_existsUnique_maxEvid_without_zero_mem`). Requiring `0 ∈ S` in
  `IsSupSemilatticedForEvId` resolves this.
- In `arXiv:2505.01444v1` (line 559), the nonemptiness claim for `MinEvid(X ∪ Y)` in an arbitrary
  algebra fails when `X, Y` are evolution ideals with no common evolution ideal above them. The 3D
  commutative algebra `peaAlg` provides a counterexample (`minEvid_pea_empty`), while
  `evlattid_isEvLatticeSet` and `isEvLattice_evlattid_of_bounded` give the partial-set and
  sharp bounded versions.
-/

public section

namespace Papers.arxiv_2505_01444

/-! ### 1. Two-sided ideals, evolution ideals, and generation over/below -/

section IdealGeneration

/-- The complete lattice of two-sided ideals of `A` over `K`. -/
abbrev TwoSidedIdeal (K A : Type*) [Semiring K] [NonUnitalNonAssocSemiring A]
    [Module K A] : Type _ :=
  twoSidedIdealOver K (∅ : Set A)

/-- The set `evlattid(A)` of two-sided evolution ideals of `A`. -/
def evlattid (K A : Type*) [CommSemiring K] [NonUnitalNonAssocSemiring A] [Module K A] :
    Set (TwoSidedIdeal K A) :=
  {I | IsEvolutionIdeal K I.1}

/-- The set `Evido(S)` of evolution ideals of `A` containing `S`. -/
def evido (K : Type*) {A : Type*} [CommSemiring K] [NonUnitalNonAssocSemiring A] [Module K A]
    (S : Set A) : Set (TwoSidedIdeal K A) :=
  {I ∈ evlattid K A | S ⊆ (I : Set A)}

/-- The set `MinEvid(S)` of minimal evolution ideals of `A` containing `S`. -/
def minEvid (K : Type*) {A : Type*} [CommSemiring K] [NonUnitalNonAssocSemiring A] [Module K A]
    (S : Set A) : Set (TwoSidedIdeal K A) :=
  {B ∈ evido K S | ∀ C ∈ evido K S, C ≤ B → C = B}

/-- The set `Evidb(S)` of evolution ideals of `A` contained in `S`. -/
def evidb (K : Type*) {A : Type*} [CommSemiring K] [NonUnitalNonAssocSemiring A] [Module K A]
    (S : Set A) : Set (TwoSidedIdeal K A) :=
  {I ∈ evlattid K A | (I : Set A) ⊆ S}

/-- The set `MaxEvid(S)` of maximal evolution ideals of `A` contained in `S`. -/
def maxEvid (K : Type*) {A : Type*} [CommSemiring K] [NonUnitalNonAssocSemiring A] [Module K A]
    (S : Set A) : Set (TwoSidedIdeal K A) :=
  {B ∈ evidb K S | ∀ C ∈ evidb K S, B ≤ C → B = C}

section BasicHelpers

variable {K A : Type*} [CommSemiring K] [NonUnitalNonAssocSemiring A] [Module K A]

theorem TwoSidedIdeal.coe_sup_submodule (X Y : TwoSidedIdeal K A) :
    (X ⊔ Y).1 = X.1 ⊔ Y.1 := by rfl

theorem TwoSidedIdeal.coe_bot_submodule :
    (⊥ : TwoSidedIdeal K A).1 = (⊥ : Submodule K A) := by
  rw [twoSidedIdealOver.coe_bot, tidSpan_empty]

theorem TwoSidedIdeal.coe_top_submodule :
    (⊤ : TwoSidedIdeal K A).1 = (⊤ : Submodule K A) := by rfl

theorem TwoSidedIdeal.coe_sInf_set (T : Set (TwoSidedIdeal K A)) :
    ((sInf T : TwoSidedIdeal K A) : Set A) = ⋂ I ∈ T, (I : Set A) := by
  change ((sInf (Subtype.val '' T) : Submodule K A) : Set A) = _
  rw [Submodule.coe_sInf]
  ext x
  simp only [Set.mem_iInter, SetLike.mem_coe]
  exact ⟨fun h I hI ↦ h I.1 (Set.mem_image_of_mem _ hI),
    fun h _ ⟨I, hI, hJ⟩ ↦ hJ ▸ h I hI⟩

theorem evlattid_def :
    evlattid K A = {I : TwoSidedIdeal K A | IsEvolutionIdeal K I.1} := by rfl

@[simp, grind =] theorem mem_evlattid_iff {I : TwoSidedIdeal K A} :
    I ∈ evlattid K A ↔ IsEvolutionIdeal K I.1 := Iff.rfl

theorem bot_mem_evlattid : (⊥ : TwoSidedIdeal K A) ∈ evlattid K A := by
  rw [mem_evlattid_iff, TwoSidedIdeal.coe_bot_submodule]
  exact isEvolutionIdeal_bot

theorem top_mem_evlattid_iff [IsScalarTower K A A] [SMulCommClass K A A] :
    (⊤ : TwoSidedIdeal K A) ∈ evlattid K A ↔ EvolutionAlgebra.IsEvolutionAlgebra K A :=
  isEvolutionIdeal_top_iff

theorem evido_def (S : Set A) :
    evido K S = {I : TwoSidedIdeal K A | I ∈ evlattid K A ∧ S ⊆ (I : Set A)} := by rfl

theorem minEvid_def (S : Set A) :
    minEvid K S = {B ∈ evido K S | ∀ C ∈ evido K S, C ≤ B → C = B} := by rfl

theorem evidb_def (S : Set A) :
    evidb K S = {I : TwoSidedIdeal K A | I ∈ evlattid K A ∧ (I : Set A) ⊆ S} := by rfl

theorem maxEvid_def (S : Set A) :
    maxEvid K S = {B ∈ evidb K S | ∀ C ∈ evidb K S, B ≤ C → B = C} := by rfl

@[grind =] theorem mem_evido_iff {S : Set A} {I : TwoSidedIdeal K A} :
    I ∈ evido K S ↔ I ∈ evlattid K A ∧ S ⊆ (I : Set A) := Iff.rfl

@[grind =] theorem mem_minEvid_iff {S : Set A} {B : TwoSidedIdeal K A} :
    B ∈ minEvid K S ↔ B ∈ evido K S ∧ ∀ C ∈ evido K S, C ≤ B → C = B := Iff.rfl

@[grind =] theorem mem_evidb_iff {S : Set A} {I : TwoSidedIdeal K A} :
    I ∈ evidb K S ↔ I ∈ evlattid K A ∧ (I : Set A) ⊆ S := Iff.rfl

@[grind =] theorem mem_maxEvid_iff {S : Set A} {B : TwoSidedIdeal K A} :
    B ∈ maxEvid K S ↔ B ∈ evidb K S ∧ ∀ C ∈ evidb K S, B ≤ C → B = C := Iff.rfl

theorem evido_subset_evlattid (S : Set A) : evido K S ⊆ evlattid K A := fun _ h ↦ h.1

theorem evidb_subset_evlattid (S : Set A) : evidb K S ⊆ evlattid K A := fun _ h ↦ h.1

theorem bot_mem_evidb_iff {S : Set A} : (⊥ : TwoSidedIdeal K A) ∈ evidb K S ↔ (0 : A) ∈ S := by
  refine ⟨fun h ↦ h.2 (by change (0 : A) ∈ (⊥ : TwoSidedIdeal K A).1; exact Submodule.zero_mem _),
    fun h0 ↦ ⟨bot_mem_evlattid, fun x hx ↦ ?_⟩⟩
  have hmem : x ∈ (⊥ : Submodule K A) := by
    rw [← TwoSidedIdeal.coe_bot_submodule]; exact hx
  rwa [(Submodule.mem_bot K).mp hmem]

theorem evidb_eq_empty_of_zero_not_mem {S : Set A} (h0 : (0 : A) ∉ S) : evidb K S = ∅ := by
  ext I; simp only [Set.mem_empty_iff_false, iff_false]; exact fun hI ↦ h0 (hI.2 I.1.zero_mem)

theorem maxEvid_eq_empty_of_zero_not_mem {S : Set A} (h0 : (0 : A) ∉ S) : maxEvid K S = ∅ := by
  ext B; simp only [Set.mem_empty_iff_false, iff_false]
  exact fun hB ↦ by simpa [evidb_eq_empty_of_zero_not_mem h0] using hB.1

theorem mem_evido_union_iff_sup_le (X Y C : TwoSidedIdeal K A) :
    C ∈ evido K ((X : Set A) ∪ (Y : Set A)) ↔ C ∈ evlattid K A ∧ X ⊔ Y ≤ C := by
  simp only [mem_evido_iff, Set.union_subset_iff, and_congr_right_iff]
  intro _; rw [sup_le_iff]; rfl

theorem mem_evidb_inter_iff_le_inf (X Y C : TwoSidedIdeal K A) :
    C ∈ evidb K ((X : Set A) ∩ (Y : Set A)) ↔ C ∈ evlattid K A ∧ C ≤ X ⊓ Y := by
  simp only [mem_evidb_iff, Set.subset_inter_iff, and_congr_right_iff]
  intro _; rw [le_inf_iff]; rfl

theorem self_mem_maxEvid_inter_of_le {X Y : TwoSidedIdeal K A}
    (hX : X ∈ evlattid K A) (hXY : X ≤ Y) :
    X ∈ maxEvid K ((X : Set A) ∩ (Y : Set A)) := by
  rw [mem_maxEvid_iff, mem_evidb_inter_iff_le_inf]
  refine ⟨⟨hX, le_inf le_rfl hXY⟩, fun C hC hXC ↦ ?_⟩
  rw [mem_evidb_inter_iff_le_inf] at hC
  exact le_antisymm hXC (le_trans hC.2 inf_le_left)

theorem self_mem_minEvid_union_of_le {X Y : TwoSidedIdeal K A}
    (hY : Y ∈ evlattid K A) (hXY : X ≤ Y) :
    Y ∈ minEvid K ((X : Set A) ∪ (Y : Set A)) := by
  rw [mem_minEvid_iff, mem_evido_union_iff_sup_le]
  refine ⟨⟨hY, sup_le hXY le_rfl⟩, fun C hC hCY ↦ ?_⟩
  rw [mem_evido_union_iff_sup_le] at hC
  exact le_antisymm hCY (le_trans le_sup_right hC.2)

end BasicHelpers

section FiniteDimHelpers

variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A] [FiniteDimensional K A]

theorem minEvid_nonempty_of_mem_evido {S : Set A} {C : TwoSidedIdeal K A} (hC : C ∈ evido K S) :
    ∃ M ∈ minEvid K S, M ≤ C := by
  classical
  have hex : ∃ n : ℕ, ∃ M ∈ evido K S, M ≤ C ∧ Module.finrank K M.1 = n :=
    ⟨Module.finrank K C.1, C, hC, le_rfl, rfl⟩
  obtain ⟨M, hM, hMC, hrank⟩ := Nat.find_spec hex
  refine ⟨M, ⟨hM, fun B hB hBM ↦ ?_⟩, hMC⟩
  by_contra hne
  have hlt : B.1 < M.1 := lt_of_le_of_ne hBM fun h ↦ hne (Subtype.ext h)
  have hrank_lt : Module.finrank K B.1 < Nat.find hex :=
    hrank ▸ Submodule.finrank_lt_finrank_of_lt hlt
  exact Nat.find_min hex hrank_lt ⟨B, hB, hBM.trans hMC, rfl⟩

theorem maxEvid_nonempty_of_mem_evidb {S : Set A} {C : TwoSidedIdeal K A} (hC : C ∈ evidb K S) :
    ∃ M ∈ maxEvid K S, C ≤ M := by
  classical
  have hex : ∃ d : ℕ, ∃ M ∈ evidb K S,
      C ≤ M ∧ Module.finrank K A - Module.finrank K M.1 = d :=
    ⟨Module.finrank K A - Module.finrank K C.1, C, hC, le_rfl, rfl⟩
  obtain ⟨M, hM, hCM, hdiff⟩ := Nat.find_spec hex
  refine ⟨M, ⟨hM, fun B hB hMB ↦ ?_⟩, hCM⟩
  by_contra hne
  have hlt : M.1 < B.1 := lt_of_le_of_ne hMB fun h ↦ hne (Subtype.ext h)
  have hrank_lt : Module.finrank K M.1 < Module.finrank K B.1 :=
    Submodule.finrank_lt_finrank_of_lt hlt
  have hB_le : Module.finrank K B.1 ≤ Module.finrank K A := Submodule.finrank_le B.1
  have hdiff_lt : Module.finrank K A - Module.finrank K B.1 < Nat.find hex := by omega
  exact Nat.find_min hex hdiff_lt ⟨B, hB, hCM.trans hMB, rfl⟩

/-- If `MinEvid(S)` has a unique element `B`, then `B = sInf (Evido(S))` in `TwoSidedIdeal K A`
and `(B : Set A) = ⋂ C ∈ Evido(S), C`. -/
theorem unique_minEvid_eq_sInf {S : Set A} (huniq : ∃! B : TwoSidedIdeal K A, B ∈ minEvid K S) :
    ∃ B ∈ minEvid K S,
      B = sInf (evido K S) ∧ (B : Set A) = ⋂ C ∈ evido K S, (C : Set A) := by
  obtain ⟨B, hB, hBu⟩ := huniq
  have hle : ∀ C ∈ evido K S, B ≤ C := fun C hC ↦ by
    obtain ⟨M, hM, hMC⟩ := minEvid_nonempty_of_mem_evido hC
    rwa [← hBu M hM]
  have hEq : B = sInf (evido K S) := le_antisymm (le_sInf hle) (sInf_le hB.1)
  refine ⟨B, hB, hEq, ?_⟩
  rw [hEq, TwoSidedIdeal.coe_sInf_set]

/-- If `MaxEvid(S)` has a unique element `B`, then `(B : Set A) = ⋃ C ∈ Evidb(S), C`. -/
theorem unique_maxEvid_eq_biUnion {S : Set A} (huniq : ∃! B : TwoSidedIdeal K A, B ∈ maxEvid K S) :
    ∃ B ∈ maxEvid K S, (B : Set A) = ⋃ C ∈ evidb K S, (C : Set A) := by
  obtain ⟨B, hB, hBu⟩ := huniq
  refine ⟨B, hB, ?_⟩
  apply Set.Subset.antisymm
  · exact Set.subset_biUnion_of_mem hB.1
  · refine Set.iUnion₂_subset fun C hC ↦ ?_
    obtain ⟨M, hM, hCM⟩ := maxEvid_nonempty_of_mem_evidb hC
    rwa [hBu M hM] at hCM

end FiniteDimHelpers

section LatticedAlgebras

variable (K A : Type*) [CommSemiring K] [NonUnitalNonAssocSemiring A] [Module K A]

/-- An algebra `A` is infimum-semilatticed for evolution ideals if every `S : Set A` admits a
unique minimal evolution ideal `minevid(S)`. -/
def IsInfSemilatticedForEvId : Prop :=
  ∀ S : Set A, ∃! B : TwoSidedIdeal K A, B ∈ minEvid K S

/-- An algebra `A` is supremum-semilatticed for evolution ideals if every subset `S : Set A`
containing `0` admits a unique maximal evolution ideal `maxevid(S)`. -/
def IsSupSemilatticedForEvId : Prop :=
  ∀ S : Set A, (0 : A) ∈ S → ∃! B : TwoSidedIdeal K A, B ∈ maxEvid K S

/-- An algebra `A` is latticed for evolution ideals if it is both infimum-semilatticed and
supremum-semilatticed for evolution ideals. -/
def IsLatticedForEvId : Prop :=
  IsInfSemilatticedForEvId K A ∧ IsSupSemilatticedForEvId K A

theorem isInfSemilatticedForEvId_def :
    IsInfSemilatticedForEvId K A = ∀ S : Set A, ∃! B : TwoSidedIdeal K A, B ∈ minEvid K S := by rfl

theorem isSupSemilatticedForEvId_def :
    IsSupSemilatticedForEvId K A =
      ∀ S : Set A, (0 : A) ∈ S → ∃! B : TwoSidedIdeal K A, B ∈ maxEvid K S := by rfl

theorem isLatticedForEvId_def :
    IsLatticedForEvId K A =
      (IsInfSemilatticedForEvId K A ∧ IsSupSemilatticedForEvId K A) := by rfl

@[grind =] theorem isInfSemilatticedForEvId_iff :
    IsInfSemilatticedForEvId K A ↔ ∀ S : Set A, ∃! B : TwoSidedIdeal K A, B ∈ minEvid K S :=
  Iff.rfl

@[grind =] theorem isSupSemilatticedForEvId_iff :
    IsSupSemilatticedForEvId K A ↔
      ∀ S : Set A, (0 : A) ∈ S → ∃! B : TwoSidedIdeal K A, B ∈ maxEvid K S := Iff.rfl

@[grind =] theorem isLatticedForEvId_iff :
    IsLatticedForEvId K A ↔ IsInfSemilatticedForEvId K A ∧ IsSupSemilatticedForEvId K A := Iff.rfl

/-- Without the `0 ∈ S` hypothesis, no algebra has a maximal evolution ideal below `S = ∅`. -/
theorem not_forall_existsUnique_maxEvid_without_zero_mem :
    ¬ ∀ S : Set A, ∃! B : TwoSidedIdeal K A, B ∈ maxEvid K S := by
  intro h
  obtain ⟨B, hB, _⟩ := h ∅
  have hemp : maxEvid K (∅ : Set A) = ∅ := maxEvid_eq_empty_of_zero_not_mem (Set.notMem_empty 0)
  rw [hemp] at hB
  exact hB

end LatticedAlgebras

section OneDimWitness

/-- The 1-dimensional diagonal evolution algebra over `ℚ`. -/
abbrev diag1Alg : Type :=
  EvolutionAlgebra.OfMatrix (EvolutionAlgebra.diagMatrix (Fin 1) ℚ)

private lemma twoSidedIdeal_eq_bot_or_top_of_finrank_one {K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] (hdim : Module.finrank K A = 1)
    (I : TwoSidedIdeal K A) : I = ⊥ ∨ I = ⊤ := by
  have : FiniteDimensional K A := Module.finite_of_finrank_eq_succ hdim
  have hle : Module.finrank K I.1 ≤ 1 := hdim ▸ Submodule.finrank_le I.1
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
  · left; apply Subtype.ext
    rw [TwoSidedIdeal.coe_bot_submodule, ← Submodule.finrank_eq_zero]; exact h0
  · right; apply Subtype.ext
    rw [TwoSidedIdeal.coe_top_submodule]
    exact Submodule.eq_top_of_finrank_eq (h1.trans hdim.symm)

theorem isInfSemilatticedForEvId_diag_fin1_rat : IsInfSemilatticedForEvId ℚ diag1Alg := by
  intro S
  have hdim : Module.finrank ℚ diag1Alg = 1 := by
    rw [EvolutionAlgebra.finrank_ofMatrix, Fintype.card_fin]
  have htop : (⊤ : TwoSidedIdeal ℚ diag1Alg) ∈ evlattid ℚ diag1Alg :=
    top_mem_evlattid_iff.mpr (EvolutionAlgebra.isEvolutionAlgebra_ofMatrix _)
  by_cases hS : S ⊆ ((⊥ : TwoSidedIdeal ℚ diag1Alg) : Set diag1Alg)
  · refine ⟨⊥, ⟨⟨bot_mem_evlattid, hS⟩, fun C _ hC ↦ le_bot_iff.mp hC⟩, fun B hB ↦ ?_⟩
    exact (hB.2 ⊥ ⟨bot_mem_evlattid, hS⟩ bot_le).symm
  · have htop_mem : (⊤ : TwoSidedIdeal ℚ diag1Alg) ∈ evido ℚ S := ⟨htop, Set.subset_univ S⟩
    refine ⟨⊤, ⟨htop_mem, fun C hC _ ↦ ?_⟩, fun B hB ↦ ?_⟩
    · rcases twoSidedIdeal_eq_bot_or_top_of_finrank_one hdim C with rfl | rfl
      · exact absurd hC.2 hS
      · rfl
    · rcases twoSidedIdeal_eq_bot_or_top_of_finrank_one hdim B with rfl | rfl
      · exact absurd hB.1.2 hS
      · rfl

theorem isSupSemilatticedForEvId_diag_fin1_rat : IsSupSemilatticedForEvId ℚ diag1Alg := by
  intro S h0
  have hdim : Module.finrank ℚ diag1Alg = 1 := by
    rw [EvolutionAlgebra.finrank_ofMatrix, Fintype.card_fin]
  have htop : (⊤ : TwoSidedIdeal ℚ diag1Alg) ∈ evlattid ℚ diag1Alg :=
    top_mem_evlattid_iff.mpr (EvolutionAlgebra.isEvolutionAlgebra_ofMatrix _)
  by_cases hS : ((⊤ : TwoSidedIdeal ℚ diag1Alg) : Set diag1Alg) ⊆ S
  · refine ⟨⊤, ⟨⟨htop, hS⟩, fun C _ hC ↦ (top_le_iff.mp hC).symm⟩, fun B hB ↦ ?_⟩
    exact hB.2 ⊤ ⟨htop, hS⟩ le_top
  · have hbot_mem : (⊥ : TwoSidedIdeal ℚ diag1Alg) ∈ evidb ℚ S := bot_mem_evidb_iff.mpr h0
    refine ⟨⊥, ⟨hbot_mem, fun C hC _ ↦ ?_⟩, fun B hB ↦ ?_⟩
    · rcases twoSidedIdeal_eq_bot_or_top_of_finrank_one hdim C with rfl | rfl
      · rfl
      · exact absurd hC.2 hS
    · rcases twoSidedIdeal_eq_bot_or_top_of_finrank_one hdim B with rfl | rfl
      · rfl
      · exact absurd hB.1.2 hS

theorem isLatticedForEvId_diag_fin1_rat : IsLatticedForEvId ℚ diag1Alg :=
  ⟨isInfSemilatticedForEvId_diag_fin1_rat, isSupSemilatticedForEvId_diag_fin1_rat⟩

end OneDimWitness

end IdealGeneration

/-! ### 2. Evlattice structures on evolution ideals and the 3D arbitrary-algebra counterexample -/

section EvlatticeConstruction

section GeneralEvlattice

variable (K : Type*) {A : Type*} [CommSemiring K] [NonUnitalNonAssocSemiring A] [Module K A]

/-- Set-valued evolved infimum on unordered pairs of evolution ideals: `MaxEvid(X ∩ Y)`. -/
def evinfSet (p : UnorderedPair (evlattid K A)) : Set (TwoSidedIdeal K A) :=
  maxEvid K (⋂ I ∈ (p.val : Set (TwoSidedIdeal K A)), (I : Set A))

/-- Set-valued evolved supremum on unordered pairs of evolution ideals: `MinEvid(X ∪ Y)`. -/
def evsupSet (p : UnorderedPair (evlattid K A)) : Set (TwoSidedIdeal K A) :=
  minEvid K (⋃ I ∈ (p.val : Set (TwoSidedIdeal K A)), (I : Set A))

variable {K}

theorem evinfSet_eq_maxEvid_of_val {p : UnorderedPair (evlattid K A)} {X Y : TwoSidedIdeal K A}
    (hp : (p.val : Set (TwoSidedIdeal K A)) = {X, Y}) :
    evinfSet K p = maxEvid K ((X : Set A) ∩ (Y : Set A)) := by
  rw [evinfSet, hp]
  congr 1; ext a; simp

theorem evsupSet_eq_minEvid_of_val {p : UnorderedPair (evlattid K A)} {X Y : TwoSidedIdeal K A}
    (hp : (p.val : Set (TwoSidedIdeal K A)) = {X, Y}) :
    evsupSet K p = minEvid K ((X : Set A) ∪ (Y : Set A)) := by
  rw [evsupSet, hp]
  congr 1; ext a; simp

theorem evinfSet_eq_maxEvid {X Y : evlattid K A} (hXY : X ≠ Y) :
    evinfSet K (UnorderedPair.mkPair hXY) = maxEvid K ((X.1 : Set A) ∩ (Y.1 : Set A)) :=
  evinfSet_eq_maxEvid_of_val (by simp [UnorderedPair.coe_val, UnorderedPair.coe_mkPair])

theorem evsupSet_eq_minEvid {X Y : evlattid K A} (hXY : X ≠ Y) :
    evsupSet K (UnorderedPair.mkPair hXY) = minEvid K ((X.1 : Set A) ∪ (Y.1 : Set A)) :=
  evsupSet_eq_minEvid_of_val (by simp [UnorderedPair.coe_val, UnorderedPair.coe_mkPair])

/-- For an arbitrary algebra `A`, `(evlattid(A), ≤, evinfSet, evsupSet)` is a partial-set
evlattice over `(TwoSidedIdeal K A, ≤)`. -/
theorem evlattid_isEvLatticeSet :
    IsEvLatticeSet (· ≤ ·) (evlattid K A) (evinfSet K) (evsupSet K) := by
  rw [isEvLatticeSet_iff_and, isInfEvLatticeSet_iff_rel, isSupEvLatticeSet_iff_rel]
  refine ⟨⟨isInfLatticeRel_of_semilatticeInf, fun p i hi Z hZ ↦ ?_⟩,
    ⟨isSupLatticeRel_of_semilatticeSup, fun p s hs Z hZ ↦ ?_⟩⟩
  · obtain ⟨X, Y, _, hpeq⟩ := p.val.exists_eq
    rw [hpeq, isInfimumRel_pair_eq_inf] at hi
    rw [evinfSet_eq_maxEvid_of_val hpeq, mem_maxEvid_iff, mem_evidb_inter_iff_le_inf] at hZ
    exact hi ▸ hZ.1.2
  · obtain ⟨X, Y, _, hpeq⟩ := p.val.exists_eq
    rw [hpeq, isSupremumRel_pair_eq_sup] at hs
    rw [evsupSet_eq_minEvid_of_val hpeq, mem_minEvid_iff, mem_evido_union_iff_sup_le] at hZ
    exact hs ▸ hZ.1.2

end GeneralEvlattice

section EvolutionEvlattice

variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A] [FiniteDimensional K A]

theorem evinfSet_nonempty (p : UnorderedPair (evlattid K A)) : (evinfSet K p).Nonempty := by
  obtain ⟨X, Y, _, hpeq⟩ := p.val.exists_eq
  rw [evinfSet_eq_maxEvid_of_val hpeq]
  have hbot : (⊥ : TwoSidedIdeal K A) ∈ evidb K ((X : Set A) ∩ (Y : Set A)) :=
    (mem_evidb_inter_iff_le_inf X Y ⊥).mpr ⟨bot_mem_evlattid, bot_le⟩
  obtain ⟨M, hM, _⟩ := maxEvid_nonempty_of_mem_evidb hbot
  exact ⟨M, hM⟩

theorem evsupSet_nonempty [IsScalarTower K A A] [SMulCommClass K A A]
    (hA : EvolutionAlgebra.IsEvolutionAlgebra K A) (p : UnorderedPair (evlattid K A)) :
    (evsupSet K p).Nonempty := by
  obtain ⟨X, Y, _, hpeq⟩ := p.val.exists_eq
  rw [evsupSet_eq_minEvid_of_val hpeq]
  have htop : (⊤ : TwoSidedIdeal K A) ∈ evido K ((X : Set A) ∪ (Y : Set A)) :=
    (mem_evido_union_iff_sup_le X Y ⊤).mpr ⟨top_mem_evlattid_iff.mpr hA, le_top⟩
  obtain ⟨M, hM, _⟩ := minEvid_nonempty_of_mem_evido htop
  exact ⟨M, hM⟩

/-- The nonempty evolved infimum map `evinf({X, Y}) = MaxEvid(X ∩ Y)`. -/
def evinfPair (p : UnorderedPair (evlattid K A)) : NonemptySubset (TwoSidedIdeal K A) :=
  ⟨evinfSet K p, evinfSet_nonempty p⟩

/-- The nonempty evolved supremum map `evsup({X, Y}) = MinEvid(X ∪ Y)` for finite-dimensional
evolution algebras. -/
def evsupPair [IsScalarTower K A A] [SMulCommClass K A A]
    (hA : EvolutionAlgebra.IsEvolutionAlgebra K A) (p : UnorderedPair (evlattid K A)) :
    NonemptySubset (TwoSidedIdeal K A) :=
  ⟨evsupSet K p, evsupSet_nonempty hA p⟩

@[simp] theorem coe_evinfPair (p : UnorderedPair (evlattid K A)) :
    (evinfPair p : Set (TwoSidedIdeal K A)) = evinfSet K p := by rfl

@[simp] theorem coe_evsupPair [IsScalarTower K A A] [SMulCommClass K A A]
    (hA : EvolutionAlgebra.IsEvolutionAlgebra K A) (p : UnorderedPair (evlattid K A)) :
    (evsupPair hA p : Set (TwoSidedIdeal K A)) = evsupSet K p := by rfl

/-- For a finite-dimensional evolution algebra `A`, `(evlattid(A), ≤, evinfPair, evsupPair)` is
an evlattice over the lattice of two-sided ideals of `A`. -/
theorem isEvLattice_evlattid [IsScalarTower K A A] [SMulCommClass K A A]
    (hA : EvolutionAlgebra.IsEvolutionAlgebra K A) :
    IsEvLattice (· ≤ ·) (evlattid K A) evinfPair (evsupPair hA) :=
  (isEvLattice_iff_isEvLatticeSet _ _ _ _).mpr evlattid_isEvLatticeSet

theorem isEvLattice_evlattid_of_bounded
    (hbound : ∀ X Y : TwoSidedIdeal K A,
      X ∈ evlattid K A → Y ∈ evlattid K A → X ≠ Y →
        ∃ Z ∈ evlattid K A, X ≤ Z ∧ Y ≤ Z) :
    let supPair : UnorderedPair (evlattid K A) → NonemptySubset (TwoSidedIdeal K A) :=
      fun p ↦ ⟨evsupSet K p, by
        obtain ⟨X, Y, hXY, hpeq⟩ := p.val.exists_eq
        have hX : X ∈ evlattid K A := UnorderedPair.val_subset p (hpeq ▸ by simp)
        have hY : Y ∈ evlattid K A := UnorderedPair.val_subset p (hpeq ▸ by simp)
        obtain ⟨Z, hZ, hXZ, hYZ⟩ := hbound X Y hX hY hXY
        rw [evsupSet_eq_minEvid_of_val hpeq]
        obtain ⟨M, hM, _⟩ := minEvid_nonempty_of_mem_evido
          ((mem_evido_union_iff_sup_le X Y Z).mpr ⟨hZ, sup_le hXZ hYZ⟩)
        exact ⟨M, hM⟩⟩
    IsEvLattice (· ≤ ·) (evlattid K A) evinfPair supPair :=
  (isEvLattice_iff_isEvLatticeSet _ _ _ _).mpr evlattid_isEvLatticeSet

end EvolutionEvlattice

section PeaCounterexample

/-- Three-dimensional commutative non-associative `ℚ`-algebra on `Fin 3 → ℚ` with
`(u * v) = (u 0 * v 0, u 1 * v 1, u 0 * v 1 + u 1 * v 0 + u 2 * v 2)`, disproving the
arbitrary-algebra nonemptiness claim for `MinEvid(X ∪ Y)`. -/
@[expose] def peaAlg : Type := Fin 3 → ℚ

instance : AddCommGroup peaAlg := inferInstanceAs (AddCommGroup (Fin 3 → ℚ))
instance : Module ℚ peaAlg := inferInstanceAs (Module ℚ (Fin 3 → ℚ))

instance : Mul peaAlg where
  mul u v := fun i ↦
    match i with
    | 0 => u 0 * v 0
    | 1 => u 1 * v 1
    | 2 => u 0 * v 1 + u 1 * v 0 + u 2 * v 2

private lemma peaAlg_zero (i : Fin 3) : (0 : peaAlg) i = 0 := rfl
private lemma peaAlg_add (u v : peaAlg) (i : Fin 3) : (u + v) i = u i + v i := rfl
private lemma peaAlg_smul (r : ℚ) (u : peaAlg) (i : Fin 3) : (r • u) i = r * u i := rfl
private lemma peaAlg_sum {α : Type*} (s : Finset α) (f : α → peaAlg) (i : Fin 3) :
    (∑ a ∈ s, f a) i = ∑ a ∈ s, f a i := Finset.sum_apply i s f
private lemma peaAlg_mul_zero (u v : peaAlg) : (u * v) 0 = u 0 * v 0 := rfl
private lemma peaAlg_mul_one (u v : peaAlg) : (u * v) 1 = u 1 * v 1 := rfl
private lemma peaAlg_mul_two (u v : peaAlg) :
    (u * v) 2 = u 0 * v 1 + u 1 * v 0 + u 2 * v 2 := rfl

instance : NonUnitalNonAssocCommRing peaAlg where
  mul_comm u v := funext fun i ↦ by
    fin_cases i
    · exact mul_comm (u 0) (v 0)
    · exact mul_comm (u 1) (v 1)
    · change u 0 * v 1 + u 1 * v 0 + u 2 * v 2 = v 0 * u 1 + v 1 * u 0 + v 2 * u 2; ring
  left_distrib u v w := funext fun i ↦ by
    fin_cases i
    · simp [peaAlg_mul_zero, peaAlg_add]; ring
    · simp [peaAlg_mul_one, peaAlg_add]; ring
    · simp [peaAlg_mul_two, peaAlg_add]; ring
  right_distrib u v w := funext fun i ↦ by
    fin_cases i
    · simp [peaAlg_mul_zero, peaAlg_add]; ring
    · simp [peaAlg_mul_one, peaAlg_add]; ring
    · simp [peaAlg_mul_two, peaAlg_add]; ring
  zero_mul u := funext fun i ↦ by
    fin_cases i
    · simp [peaAlg_mul_zero, peaAlg_zero]
    · simp [peaAlg_mul_one, peaAlg_zero]
    · simp [peaAlg_mul_two, peaAlg_zero]
  mul_zero u := funext fun i ↦ by
    fin_cases i
    · simp [peaAlg_mul_zero, peaAlg_zero]
    · simp [peaAlg_mul_one, peaAlg_zero]
    · simp [peaAlg_mul_two, peaAlg_zero]

instance : IsScalarTower ℚ peaAlg peaAlg where
  smul_assoc r u v := funext fun i ↦ by
    fin_cases i
    · simp [peaAlg_mul_zero, peaAlg_smul]; ring
    · simp [peaAlg_mul_one, peaAlg_smul]; ring
    · simp [peaAlg_mul_two, peaAlg_smul]; ring

instance : SMulCommClass ℚ peaAlg peaAlg where
  smul_comm r u v := funext fun i ↦ by
    fin_cases i
    · simp [peaAlg_mul_zero, peaAlg_smul]; ring
    · simp [peaAlg_mul_one, peaAlg_smul]; ring
    · simp [peaAlg_mul_two, peaAlg_smul]; ring

/-- Standard basis vector `e_i` of `peaAlg`. -/
def peaE (i : Fin 3) : peaAlg := Pi.single i 1

@[simp] private lemma peaE_apply (i j : Fin 3) : peaE i j = if j = i then 1 else 0 :=
  Pi.single_apply i 1 j

private lemma peaE0_mul_peaE2 : peaE 0 * peaE 2 = 0 := funext fun i ↦ by
  fin_cases i
  · simp [peaAlg_mul_zero, peaAlg_zero]
  · simp [peaAlg_mul_one, peaAlg_zero]
  · simp [peaAlg_mul_two, peaAlg_zero]

private lemma peaE1_mul_peaE2 : peaE 1 * peaE 2 = 0 := funext fun i ↦ by
  fin_cases i
  · simp [peaAlg_mul_zero, peaAlg_zero]
  · simp [peaAlg_mul_one, peaAlg_zero]
  · simp [peaAlg_mul_two, peaAlg_zero]

/-- The two-sided evolution ideal `span {e₀, e₂}` in `peaAlg`. -/
noncomputable def peaIdealX : TwoSidedIdeal ℚ peaAlg := by
  refine ⟨Submodule.span ℚ {peaE 0, peaE 2}, ?_, Set.empty_subset _⟩
  have hr : NonAssocAlgebra.IsRightIdealSubmodule ℚ (Submodule.span ℚ {peaE 0, peaE 2}) := by
    intro x hx a
    obtain ⟨c₀, c₂, rfl⟩ := Submodule.mem_span_pair.mp hx
    have hmul : (c₀ • peaE 0 + c₂ • peaE 2) * a =
        (c₀ * a 0) • peaE 0 + (c₀ * a 1 + c₂ * a 2) • peaE 2 := funext fun i ↦ by
      fin_cases i
      · simp [peaAlg_mul_zero, peaAlg_add, peaAlg_smul]
      · simp [peaAlg_mul_one, peaAlg_add, peaAlg_smul]
      · simp [peaAlg_mul_two, peaAlg_add, peaAlg_smul]
    rw [hmul]
    exact Submodule.mem_span_pair.mpr ⟨c₀ * a 0, c₀ * a 1 + c₂ * a 2, rfl⟩
  exact ⟨fun a x hx ↦ mul_comm a x ▸ hr x hx a, hr⟩

/-- The two-sided evolution ideal `span {e₁, e₂}` in `peaAlg`. -/
noncomputable def peaIdealY : TwoSidedIdeal ℚ peaAlg := by
  refine ⟨Submodule.span ℚ {peaE 1, peaE 2}, ?_, Set.empty_subset _⟩
  have hr : NonAssocAlgebra.IsRightIdealSubmodule ℚ (Submodule.span ℚ {peaE 1, peaE 2}) := by
    intro x hx a
    obtain ⟨c₁, c₂, rfl⟩ := Submodule.mem_span_pair.mp hx
    have hmul : (c₁ • peaE 1 + c₂ • peaE 2) * a =
        (c₁ * a 1) • peaE 1 + (c₁ * a 0 + c₂ * a 2) • peaE 2 := funext fun i ↦ by
      fin_cases i
      · simp [peaAlg_mul_zero, peaAlg_add, peaAlg_smul]
      · simp [peaAlg_mul_one, peaAlg_add, peaAlg_smul]
      · simp [peaAlg_mul_two, peaAlg_add, peaAlg_smul]
    rw [hmul]
    exact Submodule.mem_span_pair.mpr ⟨c₁ * a 1, c₁ * a 0 + c₂ * a 2, rfl⟩
  exact ⟨fun a x hx ↦ mul_comm a x ▸ hr x hx a, hr⟩

private lemma mem_peaIdealX_iff {x : peaAlg} : x ∈ peaIdealX ↔ x 1 = 0 := by
  change x ∈ Submodule.span ℚ {peaE 0, peaE 2} ↔ x 1 = 0
  rw [Submodule.mem_span_pair]
  constructor
  · rintro ⟨a, b, rfl⟩; simp [peaAlg_add, peaAlg_smul]
  · intro h
    refine ⟨x 0, x 2, funext fun i ↦ ?_⟩
    fin_cases i <;> simp [peaAlg_add, peaAlg_smul, h]

private lemma mem_peaIdealY_iff {x : peaAlg} : x ∈ peaIdealY ↔ x 0 = 0 := by
  change x ∈ Submodule.span ℚ {peaE 1, peaE 2} ↔ x 0 = 0
  rw [Submodule.mem_span_pair]
  constructor
  · rintro ⟨a, b, rfl⟩; simp [peaAlg_add, peaAlg_smul]
  · intro h
    refine ⟨x 1, x 2, funext fun i ↦ ?_⟩
    fin_cases i <;> simp [peaAlg_add, peaAlg_smul, h]

theorem peaIdealX_mem_evlattid : peaIdealX ∈ evlattid ℚ peaAlg := by
  rw [mem_evlattid_iff, isEvolutionIdeal_def]
  refine ⟨peaIdealX.2.1, ?_⟩
  let u₀ : idealToSubalgebra peaIdealX.2.1 :=
    ⟨peaE 0, Submodule.subset_span (Set.mem_insert _ _)⟩
  let u₂ : idealToSubalgebra peaIdealX.2.1 :=
    ⟨peaE 2, Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
  have hli : LinearIndependent ℚ ![u₀, u₂] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    rw [Fin.sum_univ_two] at hg
    have hv := congrArg Subtype.val hg
    have h0 := congrFun hv 0
    have h2 := congrFun hv 2
    have hu0 : (u₀ : peaAlg) = peaE 0 := rfl
    have hu2 : (u₂ : peaAlg) = peaE 2 := rfl
    change (g 0 • (u₀ : peaAlg) + g 1 • (u₂ : peaAlg)) 0 = (0 : peaAlg) 0 at h0
    change (g 0 • (u₀ : peaAlg) + g 1 • (u₂ : peaAlg)) 2 = (0 : peaAlg) 2 at h2
    rw [hu0, hu2, peaAlg_add, peaAlg_smul, peaAlg_smul, peaAlg_zero] at h0 h2
    simp only [peaE_apply] at h0 h2
    norm_num at h0 h2
    fin_cases i
    · exact h0
    · exact h2
  have hsp : ⊤ ≤ Submodule.span ℚ (Set.range ![u₀, u₂]) := by
    rintro ⟨x, hx⟩ _
    obtain ⟨c₀, c₂, hceq⟩ := Submodule.mem_span_pair.mp hx
    have hEq : (⟨x, hx⟩ : idealToSubalgebra peaIdealX.2.1) = c₀ • u₀ + c₂ • u₂ :=
      Subtype.ext hceq.symm
    rw [hEq]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  rw [isEvolutionSubalgebra_iff]
  exact EvolutionAlgebra.IsEvolutionAlgebra.of_basis (Module.Basis.mk hli hsp) fun i j hij ↦ by
    rw [Module.Basis.mk_apply, Module.Basis.mk_apply]
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact Subtype.ext peaE0_mul_peaE2
    · exact Subtype.ext (by change peaE 2 * peaE 0 = 0; rw [mul_comm]; exact peaE0_mul_peaE2)
    · exact absurd rfl hij

theorem peaIdealY_mem_evlattid : peaIdealY ∈ evlattid ℚ peaAlg := by
  rw [mem_evlattid_iff, isEvolutionIdeal_def]
  refine ⟨peaIdealY.2.1, ?_⟩
  let u₁ : idealToSubalgebra peaIdealY.2.1 :=
    ⟨peaE 1, Submodule.subset_span (Set.mem_insert _ _)⟩
  let u₂ : idealToSubalgebra peaIdealY.2.1 :=
    ⟨peaE 2, Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
  have hli : LinearIndependent ℚ ![u₁, u₂] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    rw [Fin.sum_univ_two] at hg
    have hv := congrArg Subtype.val hg
    have h1 := congrFun hv 1
    have h2 := congrFun hv 2
    have hu1 : (u₁ : peaAlg) = peaE 1 := rfl
    have hu2 : (u₂ : peaAlg) = peaE 2 := rfl
    change (g 0 • (u₁ : peaAlg) + g 1 • (u₂ : peaAlg)) 1 = (0 : peaAlg) 1 at h1
    change (g 0 • (u₁ : peaAlg) + g 1 • (u₂ : peaAlg)) 2 = (0 : peaAlg) 2 at h2
    rw [hu1, hu2, peaAlg_add, peaAlg_smul, peaAlg_smul, peaAlg_zero] at h1 h2
    simp only [peaE_apply] at h1 h2
    norm_num at h1 h2
    fin_cases i
    · exact h1
    · exact h2
  have hsp : ⊤ ≤ Submodule.span ℚ (Set.range ![u₁, u₂]) := by
    rintro ⟨x, hx⟩ _
    obtain ⟨c₁, c₂, hceq⟩ := Submodule.mem_span_pair.mp hx
    have hEq : (⟨x, hx⟩ : idealToSubalgebra peaIdealY.2.1) = c₁ • u₁ + c₂ • u₂ :=
      Subtype.ext hceq.symm
    rw [hEq]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  rw [isEvolutionSubalgebra_iff]
  exact EvolutionAlgebra.IsEvolutionAlgebra.of_basis (Module.Basis.mk hli hsp) fun i j hij ↦ by
    rw [Module.Basis.mk_apply, Module.Basis.mk_apply]
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact Subtype.ext peaE1_mul_peaE2
    · exact Subtype.ext (by change peaE 2 * peaE 1 = 0; rw [mul_comm]; exact peaE1_mul_peaE2)
    · exact absurd rfl hij

theorem peaIdealX_ne_peaIdealY : peaIdealX ≠ peaIdealY := by
  intro heq
  have hmem : peaE 0 ∈ peaIdealY := heq ▸ Submodule.subset_span (Set.mem_insert _ _)
  have h0 := mem_peaIdealY_iff.mp hmem
  simp at h0

theorem peaIdealX_sup_peaIdealY : peaIdealX ⊔ peaIdealY = ⊤ := by
  apply Subtype.ext
  rw [TwoSidedIdeal.coe_sup_submodule, TwoSidedIdeal.coe_top_submodule, eq_top_iff]
  intro x _
  have hx : x = (x 0 • peaE 0 + x 2 • peaE 2) + x 1 • peaE 1 := funext fun i ↦ by
    fin_cases i <;> simp [peaAlg_add, peaAlg_smul]
  rw [hx]
  exact Submodule.add_mem _
    (Submodule.mem_sup_left (mem_peaIdealX_iff.mpr (by simp [peaAlg_add, peaAlg_smul])))
    (Submodule.mem_sup_right (mem_peaIdealY_iff.mpr (by simp [peaAlg_smul])))

private lemma pea_basis_eval_eq_sum {s : Set peaAlg} (b : Module.Basis s ℚ peaAlg)
    (x : peaAlg) (k : Fin 3) :
    x k = ∑ j ∈ (b.repr x).support, b.repr x j * b j k := by
  have hx : x = ∑ j ∈ (b.repr x).support, b.repr x j • b j := by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum] using (b.linearCombination_repr x).symm
  conv_lhs => rw [hx]
  simp [peaAlg_sum, peaAlg_smul]

private lemma pea_basis_single_coeff {s : Set peaAlg} (b : Module.Basis s ℚ peaAlg)
    (i₀ : s) (k : Fin 3) (hzero : ∀ j : s, j ≠ i₀ → b j k = 0) (x : peaAlg) :
    x k = b.repr x i₀ * b i₀ k := by
  rw [pea_basis_eval_eq_sum b x k]
  by_cases hmem : i₀ ∈ (b.repr x).support
  · exact Finset.sum_eq_single i₀ (fun j _ hj ↦ by rw [hzero j hj, mul_zero])
      (fun h ↦ absurd hmem h)
  · rw [Finsupp.notMem_support_iff.mp hmem, zero_mul]
    exact Finset.sum_eq_zero fun j hj ↦ by rw [hzero j (fun h ↦ hmem (h ▸ hj)), mul_zero]

/-- `peaAlg` is not an evolution algebra over `ℚ`. -/
theorem not_isEvolutionAlgebra_peaAlg : ¬ EvolutionAlgebra.IsEvolutionAlgebra ℚ peaAlg := by
  rintro ⟨s, b, hb⟩
  have he0 : ∃ i₀ : s, b i₀ 0 ≠ 0 := by
    by_contra h; push Not at h
    have hsum := pea_basis_eval_eq_sum b (peaE 0) 0
    simp [h] at hsum
  obtain ⟨i₀, hi₀0⟩ := he0
  have hzero0 : ∀ j : s, j ≠ i₀ → b j 0 = 0 := fun j hji ↦
    (mul_eq_zero.mp (by simpa [peaAlg_mul_zero, peaAlg_zero] using congrFun (hb i₀ j hji.symm) 0))
      |>.resolve_left hi₀0
  have he1 : ∃ i₁ : s, b i₁ 1 ≠ 0 := by
    by_contra h; push Not at h
    have hsum := pea_basis_eval_eq_sum b (peaE 1) 1
    simp [h] at hsum
  obtain ⟨i₁, hi₁1⟩ := he1
  have hzero1 : ∀ j : s, j ≠ i₁ → b j 1 = 0 := fun j hji ↦
    (mul_eq_zero.mp (by simpa [peaAlg_mul_one, peaAlg_zero] using congrFun (hb i₁ j hji.symm) 1))
      |>.resolve_left hi₁1
  have hi01 : i₀ ≠ i₁ := by
    intro heq; subst heq
    have h1 := pea_basis_single_coeff b i₀ 1 hzero1 (peaE 0)
    have hc0 : b.repr (peaE 0) i₀ = 0 :=
      (mul_eq_zero.mp (by simpa using h1.symm)).resolve_right hi₁1
    have h0 := pea_basis_single_coeff b i₀ 0 hzero0 (peaE 0)
    rw [hc0, zero_mul] at h0
    simp at h0
  have hrep2_0 : b.repr (peaE 2) i₀ = 0 :=
    (mul_eq_zero.mp (by simpa using (pea_basis_single_coeff b i₀ 0 hzero0 (peaE 2)).symm))
      |>.resolve_right hi₀0
  have hrep2_1 : b.repr (peaE 2) i₁ = 0 :=
    (mul_eq_zero.mp (by simpa using (pea_basis_single_coeff b i₁ 1 hzero1 (peaE 2)).symm))
      |>.resolve_right hi₁1
  have he2 : ∃ i₂ : s, i₂ ≠ i₀ ∧ i₂ ≠ i₁ ∧ b i₂ 2 ≠ 0 := by
    by_contra h; push Not at h
    have hsum := pea_basis_eval_eq_sum b (peaE 2) 2
    have h2zero : ∑ j ∈ (b.repr (peaE 2)).support, b.repr (peaE 2) j * b j 2 = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        by_cases hj0 : j = i₀
        · rw [hj0, hrep2_0, zero_mul]
        · by_cases hj1 : j = i₁
          · rw [hj1, hrep2_1, zero_mul]
          · rw [h j hj0 hj1, mul_zero]
    rw [h2zero] at hsum
    simp at hsum
  obtain ⟨i₂, hi20, hi21, hi₂2⟩ := he2
  have hb02 : b i₀ 2 = 0 := by
    have hmul := congrFun (hb i₀ i₂ hi20.symm) 2
    rw [peaAlg_mul_two, peaAlg_zero, hzero1 i₂ hi21, hzero1 i₀ hi01,
      mul_zero, zero_mul, zero_add, zero_add] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right hi₂2
  have hb12 : b i₁ 2 = 0 := by
    have hmul := congrFun (hb i₁ i₂ hi21.symm) 2
    rw [peaAlg_mul_two, peaAlg_zero, hzero0 i₁ hi01.symm, hzero0 i₂ hi20,
      zero_mul, mul_zero, zero_add, zero_add] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right hi₂2
  have hmul01 := congrFun (hb i₀ i₁ hi01) 2
  rw [peaAlg_mul_two, peaAlg_zero, hb02, hb12, mul_zero, add_zero, hzero1 i₀ hi01,
    hzero0 i₁ hi01.symm, mul_zero, add_zero] at hmul01
  exact (mul_eq_zero.mp hmul01).elim hi₀0 hi₁1

/-- Counterexample showing `MinEvid(X ∪ Y)` can be empty in a non-evolution algebra: in `peaAlg`,
`MinEvid(peaIdealX ∪ peaIdealY) = ∅`. -/
theorem minEvid_pea_empty :
    minEvid ℚ ((peaIdealX : Set peaAlg) ∪ (peaIdealY : Set peaAlg)) = ∅ := by
  ext T
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hT
  rw [mem_minEvid_iff, mem_evido_union_iff_sup_le, peaIdealX_sup_peaIdealY, top_le_iff] at hT
  have htop : (⊤ : TwoSidedIdeal ℚ peaAlg) ∈ evlattid ℚ peaAlg := hT.1.2 ▸ hT.1.1
  exact not_isEvolutionAlgebra_peaAlg (top_mem_evlattid_iff.mp htop)

end PeaCounterexample

end EvlatticeConstruction

/-! ### 3. Definable lattices over/below `S`, Zorn's theorem, and cuts of unicity -/

section DefinableOverBelow

section DefinitionsAndZorn

variable (K : Type*) {A : Type*} [CommSemiring K] [NonUnitalNonAssocSemiring A] [Module K A]

/-- The poset `OverEvid(S)` of lattices definable over `S`. -/
abbrev OverEvid (S : Set A) : Type _ :=
  DefinableLattice (· ≤ ·) (evido K S)
    (liftPairSet (evinfSet K)) (liftPairSet (evsupSet K))

/-- The poset `BelowEvid(S)` of lattices definable below `S`. -/
abbrev BelowEvid (S : Set A) : Type _ :=
  DefinableLattice (· ≤ ·) (evidb K S)
    (liftPairSet (evinfSet K)) (liftPairSet (evsupSet K))

/-- Zorn's theorem for definable lattices over `S`. -/
theorem exists_maximal_overEvid {S : Set A} (D : OverEvid K S) :
    ∃ M : OverEvid K S, D ≤ M ∧ IsMax M :=
  DefinableLattice.exists_maximal_definableLattice D

/-- Zorn's theorem for definable lattices below `S`. -/
theorem exists_maximal_belowEvid {S : Set A} (D : BelowEvid K S) :
    ∃ M : BelowEvid K S, D ≤ M ∧ IsMax M :=
  DefinableLattice.exists_maximal_definableLattice D

/-- `S` is a cut of over unicity for `A` if there exists a unique maximal definable lattice
over `S`. -/
def IsCutOfOverUnicity (S : Set A) : Prop :=
  ∃! M : OverEvid K S, IsMax M

/-- `S` is a cut of below unicity for `A` if there exists a unique maximal definable lattice
below `S`. -/
def IsCutOfBelowUnicity (S : Set A) : Prop :=
  ∃! M : BelowEvid K S, IsMax M

theorem isCutOfOverUnicity_def (S : Set A) :
    IsCutOfOverUnicity K S = ∃! M : OverEvid K S, IsMax M := by rfl

theorem isCutOfBelowUnicity_def (S : Set A) :
    IsCutOfBelowUnicity K S = ∃! M : BelowEvid K S, IsMax M := by rfl

@[grind =] theorem isCutOfOverUnicity_iff (S : Set A) :
    IsCutOfOverUnicity K S ↔ ∃! M : OverEvid K S, IsMax M := Iff.rfl

@[grind =] theorem isCutOfBelowUnicity_iff (S : Set A) :
    IsCutOfBelowUnicity K S ↔ ∃! M : BelowEvid K S, IsMax M := Iff.rfl

end DefinitionsAndZorn

section TightDiamondHelpers

variable {K A : Type*} [CommSemiring K] [NonUnitalNonAssocSemiring A] [Module K A]

private lemma mem_liftPairSet_evinf_of_subset {p : UnorderedPair (TwoSidedIdeal K A)}
    {X Y R : TwoSidedIdeal K A} (hX : X ∈ evlattid K A) (hY : Y ∈ evlattid K A)
    (hp : (p : Set (TwoSidedIdeal K A)) = {X, Y})
    (hR : R ∈ maxEvid K ((X : Set A) ∩ (Y : Set A))) :
    R ∈ liftPairSet (evinfSet K) p := by
  have hsub : (p : Set (TwoSidedIdeal K A)) ⊆ evlattid K A := by
    rw [hp]; rintro Z (rfl | rfl) <;> assumption
  rw [liftPairSet_of_subset _ p hsub, evinfSet_eq_maxEvid_of_val (by simpa using hp)]
  exact hR

private lemma mem_liftPairSet_evsup_of_subset {p : UnorderedPair (TwoSidedIdeal K A)}
    {X Y T : TwoSidedIdeal K A} (hX : X ∈ evlattid K A) (hY : Y ∈ evlattid K A)
    (hp : (p : Set (TwoSidedIdeal K A)) = {X, Y})
    (hT : T ∈ minEvid K ((X : Set A) ∪ (Y : Set A))) :
    T ∈ liftPairSet (evsupSet K) p := by
  have hsub : (p : Set (TwoSidedIdeal K A)) ⊆ evlattid K A := by
    rw [hp]; rintro Z (rfl | rfl) <;> assumption
  rw [liftPairSet_of_subset _ p hsub, evsupSet_eq_minEvid_of_val (by simpa using hp)]
  exact hT

private lemma liftPairSet_ev_comp {a b : TwoSidedIdeal K A} (ha : a ∈ evlattid K A)
    (hb : b ∈ evlattid K A) (hle : a ≤ b) {p : UnorderedPair (TwoSidedIdeal K A)}
    (hp : (p : Set (TwoSidedIdeal K A)) = {a, b}) :
    a ∈ liftPairSet (evinfSet K) p ∧ b ∈ liftPairSet (evsupSet K) p :=
  ⟨mem_liftPairSet_evinf_of_subset ha hb hp (self_mem_maxEvid_inter_of_le ha hle),
   mem_liftPairSet_evsup_of_subset ha hb hp (self_mem_minEvid_union_of_le hb hle)⟩

private noncomputable def mkTightOverDiamond (S : Set A)
    {R I J T : TwoSidedIdeal K A} (hIJ : I ≠ J)
    (hI : I ∈ evido K S) (hJ : J ∈ evido K S)
    (hR_over : R ∈ evido K S) (hR_max : R ∈ maxEvid K ((I : Set A) ∩ (J : Set A)))
    (hT_min : T ∈ minEvid K ((I : Set A) ∪ (J : Set A))) :
    OverEvid K S :=
  have hT_over : T ∈ evido K S := by
    have hT_sup := (mem_evido_union_iff_sup_le I J T).mp hT_min.1
    exact ⟨hT_sup.1, fun x hx ↦ (le_sup_left.trans hT_sup.2) (hI.2 hx)⟩
  have htight : IsTightChainOn (· ≤ ·) (evido K S) R {I, J} T := by
    rw [isTightChainOn_pair_iff]
    have hR_le : R ≤ I ⊓ J := ((mem_evidb_inter_iff_le_inf I J R).mp hR_max.1).2
    have hT_ge : I ⊔ J ≤ T := ((mem_evido_union_iff_sup_le I J T).mp hT_min.1).2
    refine ⟨hR_over, hI, hJ, hT_over, hR_le.trans inf_le_left, hR_le.trans inf_le_right,
      le_sup_left.trans hT_ge, le_sup_right.trans hT_ge, ?_, ?_⟩
    · intro L hL hRL hLI hLJ
      exact (hR_max.2 L ((mem_evidb_inter_iff_le_inf I J L).mpr ⟨hL.1, le_inf hLI hLJ⟩) hRL).symm
    · intro M hM hIM hJM hMT
      exact hT_min.2 M ((mem_evido_union_iff_sup_le I J M).mpr ⟨hM.1, sup_le hIM hJM⟩) hMT
  DefinableLattice.ofTightDiamond (evido K S)
    (liftPairSet (evinfSet K)) (liftPairSet (evsupSet K))
    R I J T hIJ htight
    (fun _ hp ↦ mem_liftPairSet_evinf_of_subset hI.1 hJ.1 hp hR_max)
    (fun _ hp ↦ mem_liftPairSet_evsup_of_subset hI.1 hJ.1 hp hT_min)
    (fun a ha b hb _ hle _ hp ↦ liftPairSet_ev_comp ha.1 hb.1 hle hp)

private noncomputable def mkTightBelowDiamond (S : Set A)
    {T I J R : TwoSidedIdeal K A} (hIJ : I ≠ J)
    (hI : I ∈ evidb K S) (hJ : J ∈ evidb K S)
    (hR_below : R ∈ evidb K S) (hT_max : T ∈ maxEvid K ((I : Set A) ∩ (J : Set A)))
    (hR_min : R ∈ minEvid K ((I : Set A) ∪ (J : Set A))) :
    BelowEvid K S :=
  have hT_below : T ∈ evidb K S := by
    have hT_inf := (mem_evidb_inter_iff_le_inf I J T).mp hT_max.1
    exact ⟨hT_inf.1, Set.Subset.trans (hT_inf.2.trans inf_le_left) hI.2⟩
  have htight : IsTightChainOn (· ≤ ·) (evidb K S) T {I, J} R := by
    rw [isTightChainOn_pair_iff]
    have hT_le : T ≤ I ⊓ J := ((mem_evidb_inter_iff_le_inf I J T).mp hT_max.1).2
    have hR_ge : I ⊔ J ≤ R := ((mem_evido_union_iff_sup_le I J R).mp hR_min.1).2
    refine ⟨hT_below, hI, hJ, hR_below, hT_le.trans inf_le_left, hT_le.trans inf_le_right,
      le_sup_left.trans hR_ge, le_sup_right.trans hR_ge, ?_, ?_⟩
    · intro L hL hTL hLI hLJ
      exact (hT_max.2 L ((mem_evidb_inter_iff_le_inf I J L).mpr ⟨hL.1, le_inf hLI hLJ⟩) hTL).symm
    · intro M hM hIM hJM hMR
      exact hR_min.2 M ((mem_evido_union_iff_sup_le I J M).mpr ⟨hM.1, sup_le hIM hJM⟩) hMR
  DefinableLattice.ofTightDiamond (evidb K S)
    (liftPairSet (evinfSet K)) (liftPairSet (evsupSet K))
    T I J R hIJ htight
    (fun _ hp ↦ mem_liftPairSet_evinf_of_subset hI.1 hJ.1 hp hT_max)
    (fun _ hp ↦ mem_liftPairSet_evsup_of_subset hI.1 hJ.1 hp hR_min)
    (fun a ha b hb _ hle _ hp ↦ liftPairSet_ev_comp ha.1 hb.1 hle hp)

private lemma over_diamond_uniqueness {S : Set A} (hcut : IsCutOfOverUnicity K S)
    {I J : TwoSidedIdeal K A} (hIJ : I ≠ J) (hI : I ∈ evido K S) (hJ : J ∈ evido K S)
    {R₁ R₂ T₁ T₂ : TwoSidedIdeal K A}
    (hR₁_over : R₁ ∈ evido K S) (hR₁_max : R₁ ∈ maxEvid K ((I : Set A) ∩ (J : Set A)))
    (hT₁_min : T₁ ∈ minEvid K ((I : Set A) ∪ (J : Set A)))
    (hR₂_over : R₂ ∈ evido K S) (hR₂_max : R₂ ∈ maxEvid K ((I : Set A) ∩ (J : Set A)))
    (hT₂_min : T₂ ∈ minEvid K ((I : Set A) ∪ (J : Set A))) :
    R₁ = R₂ ∧ T₁ = T₂ := by
  obtain ⟨M₀, _, hMu⟩ := hcut
  let D₁ := mkTightOverDiamond S hIJ hI hJ hR₁_over hR₁_max hT₁_min
  let D₂ := mkTightOverDiamond S hIJ hI hJ hR₂_over hR₂_max hT₂_min
  obtain ⟨M₁, hD₁M₁, hM₁⟩ := exists_maximal_overEvid K D₁
  obtain ⟨M₂, hD₂M₂, hM₂⟩ := exists_maximal_overEvid K D₂
  rw [hMu M₁ hM₁] at hD₁M₁
  rw [hMu M₂ hM₂] at hD₂M₂
  let p := UnorderedPair.mkPair hIJ
  have hp₁ : (p : Set (TwoSidedIdeal K A)) ⊆ D₁.carrier := by
    simp [D₁, mkTightOverDiamond, p, Set.insert_subset_iff]
  have hp₂ : (p : Set (TwoSidedIdeal K A)) ⊆ D₂.carrier := by
    simp [D₂, mkTightOverDiamond, p, Set.insert_subset_iff]
  have hinf₁ : D₁.infOp p hp₁ = M₀.infOp p (hp₁.trans (DefinableLattice.le_def.mp hD₁M₁).1) :=
    (DefinableLattice.le_def.mp hD₁M₁).2.1 p hp₁
  have hinf₂ : D₂.infOp p hp₂ = M₀.infOp p (hp₂.trans (DefinableLattice.le_def.mp hD₂M₂).1) :=
    (DefinableLattice.le_def.mp hD₂M₂).2.1 p hp₂
  have hsup₁ : D₁.supOp p hp₁ = M₀.supOp p (hp₁.trans (DefinableLattice.le_def.mp hD₁M₁).1) :=
    (DefinableLattice.le_def.mp hD₁M₁).2.2 p hp₁
  have hsup₂ : D₂.supOp p hp₂ = M₀.supOp p (hp₂.trans (DefinableLattice.le_def.mp hD₂M₂).1) :=
    (DefinableLattice.le_def.mp hD₂M₂).2.2 p hp₂
  have hR₁_val : D₁.infOp p hp₁ = R₁ := by
    dsimp only [D₁, mkTightOverDiamond]
    exact DefinableLattice.ofTightDiamond_infOp_pair _ _ _ _ _ _ _ _ _ _ _ _ p hp₁
      (UnorderedPair.coe_mkPair hIJ)
  have hR₂_val : D₂.infOp p hp₂ = R₂ := by
    dsimp only [D₂, mkTightOverDiamond]
    exact DefinableLattice.ofTightDiamond_infOp_pair _ _ _ _ _ _ _ _ _ _ _ _ p hp₂
      (UnorderedPair.coe_mkPair hIJ)
  have hT₁_val : D₁.supOp p hp₁ = T₁ := by
    dsimp only [D₁, mkTightOverDiamond]
    exact DefinableLattice.ofTightDiamond_supOp_pair _ _ _ _ _ _ _ _ _ _ _ _ p hp₁
      (UnorderedPair.coe_mkPair hIJ)
  have hT₂_val : D₂.supOp p hp₂ = T₂ := by
    dsimp only [D₂, mkTightOverDiamond]
    exact DefinableLattice.ofTightDiamond_supOp_pair _ _ _ _ _ _ _ _ _ _ _ _ p hp₂
      (UnorderedPair.coe_mkPair hIJ)
  exact ⟨hR₁_val.symm.trans (hinf₁.trans (hinf₂.symm.trans hR₂_val)),
    hT₁_val.symm.trans (hsup₁.trans (hsup₂.symm.trans hT₂_val))⟩

private lemma below_diamond_uniqueness {S : Set A} (hcut : IsCutOfBelowUnicity K S)
    {I J : TwoSidedIdeal K A} (hIJ : I ≠ J) (hI : I ∈ evidb K S) (hJ : J ∈ evidb K S)
    {T₁ T₂ R₁ R₂ : TwoSidedIdeal K A}
    (hR₁_below : R₁ ∈ evidb K S) (hT₁_max : T₁ ∈ maxEvid K ((I : Set A) ∩ (J : Set A)))
    (hR₁_min : R₁ ∈ minEvid K ((I : Set A) ∪ (J : Set A)))
    (hR₂_below : R₂ ∈ evidb K S) (hT₂_max : T₂ ∈ maxEvid K ((I : Set A) ∩ (J : Set A)))
    (hR₂_min : R₂ ∈ minEvid K ((I : Set A) ∪ (J : Set A))) :
    T₁ = T₂ ∧ R₁ = R₂ := by
  obtain ⟨M₀, _, hMu⟩ := hcut
  let D₁ := mkTightBelowDiamond S hIJ hI hJ hR₁_below hT₁_max hR₁_min
  let D₂ := mkTightBelowDiamond S hIJ hI hJ hR₂_below hT₂_max hR₂_min
  obtain ⟨M₁, hD₁M₁, hM₁⟩ := exists_maximal_belowEvid K D₁
  obtain ⟨M₂, hD₂M₂, hM₂⟩ := exists_maximal_belowEvid K D₂
  rw [hMu M₁ hM₁] at hD₁M₁
  rw [hMu M₂ hM₂] at hD₂M₂
  let p := UnorderedPair.mkPair hIJ
  have hp₁ : (p : Set (TwoSidedIdeal K A)) ⊆ D₁.carrier := by
    simp [D₁, mkTightBelowDiamond, p, Set.insert_subset_iff]
  have hp₂ : (p : Set (TwoSidedIdeal K A)) ⊆ D₂.carrier := by
    simp [D₂, mkTightBelowDiamond, p, Set.insert_subset_iff]
  have hinf₁ : D₁.infOp p hp₁ = M₀.infOp p (hp₁.trans (DefinableLattice.le_def.mp hD₁M₁).1) :=
    (DefinableLattice.le_def.mp hD₁M₁).2.1 p hp₁
  have hinf₂ : D₂.infOp p hp₂ = M₀.infOp p (hp₂.trans (DefinableLattice.le_def.mp hD₂M₂).1) :=
    (DefinableLattice.le_def.mp hD₂M₂).2.1 p hp₂
  have hsup₁ : D₁.supOp p hp₁ = M₀.supOp p (hp₁.trans (DefinableLattice.le_def.mp hD₁M₁).1) :=
    (DefinableLattice.le_def.mp hD₁M₁).2.2 p hp₁
  have hsup₂ : D₂.supOp p hp₂ = M₀.supOp p (hp₂.trans (DefinableLattice.le_def.mp hD₂M₂).1) :=
    (DefinableLattice.le_def.mp hD₂M₂).2.2 p hp₂
  have hT₁_val : D₁.infOp p hp₁ = T₁ := by
    dsimp only [D₁, mkTightBelowDiamond]
    exact DefinableLattice.ofTightDiamond_infOp_pair _ _ _ _ _ _ _ _ _ _ _ _ p hp₁
      (UnorderedPair.coe_mkPair hIJ)
  have hT₂_val : D₂.infOp p hp₂ = T₂ := by
    dsimp only [D₂, mkTightBelowDiamond]
    exact DefinableLattice.ofTightDiamond_infOp_pair _ _ _ _ _ _ _ _ _ _ _ _ p hp₂
      (UnorderedPair.coe_mkPair hIJ)
  have hR₁_val : D₁.supOp p hp₁ = R₁ := by
    dsimp only [D₁, mkTightBelowDiamond]
    exact DefinableLattice.ofTightDiamond_supOp_pair _ _ _ _ _ _ _ _ _ _ _ _ p hp₁
      (UnorderedPair.coe_mkPair hIJ)
  have hR₂_val : D₂.supOp p hp₂ = R₂ := by
    dsimp only [D₂, mkTightBelowDiamond]
    exact DefinableLattice.ofTightDiamond_supOp_pair _ _ _ _ _ _ _ _ _ _ _ _ p hp₂
      (UnorderedPair.coe_mkPair hIJ)
  exact ⟨hT₁_val.symm.trans (hinf₁.trans (hinf₂.symm.trans hT₂_val)),
    hR₁_val.symm.trans (hsup₁.trans (hsup₂.symm.trans hR₂_val))⟩

private lemma singleton_pair_absurd (R : TwoSidedIdeal K A) (p : UnorderedPair (TwoSidedIdeal K A))
    (hp : (p : Set (TwoSidedIdeal K A)) ⊆ {R}) : False := by
  obtain ⟨a, b, hab, hpeq⟩ := p.exists_eq
  have ha : a ∈ ({R} : Set (TwoSidedIdeal K A)) := hp (hpeq ▸ by simp)
  have hb : b ∈ ({R} : Set (TwoSidedIdeal K A)) := hp (hpeq ▸ by simp)
  rw [Set.mem_singleton_iff] at ha hb
  exact hab (ha.trans hb.symm)

private def singletonBelowEvid (S : Set A) {R : TwoSidedIdeal K A} (hR : R ∈ evidb K S) :
    BelowEvid K S where
  carrier := {R}
  subset := Set.singleton_subset_iff.mpr hR
  infOp p hp := False.elim (singleton_pair_absurd R p hp)
  supOp p hp := False.elim (singleton_pair_absurd R p hp)
  isInf p hp := False.elim (singleton_pair_absurd R p hp)
  isSup p hp := False.elim (singleton_pair_absurd R p hp)
  inf_mem p hp := False.elim (singleton_pair_absurd R p hp)
  sup_mem p hp := False.elim (singleton_pair_absurd R p hp)

private lemma unique_max_evidb_of_below_unicity {S : Set A} (hcut : IsCutOfBelowUnicity K S)
    {R₁ R₂ : TwoSidedIdeal K A}
    (hR₁ : R₁ ∈ evidb K S) (hmax₁ : ∀ R' ∈ evidb K S, R₁ ≤ R' → R₁ = R')
    (hR₂ : R₂ ∈ evidb K S) (hmax₂ : ∀ R' ∈ evidb K S, R₂ ≤ R' → R₂ = R') :
    R₁ = R₂ := by
  by_contra hne
  obtain ⟨M, _, hMu⟩ := hcut
  obtain ⟨M₁, hD₁M₁, hM₁⟩ := exists_maximal_belowEvid K (singletonBelowEvid S hR₁)
  obtain ⟨M₂, hD₂M₂, hM₂⟩ := exists_maximal_belowEvid K (singletonBelowEvid S hR₂)
  rw [hMu M₁ hM₁] at hD₁M₁
  rw [hMu M₂ hM₂] at hD₂M₂
  have hR₁M : R₁ ∈ M.carrier := (DefinableLattice.le_def.mp hD₁M₁).1 rfl
  have hR₂M : R₂ ∈ M.carrier := (DefinableLattice.le_def.mp hD₂M₂).1 rfl
  let U := M.supPair hR₁M hR₂M hne
  have hUsup := (isSupremumIn_iff _ _ _ _).mp (M.isSupremumIn_supPair hR₁M hR₂M hne)
  have hU_mem : U ∈ evidb K S := M.subset hUsup.1
  have hR₁U : R₁ ≤ U := hUsup.2.1 R₁ (by simp)
  have hR₂U : R₂ ≤ U := hUsup.2.1 R₂ (by simp)
  exact hne ((hmax₁ U hU_mem hR₁U).trans (hmax₂ U hU_mem hR₂U).symm)

/-- In any algebra bounded above by a unique maximal evolution ideal `M`, if `¬ (S ⊆ M)` then
`Evido(S) = ∅` and every definable lattice over `S` is `DefinableLattice.empty`. -/
theorem over_unicity_empty_of_not_subset_unique_max {S : Set A} {M : TwoSidedIdeal K A}
    (hM_top : ∀ C ∈ evlattid K A, C ≤ M) (hSM : ¬ S ⊆ (M : Set A)) :
    evido K S = ∅ ∧ ∀ D : OverEvid K S, D = DefinableLattice.empty := by
  have hemp : evido K S = ∅ := by
    ext C; simp only [Set.mem_empty_iff_false, iff_false]
    intro hC; exact hSM (Set.Subset.trans hC.2 (hM_top C hC.1))
  refine ⟨hemp, fun D ↦ ?_⟩
  have hc : D.carrier = ∅ := Set.subset_empty_iff.mp (hemp ▸ D.subset)
  exact DefinableLattice.ext (hc.trans DefinableLattice.empty_carrier.symm)
    (fun p hp ↦ False.elim (let ⟨_, hx⟩ := p.nonempty; (hc ▸ hp) hx))
    (fun p hp ↦ False.elim (let ⟨_, hx⟩ := p.nonempty; (hc ▸ hp) hx))

end TightDiamondHelpers

section UnicityTheorems

variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A] [FiniteDimensional K A]

/-- Generalization of the over-unicity extrema theorem to an algebra bounded above by a unique
maximal evolution ideal `M`. -/
theorem over_unicity_extrema_of_unique_max {S : Set A} {M : TwoSidedIdeal K A}
    (hM_ev : M ∈ evlattid K A) (hM_top : ∀ C ∈ evlattid K A, C ≤ M)
    (hcut : IsCutOfOverUnicity K S)
    {I J : TwoSidedIdeal K A} (hI : I ∈ evido K S) (hJ : J ∈ evido K S) (hIJ : I ≠ J)
    (hR : ∃ R ∈ evido K S, R ∈ maxEvid K ((I : Set A) ∩ (J : Set A))) :
    (∃! T : TwoSidedIdeal K A, T ∈ minEvid K ((I : Set A) ∪ (J : Set A))) ∧
      (∃! R : TwoSidedIdeal K A, R ∈ evido K S ∧ R ∈ maxEvid K ((I : Set A) ∩ (J : Set A))) := by
  obtain ⟨R₀, hR₀_over, hR₀_max⟩ := hR
  have hM_union : M ∈ evido K ((I : Set A) ∪ (J : Set A)) :=
    (mem_evido_union_iff_sup_le I J M).mpr ⟨hM_ev, sup_le (hM_top I hI.1) (hM_top J hJ.1)⟩
  obtain ⟨T₀, hT₀_min, _⟩ := minEvid_nonempty_of_mem_evido hM_union
  refine ⟨⟨T₀, hT₀_min, fun T hT ↦ ?_⟩, ⟨R₀, ⟨hR₀_over, hR₀_max⟩, fun R ⟨hRo, hRm⟩ ↦ ?_⟩⟩
  · exact (over_diamond_uniqueness hcut hIJ hI hJ hR₀_over hR₀_max hT hR₀_over hR₀_max hT₀_min).2
  · exact (over_diamond_uniqueness hcut hIJ hI hJ hRo hRm hT₀_min hR₀_over hR₀_max hT₀_min).1

/-- Dichotomy for an algebra with a unique maximal evolution ideal `M`: if `S ⊆ M`, then
`M ∈ Evido(S)` and the over-unicity extrema theorem holds; otherwise `Evido(S) = ∅`. -/
theorem remark_unique_max_evid_dichotomy {S : Set A} {M : TwoSidedIdeal K A}
    (hM_ev : M ∈ evlattid K A) (hM_top : ∀ C ∈ evlattid K A, C ≤ M) :
    (S ⊆ (M : Set A) →
      M ∈ evido K S ∧ (IsCutOfOverUnicity K S → ∀ I ∈ evido K S, ∀ J ∈ evido K S, I ≠ J →
        (∃ R ∈ evido K S, R ∈ maxEvid K ((I : Set A) ∩ (J : Set A))) →
        (∃! T : TwoSidedIdeal K A, T ∈ minEvid K ((I : Set A) ∪ (J : Set A))) ∧
        (∃! R : TwoSidedIdeal K A, R ∈ evido K S ∧ R ∈ maxEvid K ((I : Set A) ∩ (J : Set A))))) ∧
    (¬ S ⊆ (M : Set A) →
      evido K S = ∅ ∧ ∀ D : OverEvid K S, D = DefinableLattice.empty) :=
  ⟨fun hSM ↦ ⟨⟨hM_ev, hSM⟩, fun hcut _ hI _ hJ hIJ hR ↦
      over_unicity_extrema_of_unique_max hM_ev hM_top hcut hI hJ hIJ hR⟩,
    fun hSM ↦ over_unicity_empty_of_not_subset_unique_max hM_top hSM⟩

/-- Over-unicity theorem for finite-dimensional evolution algebras: if `S` is a cut of over
unicity and `I ≠ J ∈ Evido(S)` admit `R ∈ Evido(S) ∩ MaxEvid(I ∩ J)`, then both `MinEvid(I ∪ J)`
and such `R` are unique. -/
theorem over_unicity_extrema [IsScalarTower K A A] [SMulCommClass K A A]
    (hA : EvolutionAlgebra.IsEvolutionAlgebra K A) {S : Set A} (hcut : IsCutOfOverUnicity K S)
    {I J : TwoSidedIdeal K A} (hI : I ∈ evido K S) (hJ : J ∈ evido K S) (hIJ : I ≠ J)
    (hR : ∃ R ∈ evido K S, R ∈ maxEvid K ((I : Set A) ∩ (J : Set A))) :
    (∃! T : TwoSidedIdeal K A, T ∈ minEvid K ((I : Set A) ∪ (J : Set A))) ∧
      (∃! R : TwoSidedIdeal K A, R ∈ evido K S ∧ R ∈ maxEvid K ((I : Set A) ∩ (J : Set A))) :=
  over_unicity_extrema_of_unique_max (top_mem_evlattid_iff.mpr hA) (fun _ _ ↦ le_top)
    hcut hI hJ hIJ hR

/-- Below-unicity theorem for finite-dimensional algebras: if `S` is a cut of below unicity and
`I ≠ J ∈ Evidb(S)` admit `R ∈ Evidb(S) ∩ MinEvid(I ∪ J)`, then both `MaxEvid(I ∩ J)` and such
`R` are unique. -/
theorem below_unicity_extrema {S : Set A} (hcut : IsCutOfBelowUnicity K S)
    {I J : TwoSidedIdeal K A} (hI : I ∈ evidb K S) (hJ : J ∈ evidb K S) (hIJ : I ≠ J)
    (hR : ∃ R ∈ evidb K S, R ∈ minEvid K ((I : Set A) ∪ (J : Set A))) :
    (∃! T : TwoSidedIdeal K A, T ∈ maxEvid K ((I : Set A) ∩ (J : Set A))) ∧
      (∃! R : TwoSidedIdeal K A, R ∈ evidb K S ∧ R ∈ minEvid K ((I : Set A) ∪ (J : Set A))) := by
  obtain ⟨R₀, hR₀_below, hR₀_min⟩ := hR
  have hbot_inter : (⊥ : TwoSidedIdeal K A) ∈ evidb K ((I : Set A) ∩ (J : Set A)) :=
    (mem_evidb_inter_iff_le_inf I J ⊥).mpr ⟨bot_mem_evlattid, bot_le⟩
  obtain ⟨T₀, hT₀_max, _⟩ := maxEvid_nonempty_of_mem_evidb hbot_inter
  refine ⟨⟨T₀, hT₀_max, fun T hT ↦ ?_⟩, ⟨R₀, ⟨hR₀_below, hR₀_min⟩, fun R ⟨hRb, hRm⟩ ↦ ?_⟩⟩
  · exact (below_diamond_uniqueness hcut hIJ hI hJ hR₀_below hT hR₀_min hR₀_below hT₀_max hR₀_min).1
  · exact (below_diamond_uniqueness hcut hIJ hI hJ hRb hT₀_max hRm hR₀_below hT₀_max hR₀_min).2

/-- Finite-dimensional restatement of over-unicity when `∃ R ∈ Evido(S), R ≤ I ⊓ J`. -/
theorem over_unicity_of_exists_le_inf [IsScalarTower K A A] [SMulCommClass K A A]
    (hA : EvolutionAlgebra.IsEvolutionAlgebra K A) {S : Set A} (hcut : IsCutOfOverUnicity K S)
    {I J : TwoSidedIdeal K A} (hI : I ∈ evido K S) (hJ : J ∈ evido K S) (hIJ : I ≠ J)
    (hR : ∃ R ∈ evido K S, R ≤ I ⊓ J) :
    (∃! T : TwoSidedIdeal K A, T ∈ minEvid K ((I : Set A) ∪ (J : Set A))) ∧
      (∃! R : TwoSidedIdeal K A, R ∈ evido K S ∧ R ∈ maxEvid K ((I : Set A) ∩ (J : Set A))) := by
  obtain ⟨R, hR_over, hR_le⟩ := hR
  obtain ⟨R_max, hR_max, hRR_max⟩ := maxEvid_nonempty_of_mem_evidb
    ((mem_evidb_inter_iff_le_inf I J R).mpr ⟨hR_over.1, hR_le⟩)
  have hR_max_over : R_max ∈ evido K S := ⟨hR_max.1.1, hR_over.2.trans hRR_max⟩
  exact over_unicity_extrema hA hcut hI hJ hIJ ⟨R_max, hR_max_over, hR_max⟩

/-- Finite-dimensional restatement of below-unicity when `∃ R ∈ Evidb(S), I ⊔ J ≤ R`, giving
unique `MaxEvid(I ∩ J)`, unique `R_min ∈ Evidb(S) ∩ MinEvid(I ∪ J)`, and a unique maximal
`R_max ∈ Evidb(S)` above `I ⊔ J`. -/
theorem below_unicity_of_exists_sup_le {S : Set A} (hcut : IsCutOfBelowUnicity K S)
    {I J : TwoSidedIdeal K A} (hI : I ∈ evidb K S) (hJ : J ∈ evidb K S) (hIJ : I ≠ J)
    (hR : ∃ R ∈ evidb K S, I ⊔ J ≤ R) :
    (∃! T : TwoSidedIdeal K A, T ∈ maxEvid K ((I : Set A) ∩ (J : Set A))) ∧
      (∃! R_min : TwoSidedIdeal K A,
        R_min ∈ evidb K S ∧ R_min ∈ minEvid K ((I : Set A) ∪ (J : Set A))) ∧
      (∃! R_max : TwoSidedIdeal K A,
        R_max ∈ evidb K S ∧ I ⊔ J ≤ R_max ∧ ∀ R' ∈ evidb K S, R_max ≤ R' → R_max = R') := by
  obtain ⟨R, hR_below, hR_ge⟩ := hR
  obtain ⟨R_min, hR_min, hR_min_le⟩ := minEvid_nonempty_of_mem_evido
    ((mem_evido_union_iff_sup_le I J R).mpr ⟨hR_below.1, hR_ge⟩)
  have hR_min_below : R_min ∈ evidb K S := ⟨hR_min.1.1, Set.Subset.trans hR_min_le hR_below.2⟩
  obtain ⟨hT_uniq, hR_min_uniq⟩ :=
    below_unicity_extrema hcut hI hJ hIJ ⟨R_min, hR_min_below, hR_min⟩
  obtain ⟨R_max, hR_max, hRR_max⟩ := maxEvid_nonempty_of_mem_evidb hR_below
  refine ⟨hT_uniq, hR_min_uniq, R_max, ⟨hR_max.1, hR_ge.trans hRR_max, hR_max.2⟩,
    fun R' ⟨hR'_below, _, hR'_max⟩ ↦
      unique_max_evidb_of_below_unicity hcut hR'_below hR'_max hR_max.1 hR_max.2⟩

end UnicityTheorems

section JointNonVacuityWitness

/-- The 2-dimensional diagonal evolution algebra over `ℚ`. -/
abbrev diag2Alg : Type :=
  EvolutionAlgebra.OfMatrix (EvolutionAlgebra.diagMatrix (Fin 2) ℚ)

/-- First standard basis vector `e₀` of `diag2Alg`. -/
noncomputable def diag2E0 : diag2Alg :=
  EvolutionAlgebra.stdBasis (EvolutionAlgebra.diagMatrix (Fin 2) ℚ) 0

/-- Second standard basis vector `e₁` of `diag2Alg`. -/
noncomputable def diag2E1 : diag2Alg :=
  EvolutionAlgebra.stdBasis (EvolutionAlgebra.diagMatrix (Fin 2) ℚ) 1

/-- The 1-dimensional evolution ideal `span_ℚ {e₀}` inside `diag2Alg`. -/
noncomputable def diag2Ideal0 : TwoSidedIdeal ℚ diag2Alg := by
  refine ⟨Submodule.span ℚ {diag2E0}, ?_, Set.empty_subset _⟩
  have hr : NonAssocAlgebra.IsRightIdealSubmodule ℚ (Submodule.span ℚ {diag2E0}) := by
    intro x hx a
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    have hmul : (c • diag2E0) * a = (c * a 0) • diag2E0 := funext fun j ↦ by
      rw [EvolutionAlgebra.ofMatrix_mul_apply, Fin.sum_univ_two]
      fin_cases j <;>
        simp [diag2E0, EvolutionAlgebra.ofMatrix_smul_apply, EvolutionAlgebra.stdBasis_apply]
    rw [hmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  exact ⟨fun a x hx ↦ mul_comm a x ▸ hr x hx a, hr⟩

private lemma diag2Ideal0_mem_evlattid : diag2Ideal0 ∈ evlattid ℚ diag2Alg := by
  rw [mem_evlattid_iff, isEvolutionIdeal_def]
  refine ⟨diag2Ideal0.2.1, ?_⟩
  let u₀ : idealToSubalgebra diag2Ideal0.2.1 :=
    ⟨diag2E0, Submodule.subset_span (Set.mem_singleton _)⟩
  have hu0_ne : u₀ ≠ 0 := fun h ↦ by
    have h0 := congrFun (congrArg Subtype.val h) 0
    simp [u₀, diag2E0, EvolutionAlgebra.stdBasis_apply, EvolutionAlgebra.ofMatrix_zero_apply] at h0
  have hli : LinearIndependent ℚ ![u₀] := Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
    fin_cases i
    exact (smul_eq_zero.mp (by simpa using hg)).resolve_right hu0_ne
  have hsp : ⊤ ≤ Submodule.span ℚ (Set.range ![u₀]) := by
    rintro ⟨x, hx⟩ _
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx
    have heq : (⟨x, hx⟩ : idealToSubalgebra diag2Ideal0.2.1) = c • u₀ := Subtype.ext hc.symm
    rw [heq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  rw [isEvolutionSubalgebra_iff]
  exact EvolutionAlgebra.IsEvolutionAlgebra.of_basis (Module.Basis.mk hli hsp) fun i j hij ↦
    absurd (Subsingleton.elim i j) hij

private lemma mem_diag2Ideal0_iff {x : diag2Alg} : x ∈ diag2Ideal0 ↔ x 1 = 0 := by
  change x ∈ Submodule.span ℚ {diag2E0} ↔ x 1 = 0
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩; simp [diag2E0, EvolutionAlgebra.ofMatrix_smul_apply,
      EvolutionAlgebra.stdBasis_apply]
  · intro h1
    refine ⟨x 0, funext fun j ↦ ?_⟩
    fin_cases j <;> simp [diag2E0, EvolutionAlgebra.ofMatrix_smul_apply,
      EvolutionAlgebra.stdBasis_apply, h1]

private lemma evido_diag2_singleton_eq :
    evido ℚ ({diag2E0} : Set diag2Alg) = {diag2Ideal0, ⊤} := by
  ext C
  simp only [mem_evido_iff, Set.singleton_subset_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, hC⟩
    by_cases h1 : ∃ x ∈ C, x 1 ≠ 0
    · obtain ⟨x, hxC, hx1⟩ := h1
      right; apply Subtype.ext
      rw [TwoSidedIdeal.coe_top_submodule, eq_top_iff]
      intro y _
      have he1_mul : x * diag2E1 = (x 1) • diag2E1 := funext fun j ↦ by
        rw [EvolutionAlgebra.ofMatrix_mul_apply, Fin.sum_univ_two]
        fin_cases j <;> simp [diag2E1, EvolutionAlgebra.ofMatrix_smul_apply,
          EvolutionAlgebra.stdBasis_apply]
      have he1_mem : diag2E1 ∈ C.1 := by
        have hmem := C.2.1.2 x hxC diag2E1
        rw [he1_mul] at hmem
        simpa [inv_smul_smul₀ hx1] using C.1.smul_mem (x 1)⁻¹ hmem
      have hy : y = y 0 • diag2E0 + y 1 • diag2E1 := funext fun j ↦ by
        fin_cases j <;> simp [diag2E0, diag2E1, EvolutionAlgebra.ofMatrix_add_apply,
          EvolutionAlgebra.ofMatrix_smul_apply, EvolutionAlgebra.stdBasis_apply]
      rw [hy]
      exact C.1.add_mem (C.1.smul_mem _ hC) (C.1.smul_mem _ he1_mem)
    · push Not at h1
      left; apply le_antisymm
      · intro x hx; exact mem_diag2Ideal0_iff.mpr (h1 x hx)
      · change Submodule.span ℚ {diag2E0} ≤ C.1
        rw [Submodule.span_singleton_le_iff_mem]; exact hC
  · rintro (rfl | rfl)
    · exact ⟨diag2Ideal0_mem_evlattid, Submodule.subset_span (Set.mem_singleton _)⟩
    · exact ⟨top_mem_evlattid_iff.mpr (EvolutionAlgebra.isEvolutionAlgebra_ofMatrix _),
        Submodule.mem_top⟩

private lemma evidb_diag2_ideal0_eq :
    evidb ℚ (diag2Ideal0 : Set diag2Alg) = {⊥, diag2Ideal0} := by
  ext C
  simp only [mem_evidb_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, hC⟩
    have hCle : C ≤ diag2Ideal0 := hC
    by_cases h0 : ∃ x ∈ C, x 0 ≠ 0
    · obtain ⟨x, hxC, hx0⟩ := h0
      right; refine le_antisymm hCle ?_
      change Submodule.span ℚ {diag2E0} ≤ C.1
      rw [Submodule.span_singleton_le_iff_mem]
      have hx1 : x 1 = 0 := mem_diag2Ideal0_iff.mp (hCle hxC)
      have hxEq : x = (x 0) • diag2E0 := funext fun j ↦ by
        fin_cases j <;> simp [diag2E0, EvolutionAlgebra.ofMatrix_smul_apply,
          EvolutionAlgebra.stdBasis_apply, hx1]
      rw [hxEq] at hxC
      simpa [inv_smul_smul₀ hx0] using C.1.smul_mem (x 0)⁻¹ hxC
    · push Not at h0
      left; apply Subtype.ext
      rw [TwoSidedIdeal.coe_bot_submodule, Submodule.eq_bot_iff]
      intro x hxC
      have hx0 := h0 x hxC
      have hx1 := mem_diag2Ideal0_iff.mp (hCle hxC)
      funext j
      fin_cases j <;> simp [hx0, hx1, EvolutionAlgebra.ofMatrix_zero_apply]
  · rintro (rfl | rfl)
    · exact ⟨bot_mem_evlattid, fun x hx ↦ by
        have hxbot : x ∈ (⊥ : Submodule ℚ diag2Alg) := by
          rw [← TwoSidedIdeal.coe_bot_submodule]; exact hx
        rw [(Submodule.mem_bot ℚ).mp hxbot]; exact diag2Ideal0.1.zero_mem⟩
    · exact ⟨diag2Ideal0_mem_evlattid, Set.Subset.rfl⟩

private lemma existsUnique_isMax_of_pair {L : Type*} [PartialOrder L]
    {E : Set L} {f g : UnorderedPair L → Set L} {a b : L}
    (hE : E = {a, b}) (hab : a < b)
    (haf : ∀ p : UnorderedPair L, (p : Set L) = {a, b} → a ∈ f p)
    (hbg : ∀ p : UnorderedPair L, (p : Set L) = {a, b} → b ∈ g p) :
    ∃! M : DefinableLattice (· ≤ ·) E f g, IsMax M := by
  have haE : a ∈ E := hE ▸ Set.mem_insert a {b}
  have hbE : b ∈ E := hE ▸ Set.mem_insert_of_mem a rfl
  let M₀ := DefinableLattice.ofComparable E f g a b haE hbE hab haf hbg
  have hle : ∀ D : DefinableLattice (· ≤ ·) E f g, D ≤ M₀ := fun D ↦ by
    have hsub : D.carrier ⊆ M₀.carrier := by simpa [M₀, hE] using D.subset
    have hsub_ab : D.carrier ⊆ ({a, b} : Set L) := by simpa [M₀] using hsub
    refine ⟨hsub, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
    · have hp_eq : (p : Set L) = {a, b} := UnorderedPair.eq_pair_of_subset (hp.trans hsub_ab)
      have hDinf := (isInfimumIn_iff _ _ _ _).mp (D.isInf p hp)
      have hle_a : D.infOp p hp ≤ a := hDinf.2.1 a (hp_eq ▸ by simp)
      have ha_le : a ≤ D.infOp p hp := by
        rcases hsub_ab hDinf.1 with h1 | h2
        · exact h1 ▸ le_rfl
        · exact h2 ▸ hab.le
      rw [DefinableLattice.ofComparable_infOp]
      exact le_antisymm hle_a ha_le
    · have hp_eq : (p : Set L) = {a, b} := UnorderedPair.eq_pair_of_subset (hp.trans hsub_ab)
      have hDsup := (isSupremumIn_iff _ _ _ _).mp (D.isSup p hp)
      have hb_le : b ≤ D.supOp p hp := hDsup.2.1 b (hp_eq ▸ by simp)
      have hle_b : D.supOp p hp ≤ b := by
        rcases hsub_ab hDsup.1 with h1 | h2
        · exact h1 ▸ hab.le
        · exact h2 ▸ le_rfl
      rw [DefinableLattice.ofComparable_supOp]
      exact le_antisymm hle_b hb_le
  refine ⟨M₀, fun _ _ ↦ hle _, fun M hM ↦ le_antisymm (hle M) (hM (hle M))⟩

/-- Joint non-vacuity witness for the over-unicity theorems on `OfMatrix (diagMatrix (Fin 2) ℚ)`
with `S = {e₀}`: `dim = 2`, `IsCutOfOverUnicity`, and distinct ideals `diag2Ideal0 ≠ ⊤` in
`Evido({e₀})` satisfying all hypotheses. -/
theorem joint_nonvacuity_over_unicity_diag_fin2 :
    Module.finrank ℚ diag2Alg = 2 ∧
      EvolutionAlgebra.IsEvolutionAlgebra ℚ diag2Alg ∧
      IsCutOfOverUnicity ℚ ({diag2E0} : Set diag2Alg) ∧
      diag2Ideal0 ∈ evido ℚ ({diag2E0} : Set diag2Alg) ∧
      (⊤ : TwoSidedIdeal ℚ diag2Alg) ∈ evido ℚ ({diag2E0} : Set diag2Alg) ∧
      diag2Ideal0 ≠ ⊤ ∧
      (∃ R ∈ evido ℚ ({diag2E0} : Set diag2Alg),
        R ∈ maxEvid ℚ ((diag2Ideal0 : Set diag2Alg) ∩
          ((⊤ : TwoSidedIdeal ℚ diag2Alg) : Set diag2Alg))) := by
  have hdim : Module.finrank ℚ diag2Alg = 2 := by
    rw [EvolutionAlgebra.finrank_ofMatrix, Fintype.card_fin]
  have hlt : diag2Ideal0 < (⊤ : TwoSidedIdeal ℚ diag2Alg) := by
    refine lt_of_le_of_ne le_top fun h ↦ ?_
    have he1 : diag2E1 ∈ diag2Ideal0 := h ▸ Submodule.mem_top
    have h0 := mem_diag2Ideal0_iff.mp he1
    simp [diag2E1, EvolutionAlgebra.stdBasis_apply] at h0
  have hcut : IsCutOfOverUnicity ℚ ({diag2E0} : Set diag2Alg) := by
    refine existsUnique_isMax_of_pair evido_diag2_singleton_eq hlt ?_ ?_
    · intro p hp
      exact (liftPairSet_ev_comp diag2Ideal0_mem_evlattid
        (top_mem_evlattid_iff.mpr (EvolutionAlgebra.isEvolutionAlgebra_ofMatrix _))
        hlt.le hp).1
    · intro p hp
      exact (liftPairSet_ev_comp diag2Ideal0_mem_evlattid
        (top_mem_evlattid_iff.mpr (EvolutionAlgebra.isEvolutionAlgebra_ofMatrix _))
        hlt.le hp).2
  have hI0 : diag2Ideal0 ∈ evido ℚ ({diag2E0} : Set diag2Alg) := by
    rw [evido_diag2_singleton_eq]; exact Set.mem_insert _ _
  have htop : (⊤ : TwoSidedIdeal ℚ diag2Alg) ∈ evido ℚ ({diag2E0} : Set diag2Alg) := by
    rw [evido_diag2_singleton_eq]; exact Set.mem_insert_of_mem _ rfl
  refine ⟨hdim, EvolutionAlgebra.isEvolutionAlgebra_ofMatrix _, hcut, hI0, htop, hlt.ne,
    diag2Ideal0, hI0, self_mem_maxEvid_inter_of_le diag2Ideal0_mem_evlattid le_top⟩

/-- Joint non-vacuity witness for the below-unicity theorems on `OfMatrix (diagMatrix (Fin 2) ℚ)`
with `S = diag2Ideal0`: `dim = 2`, `IsCutOfBelowUnicity`, and distinct ideals `⊥ ≠ diag2Ideal0` in
`Evidb(diag2Ideal0)` satisfying all hypotheses. -/
theorem joint_nonvacuity_below_unicity_diag_fin2 :
    Module.finrank ℚ diag2Alg = 2 ∧
      IsCutOfBelowUnicity ℚ (diag2Ideal0 : Set diag2Alg) ∧
      (⊥ : TwoSidedIdeal ℚ diag2Alg) ∈ evidb ℚ (diag2Ideal0 : Set diag2Alg) ∧
      diag2Ideal0 ∈ evidb ℚ (diag2Ideal0 : Set diag2Alg) ∧
      (⊥ : TwoSidedIdeal ℚ diag2Alg) ≠ diag2Ideal0 ∧
      (∃ R ∈ evidb ℚ (diag2Ideal0 : Set diag2Alg),
        R ∈ minEvid ℚ (((⊥ : TwoSidedIdeal ℚ diag2Alg) : Set diag2Alg) ∪
          (diag2Ideal0 : Set diag2Alg))) := by
  have hdim : Module.finrank ℚ diag2Alg = 2 := by
    rw [EvolutionAlgebra.finrank_ofMatrix, Fintype.card_fin]
  have hlt : (⊥ : TwoSidedIdeal ℚ diag2Alg) < diag2Ideal0 := by
    refine lt_of_le_of_ne bot_le fun h ↦ ?_
    have he0 : diag2E0 ∈ (⊥ : TwoSidedIdeal ℚ diag2Alg) :=
      h ▸ Submodule.subset_span (Set.mem_singleton _)
    have hbot : diag2E0 ∈ (⊥ : Submodule ℚ diag2Alg) := by
      rwa [← TwoSidedIdeal.coe_bot_submodule]
    have hzero : diag2E0 = (0 : diag2Alg) := (Submodule.mem_bot ℚ).mp hbot
    have h0 := congrFun hzero 0
    rw [EvolutionAlgebra.ofMatrix_zero_apply] at h0
    simp [diag2E0, EvolutionAlgebra.stdBasis_apply] at h0
  have hcut : IsCutOfBelowUnicity ℚ (diag2Ideal0 : Set diag2Alg) := by
    refine existsUnique_isMax_of_pair evidb_diag2_ideal0_eq hlt ?_ ?_
    · intro p hp
      exact (liftPairSet_ev_comp bot_mem_evlattid diag2Ideal0_mem_evlattid hlt.le hp).1
    · intro p hp
      exact (liftPairSet_ev_comp bot_mem_evlattid diag2Ideal0_mem_evlattid hlt.le hp).2
  have hbot : (⊥ : TwoSidedIdeal ℚ diag2Alg) ∈ evidb ℚ (diag2Ideal0 : Set diag2Alg) := by
    rw [evidb_diag2_ideal0_eq]; exact Set.mem_insert _ _
  have hI0 : diag2Ideal0 ∈ evidb ℚ (diag2Ideal0 : Set diag2Alg) := by
    rw [evidb_diag2_ideal0_eq]; exact Set.mem_insert_of_mem _ rfl
  refine ⟨hdim, hcut, hbot, hI0, hlt.ne,
    diag2Ideal0, hI0, self_mem_minEvid_union_of_le diag2Ideal0_mem_evlattid bot_le⟩

end JointNonVacuityWitness

end DefinableOverBelow

end Papers.arxiv_2505_01444
