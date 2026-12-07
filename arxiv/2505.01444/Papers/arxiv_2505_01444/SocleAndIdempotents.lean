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

public import Papers.arxiv_2505_01444.EvolutionIdealLattices
public import Papers.arxiv_2505_01444.NondegeneracyAndSystems
public import PaperLib.Algebra.EvolutionAlgebra.Structure
public import Mathlib.Algebra.CharP.Defs

import PaperLib.Algebra.EvolutionAlgebra.Automorphism
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Socles, Idempotent-Generated Ideal Classes, and Triangular Evolution Algebras

This module formalizes the first part of Section 4.2 (`main.tex` lines 930–982) of Alejandro
González Nevado's *Order Structures around Evolution Algebras* (`arXiv:2505.01444v1`) under
standard Lean axioms: ideal and evolution socles, relative socles, the Warning 62 counterexample,
a positive answer to Question 63 for finite-dimensional evolution algebras, idempotent-generated
ideal classes, and the triangular block evolution algebra examples.

## Main declarations

- **Socles, evolution socles, and Question 63**:
  `IsMinimalEvolutionIdeal`, `socle`, `evSocle`, `relSocle`, `relEvSocle`, `relSocle_le_socle`,
  `relEvSocle_le_evSocle`, `socle_le_evSocle_of_forall_isEvolutionIdeal`,
  `exists_isMinimalEvolutionIdeal_le_of_isEvolutionAlgebra`,
  `socle_le_evSocle_of_isEvolutionAlgebra`.
- **Warning 62 counterexample**: `socleCounterAlg`, `scE`, `socleCounterIdealI`,
  `socleCounterIdealG`, `isMinimalIdeal_socleCounterIdealI`,
  `isMinimalEvolutionIdeal_socleCounterIdealG`, `not_socle_le_evSocle_witness`.
- **Idempotent-generated ideal classes and triangular evolution algebras**:
  `HasMinEvIdGenByIdemp`, `HasEvIdGenByIdemp`, `HasMinAndEvIdGenByIdemp`, `HasMinIdGenByIdemp`,
  `TriIdx`, `card_triIdx`, `triBlockMatrix`, `triBlockIdeal`, `triBlockIdeal_isEvolutionIdeal`,
  `finrank_triBlockIdeal`, `triCyclicMatrix`, `triCyclic_minimal_evolution_ideal`,
  `triTelescopicMatrix`, `triTelescopic_minimal_evolution_ideal`, `triDiagOneMatrix`,
  `triDiagOne_minimal_evolution_ideal`, `triDiagOneMatrix_zero_diag_eq_two`.

## Source correspondence

`main.tex`, Section 4.2 (lines 930–982): Def 61 &
L934 (`IsMinimalEvolutionIdeal`, `socle`, `evSocle`, `relSocle`, `relEvSocle`); Warning
62 & Question 63 L936–950 (`not_socle_le_evSocle_witness`,
`socle_le_evSocle_of_isEvolutionAlgebra`); Defs 64–67 L954–968
(`HasMinEvIdGenByIdemp`, `HasEvIdGenByIdemp`, `HasMinAndEvIdGenByIdemp`, `HasMinIdGenByIdemp`);
Ex 68 L972–980 (`TriIdx`, `triCyclicMatrix`, `triTelescopicMatrix`, `triDiagOneMatrix`).

## Formalization notes

- Example L972 part 3 (`main.tex` line 979): for the `1`-dimensional (`i = 1`, `0`-indexed `0`,
  odd dimension) block of `triDiagOneMatrix`, `e_{11}² = e_{11} + e_{11} = 2 e_{11}`, so the
  structure matrix diagonal entry is `2 ≠ 1` when `ringChar K = 0 ∨ 2 < ringChar K`
  (`triDiagOneMatrix_zero_diag_eq_two`), whereas every odd block of dimension `≥ 3` (`0 < i.val`)
  has diagonal constantly `1` (`triDiagOne_minimal_evolution_ideal`).
-/

public section

namespace Papers.arxiv_2505_01444

/-! ### 1. Socles, evolution socles, Warning 62, and Question 63 -/

section Socles

section SocleDefs

variable (K : Type*) {A : Type*} [CommSemiring K] [NonUnitalNonAssocSemiring A] [Module K A]

/-- A submodule `I` is a minimal evolution ideal if it is nonzero, an evolution ideal, and
minimal among nonzero evolution ideals of `A`. -/
def IsMinimalEvolutionIdeal (I : Submodule K A) : Prop :=
  I ≠ ⊥ ∧ IsEvolutionIdeal K I ∧ ∀ J : Submodule K A, IsEvolutionIdeal K J → J ≠ ⊥ → J ≤ I → J = I

theorem isMinimalEvolutionIdeal_def (I : Submodule K A) :
    IsMinimalEvolutionIdeal K I =
      (I ≠ ⊥ ∧ IsEvolutionIdeal K I ∧
        ∀ J : Submodule K A, IsEvolutionIdeal K J → J ≠ ⊥ → J ≤ I → J = I) := by rfl

@[grind =] theorem isMinimalEvolutionIdeal_iff (I : Submodule K A) :
    IsMinimalEvolutionIdeal K I ↔
      I ≠ ⊥ ∧ IsEvolutionIdeal K I ∧
        ∀ J : Submodule K A, IsEvolutionIdeal K J → J ≠ ⊥ → J ≤ I → J = I := Iff.rfl

variable (A)

/-- The ideal socle `soc(A)`: the supremum (sum) of all minimal two-sided ideals of `A`. -/
def socle : Submodule K A := ⨆ (I : Submodule K A) (_ : IsMinimalIdeal K I), I

/-- The evolution socle `evsoc(A)`: the supremum (sum) of all minimal evolution ideals of `A`. -/
def evSocle : Submodule K A := ⨆ (E : Submodule K A) (_ : IsMinimalEvolutionIdeal K E), E

variable {A}

/-- The `A`-socle `A-soc(E)` of a submodule `E`: sum of minimal ideals of `A` contained in `E`. -/
def relSocle (E : Submodule K A) : Submodule K A :=
  ⨆ (I : Submodule K A) (_ : IsMinimalIdeal K I ∧ I ≤ E), I

/-- The `A`-evolution socle `A-evsoc(I)` of a minimal ideal `I`: sum of minimal evolution ideals
of `A` contained in some minimal evolution ideal over `I` (`M ∈ MinEvid(I)`). -/
def relEvSocle (I : Submodule K A) : Submodule K A :=
  ⨆ (E : Submodule K A)
    (_ : IsMinimalEvolutionIdeal K E ∧
      ∃ M : TwoSidedIdeal K A, M ∈ minEvid K (I : Set A) ∧ E ≤ M.1), E

theorem socle_def : socle K A = ⨆ (I : Submodule K A) (_ : IsMinimalIdeal K I), I := by rfl
theorem evSocle_def :
    evSocle K A = ⨆ (E : Submodule K A) (_ : IsMinimalEvolutionIdeal K E), E := by rfl
theorem relSocle_def (E : Submodule K A) :
    relSocle K E = ⨆ (I : Submodule K A) (_ : IsMinimalIdeal K I ∧ I ≤ E), I := by rfl
theorem relEvSocle_def (I : Submodule K A) :
    relEvSocle K I = ⨆ (E : Submodule K A)
      (_ : IsMinimalEvolutionIdeal K E ∧
        ∃ M : TwoSidedIdeal K A, M ∈ minEvid K (I : Set A) ∧ E ≤ M.1), E := by rfl

variable {K}

theorem le_socle_of_isMinimalIdeal {I : Submodule K A} (hI : IsMinimalIdeal K I) :
    I ≤ socle K A :=
  le_iSup₂ (f := fun J (_ : IsMinimalIdeal K J) ↦ J) I hI

theorem le_evSocle_of_isMinimalEvolutionIdeal {E : Submodule K A}
    (hE : IsMinimalEvolutionIdeal K E) : E ≤ evSocle K A :=
  le_iSup₂ (f := fun J (_ : IsMinimalEvolutionIdeal K J) ↦ J) E hE

theorem relSocle_le_socle (E : Submodule K A) : relSocle K E ≤ socle K A :=
  iSup₂_le fun _ hI ↦ le_socle_of_isMinimalIdeal hI.1

theorem relSocle_le_self (E : Submodule K A) : relSocle K E ≤ E :=
  iSup₂_le fun _ hI ↦ hI.2

theorem relEvSocle_le_evSocle (I : Submodule K A) : relEvSocle K I ≤ evSocle K A :=
  iSup₂_le fun _ hE ↦ le_evSocle_of_isMinimalEvolutionIdeal hE.1

theorem isTwoSidedIdealSubmodule_socle :
    NonAssocAlgebra.IsTwoSidedIdealSubmodule K (socle K A) :=
  isTwoSidedIdealSubmodule_iSup fun _ ↦
    isTwoSidedIdealSubmodule_iSup fun hI ↦ (isMinimalIdeal_iff K _).mp hI |>.2.1

theorem isTwoSidedIdealSubmodule_evSocle :
    NonAssocAlgebra.IsTwoSidedIdealSubmodule K (evSocle K A) :=
  isTwoSidedIdealSubmodule_iSup fun _ ↦
    isTwoSidedIdealSubmodule_iSup fun hE ↦ hE.2.1.toIsTwoSidedIdealSubmodule

theorem isMinimalEvolutionIdeal_of_isMinimalIdeal_of_isEvolutionIdeal {I : Submodule K A}
    (hmin : IsMinimalIdeal K I) (hev : IsEvolutionIdeal K I) :
    IsMinimalEvolutionIdeal K I := by
  rw [isMinimalIdeal_iff] at hmin
  exact ⟨hmin.1, hev, fun J hJ hJne hJI ↦ hmin.2.2 J hJ.toIsTwoSidedIdealSubmodule hJne hJI⟩

/-- If every minimal ideal of `A` is an evolution ideal, then `socle K A ≤ evSocle K A`. -/
theorem socle_le_evSocle_of_forall_isEvolutionIdeal
    (h : ∀ I : Submodule K A, IsMinimalIdeal K I → IsEvolutionIdeal K I) :
    socle K A ≤ evSocle K A :=
  iSup₂_le fun I hI ↦
    le_evSocle_of_isMinimalEvolutionIdeal
      (isMinimalEvolutionIdeal_of_isMinimalIdeal_of_isEvolutionIdeal hI (h I hI))

end SocleDefs

section Question63EvolutionAlgebra

variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A] [FiniteDimensional K A]

omit [FiniteDimensional K A] in
private lemma isTwoSidedIdealSubmodule_annihilator :
    NonAssocAlgebra.IsTwoSidedIdealSubmodule K (NonAssocAlgebra.annihilator K A) :=
  ⟨fun a x hx ↦ NonAssocAlgebra.mem_annihilator_iff.mpr fun _ ↦ by
      have h2 : a * x = 0 := (NonAssocAlgebra.mem_annihilator_iff.mp hx a).2
      simp only [h2, zero_mul, mul_zero, and_self],
   fun x hx a ↦ NonAssocAlgebra.mem_annihilator_iff.mpr fun _ ↦ by
      have h1 : x * a = 0 := (NonAssocAlgebra.mem_annihilator_iff.mp hx a).1
      simp only [h1, zero_mul, mul_zero, and_self]⟩

omit [FiniteDimensional K A] in
private lemma isEvolutionIdeal_span_singleton_of_le_ann {I : Submodule K A}
    (hI : IsMinimalIdeal K I) (hann : I ≤ NonAssocAlgebra.annihilator K A) :
    IsEvolutionIdeal K I := by
  rw [isMinimalIdeal_iff] at hI
  have hex : ∃ x ∈ I, x ≠ 0 := by
    by_contra hall; push Not at hall
    exact hI.1 (le_bot_iff.mp fun x hx ↦ (Submodule.mem_bot K).mpr (hall x hx))
  obtain ⟨x, hxI, hx0⟩ := hex
  let J : Submodule K A := Submodule.span K {x}
  have hJ_le : J ≤ I := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxI)
  have hJann : ∀ y ∈ J, ∀ a : A, y * a = 0 ∧ a * y = 0 := fun y hy a ↦
    NonAssocAlgebra.mem_annihilator_iff.mp (hann (hJ_le hy)) a
  have hJ : NonAssocAlgebra.IsTwoSidedIdealSubmodule K J :=
    ⟨fun a y hy ↦ by rw [(hJann y hy a).2]; exact J.zero_mem,
     fun y hy a ↦ by rw [(hJann y hy a).1]; exact J.zero_mem⟩
  have hJne : J ≠ ⊥ := fun hbot ↦
    hx0 ((Submodule.mem_bot K).mp (hbot ▸ Submodule.subset_span (Set.mem_singleton x)))
  have hJI : J = I := hI.2.2 J hJ hJne hJ_le
  rw [← hJI, isEvolutionIdeal_def]
  refine ⟨hJ, ?_⟩
  let x' : idealToSubalgebra hJ := ⟨x, Submodule.subset_span (Set.mem_singleton x)⟩
  have hx'0 : x' ≠ 0 := fun h ↦ hx0 (congrArg Subtype.val h)
  have hli : LinearIndependent K ![x'] := Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
    fin_cases i; exact (smul_eq_zero.mp (by simpa using hg)).resolve_right hx'0
  have hsp : ⊤ ≤ Submodule.span K (Set.range ![x']) := by
    rintro ⟨y, hy⟩ _
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy
    change (⟨r • x, hy⟩ : idealToSubalgebra hJ) ∈ _
    rw [show (⟨r • x, hy⟩ : idealToSubalgebra hJ) = r • x' from Subtype.ext rfl]
    exact Submodule.smul_mem _ r (Submodule.subset_span ⟨0, rfl⟩)
  exact (isEvolutionSubalgebra_iff K _).mpr <|
    EvolutionAlgebra.IsEvolutionAlgebra.of_basis (Module.Basis.mk hli hsp) fun i j hij ↦
      absurd (Subsingleton.elim i j) hij

omit [FiniteDimensional K A] in
private lemma exists_section_of_piN {I W : Submodule K A} (piN piZ : A →ₗ[K] A)
    (hsum : ∀ x : A, piN x + piZ x = x)
    (hsub : ∀ x ∈ I, piN x ∈ W)
    (hinj : ∀ x ∈ I, piN x = 0 → x = 0)
    (hZ : ∀ x : A, piZ x ∈ NonAssocAlgebra.annihilator K A) :
    ∃ L : W →ₗ[K] A,
      (∀ w : W, L w ∈ NonAssocAlgebra.annihilator K A) ∧
      ∀ (x : A) (hx : x ∈ I), x = piN x + L ⟨piN x, hsub x hx⟩ := by
  let f : I →ₗ[K] W :=
    { toFun := fun x ↦ ⟨piN x.1, hsub x.1 x.2⟩
      map_add' := fun x y ↦ Subtype.ext (map_add piN x.1 y.1)
      map_smul' := fun r x ↦ Subtype.ext (map_smul piN r x.1) }
  have hf_inj : Function.Injective f := fun x y hxy ↦ Subtype.ext <| by
    have h0 : piN (x.1 - y.1) = 0 := by
      rw [map_sub, sub_eq_zero]; exact congrArg Subtype.val hxy
    exact sub_eq_zero.mp (hinj (x.1 - y.1) (I.sub_mem x.2 y.2) h0)
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf_inj)
  refine ⟨(piZ.comp I.subtype).comp g, fun _ ↦ hZ _, fun x hx ↦ ?_⟩
  have hfg := DFunLike.congr_fun hg ⟨x, hx⟩
  rw [LinearMap.comp_apply, LinearMap.id_apply] at hfg
  have hf_eq : f ⟨x, hx⟩ = ⟨piN x, hsub x hx⟩ := rfl
  rw [hf_eq] at hfg
  have hL : ((piZ.comp I.subtype).comp g) ⟨piN x, hsub x hx⟩ = piZ x := by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hfg]; rfl
  rw [hL, hsum x]

/-- In any finite-dimensional evolution algebra `A` over a field `K`, every minimal ideal `I` is
contained in a minimal nonzero evolution ideal `E` of `A`. -/
theorem exists_isMinimalEvolutionIdeal_le_of_isEvolutionAlgebra
    (hA : EvolutionAlgebra.IsEvolutionAlgebra K A) {I : Submodule K A} (hI : IsMinimalIdeal K I) :
    ∃ E : Submodule K A, IsMinimalEvolutionIdeal K E ∧ I ≤ E := by
  classical
  have hI' := (isMinimalIdeal_iff K I).mp hI
  by_cases hann : I ≤ NonAssocAlgebra.annihilator K A
  · exact ⟨I, isMinimalEvolutionIdeal_of_isMinimalIdeal_of_isEvolutionIdeal hI
      (isEvolutionIdeal_span_singleton_of_le_ann hI hann), le_rfl⟩
  · have hI_inf_ann : I ⊓ NonAssocAlgebra.annihilator K A = ⊥ := by
      by_contra hne
      have hsub := hI'.2.2 (I ⊓ NonAssocAlgebra.annihilator K A)
        ⟨fun a x hx ↦ ⟨hI'.2.1.1 a x hx.1, isTwoSidedIdealSubmodule_annihilator.1 a x hx.2⟩,
         fun x hx a ↦ ⟨hI'.2.1.2 x hx.1 a, isTwoSidedIdealSubmodule_annihilator.2 x hx.2 a⟩⟩
        hne inf_le_left
      exact hann (hsub ▸ inf_le_right)
    rcases hA with ⟨s, b, hb⟩
    have hfin : Finite s := Module.Finite.finite_basis b
    let _ : Fintype s := Fintype.ofFinite s
    let N : Set s := {i | b i * b i ≠ 0}
    let S_N : Set s := {i ∈ N | ∃ x ∈ I, b.repr x i ≠ 0}
    let piN : A →ₗ[K] A := b.constr K fun i ↦ if i ∈ N then b i else 0
    let piZ : A →ₗ[K] A := LinearMap.id - piN
    have hpiZ_ann : ∀ x : A, piZ x ∈ NonAssocAlgebra.annihilator K A := fun x ↦ by
      rw [NonAssocAlgebra.mem_annihilator_iff]; intro y
      suffices h : ∀ z : A, piZ z * y = 0 by exact ⟨h x, by rw [hb.comm]; exact h x⟩
      intro z
      have hdecomp : z = ∑ i : s, b.repr z i • b i := by simp
      calc piZ z * y = (∑ i : s, b.repr z i • piZ (b i)) * y := by
            conv_lhs => rw [hdecomp, map_sum]
            simp_rw [map_smul]
        _ = ∑ i : s, b.repr z i • (piZ (b i) * y) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [smul_mul_assoc]
        _ = 0 := Finset.sum_eq_zero fun i _ ↦ by
            simp only [piZ, piN, LinearMap.sub_apply, LinearMap.id_apply, Module.Basis.constr_basis]
            by_cases hi : i ∈ N
            · simp [hi]
            · have hisq : b i * b i = 0 := by simpa [N] using hi
              rw [ite_eq_right hi, sub_zero, hb.comm (b i) y,
                hb.mul_basis_eq_smul_mul_self y i, hisq, smul_zero, smul_zero]
    have hpiN_sub : ∀ x ∈ I, piN x ∈ Submodule.span K (b '' S_N) := fun x hx ↦ by
      have hdecomp : x = ∑ i ∈ (b.repr x).support, b.repr x i • b i := by
        simpa [Finsupp.linearCombination_apply, Finsupp.sum] using (b.linearCombination_repr x).symm
      rw [hdecomp, map_sum]
      refine Submodule.sum_mem _ fun i hi ↦ ?_
      rw [map_smul]; simp only [piN, Module.Basis.constr_basis]
      by_cases hiN : i ∈ N
      · rw [ite_eq_left hiN]
        exact Submodule.smul_mem _ _
          (Submodule.subset_span ⟨i, ⟨hiN, x, hx, Finsupp.mem_support_iff.mp hi⟩, rfl⟩)
      · rw [ite_eq_right hiN, smul_zero]; exact Submodule.zero_mem _
    have hpiN_inj : ∀ x ∈ I, piN x = 0 → x = 0 := fun x hx h0 ↦ by
      have hx_eq : x = piZ x := by
        simp only [piZ, LinearMap.sub_apply, LinearMap.id_apply, h0, sub_zero]
      have hx_ann : x ∈ I ⊓ NonAssocAlgebra.annihilator K A :=
        ⟨hx, hx_eq ▸ hpiZ_ann x⟩
      rw [hI_inf_ann, Submodule.mem_bot] at hx_ann; exact hx_ann
    let W := Submodule.span K (b '' S_N)
    obtain ⟨L, hL_ann, hL_piN⟩ := exists_section_of_piN piN piZ
      (fun x ↦ by simp [piZ]) hpiN_sub hpiN_inj hpiZ_ann
    let wFun : S_N → A := fun i ↦
      b i.1 + L ⟨b i.1, Submodule.subset_span ⟨i.1, i.2, rfl⟩⟩
    let E₀ : Submodule K A := Submodule.span K (Set.range wFun)
    have hIE₀ : I ≤ E₀ := fun x hx ↦ by
      rw [hL_piN x hx]
      refine Submodule.span_induction (p := fun y hy ↦ y + L ⟨y, hy⟩ ∈ E₀)
        (by rintro _ ⟨i, hi, rfl⟩; exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
        (by rw [show (⟨0, W.zero_mem⟩ : W) = 0 from rfl, map_zero, add_zero]; exact E₀.zero_mem)
        (fun y z hyW hzW hy hz ↦ by
          rw [show (⟨y + z, W.add_mem hyW hzW⟩ : W) = ⟨y, hyW⟩ + ⟨z, hzW⟩ from rfl,
            map_add, add_add_add_comm]
          exact E₀.add_mem hy hz)
        (fun r y hyW hy ↦ by
          rw [show (⟨r • y, W.smul_mem r hyW⟩ : W) = r • ⟨y, hyW⟩ from rfl,
            map_smul, ← smul_add]
          exact E₀.smul_mem r hy)
        (hpiN_sub x hx)
    have hpiN_ann : ∀ z : A, z ∈ NonAssocAlgebra.annihilator K A → piN z = 0 := fun z hz ↦ by
      have hdecomp : z = ∑ i : s, b.repr z i • b i := by simp
      conv_lhs => rw [hdecomp]
      rw [map_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [map_smul]; simp only [piN, Module.Basis.constr_basis]
      by_cases hiN : i ∈ N
      · rw [ite_eq_left hiN]
        have hmul : b.repr z i • (b i * b i) = 0 := by
          rw [← hb.mul_basis_eq_smul_mul_self z i]
          exact (NonAssocAlgebra.mem_annihilator_iff.mp hz (b i)).1
        have hrep : b.repr z i = 0 := (smul_eq_zero.mp hmul).resolve_right hiN
        rw [hrep, zero_smul]
      · rw [ite_eq_right hiN, smul_zero]
    have hw_li : LinearIndependent K wFun := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have hpi : piN (∑ j : S_N, c j • wFun j) = 0 := by rw [hc, map_zero]
      have hsum : ∑ j : S_N, c j • b j.1 = 0 := by
        rw [map_sum] at hpi
        refine (Finset.sum_congr rfl fun j _ ↦ ?_).symm.trans hpi
        rw [map_smul, map_add, hpiN_ann _ (hL_ann _), add_zero]
        dsimp only [piN]; rw [Module.Basis.constr_basis, ite_eq_left j.2.1]
      exact (Fintype.linearIndependent_iff.mp
        (b.linearIndependent.comp _ Subtype.val_injective)) c hsum i
    have hmul_SN : ∀ i : S_N, ∀ a : A, wFun i * a ∈ I ∧ a * wFun i ∈ I := fun i a ↦ by
      obtain ⟨_, x, hxI, hxi⟩ := i.2
      have hbi_sq : b i.1 * b i.1 ∈ I := by
        have hmul : b.repr x i.1 • (b i.1 * b i.1) ∈ I :=
          hb.mul_basis_eq_smul_mul_self x i.1 ▸ hI'.2.1.2 x hxI (b i.1)
        simpa [inv_smul_smul₀ hxi] using I.smul_mem (b.repr x i.1)⁻¹ hmul
      have hwa : wFun i * a = b.repr a i.1 • (b i.1 * b i.1) := by
        calc wFun i * a = b i.1 * a + L _ * a := add_mul _ _ a
          _ = b i.1 * a := by
              rw [(NonAssocAlgebra.mem_annihilator_iff.mp (hL_ann _) a).1, add_zero]
          _ = a * b i.1 := hb.comm _ _
          _ = b.repr a i.1 • (b i.1 * b i.1) := hb.mul_basis_eq_smul_mul_self a i.1
      refine ⟨hwa ▸ I.smul_mem _ hbi_sq, ?_⟩
      rw [hb.comm, hwa]; exact I.smul_mem _ hbi_sq
    have hE₀_ideal : NonAssocAlgebra.IsTwoSidedIdealSubmodule K E₀ := by
      refine ⟨fun a x hx ↦ Submodule.span_induction (p := fun y _ ↦ a * y ∈ E₀)
          (by rintro _ ⟨i, rfl⟩; exact hIE₀ (hmul_SN i a).2)
          (by rw [mul_zero]; exact E₀.zero_mem)
          (fun y z _ _ hy hz ↦ by rw [mul_add]; exact E₀.add_mem hy hz)
          (fun r y _ hy ↦ by rw [mul_smul_comm]; exact E₀.smul_mem r hy) hx,
        fun x hx a ↦ Submodule.span_induction (p := fun y _ ↦ y * a ∈ E₀)
          (by rintro _ ⟨i, rfl⟩; exact hIE₀ (hmul_SN i a).1)
          (by rw [zero_mul]; exact E₀.zero_mem)
          (fun y z _ _ hy hz ↦ by rw [add_mul]; exact E₀.add_mem hy hz)
          (fun r y _ hy ↦ by rw [smul_mul_assoc]; exact E₀.smul_mem r hy) hx⟩
    have hE₀_mul_le : ∀ x ∈ E₀, ∀ a : A, x * a ∈ I := fun x hx a ↦
      Submodule.span_induction (p := fun y _ ↦ y * a ∈ I)
        (by rintro _ ⟨i, rfl⟩; exact (hmul_SN i a).1) (by rw [zero_mul]; exact I.zero_mem)
        (fun y z _ _ hy hz ↦ by rw [add_mul]; exact I.add_mem hy hz)
        (fun r y _ hy ↦ by rw [smul_mul_assoc]; exact I.smul_mem r hy) hx
    have hE₀_inf_ann : E₀ ⊓ NonAssocAlgebra.annihilator K A = ⊥ := by
      rw [eq_bot_iff]; intro y ⟨hyE₀, hyann⟩; rw [Submodule.mem_bot]
      have hsum : y = ∑ i : S_N, (Module.Basis.span hw_li).repr ⟨y, hyE₀⟩ i • wFun i := by
        have h := (Module.Basis.span hw_li).linearCombination_repr ⟨y, hyE₀⟩
        have hval := congrArg Subtype.val h.symm
        rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at hval
        simpa [map_sum E₀.subtype] using hval
      have hpi : piN y = 0 := hpiN_ann y hyann
      have hsum_b : ∑ i : S_N,
          (Module.Basis.span hw_li).repr ⟨y, hyE₀⟩ i • b i.1 = 0 := by
        conv_lhs =>
          arg 2; ext i; rw [show b i.1 = piN (wFun i) by
            rw [map_add, hpiN_ann _ (hL_ann _), add_zero]
            dsimp only [piN]; rw [Module.Basis.constr_basis, ite_eq_left i.2.1]]
        simp_rw [← map_smul, ← map_sum, ← hsum, hpi]
      have hcoeffs := Fintype.linearIndependent_iff.mp
        (b.linearIndependent.comp _ Subtype.val_injective) _ hsum_b
      rw [hsum]; exact Finset.sum_eq_zero fun i _ ↦ by rw [hcoeffs i, zero_smul]
    have hE₀_ev : IsEvolutionIdeal K E₀ := by
      rw [isEvolutionIdeal_def]
      refine ⟨hE₀_ideal, ?_⟩
      let bw : S_N → idealToSubalgebra hE₀_ideal := fun i ↦
        ⟨wFun i, Submodule.subset_span ⟨i, rfl⟩⟩
      have hli' : LinearIndependent K bw :=
        LinearIndependent.of_comp (idealToSubalgebra hE₀_ideal).toSubmodule.subtype hw_li
      have hsp' : ⊤ ≤ Submodule.span K (Set.range bw) := by
        rintro ⟨y, hy⟩ _
        have hmem : y ∈ Submodule.span K (Set.range wFun) := hy
        refine Submodule.span_induction (p := fun z hz ↦ (⟨z, hz⟩ : idealToSubalgebra hE₀_ideal)
            ∈ Submodule.span K (Set.range bw))
          (by rintro _ ⟨i, rfl⟩; exact Submodule.subset_span ⟨i, rfl⟩)
          (Submodule.zero_mem _)
          (fun u v hu hv ihu ihv ↦ Submodule.add_mem _ ihu ihv)
          (fun r u hu ihu ↦ Submodule.smul_mem _ r ihu) hmem
      rw [isEvolutionSubalgebra_iff]
      refine EvolutionAlgebra.IsEvolutionAlgebra.of_basis (Module.Basis.mk hli' hsp')
        fun i j hij ↦ Subtype.ext <| ?_
      rw [Module.Basis.mk_apply, Module.Basis.mk_apply]
      change wFun i * wFun j = 0
      calc wFun i * wFun j = (b i.1 + L _) * (b j.1 + L _) := rfl
        _ = b i.1 * b j.1 + b i.1 * L _ + (L _ * b j.1 + L _ * L _) := by
            rw [add_mul, mul_add, mul_add]
        _ = 0 := by
            rw [hb i.1 j.1 (fun h ↦ hij (Subtype.ext h)),
              (NonAssocAlgebra.mem_annihilator_iff.mp (hL_ann _) (b i.1)).2,
              (NonAssocAlgebra.mem_annihilator_iff.mp (hL_ann _) (b j.1)).1,
              (NonAssocAlgebra.mem_annihilator_iff.mp (hL_ann _) (L _)).1]
            simp
    let E₀_id : TwoSidedIdeal K A := ⟨E₀, hE₀_ideal, Set.empty_subset _⟩
    have hE₀_evido : E₀_id ∈ evido K (I : Set A) :=
      mem_evido_iff.mpr ⟨mem_evlattid_iff.mpr hE₀_ev, hIE₀⟩
    obtain ⟨E, hE_min, hEE₀⟩ := minEvid_nonempty_of_mem_evido hE₀_evido
    rw [mem_minEvid_iff, mem_evido_iff, mem_evlattid_iff] at hE_min
    have hE_ne : E.1 ≠ ⊥ := fun hbot ↦ hI'.1 <| le_bot_iff.mp <| by
      intro x hx; exact hbot ▸ hE_min.1.2 hx
    refine ⟨E.1, ⟨hE_ne, hE_min.1.1, fun G hG hGne hGE ↦ ?_⟩, hE_min.1.2⟩
    have hGI_ne : G ⊓ I ≠ ⊥ := by
      intro hbot
      have hG_ann : G ≤ NonAssocAlgebra.annihilator K A := fun x hx ↦
        NonAssocAlgebra.mem_annihilator_iff.mpr fun y ↦ by
          have hxy_G : x * y ∈ G := hG.toIsTwoSidedIdealSubmodule.2 x hx y
          have hxy_I : x * y ∈ I := hE₀_mul_le x (hEE₀ (hGE hx)) y
          have hxy0 : x * y = 0 := (Submodule.mem_bot K).mp (hbot ▸ ⟨hxy_G, hxy_I⟩)
          exact ⟨hxy0, hb.comm y x ▸ hxy0⟩
      exact hGne (le_bot_iff.mp <| hE₀_inf_ann ▸ le_inf (hGE.trans hEE₀) hG_ann)
    have hIG : I ≤ G := by
      have hsub := hI'.2.2 (G ⊓ I)
        ⟨fun a x hx ↦ ⟨hG.toIsTwoSidedIdealSubmodule.1 a x hx.1, hI'.2.1.1 a x hx.2⟩,
         fun x hx a ↦ ⟨hG.toIsTwoSidedIdealSubmodule.2 x hx.1 a, hI'.2.1.2 x hx.2 a⟩⟩
        hGI_ne inf_le_right
      exact hsub ▸ inf_le_left
    let G_id : TwoSidedIdeal K A := ⟨G, hG.toIsTwoSidedIdealSubmodule, Set.empty_subset _⟩
    exact congrArg Subtype.val
      (hE_min.2 G_id (mem_evido_iff.mpr ⟨mem_evlattid_iff.mpr hG, hIG⟩) hGE)

/-- Over any field `K`, every finite-dimensional evolution algebra `A` satisfies
`socle K A ≤ evSocle K A`. -/
theorem socle_le_evSocle_of_isEvolutionAlgebra
    (hA : EvolutionAlgebra.IsEvolutionAlgebra K A) : socle K A ≤ evSocle K A :=
  iSup₂_le fun _ hI ↦
    let ⟨_, hE, hIE⟩ := exists_isMinimalEvolutionIdeal_le_of_isEvolutionAlgebra hA hI
    hIE.trans (le_evSocle_of_isMinimalEvolutionIdeal hE)

end Question63EvolutionAlgebra

section SocleCounterexamples

/-- 3D commutative associative non-evolution `ℚ`-algebra `ℚ[i] × ℚ` (`K₂ ⊕ ℚ g`) refuting
`socle ≤ evSocle` in general commutative algebras. -/
@[expose] def socleCounterAlg : Type := Fin 3 → ℚ

instance : AddCommGroup socleCounterAlg := inferInstanceAs (AddCommGroup (Fin 3 → ℚ))
instance : Module ℚ socleCounterAlg := inferInstanceAs (Module ℚ (Fin 3 → ℚ))

instance : Mul socleCounterAlg where
  mul u v := ![u 0 * v 0 - u 1 * v 1, u 0 * v 1 + u 1 * v 0, u 2 * v 2]

private lemma socleCounterAlg_mul_zero (u v : socleCounterAlg) :
    (u * v) 0 = u 0 * v 0 - u 1 * v 1 := rfl
private lemma socleCounterAlg_mul_one (u v : socleCounterAlg) :
    (u * v) 1 = u 0 * v 1 + u 1 * v 0 := rfl
private lemma socleCounterAlg_mul_two (u v : socleCounterAlg) :
    (u * v) 2 = u 2 * v 2 := rfl
private lemma socleCounterAlg_add (u v : socleCounterAlg) (i : Fin 3) :
    (u + v) i = u i + v i := rfl
private lemma socleCounterAlg_smul (r : ℚ) (u : socleCounterAlg) (i : Fin 3) :
    (r • u) i = r * u i := rfl
private lemma socleCounterAlg_zero (i : Fin 3) : (0 : socleCounterAlg) i = 0 := rfl
private lemma socleCounterAlg_sum {α : Type*} (s : Finset α) (f : α → socleCounterAlg)
    (i : Fin 3) : (∑ a ∈ s, f a) i = ∑ a ∈ s, f a i := Finset.sum_apply i s f

instance : NonUnitalNonAssocCommRing socleCounterAlg where
  mul_comm u v := funext fun i ↦ by
    fin_cases i
    · change (u * v) 0 = (v * u) 0; rw [socleCounterAlg_mul_zero, socleCounterAlg_mul_zero]; ring
    · change (u * v) 1 = (v * u) 1; rw [socleCounterAlg_mul_one, socleCounterAlg_mul_one]; ring
    · change (u * v) 2 = (v * u) 2; rw [socleCounterAlg_mul_two, socleCounterAlg_mul_two]; ring
  left_distrib u v w := funext fun i ↦ by
    fin_cases i
    · change (u * (v + w)) 0 = (u * v + u * w) 0
      simp only [socleCounterAlg_add, socleCounterAlg_mul_zero]; ring
    · change (u * (v + w)) 1 = (u * v + u * w) 1
      simp only [socleCounterAlg_add, socleCounterAlg_mul_one]; ring
    · change (u * (v + w)) 2 = (u * v + u * w) 2
      simp only [socleCounterAlg_add, socleCounterAlg_mul_two]; ring
  right_distrib u v w := funext fun i ↦ by
    fin_cases i
    · change ((u + v) * w) 0 = (u * w + v * w) 0
      simp only [socleCounterAlg_add, socleCounterAlg_mul_zero]; ring
    · change ((u + v) * w) 1 = (u * w + v * w) 1
      simp only [socleCounterAlg_add, socleCounterAlg_mul_one]; ring
    · change ((u + v) * w) 2 = (u * w + v * w) 2
      simp only [socleCounterAlg_add, socleCounterAlg_mul_two]; ring
  zero_mul u := funext fun i ↦ by
    fin_cases i
    · change (0 * u) 0 = 0; simp only [socleCounterAlg_mul_zero, socleCounterAlg_zero]; ring
    · change (0 * u) 1 = 0; simp only [socleCounterAlg_mul_one, socleCounterAlg_zero]; ring
    · change (0 * u) 2 = 0; simp only [socleCounterAlg_mul_two, socleCounterAlg_zero]; ring
  mul_zero u := funext fun i ↦ by
    fin_cases i
    · change (u * 0) 0 = 0; simp only [socleCounterAlg_mul_zero, socleCounterAlg_zero]; ring
    · change (u * 0) 1 = 0; simp only [socleCounterAlg_mul_one, socleCounterAlg_zero]; ring
    · change (u * 0) 2 = 0; simp only [socleCounterAlg_mul_two, socleCounterAlg_zero]; ring

instance : IsScalarTower ℚ socleCounterAlg socleCounterAlg where
  smul_assoc r u v := funext fun i ↦ by
    fin_cases i
    · change ((r • u) * v) 0 = (r • (u * v)) 0
      simp only [socleCounterAlg_smul, socleCounterAlg_mul_zero]; ring
    · change ((r • u) * v) 1 = (r • (u * v)) 1
      simp only [socleCounterAlg_smul, socleCounterAlg_mul_one]; ring
    · change ((r • u) * v) 2 = (r • (u * v)) 2
      simp only [socleCounterAlg_smul, socleCounterAlg_mul_two]; ring

instance : SMulCommClass ℚ socleCounterAlg socleCounterAlg where
  smul_comm r u v := funext fun i ↦ by
    fin_cases i
    · change (r • (u * v)) 0 = (u * (r • v)) 0
      simp only [socleCounterAlg_smul, socleCounterAlg_mul_zero]; ring
    · change (r • (u * v)) 1 = (u * (r • v)) 1
      simp only [socleCounterAlg_smul, socleCounterAlg_mul_one]; ring
    · change (r • (u * v)) 2 = (u * (r • v)) 2
      simp only [socleCounterAlg_smul, socleCounterAlg_mul_two]; ring

/-- Basis unit `Pi.single i 1` in `socleCounterAlg`. -/
def scE (i : Fin 3) : socleCounterAlg := Pi.single i 1

@[simp] private lemma scE_apply (i j : Fin 3) : scE i j = if j = i then 1 else 0 :=
  Pi.single_apply i 1 j

private lemma socleCounterAlg_comm_domain (u v : socleCounterAlg) (huv : u * v = 0) :
    (u 0 = 0 ∧ u 1 = 0) ∨ (v 0 = 0 ∧ v 1 = 0) := by
  have h0 : u 0 * v 0 - u 1 * v 1 = 0 := congrFun huv 0
  have h1 : u 0 * v 1 + u 1 * v 0 = 0 := congrFun huv 1
  have hnorm : (u 0 ^ 2 + u 1 ^ 2) * (v 0 ^ 2 + v 1 ^ 2) = 0 := by nlinarith [h0, h1]
  rcases mul_eq_zero.mp hnorm with hu | hv
  · left; exact ⟨by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)],
      by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]⟩
  · right; exact ⟨by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)],
      by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]⟩

/-- The 2D minimal ideal `ℚ[i] × 0` in `socleCounterAlg`. -/
noncomputable def socleCounterIdealI : Submodule ℚ socleCounterAlg :=
  Submodule.span ℚ {scE 0, scE 1}

/-- The 1D minimal evolution ideal `0 × ℚ` in `socleCounterAlg`. -/
noncomputable def socleCounterIdealG : Submodule ℚ socleCounterAlg :=
  Submodule.span ℚ {scE 2}

private lemma mem_socleCounterIdealI_iff {x : socleCounterAlg} :
    x ∈ socleCounterIdealI ↔ x 2 = 0 := by
  change x ∈ Submodule.span ℚ {scE 0, scE 1} ↔ x 2 = 0
  rw [Submodule.mem_span_pair]
  refine ⟨by rintro ⟨a, b, rfl⟩; simp [socleCounterAlg_add, socleCounterAlg_smul], fun h2 ↦ ?_⟩
  refine ⟨x 0, x 1, funext fun i ↦ ?_⟩
  fin_cases i <;> simp [socleCounterAlg_add, socleCounterAlg_smul, h2]

private lemma mem_socleCounterIdealG_iff {x : socleCounterAlg} :
    x ∈ socleCounterIdealG ↔ x 0 = 0 ∧ x 1 = 0 := by
  change x ∈ Submodule.span ℚ {scE 2} ↔ x 0 = 0 ∧ x 1 = 0
  rw [Submodule.mem_span_singleton]
  refine ⟨by rintro ⟨a, rfl⟩; simp [socleCounterAlg_smul], fun ⟨h0, h1⟩ ↦ ?_⟩
  refine ⟨x 2, funext fun i ↦ ?_⟩
  fin_cases i <;> simp [socleCounterAlg_smul, h0, h1]

theorem isMinimalIdeal_socleCounterIdealI : IsMinimalIdeal ℚ socleCounterIdealI := by
  rw [isMinimalIdeal_iff]
  refine ⟨fun hbot ↦ ?_, ⟨fun a x hx ↦ ?_, fun x hx a ↦ ?_⟩, fun J hJ hJne hJI ↦ ?_⟩
  · have hmem : scE 0 ∈ socleCounterIdealI := Submodule.subset_span (Set.mem_insert _ _)
    rw [hbot, Submodule.mem_bot] at hmem
    have h0 := congrFun hmem 0
    change scE 0 0 = (0 : socleCounterAlg) 0 at h0
    simp [socleCounterAlg_zero] at h0
  · rw [mem_socleCounterIdealI_iff] at hx ⊢
    change (a * x) 2 = 0; rw [socleCounterAlg_mul_two, hx, mul_zero]
  · rw [mem_socleCounterIdealI_iff] at hx ⊢
    change (x * a) 2 = 0; rw [socleCounterAlg_mul_two, hx, zero_mul]
  · refine le_antisymm hJI fun y hy ↦ ?_
    have hex : ∃ x ∈ J, x ≠ 0 := by
      by_contra hall; push Not at hall
      exact hJne (le_bot_iff.mp fun x hx ↦ (Submodule.mem_bot ℚ).mpr (hall x hx))
    obtain ⟨x, hxJ, hxne⟩ := hex
    have hx2 : x 2 = 0 := mem_socleCounterIdealI_iff.mp (hJI hxJ)
    have hy2 : y 2 = 0 := mem_socleCounterIdealI_iff.mp hy
    have hd : x 0 ^ 2 + x 1 ^ 2 ≠ 0 := fun hsum ↦ hxne <| funext fun i ↦ by
      fin_cases i <;>
        simp [show x 0 = 0 by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)],
          show x 1 = 0 by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)], hx2, socleCounterAlg_zero]
    let d := x 0 ^ 2 + x 1 ^ 2
    let a : socleCounterAlg :=
      ![(x 0 * y 0 + x 1 * y 1) / d, (x 0 * y 1 - x 1 * y 0) / d, 0]
    have hmul : a * x = y := funext fun i ↦ by
      fin_cases i
      · change (a * x) 0 = y 0; rw [socleCounterAlg_mul_zero]
        simp only [a, Matrix.cons_val_zero, Matrix.cons_val_one]
        dsimp only [d]; field_simp [hd]; ring
      · change (a * x) 1 = y 1; rw [socleCounterAlg_mul_one]
        simp only [a, Matrix.cons_val_zero, Matrix.cons_val_one]
        dsimp only [d]; field_simp [hd]; ring
      · change (a * x) 2 = y 2; rw [socleCounterAlg_mul_two]
        simp [a, hx2, hy2]
    exact hmul ▸ hJ.1 a x hxJ

private lemma isTwoSidedIdealSubmodule_socleCounterIdealG :
    NonAssocAlgebra.IsTwoSidedIdealSubmodule ℚ socleCounterIdealG :=
  ⟨fun a x hx ↦ by
      obtain ⟨h0, h1⟩ := mem_socleCounterIdealG_iff.mp hx
      refine mem_socleCounterIdealG_iff.mpr ⟨?_, ?_⟩
      · change (a * x) 0 = 0; rw [socleCounterAlg_mul_zero, h0, h1]; ring
      · change (a * x) 1 = 0; rw [socleCounterAlg_mul_one, h0, h1]; ring,
   fun x hx a ↦ by
      obtain ⟨h0, h1⟩ := mem_socleCounterIdealG_iff.mp hx
      refine mem_socleCounterIdealG_iff.mpr ⟨?_, ?_⟩
      · change (x * a) 0 = 0; rw [socleCounterAlg_mul_zero, h0, h1]; ring
      · change (x * a) 1 = 0; rw [socleCounterAlg_mul_one, h0, h1]; ring⟩

theorem isMinimalIdeal_socleCounterIdealG : IsMinimalIdeal ℚ socleCounterIdealG := by
  have hG_ne : socleCounterIdealG ≠ ⊥ := fun hbot ↦ by
    have hmem : scE 2 ∈ socleCounterIdealG := Submodule.subset_span (Set.mem_singleton _)
    rw [hbot, Submodule.mem_bot] at hmem
    have h2 := congrFun hmem 2
    change scE 2 2 = (0 : socleCounterAlg) 2 at h2
    simp [socleCounterAlg_zero] at h2
  rw [isMinimalIdeal_iff]
  refine ⟨hG_ne, isTwoSidedIdealSubmodule_socleCounterIdealG, fun J _ hJne hJG ↦
    le_antisymm hJG ?_⟩
  have hex : ∃ x ∈ J, x ≠ 0 := by
    by_contra hall; push Not at hall
    exact hJne (le_bot_iff.mp fun x hx ↦ (Submodule.mem_bot ℚ).mpr (hall x hx))
  obtain ⟨x, hxJ, hxne⟩ := hex
  obtain ⟨h0, h1⟩ := mem_socleCounterIdealG_iff.mp (hJG hxJ)
  have hx2 : x 2 ≠ 0 := fun h2 ↦ hxne <| funext fun i ↦ by
    fin_cases i <;> simp [h0, h1, h2, socleCounterAlg_zero]
  have hsc2 : scE 2 ∈ J := by
    have hs := J.smul_mem (x 2)⁻¹ hxJ
    have hsm : (x 2)⁻¹ • x = scE 2 := funext fun i ↦ by
      fin_cases i <;> simp [socleCounterAlg_smul, h0, h1, hx2]
    exact hsm ▸ hs
  change Submodule.span ℚ {scE 2} ≤ J
  exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hsc2)

theorem isMinimalEvolutionIdeal_socleCounterIdealG :
    IsMinimalEvolutionIdeal ℚ socleCounterIdealG := by
  let hG_id := isTwoSidedIdealSubmodule_socleCounterIdealG
  refine isMinimalEvolutionIdeal_of_isMinimalIdeal_of_isEvolutionIdeal
    isMinimalIdeal_socleCounterIdealG ?_
  rw [isEvolutionIdeal_def]
  refine ⟨hG_id, ?_⟩
  let u : idealToSubalgebra hG_id := ⟨scE 2, Submodule.subset_span (Set.mem_singleton _)⟩
  have hu0 : u ≠ 0 := fun h ↦ by
    have h2 := congrFun (congrArg Subtype.val h) 2; simp [u, socleCounterAlg_zero] at h2
  have hli : LinearIndependent ℚ ![u] := Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
    fin_cases i; exact (smul_eq_zero.mp (by simpa using hg)).resolve_right hu0
  have hsp : ⊤ ≤ Submodule.span ℚ (Set.range ![u]) := by
    rintro ⟨x, hx⟩ _
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
    change (⟨r • scE 2, hx⟩ : idealToSubalgebra hG_id) ∈ _
    rw [show (⟨r • scE 2, hx⟩ : idealToSubalgebra hG_id) = r • u from Subtype.ext rfl]
    exact Submodule.smul_mem _ r (Submodule.subset_span ⟨0, rfl⟩)
  exact (isEvolutionSubalgebra_iff ℚ _).mpr <|
    EvolutionAlgebra.IsEvolutionAlgebra.of_basis (Module.Basis.mk hli hsp) fun i j hij ↦
      absurd (Subsingleton.elim i j) hij

private lemma isEvolutionIdeal_le_G_socleCounterAlg {E : Submodule ℚ socleCounterAlg}
    (hE : IsEvolutionIdeal ℚ E) : E ≤ socleCounterIdealG := by
  intro x hx
  rw [mem_socleCounterIdealG_iff]
  by_contra hnz
  have hI_min := (isMinimalIdeal_iff ℚ socleCounterIdealI).mp isMinimalIdeal_socleCounterIdealI
  have hI_le : socleCounterIdealI ≤ E := by
    have hJI_ne : E ⊓ socleCounterIdealI ≠ ⊥ := fun hbot ↦ hnz <| by
      have hmul : scE 0 * x ∈ E ⊓ socleCounterIdealI :=
        ⟨hE.toIsTwoSidedIdealSubmodule.1 (scE 0) x hx,
          mem_socleCounterIdealI_iff.mpr (by rw [socleCounterAlg_mul_two]; simp)⟩
      rw [hbot, Submodule.mem_bot] at hmul
      have hc0 : (scE 0 * x) 0 = 0 := congrFun hmul 0
      have hc1 : (scE 0 * x) 1 = 0 := congrFun hmul 1
      rw [socleCounterAlg_mul_zero] at hc0
      rw [socleCounterAlg_mul_one] at hc1
      simp only [scE_apply, Fin.isValue, ↓reduceIte, one_mul, Fin.reduceEq, zero_mul, sub_zero,
        add_zero] at hc0 hc1
      exact ⟨hc0, hc1⟩
    have hsub := hI_min.2.2 (E ⊓ socleCounterIdealI)
      ⟨fun a y hy ↦ ⟨hE.toIsTwoSidedIdealSubmodule.1 a y hy.1, hI_min.2.1.1 a y hy.2⟩,
       fun y hy a ↦ ⟨hE.toIsTwoSidedIdealSubmodule.2 y hy.1 a, hI_min.2.1.2 y hy.2 a⟩⟩
      hJI_ne inf_le_right
    exact hsub ▸ inf_le_left
  have hE_ev := (isEvolutionSubalgebra_iff ℚ _).mp hE.isEvolutionSubalgebra
  rcases hE_ev with ⟨s, b, hb⟩
  have he0_mem : scE 0 ∈ idealToSubalgebra hE.toIsTwoSidedIdealSubmodule :=
    hI_le (Submodule.subset_span (Set.mem_insert _ _))
  have he1_mem : scE 1 ∈ idealToSubalgebra hE.toIsTwoSidedIdealSubmodule :=
    hI_le (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have hnz_idx : ∃ i₀ : s,
      (b i₀ : socleCounterAlg) 0 ≠ 0 ∨ (b i₀ : socleCounterAlg) 1 ≠ 0 := by
    by_contra hall; push Not at hall
    let u0 : idealToSubalgebra hE.toIsTwoSidedIdealSubmodule := ⟨scE 0, he0_mem⟩
    have h0mem : u0 = ∑ i ∈ (b.repr u0).support, b.repr u0 i • b i := by
      simpa [Finsupp.linearCombination_apply, Finsupp.sum] using (b.linearCombination_repr u0).symm
    have hval := congrArg (fun z : idealToSubalgebra hE.toIsTwoSidedIdealSubmodule ↦
      (z : socleCounterAlg) 0) h0mem
    have hsum0 : ((∑ i ∈ (b.repr u0).support, b.repr u0 i • b i :
        idealToSubalgebra hE.toIsTwoSidedIdealSubmodule) : socleCounterAlg) 0 = 0 := by
      rw [show ((∑ i ∈ (b.repr u0).support, b.repr u0 i • b i :
            idealToSubalgebra hE.toIsTwoSidedIdealSubmodule) : socleCounterAlg) =
          ∑ i ∈ (b.repr u0).support, (b.repr u0 i • b i : socleCounterAlg) from
        map_sum (idealToSubalgebra hE.toIsTwoSidedIdealSubmodule).toSubmodule.subtype _ _,
        socleCounterAlg_sum]
      exact Finset.sum_eq_zero fun i _ ↦ by
        change b.repr u0 i * (b i : socleCounterAlg) 0 = 0; simp [(hall i).1]
    rw [hsum0] at hval; simp [u0] at hval
  obtain ⟨i₀, hi₀⟩ := hnz_idx
  have hother : ∀ j : s, j ≠ i₀ →
      (b j : socleCounterAlg) 0 = 0 ∧ (b j : socleCounterAlg) 1 = 0 := fun j hji ↦ by
    have hmul : (b i₀ : socleCounterAlg) * (b j : socleCounterAlg) = 0 :=
      congrArg Subtype.val (hb i₀ j hji.symm)
    rcases socleCounterAlg_comm_domain _ _ hmul with h | h
    · exfalso; rcases hi₀ with hne | hne; exacts [hne h.1, hne h.2]
    · exact h
  have hc0 : ∀ z : idealToSubalgebra hE.toIsTwoSidedIdealSubmodule,
      ∃ r : ℚ, (z : socleCounterAlg) 0 = r * (b i₀ : socleCounterAlg) 0 ∧
        (z : socleCounterAlg) 1 = r * (b i₀ : socleCounterAlg) 1 := fun z ↦ by
    have hz := (b.linearCombination_repr z).symm
    simp only [Finsupp.linearCombination_apply, Finsupp.sum] at hz
    let r := b.repr z i₀
    refine ⟨r, ?_, ?_⟩
    · have hval := congrArg (fun w : idealToSubalgebra hE.toIsTwoSidedIdealSubmodule ↦
          (w : socleCounterAlg) 0) hz
      rw [show ((∑ i ∈ (b.repr z).support, b.repr z i • b i :
            idealToSubalgebra hE.toIsTwoSidedIdealSubmodule) : socleCounterAlg) =
          ∑ i ∈ (b.repr z).support, (b.repr z i • b i : socleCounterAlg) from
        map_sum (idealToSubalgebra hE.toIsTwoSidedIdealSubmodule).toSubmodule.subtype _ _,
        socleCounterAlg_sum] at hval
      refine hval.trans ?_
      by_cases hm : i₀ ∈ (b.repr z).support
      · rw [Finset.sum_eq_single i₀]
        · rfl
        · intro j _ hji; change b.repr z j * (b j : socleCounterAlg) 0 = 0
          simp [(hother j hji).1]
        · intro hnm; exact (hnm hm).elim
      · have hr0 : r = 0 := by simpa [r, Finsupp.mem_support_iff] using hm
        rw [hr0, zero_mul]
        exact Finset.sum_eq_zero fun j hj ↦ by
          change b.repr z j * (b j : socleCounterAlg) 0 = 0
          simp [(hother j (fun h ↦ hm (h ▸ hj))).1]
    · have hval := congrArg (fun w : idealToSubalgebra hE.toIsTwoSidedIdealSubmodule ↦
          (w : socleCounterAlg) 1) hz
      rw [show ((∑ i ∈ (b.repr z).support, b.repr z i • b i :
            idealToSubalgebra hE.toIsTwoSidedIdealSubmodule) : socleCounterAlg) =
          ∑ i ∈ (b.repr z).support, (b.repr z i • b i : socleCounterAlg) from
        map_sum (idealToSubalgebra hE.toIsTwoSidedIdealSubmodule).toSubmodule.subtype _ _,
        socleCounterAlg_sum] at hval
      refine hval.trans ?_
      by_cases hm : i₀ ∈ (b.repr z).support
      · rw [Finset.sum_eq_single i₀]
        · rfl
        · intro j _ hji; change b.repr z j * (b j : socleCounterAlg) 1 = 0
          simp [(hother j hji).2]
        · intro hnm; exact (hnm hm).elim
      · have hr0 : r = 0 := by simpa [r, Finsupp.mem_support_iff] using hm
        rw [hr0, zero_mul]
        exact Finset.sum_eq_zero fun j hj ↦ by
          change b.repr z j * (b j : socleCounterAlg) 1 = 0
          simp [(hother j (fun h ↦ hm (h ▸ hj))).2]
  obtain ⟨r₀, hr00, hr01⟩ := hc0 ⟨scE 0, he0_mem⟩
  obtain ⟨r₁, hr10, hr11⟩ := hc0 ⟨scE 1, he1_mem⟩
  simp only [scE_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq] at hr00 hr01 hr10 hr11
  have ha : r₀ * (b i₀ : socleCounterAlg) 0 = 1 := hr00.symm
  have hb' : r₀ * (b i₀ : socleCounterAlg) 1 = 0 := hr01.symm
  have hc' : r₁ * (b i₀ : socleCounterAlg) 0 = 0 := hr10.symm
  have hd' : r₁ * (b i₀ : socleCounterAlg) 1 = 1 := hr11.symm
  have : (0 : ℚ) = 1 := by nlinarith [ha, hb', hc', hd']
  norm_num at this

/-- Counterexample on `socleCounterAlg` (`ℚ[i] × ℚ`): a 3D commutative associative
non-evolution `ℚ`-algebra where `socle = ⊤` while `evSocle = socleCounterIdealG < ⊤`, so
`¬ socle ≤ evSocle`. -/
theorem not_socle_le_evSocle_witness :
    IsCommutativeAlg socleCounterAlg ∧
      ¬ EvolutionAlgebra.IsEvolutionAlgebra ℚ socleCounterAlg ∧
      socle ℚ socleCounterAlg = ⊤ ∧
      evSocle ℚ socleCounterAlg = socleCounterIdealG ∧
      ¬ socle ℚ socleCounterAlg ≤ evSocle ℚ socleCounterAlg := by
  have hsoc : socle ℚ socleCounterAlg = ⊤ := by
    rw [eq_top_iff]; intro x _
    have hx : x = (x 0 • scE 0 + x 1 • scE 1) + x 2 • scE 2 := funext fun i ↦ by
      fin_cases i <;> simp [socleCounterAlg_add, socleCounterAlg_smul]
    rw [hx]
    refine Submodule.add_mem _
      (le_socle_of_isMinimalIdeal isMinimalIdeal_socleCounterIdealI
        (mem_socleCounterIdealI_iff.mpr (by simp [socleCounterAlg_add, socleCounterAlg_smul])))
      (le_socle_of_isMinimalIdeal isMinimalIdeal_socleCounterIdealG
        (mem_socleCounterIdealG_iff.mpr (by simp [socleCounterAlg_smul])))
  have hevsoc : evSocle ℚ socleCounterAlg = socleCounterIdealG :=
    le_antisymm (iSup₂_le fun _ hE ↦ isEvolutionIdeal_le_G_socleCounterAlg hE.2.1)
      (le_evSocle_of_isMinimalEvolutionIdeal isMinimalEvolutionIdeal_socleCounterIdealG)
  have hnot : ¬ socle ℚ socleCounterAlg ≤ evSocle ℚ socleCounterAlg := fun hle ↦ by
    rw [hsoc, hevsoc] at hle
    have hm : scE 0 ∈ socleCounterIdealG := hle Submodule.mem_top
    have h0 := (mem_socleCounterIdealG_iff.mp hm).1
    simp at h0
  rw [isCommutativeAlg_def]
  refine ⟨fun a b ↦ mul_comm a b, fun hEv ↦ ?_, hsoc, hevsoc, hnot⟩
  have htop : (⊤ : Submodule ℚ socleCounterAlg) ≤ socleCounterIdealG :=
    isEvolutionIdeal_le_G_socleCounterAlg (isEvolutionIdeal_top_iff.mpr hEv)
  have h0 := (mem_socleCounterIdealG_iff.mp (htop Submodule.mem_top : scE 0 ∈ _)).1
  simp at h0

end SocleCounterexamples

end Socles

/-! ### 2. Idempotent-generated ideal classes and triangular evolution algebras -/

section IdempotentGeneratedIdeals

section ClassDefs

variable (K A : Type*) [CommSemiring K] [NonUnitalNonAssocSemiring A] [Module K A]

/-- Every minimal evolution ideal of `A` is generated as a two-sided ideal by an idempotent. -/
def HasMinEvIdGenByIdemp : Prop :=
  ∀ I : Submodule K A, IsMinimalEvolutionIdeal K I → ∃ e ∈ I, e * e = e ∧ tidSpan K {e} = I

/-- Every evolution ideal of `A` is generated as a two-sided ideal by an idempotent. -/
def HasEvIdGenByIdemp : Prop :=
  ∀ I : Submodule K A, IsEvolutionIdeal K I → ∃ e ∈ I, e * e = e ∧ tidSpan K {e} = I

/-- Every minimal ideal that is an evolution ideal is generated by an idempotent. -/
def HasMinAndEvIdGenByIdemp : Prop :=
  ∀ I : Submodule K A, IsMinimalIdeal K I → IsEvolutionIdeal K I →
    ∃ e ∈ I, e * e = e ∧ tidSpan K {e} = I

/-- Every minimal ideal of `A` is generated as a two-sided ideal by an idempotent. -/
def HasMinIdGenByIdemp : Prop :=
  ∀ I : Submodule K A, IsMinimalIdeal K I → ∃ e ∈ I, e * e = e ∧ tidSpan K {e} = I

theorem hasMinEvIdGenByIdemp_def :
    HasMinEvIdGenByIdemp K A =
      (∀ I : Submodule K A, IsMinimalEvolutionIdeal K I →
        ∃ e ∈ I, e * e = e ∧ tidSpan K {e} = I) := by rfl

theorem hasEvIdGenByIdemp_def :
    HasEvIdGenByIdemp K A =
      (∀ I : Submodule K A, IsEvolutionIdeal K I →
        ∃ e ∈ I, e * e = e ∧ tidSpan K {e} = I) := by rfl

theorem hasMinAndEvIdGenByIdemp_def :
    HasMinAndEvIdGenByIdemp K A =
      (∀ I : Submodule K A, IsMinimalIdeal K I → IsEvolutionIdeal K I →
        ∃ e ∈ I, e * e = e ∧ tidSpan K {e} = I) := by rfl

theorem hasMinIdGenByIdemp_def :
    HasMinIdGenByIdemp K A =
      (∀ I : Submodule K A, IsMinimalIdeal K I →
        ∃ e ∈ I, e * e = e ∧ tidSpan K {e} = I) := by rfl

@[grind =] theorem hasMinEvIdGenByIdemp_iff :
    HasMinEvIdGenByIdemp K A ↔
      ∀ I : Submodule K A, IsMinimalEvolutionIdeal K I →
        ∃ e ∈ I, e * e = e ∧ tidSpan K {e} = I := Iff.rfl

@[grind =] theorem hasEvIdGenByIdemp_iff :
    HasEvIdGenByIdemp K A ↔
      ∀ I : Submodule K A, IsEvolutionIdeal K I →
        ∃ e ∈ I, e * e = e ∧ tidSpan K {e} = I := Iff.rfl

@[grind =] theorem hasMinAndEvIdGenByIdemp_iff :
    HasMinAndEvIdGenByIdemp K A ↔
      ∀ I : Submodule K A, IsMinimalIdeal K I → IsEvolutionIdeal K I →
        ∃ e ∈ I, e * e = e ∧ tidSpan K {e} = I := Iff.rfl

@[grind =] theorem hasMinIdGenByIdemp_iff :
    HasMinIdGenByIdemp K A ↔
      ∀ I : Submodule K A, IsMinimalIdeal K I →
        ∃ e ∈ I, e * e = e ∧ tidSpan K {e} = I := Iff.rfl

variable {K A}

theorem HasMinIdGenByIdemp.toHasMinAndEvIdGenByIdemp (h : HasMinIdGenByIdemp K A) :
    HasMinAndEvIdGenByIdemp K A := fun I hmin _ ↦ h I hmin

theorem HasEvIdGenByIdemp.toHasMinEvIdGenByIdemp (h : HasEvIdGenByIdemp K A) :
    HasMinEvIdGenByIdemp K A := fun I hI ↦ h I hI.2.1

theorem HasMinAndEvIdGenByIdemp.toHasMinIdGenByIdemp_of_forall_isEvolutionIdeal
    (hmin : HasMinAndEvIdGenByIdemp K A)
    (hev : ∀ I : Submodule K A, IsMinimalIdeal K I → IsEvolutionIdeal K I) :
    HasMinIdGenByIdemp K A := fun I hI ↦ hmin I hI (hev I hI)

end ClassDefs

section TriangularZoo

/-- Dependent triangular index `Σ i : Fin n, Fin (i.val + 1)` with `n * (n + 1) / 2` pairs. -/
abbrev TriIdx (n : ℕ) : Type := Σ i : Fin n, Fin (i.val + 1)

theorem card_triIdx (n : ℕ) : Fintype.card (TriIdx n) = n * (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fintype.card_sigma, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Fintype.card_fin]
    have heq : (∑ i : Fin n, (i.val + 1)) = Fintype.card (TriIdx n) := by
      rw [Fintype.card_sigma]; simp
    rw [heq, ih]
    have hdvd : ∃ k, n * (n + 1) = 2 * k := by
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (k + k + 1), by ring⟩
      · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
    obtain ⟨k, hk⟩ := hdvd
    have hmul : (n + 1) * (n + 1 + 1) = 2 * (k + n + 1) := by
      calc (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by ring
        _ = 2 * (k + n + 1) := by rw [hk]; ring
    rw [hk, hmul]; omega

/-- Block-diagonal triangular evolution structure matrix on `TriIdx n` from block matrices `a`.
-/
def triBlockMatrix {n : ℕ} {K : Type*} [Zero K]
    (a : (i : Fin n) → Fin (i.val + 1) → Fin (i.val + 1) → K) :
    Matrix (TriIdx n) (TriIdx n) K :=
  Matrix.of fun p q ↦ if h : p.1 = q.1 then a p.1 p.2 (h ▸ q.2) else 0

theorem triBlockMatrix_apply_same {n : ℕ} {K : Type*} [Zero K]
    (a : (i : Fin n) → Fin (i.val + 1) → Fin (i.val + 1) → K)
    (i : Fin n) (j k : Fin (i.val + 1)) :
    triBlockMatrix a ⟨i, j⟩ ⟨i, k⟩ = a i j k := by
  simp [triBlockMatrix]

theorem triBlockMatrix_apply_ne {n : ℕ} {K : Type*} [Zero K]
    (a : (i : Fin n) → Fin (i.val + 1) → Fin (i.val + 1) → K)
    {p q : TriIdx n} (hpq : p.1 ≠ q.1) : triBlockMatrix a p q = 0 := by
  simp [triBlockMatrix, hpq]

/-- The `i`-th block ideal `span {e_{i, j} | j : Fin (i + 1)}` inside
`EvolutionAlgebra.OfMatrix (triBlockMatrix a)`. -/
noncomputable def triBlockIdeal {n : ℕ} {K : Type*} [Field K]
    (a : (i : Fin n) → Fin (i.val + 1) → Fin (i.val + 1) → K) (i : Fin n) :
    Submodule K (EvolutionAlgebra.OfMatrix (triBlockMatrix a)) :=
  Submodule.span K (Set.range fun j : Fin (i.val + 1) ↦
    EvolutionAlgebra.stdBasis (triBlockMatrix a) ⟨i, j⟩)

private lemma mem_triBlockIdeal_iff {n : ℕ} {K : Type*} [Field K]
    (a : (i : Fin n) → Fin (i.val + 1) → Fin (i.val + 1) → K) (i : Fin n)
    {x : EvolutionAlgebra.OfMatrix (triBlockMatrix a)} :
    x ∈ triBlockIdeal a i ↔ ∀ p : TriIdx n, p.1 ≠ i → x p = 0 := by
  classical
  constructor
  · intro hx p hp
    refine Submodule.span_induction (p := fun y _ ↦ y p = 0)
      (by rintro _ ⟨j, rfl⟩
          dsimp only; rw [EvolutionAlgebra.stdBasis_apply]
          simp [show p ≠ ⟨i, j⟩ from fun h ↦ hp (congrArg Sigma.fst h)])
      rfl
      (fun u v _ _ hu hv ↦ by simp [EvolutionAlgebra.ofMatrix_add_apply, hu, hv])
      (fun r u _ hu ↦ by simp [EvolutionAlgebra.ofMatrix_smul_apply, hu]) hx
  · intro hx
    have hx_eq : x = ∑ j : Fin (i.val + 1),
        x ⟨i, j⟩ • EvolutionAlgebra.stdBasis (triBlockMatrix a) ⟨i, j⟩ := funext fun p ↦ by
      rw [EvolutionAlgebra.ofMatrix_sum_apply]
      by_cases hp : p.1 = i
      · obtain ⟨i', j'⟩ := p
        dsimp only at hp; subst hp
        rw [Finset.sum_eq_single j']
        · simp [EvolutionAlgebra.ofMatrix_smul_apply, EvolutionAlgebra.stdBasis_apply]
        · intro k _ hkj
          simp [EvolutionAlgebra.ofMatrix_smul_apply, EvolutionAlgebra.stdBasis_apply, hkj.symm]
        · intro hnm; exact (hnm (Finset.mem_univ j')).elim
      · rw [hx p hp]; symm
        exact Finset.sum_eq_zero fun k _ ↦ by
          simp [EvolutionAlgebra.ofMatrix_smul_apply, EvolutionAlgebra.stdBasis_apply,
            show p ≠ ⟨i, k⟩ from fun h ↦ hp (congrArg Sigma.fst h)]
    rw [hx_eq]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

theorem triBlockIdeal_isEvolutionIdeal {n : ℕ} {K : Type*} [Field K]
    (a : (i : Fin n) → Fin (i.val + 1) → Fin (i.val + 1) → K) (i : Fin n) :
    IsEvolutionIdeal K (triBlockIdeal a i) := by
  classical
  have hid : NonAssocAlgebra.IsTwoSidedIdealSubmodule K (triBlockIdeal a i) := by
    have hr : NonAssocAlgebra.IsRightIdealSubmodule K (triBlockIdeal a i) := by
      intro x hx y
      rw [mem_triBlockIdeal_iff] at hx ⊢
      intro p hp
      rw [EvolutionAlgebra.ofMatrix_mul_apply]
      exact Finset.sum_eq_zero fun q _ ↦ by
        by_cases hq : q.1 = i
        · have hqm : triBlockMatrix a q p = 0 :=
            triBlockMatrix_apply_ne a (hq ▸ Ne.symm hp)
          rw [hqm, zero_mul]
        · rw [hx q hq, zero_mul, mul_zero]
    exact ⟨fun u x hx ↦ mul_comm u x ▸ hr x hx u, hr⟩
  rw [isEvolutionIdeal_def]
  refine ⟨hid, ?_⟩
  let bf : Fin (i.val + 1) → idealToSubalgebra hid := fun j ↦
    ⟨EvolutionAlgebra.stdBasis (triBlockMatrix a) ⟨i, j⟩, Submodule.subset_span ⟨j, rfl⟩⟩
  have hli : LinearIndependent K bf := by
    refine LinearIndependent.of_comp (idealToSubalgebra hid).toSubmodule.subtype ?_
    exact (EvolutionAlgebra.stdBasis (triBlockMatrix a)).linearIndependent.comp
      (fun j : Fin (i.val + 1) ↦ (⟨i, j⟩ : TriIdx n))
      fun j k hjk ↦ by cases hjk; rfl
  have hsp : ⊤ ≤ Submodule.span K (Set.range bf) := by
    rintro ⟨x, hx⟩ _
    have hx' : x ∈ triBlockIdeal a i := hx
    refine Submodule.span_induction (p := fun y hy ↦ (⟨y, hy⟩ : idealToSubalgebra hid) ∈
        Submodule.span K (Set.range bf))
      (by rintro _ ⟨j, rfl⟩; exact Submodule.subset_span ⟨j, rfl⟩)
      (Submodule.zero_mem _)
      (fun u v hu hv ihu ihv ↦ Submodule.add_mem _ ihu ihv)
      (fun r u hu ihu ↦ Submodule.smul_mem _ r ihu) hx'
  rw [isEvolutionSubalgebra_iff]
  refine EvolutionAlgebra.IsEvolutionAlgebra.of_basis (Module.Basis.mk hli hsp)
    fun j k hjk ↦ Subtype.ext ?_
  rw [Module.Basis.mk_apply, Module.Basis.mk_apply]
  exact EvolutionAlgebra.isNaturalBasis_stdBasis (triBlockMatrix a) ⟨i, j⟩ ⟨i, k⟩
    (fun h ↦ hjk (by cases h; rfl))

theorem finrank_triBlockIdeal {n : ℕ} {K : Type*} [Field K]
    (a : (i : Fin n) → Fin (i.val + 1) → Fin (i.val + 1) → K) (i : Fin n) :
    Module.finrank K (triBlockIdeal a i) = i.val + 1 := by
  classical
  let bf : Fin (i.val + 1) → triBlockIdeal a i := fun j ↦
    ⟨EvolutionAlgebra.stdBasis (triBlockMatrix a) ⟨i, j⟩, Submodule.subset_span ⟨j, rfl⟩⟩
  have hli : LinearIndependent K bf :=
    LinearIndependent.of_comp (triBlockIdeal a i).subtype <|
      (EvolutionAlgebra.stdBasis (triBlockMatrix a)).linearIndependent.comp
        (fun j : Fin (i.val + 1) ↦ (⟨i, j⟩ : TriIdx n))
        fun j k hjk ↦ by cases hjk; rfl
  have hsp : ⊤ ≤ Submodule.span K (Set.range bf) := by
    rintro ⟨x, hx⟩ _
    refine Submodule.span_induction (p := fun y hy ↦ (⟨y, hy⟩ : triBlockIdeal a i) ∈
        Submodule.span K (Set.range bf))
      (by rintro _ ⟨j, rfl⟩; exact Submodule.subset_span ⟨j, rfl⟩)
      (Submodule.zero_mem _)
      (fun u v hu hv ihu ihv ↦ Submodule.add_mem _ ihu ihv)
      (fun r u hu ihu ↦ Submodule.smul_mem _ r ihu) hx
  simpa [Fintype.card_fin] using Module.finrank_eq_card_basis (Module.Basis.mk hli hsp)

private lemma natCast_ne_zero_of_ringChar {K : Type*} [Field K] {m : ℕ}
    (hm : 0 < m) (hchar : ringChar K = 0 ∨ m < ringChar K) : ((m : ℕ) : K) ≠ 0 := by
  intro h0
  have hdvd : ringChar K ∣ m := (CharP.cast_eq_zero_iff K (ringChar K) m).mp h0
  rcases hchar with hzero | hlt
  · rw [hzero, zero_dvd_iff] at hdvd; omega
  · exact absurd (Nat.le_of_dvd hm hdvd) (not_le_of_gt hlt)

private lemma triBlockIdeal_ne_bot {n : ℕ} {K : Type*} [Field K]
    (a : (i : Fin n) → Fin (i.val + 1) → Fin (i.val + 1) → K) (i : Fin n) :
    triBlockIdeal a i ≠ ⊥ := by
  intro hbot
  have hmem : EvolutionAlgebra.stdBasis (triBlockMatrix a) ⟨i, 0⟩ ∈ triBlockIdeal a i :=
    Submodule.subset_span ⟨0, rfl⟩
  rw [hbot, Submodule.mem_bot] at hmem
  have h0 := congrFun hmem ⟨i, 0⟩
  simp [EvolutionAlgebra.stdBasis_apply, EvolutionAlgebra.ofMatrix_zero_apply] at h0

private lemma triBlockIdeal_mul_basis {n : ℕ} {K : Type*} [Field K]
    (a : (i : Fin n) → Fin (i.val + 1) → Fin (i.val + 1) → K) (i : Fin n)
    (j : Fin (i.val + 1)) (w : EvolutionAlgebra.OfMatrix (triBlockMatrix a)) :
    w * EvolutionAlgebra.stdBasis (triBlockMatrix a) ⟨i, j⟩ =
      w ⟨i, j⟩ •
        (EvolutionAlgebra.stdBasis (triBlockMatrix a) ⟨i, j⟩ *
          EvolutionAlgebra.stdBasis (triBlockMatrix a) ⟨i, j⟩) := by
  classical
  funext p
  rw [EvolutionAlgebra.ofMatrix_mul_apply, EvolutionAlgebra.ofMatrix_smul_apply,
    EvolutionAlgebra.stdBasis_mul_self, Finset.sum_eq_single ⟨i, j⟩]
  · simp [EvolutionAlgebra.stdBasis_apply, mul_comm]
  · intro q _ hq; simp [EvolutionAlgebra.stdBasis_apply, hq]
  · intro hnm; exact (hnm (Finset.mem_univ _)).elim

private lemma exists_coord_ne_zero_of_ne_zero_mem_triBlockIdeal {n : ℕ} {K : Type*} [Field K]
    (a : (i : Fin n) → Fin (i.val + 1) → Fin (i.val + 1) → K) {i : Fin n}
    {w : EvolutionAlgebra.OfMatrix (triBlockMatrix a)}
    (hw : w ∈ triBlockIdeal a i) (hw0 : w ≠ 0) :
    ∃ j : Fin (i.val + 1), w ⟨i, j⟩ ≠ 0 := by
  by_contra hall; push Not at hall
  exact hw0 <| funext fun p ↦ by
    by_cases hp : p.1 = i
    · obtain ⟨i', j'⟩ := p; dsimp only at hp; subst hp; exact hall j'
    · exact (mem_triBlockIdeal_iff a i).mp hw p hp

/-- Cyclic-shift triangular block evolution algebra on `TriIdx n` whose `i`-th block ideal is
minimal (and minimal evolution) of dimension `i + 1` over any field `K`. -/
def triCyclicMatrix (n : ℕ) (K : Type*) [Field K] :
    Matrix (TriIdx n) (TriIdx n) K :=
  triBlockMatrix fun i j k ↦ if k.val = (j.val + 1) % (i.val + 1) then 1 else 0

theorem triCyclic_minimal_evolution_ideal {n : ℕ} {K : Type*} [Field K] (i : Fin n) :
    let a : (i : Fin n) → Fin (i.val + 1) → Fin (i.val + 1) → K :=
      fun i j k ↦ if k.val = (j.val + 1) % (i.val + 1) then 1 else 0
    IsMinimalIdeal K (triBlockIdeal a i) ∧
      IsMinimalEvolutionIdeal K (triBlockIdeal a i) ∧
      Module.finrank K (triBlockIdeal a i) = i.val + 1 := by
  classical
  intro a
  let ω := triBlockMatrix a
  have hsq : ∀ j : Fin (i.val + 1),
      EvolutionAlgebra.stdBasis ω ⟨i, j⟩ * EvolutionAlgebra.stdBasis ω ⟨i, j⟩ =
        EvolutionAlgebra.stdBasis ω ⟨i, ⟨(j.val + 1) % (i.val + 1),
          Nat.mod_lt _ (Nat.succ_pos _)⟩⟩ := fun j ↦ funext fun p ↦ by
    rw [EvolutionAlgebra.stdBasis_mul_self, EvolutionAlgebra.stdBasis_apply]
    by_cases hp : p.1 = i
    · obtain ⟨i', k⟩ := p; dsimp only at hp; subst hp
      dsimp only [ω]; rw [triBlockMatrix_apply_same]; dsimp only [a]
      by_cases hk : k.val = (j.val + 1) % (i'.val + 1)
      · have hpk : (⟨i', k⟩ : TriIdx n) = ⟨i', ⟨(j.val + 1) % (i'.val + 1),
            Nat.mod_lt _ (Nat.succ_pos _)⟩⟩ := by simp [Fin.ext_iff, hk]
        rw [ite_eq_left hk, ite_eq_left hpk]
      · have hpk : (⟨i', k⟩ : TriIdx n) ≠ ⟨i', ⟨(j.val + 1) % (i'.val + 1),
            Nat.mod_lt _ (Nat.succ_pos _)⟩⟩ := fun h ↦ hk (by cases h; rfl)
        rw [ite_eq_right hk, ite_eq_right hpk]
    · dsimp only [ω]; rw [triBlockMatrix_apply_ne a (Ne.symm hp),
        ite_eq_right (fun h ↦ hp (congrArg Sigma.fst h))]
  have hmin : IsMinimalIdeal K (triBlockIdeal a i) := by
    rw [isMinimalIdeal_iff]
    refine ⟨triBlockIdeal_ne_bot a i,
      (triBlockIdeal_isEvolutionIdeal a i).toIsTwoSidedIdealSubmodule,
      fun J hJ hJne hJI ↦ le_antisymm hJI ?_⟩
    have hex : ∃ w ∈ J, w ≠ 0 := by
      by_contra hall; push Not at hall
      exact hJne (le_bot_iff.mp fun x hx ↦ (Submodule.mem_bot K).mpr (hall x hx))
    obtain ⟨w, hwJ, hw0⟩ := hex
    obtain ⟨j₀, hj₀⟩ := exists_coord_ne_zero_of_ne_zero_mem_triBlockIdeal a (hJI hwJ) hw0
    have hnext_mem : EvolutionAlgebra.stdBasis ω
        ⟨i, ⟨(j₀.val + 1) % (i.val + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩⟩ ∈ J := by
      have hmul : w * EvolutionAlgebra.stdBasis ω ⟨i, j₀⟩ ∈ J :=
        hJ.2 w hwJ _
      rw [triBlockIdeal_mul_basis, hsq] at hmul
      simpa [inv_smul_smul₀ hj₀] using J.smul_mem (w ⟨i, j₀⟩)⁻¹ hmul
    have hall_step : ∀ m : ℕ, EvolutionAlgebra.stdBasis ω
        ⟨i, ⟨(j₀.val + 1 + m) % (i.val + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩⟩ ∈ J := by
      intro m; induction m with
      | zero => simpa using hnext_mem
      | succ m ih =>
        have hmul := hJ.2 _ ih (EvolutionAlgebra.stdBasis ω
          ⟨i, ⟨(j₀.val + 1 + m) % (i.val + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩⟩)
        rw [hsq] at hmul
        have hidx : ((j₀.val + 1 + m) % (i.val + 1) + 1) % (i.val + 1) =
            (j₀.val + 1 + (m + 1)) % (i.val + 1) := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
        simpa [hidx] using hmul
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    let d := (i.val + 1) - (j₀.val + 1) % (i.val + 1) + k.val
    have hd_eq : (j₀.val + 1 + d) % (i.val + 1) = k.val := by
      have hlt : (j₀.val + 1) % (i.val + 1) < i.val + 1 := Nat.mod_lt _ (Nat.succ_pos _)
      calc (j₀.val + 1 + d) % (i.val + 1)
          = ((j₀.val + 1) % (i.val + 1) + d % (i.val + 1)) % (i.val + 1) :=
              Nat.add_mod (j₀.val + 1) d (i.val + 1)
        _ = ((j₀.val + 1) % (i.val + 1) + d) % (i.val + 1) := by
              rw [Nat.add_mod ((j₀.val + 1) % (i.val + 1)) d (i.val + 1), Nat.mod_mod]
        _ = ((i.val + 1) + k.val) % (i.val + 1) := by congr 1; dsimp only [d]; omega
        _ = k.val % (i.val + 1) := Nat.add_mod_left _ _
        _ = k.val := Nat.mod_eq_of_lt k.isLt
    simpa [hd_eq] using hall_step d
  exact ⟨hmin, isMinimalEvolutionIdeal_of_isMinimalIdeal_of_isEvolutionIdeal hmin
    (triBlockIdeal_isEvolutionIdeal a i), finrank_triBlockIdeal a i⟩

private lemma triTwoStep_isMinimalIdeal {n : ℕ} {K : Type*} [Field K]
    (c : (i : Fin n) → ℕ → K) (i : Fin n)
    (hc_step : ∀ j : Fin (i.val + 1), c i (j.val + 1) ≠ 0)
    (hc_alt : 0 < i.val → c i 0 + (-1 : K) ^ i.val * c i (i.val + 1) ≠ 0) :
    let a : (i : Fin n) → Fin (i.val + 1) → Fin (i.val + 1) → K := fun i j k ↦
      (if k = j then c i j.val else 0) +
        (if k.val = (j.val + 1) % (i.val + 1) then c i (j.val + 1) else 0)
    IsMinimalIdeal K (triBlockIdeal a i) := by
  classical
  intro a
  let ω := triBlockMatrix a
  have hsq : ∀ j : Fin (i.val + 1),
      EvolutionAlgebra.stdBasis ω ⟨i, j⟩ * EvolutionAlgebra.stdBasis ω ⟨i, j⟩ =
        c i j.val • EvolutionAlgebra.stdBasis ω ⟨i, j⟩ +
        c i (j.val + 1) • EvolutionAlgebra.stdBasis ω
          ⟨i, ⟨(j.val + 1) % (i.val + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩⟩ :=
    fun j ↦ funext fun p ↦ by
      rw [EvolutionAlgebra.stdBasis_mul_self, EvolutionAlgebra.ofMatrix_add_apply,
        EvolutionAlgebra.ofMatrix_smul_apply, EvolutionAlgebra.ofMatrix_smul_apply,
        EvolutionAlgebra.stdBasis_apply, EvolutionAlgebra.stdBasis_apply]
      by_cases hp : p.1 = i
      · obtain ⟨i', k⟩ := p; dsimp only at hp; subst hp
        dsimp only [ω]; rw [triBlockMatrix_apply_same]; dsimp only [a]
        congr 1
        · by_cases hk : k = j
          · have hpk : (⟨i', k⟩ : TriIdx n) = ⟨i', j⟩ := by rw [hk]
            rw [ite_eq_left hk, ite_eq_left hpk, mul_one]
          · have hpk : (⟨i', k⟩ : TriIdx n) ≠ ⟨i', j⟩ := fun h ↦ hk (by cases h; rfl)
            rw [ite_eq_right hk, ite_eq_right hpk, mul_zero]
        · by_cases hk : k.val = (j.val + 1) % (i'.val + 1)
          · have hpk : (⟨i', k⟩ : TriIdx n) = ⟨i', ⟨(j.val + 1) % (i'.val + 1),
                Nat.mod_lt _ (Nat.succ_pos _)⟩⟩ := by simp [Fin.ext_iff, hk]
            rw [ite_eq_left hk, ite_eq_left hpk, mul_one]
          · have hpk : (⟨i', k⟩ : TriIdx n) ≠ ⟨i', ⟨(j.val + 1) % (i'.val + 1),
                Nat.mod_lt _ (Nat.succ_pos _)⟩⟩ := fun h ↦ hk (by cases h; rfl)
            rw [ite_eq_right hk, ite_eq_right hpk, mul_zero]
      · dsimp only [ω]; rw [triBlockMatrix_apply_ne a (Ne.symm hp),
          ite_eq_right (fun h ↦ hp (congrArg Sigma.fst h)),
          ite_eq_right (fun h ↦ hp (congrArg Sigma.fst h))]; simp
  rw [isMinimalIdeal_iff]
  refine ⟨triBlockIdeal_ne_bot a i,
    (triBlockIdeal_isEvolutionIdeal a i).toIsTwoSidedIdealSubmodule,
    fun J hJ hJne hJI ↦ le_antisymm hJI ?_⟩
  have hex : ∃ w ∈ J, w ≠ 0 := by
    by_contra hall; push Not at hall
    exact hJne (le_bot_iff.mp fun x hx ↦ (Submodule.mem_bot K).mpr (hall x hx))
  obtain ⟨w, hwJ, hw0⟩ := hex
  obtain ⟨j₀, hj₀⟩ := exists_coord_ne_zero_of_ne_zero_mem_triBlockIdeal a (hJI hwJ) hw0
  by_cases hi0 : i.val = 0
  · refine Submodule.span_le.mpr ?_; rintro _ ⟨k, rfl⟩
    have hk0 : k = j₀ := Fin.ext (by omega)
    subst hk0
    have hw_eq : w = w ⟨i, k⟩ • EvolutionAlgebra.stdBasis ω ⟨i, k⟩ := funext fun p ↦ by
      by_cases hp : p.1 = i
      · obtain ⟨i', k'⟩ := p; dsimp only at hp; subst hp
        have hk' : k' = k := Fin.ext (by omega)
        rw [EvolutionAlgebra.ofMatrix_smul_apply, EvolutionAlgebra.stdBasis_apply, hk',
          ite_eq_left rfl, mul_one]
      · rw [(mem_triBlockIdeal_iff a i).mp (hJI hwJ) p hp]
        rw [EvolutionAlgebra.ofMatrix_smul_apply, EvolutionAlgebra.stdBasis_apply,
          ite_eq_right (fun h ↦ hp (congrArg Sigma.fst h)), mul_zero]
    have hm : (w ⟨i, k⟩)⁻¹ • w ∈ J := J.smul_mem _ hwJ
    have hsm : (w ⟨i, k⟩)⁻¹ • w = EvolutionAlgebra.stdBasis ω ⟨i, k⟩ := by
      conv_lhs => arg 2; rw [hw_eq]
      rw [smul_smul, inv_mul_cancel₀ hj₀, one_smul]
    dsimp only; rw [← hsm]; exact hm
  · have hi_pos : 0 < i.val := Nat.pos_of_ne_zero hi0
    have hsq_j0 : EvolutionAlgebra.stdBasis ω ⟨i, j₀⟩ *
        EvolutionAlgebra.stdBasis ω ⟨i, j₀⟩ ∈ J := by
      have hmul := hJ.2 w hwJ (EvolutionAlgebra.stdBasis ω ⟨i, j₀⟩)
      rw [triBlockIdeal_mul_basis] at hmul
      simpa [inv_smul_smul₀ hj₀] using J.smul_mem (w ⟨i, j₀⟩)⁻¹ hmul
    have hstep_sq : ∀ j : Fin (i.val + 1),
        EvolutionAlgebra.stdBasis ω ⟨i, j⟩ * EvolutionAlgebra.stdBasis ω ⟨i, j⟩ ∈ J →
        EvolutionAlgebra.stdBasis ω
          ⟨i, ⟨(j.val + 1) % (i.val + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩⟩ *
        EvolutionAlgebra.stdBasis ω
          ⟨i, ⟨(j.val + 1) % (i.val + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩⟩ ∈ J := by
      intro j hjsq
      let j' : Fin (i.val + 1) := ⟨(j.val + 1) % (i.val + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
      have hj_ne : j' ≠ j := by
        intro heq
        have hv : (j.val + 1) % (i.val + 1) = j.val := congrArg Fin.val heq
        by_cases hjlt : j.val + 1 < i.val + 1
        · rw [Nat.mod_eq_of_lt hjlt] at hv; omega
        · have hj_last : j.val = i.val := by omega
          rw [hj_last, Nat.mod_self] at hv; omega
      have hmul := hJ.2 _ hjsq (EvolutionAlgebra.stdBasis ω ⟨i, j'⟩)
      rw [triBlockIdeal_mul_basis, hsq j] at hmul
      have hji : (⟨i, j'⟩ : TriIdx n) ≠ ⟨i, j⟩ :=
        fun h ↦ hj_ne (Fin.ext (congrArg (fun p : TriIdx n ↦ p.2.val) h))
      have hcoeff : ((c i j.val • EvolutionAlgebra.stdBasis ω ⟨i, j⟩ +
          c i (j.val + 1) • EvolutionAlgebra.stdBasis ω ⟨i, j'⟩ :
          EvolutionAlgebra.OfMatrix ω) ⟨i, j'⟩) = c i (j.val + 1) := by
        rw [EvolutionAlgebra.ofMatrix_add_apply, EvolutionAlgebra.ofMatrix_smul_apply,
          EvolutionAlgebra.ofMatrix_smul_apply, EvolutionAlgebra.stdBasis_apply,
          EvolutionAlgebra.stdBasis_apply, ite_eq_right hji, ite_eq_left rfl, mul_zero, zero_add,
          mul_one]
      rw [hcoeff] at hmul
      have hm := J.smul_mem (c i (j.val + 1))⁻¹ hmul
      rwa [smul_smul, inv_mul_cancel₀ (hc_step j), one_smul] at hm
    have hall_sq_m : ∀ m : ℕ,
        EvolutionAlgebra.stdBasis ω
          ⟨i, ⟨(j₀.val + m) % (i.val + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩⟩ *
        EvolutionAlgebra.stdBasis ω
          ⟨i, ⟨(j₀.val + m) % (i.val + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩⟩ ∈ J := by
      intro m; induction m with
      | zero => simpa [Nat.mod_eq_of_lt j₀.isLt] using hsq_j0
      | succ m ih =>
        have hnxt := hstep_sq _ ih
        have hidx : ((j₀.val + m) % (i.val + 1) + 1) % (i.val + 1) =
            (j₀.val + (m + 1)) % (i.val + 1) := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
        simpa [hidx] using hnxt
    have hall_sq : ∀ j : Fin (i.val + 1),
        EvolutionAlgebra.stdBasis ω ⟨i, j⟩ * EvolutionAlgebra.stdBasis ω ⟨i, j⟩ ∈ J := by
      intro j
      let d := (i.val + 1) - j₀.val + j.val
      have hd_eq : (j₀.val + d) % (i.val + 1) = j.val := by
        calc (j₀.val + d) % (i.val + 1) = ((i.val + 1) + j.val) % (i.val + 1) := by
              congr 1; dsimp only [d]; omega
          _ = j.val % (i.val + 1) := Nat.add_mod_left _ _
          _ = j.val := Nat.mod_eq_of_lt j.isLt
      simpa [hd_eq] using hall_sq_m d
    have halt_sum : (∑ j : Fin (i.val + 1), (-1 : K) ^ j.val •
        (EvolutionAlgebra.stdBasis ω ⟨i, j⟩ * EvolutionAlgebra.stdBasis ω ⟨i, j⟩)) ∈ J :=
      J.sum_mem fun j _ ↦ J.smul_mem _ (hall_sq j)
    let eFun : ℕ → EvolutionAlgebra.OfMatrix ω := fun m ↦
      if hm : m < i.val + 1 then EvolutionAlgebra.stdBasis ω ⟨i, ⟨m, hm⟩⟩
      else EvolutionAlgebra.stdBasis ω ⟨i, 0⟩
    have he0_eq : eFun 0 = EvolutionAlgebra.stdBasis ω ⟨i, 0⟩ := by simp [eFun]
    have he_last : eFun (i.val + 1) = EvolutionAlgebra.stdBasis ω ⟨i, 0⟩ := by simp [eFun]
    have hterm : ∀ j : Fin (i.val + 1),
        (-1 : K) ^ j.val •
          (EvolutionAlgebra.stdBasis ω ⟨i, j⟩ * EvolutionAlgebra.stdBasis ω ⟨i, j⟩) =
        ((-1 : K) ^ j.val * c i j.val) • eFun j.val -
        ((-1 : K) ^ (j.val + 1) * c i (j.val + 1)) • eFun (j.val + 1) := by
      intro j
      rw [hsq j, smul_add, smul_smul, smul_smul]
      have he1 : eFun j.val = EvolutionAlgebra.stdBasis ω ⟨i, j⟩ := by
        dsimp only [eFun]; rw [dite_eq_left j.isLt]
      have he2 : eFun (j.val + 1) = EvolutionAlgebra.stdBasis ω
          ⟨i, ⟨(j.val + 1) % (i.val + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩⟩ := by
        dsimp only [eFun]
        by_cases hj : j.val + 1 < i.val + 1
        · rw [dite_eq_left hj]; congr 2; ext; simp [Nat.mod_eq_of_lt hj]
        · have hj_eq : j.val = i.val := by omega
          rw [dite_eq_right hj]; congr 2; ext; simp [hj_eq, Nat.mod_self]
      rw [he1, he2, pow_succ, mul_neg, mul_one, neg_mul, neg_smul, sub_neg_eq_add]
    have htele : (∑ j : Fin (i.val + 1), (-1 : K) ^ j.val •
        (EvolutionAlgebra.stdBasis ω ⟨i, j⟩ * EvolutionAlgebra.stdBasis ω ⟨i, j⟩)) =
        (c i 0 + (-1 : K) ^ i.val * c i (i.val + 1)) •
          EvolutionAlgebra.stdBasis ω ⟨i, 0⟩ := by
      simp_rw [hterm]
      rw [Fin.sum_univ_eq_sum_range (fun m ↦
        ((-1 : K) ^ m * c i m) • eFun m -
        ((-1 : K) ^ (m + 1) * c i (m + 1)) • eFun (m + 1)) (i.val + 1)]
      rw [Finset.sum_range_sub' (fun m ↦ ((-1 : K) ^ m * c i m) • eFun m) (i.val + 1)]
      rw [he0_eq, he_last, pow_zero, one_mul, pow_succ, mul_neg, mul_one, neg_mul, neg_smul,
        sub_neg_eq_add, ← add_smul, add_comm]
    have he0_mem : EvolutionAlgebra.stdBasis ω ⟨i, 0⟩ ∈ J := by
      rw [htele] at halt_sum
      have hm := J.smul_mem (c i 0 + (-1 : K) ^ i.val * c i (i.val + 1))⁻¹ halt_sum
      rwa [smul_smul, inv_mul_cancel₀ (hc_alt hi_pos), one_smul] at hm
    have hall_m : ∀ (m : ℕ) (hm : m < i.val + 1),
        EvolutionAlgebra.stdBasis ω ⟨i, ⟨m, hm⟩⟩ ∈ J := by
      intro m; induction m with
      | zero => intro _; exact he0_mem
      | succ m ih =>
        intro hm
        let jm : Fin (i.val + 1) := ⟨m, Nat.lt_of_succ_lt hm⟩
        have hj_mem : EvolutionAlgebra.stdBasis ω ⟨i, jm⟩ ∈ J := ih (Nat.lt_of_succ_lt hm)
        have hjsq_mem : EvolutionAlgebra.stdBasis ω ⟨i, jm⟩ *
            EvolutionAlgebra.stdBasis ω ⟨i, jm⟩ ∈ J := hJ.1 _ _ hj_mem
        have hsub : c i (m + 1) • EvolutionAlgebra.stdBasis ω ⟨i, ⟨m + 1, hm⟩⟩ ∈ J := by
          have h1 := J.sub_mem hjsq_mem (J.smul_mem (c i m) hj_mem)
          have heq : EvolutionAlgebra.stdBasis ω ⟨i, jm⟩ *
                EvolutionAlgebra.stdBasis ω ⟨i, jm⟩ -
              c i m • EvolutionAlgebra.stdBasis ω ⟨i, jm⟩ =
              c i (m + 1) • EvolutionAlgebra.stdBasis ω ⟨i, ⟨m + 1, hm⟩⟩ := by
            rw [hsq jm]
            have hmod : (jm.val + 1) % (i.val + 1) = m + 1 := Nat.mod_eq_of_lt hm
            have h1' : (⟨i, ⟨(jm.val + 1) % (i.val + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩⟩ :
                TriIdx n) = ⟨i, ⟨m + 1, hm⟩⟩ := by simp [hmod]
            rw [h1', show jm.val = m from rfl, add_sub_cancel_left]
          exact heq ▸ h1
        have hm' := J.smul_mem (c i (m + 1))⁻¹ hsub
        rwa [smul_smul, inv_mul_cancel₀ (hc_step jm), one_smul] at hm'
    refine Submodule.span_le.mpr ?_; rintro _ ⟨k, rfl⟩
    exact hall_m k.val k.isLt

/-- Telescopic triangular block evolution algebra on `TriIdx n`
(`e_{ij}² = (j + 1) e_{i,j} + (j + 2) e_{i,j+1}`), whose `i`-th block ideal is minimal of
dimension `i + 1` whenever `ringChar K = 0 ∨ n + 2 < ringChar K`. -/
def triTelescopicMatrix (n : ℕ) (K : Type*) [Field K] :
    Matrix (TriIdx n) (TriIdx n) K :=
  triBlockMatrix fun i j k ↦
    (if k = j then ((j.val + 1 : ℕ) : K) else 0) +
      (if k.val = (j.val + 1) % (i.val + 1) then ((j.val + 2 : ℕ) : K) else 0)

theorem triTelescopic_minimal_evolution_ideal {n : ℕ} {K : Type*} [Field K]
    (hchar : ringChar K = 0 ∨ n + 2 < ringChar K) (i : Fin n) :
    let a : (i : Fin n) → Fin (i.val + 1) → Fin (i.val + 1) → K := fun i j k ↦
      (if k = j then ((j.val + 1 : ℕ) : K) else 0) +
        (if k.val = (j.val + 1) % (i.val + 1) then ((j.val + 2 : ℕ) : K) else 0)
    IsMinimalIdeal K (triBlockIdeal a i) ∧
      IsMinimalEvolutionIdeal K (triBlockIdeal a i) ∧
      Module.finrank K (triBlockIdeal a i) = i.val + 1 ∧
      ∀ j : Fin (i.val + 1), triBlockMatrix a ⟨i, j⟩ ⟨i, j⟩ ≠ 0 := by
  classical
  intro a
  have hcast_nz : ∀ m : ℕ, 0 < m → m ≤ n + 2 → ((m : ℕ) : K) ≠ 0 := fun m hm0 hmn ↦
    natCast_ne_zero_of_ringChar hm0 (hchar.imp id fun hlt ↦ lt_of_le_of_lt hmn hlt)
  have hdiag : ∀ j : Fin (i.val + 1), triBlockMatrix a ⟨i, j⟩ ⟨i, j⟩ ≠ 0 := fun j ↦ by
    rw [triBlockMatrix_apply_same]; dsimp only [a]; simp only [↓reduceIte]
    by_cases h0 : i.val = 0
    · have hj0 : j.val = 0 := by omega
      have hmod : j.val = (j.val + 1) % (i.val + 1) := by simp [hj0, h0]
      rw [ite_eq_left hmod, hj0]; norm_cast; exact hcast_nz 3 (by omega) (by omega)
    · have hne : j.val ≠ (j.val + 1) % (i.val + 1) := by
        intro heq
        by_cases hj : j.val + 1 < i.val + 1
        · rw [Nat.mod_eq_of_lt hj] at heq; omega
        · have hj_last : j.val = i.val := by omega
          rw [hj_last, Nat.mod_self] at heq; omega
      rw [ite_eq_right hne, add_zero]; exact hcast_nz (j.val + 1) (by omega) (by omega)
  let c : (i : Fin n) → ℕ → K := fun _ m ↦ ((m + 1 : ℕ) : K)
  have hmin : IsMinimalIdeal K (triBlockIdeal a i) :=
    triTwoStep_isMinimalIdeal c i
      (fun j ↦ hcast_nz (j.val + 2) (by omega) (by omega))
      (fun _ ↦ by
        rcases Nat.even_or_odd i.val with ⟨k, hk⟩ | ⟨k, hk⟩
        · have hp : (-1 : K) ^ i.val = 1 := by rw [hk, ← two_mul, pow_mul]; norm_num
          simp only [c, Nat.zero_add, Nat.cast_one, hp, one_mul]
          rw [show (1 : K) + ((i.val + 2 : ℕ) : K) = ((i.val + 3 : ℕ) : K) by push_cast; ring]
          exact hcast_nz (i.val + 3) (by omega) (by omega)
        · have hp : (-1 : K) ^ i.val = -1 := by rw [hk, pow_add, pow_mul]; norm_num
          simp only [c, Nat.zero_add, Nat.cast_one, hp, neg_one_mul]
          rw [show (1 : K) + -((i.val + 2 : ℕ) : K) = -((i.val + 1 : ℕ) : K) by push_cast; ring]
          exact neg_ne_zero.mpr (hcast_nz (i.val + 1) (by omega) (by omega)))
  exact ⟨hmin, isMinimalEvolutionIdeal_of_isMinimalIdeal_of_isEvolutionIdeal hmin
    (triBlockIdeal_isEvolutionIdeal a i), finrank_triBlockIdeal a i, hdiag⟩

/-- Triangular block evolution algebra with `e_{ij}² = e_{i,j} + e_{i,j+1}` (diagonal `1` on
every block of dimension `≥ 2`, `2` on the `1`-dimensional block). Every odd-dimensional block
ideal is minimal of dimension `i + 1` when `ringChar K = 0 ∨ 2 < ringChar K`. -/
def triDiagOneMatrix (n : ℕ) (K : Type*) [Field K] :
    Matrix (TriIdx n) (TriIdx n) K :=
  triBlockMatrix fun i j k ↦
    (if k = j then (1 : K) else 0) +
      (if k.val = (j.val + 1) % (i.val + 1) then (1 : K) else 0)

theorem triDiagOne_minimal_evolution_ideal {n : ℕ} {K : Type*} [Field K]
    (hchar : ringChar K = 0 ∨ 2 < ringChar K) (i : Fin n) (hodd : Odd (i.val + 1)) :
    let a : (i : Fin n) → Fin (i.val + 1) → Fin (i.val + 1) → K := fun i j k ↦
      (if k = j then (1 : K) else 0) +
        (if k.val = (j.val + 1) % (i.val + 1) then (1 : K) else 0)
    IsMinimalIdeal K (triBlockIdeal a i) ∧
      IsMinimalEvolutionIdeal K (triBlockIdeal a i) ∧
      Module.finrank K (triBlockIdeal a i) = i.val + 1 ∧
      (0 < i.val → ∀ j : Fin (i.val + 1), triBlockMatrix a ⟨i, j⟩ ⟨i, j⟩ = 1) := by
  classical
  intro a
  have h2_nz : (2 : K) ≠ 0 := by
    simpa using natCast_ne_zero_of_ringChar (K := K) (m := 2) (by omega) hchar
  have hdiag : 0 < i.val → ∀ j : Fin (i.val + 1), triBlockMatrix a ⟨i, j⟩ ⟨i, j⟩ = 1 :=
    fun hi j ↦ by
      rw [triBlockMatrix_apply_same]; dsimp only [a]; simp only [↓reduceIte]
      have hne : j.val ≠ (j.val + 1) % (i.val + 1) := by
        intro heq
        by_cases hj : j.val + 1 < i.val + 1
        · rw [Nat.mod_eq_of_lt hj] at heq; omega
        · have hj_last : j.val = i.val := by omega
          rw [hj_last, Nat.mod_self] at heq; omega
      rw [ite_eq_right hne, add_zero]
  let c : (i : Fin n) → ℕ → K := fun _ _ ↦ 1
  have hmin : IsMinimalIdeal K (triBlockIdeal a i) :=
    triTwoStep_isMinimalIdeal c i (fun _ ↦ one_ne_zero) fun _ ↦ by
      have heven : Even i.val := by rcases hodd with ⟨k, hk⟩; exact ⟨k, by omega⟩
      have hpow : (-1 : K) ^ i.val = 1 := by
        rcases heven with ⟨k, hk⟩; rw [hk, ← two_mul, pow_mul]; norm_num
      simpa [c, hpow, one_add_one_eq_two] using h2_nz
  exact ⟨hmin, isMinimalEvolutionIdeal_of_isMinimalIdeal_of_isEvolutionIdeal hmin
    (triBlockIdeal_isEvolutionIdeal a i), finrank_triBlockIdeal a i, hdiag⟩

/-- Discrepancy witness for Example 68 part 3 (`main.tex` line 979): in `triDiagOneMatrix n K`,
the odd `1`-dimensional (`0`-indexed `0`) block satisfies `e_{11}² = 2 e_{11}`, so its diagonal
entry is `2 ≠ 1` when `ringChar K = 0 ∨ 2 < ringChar K`. -/
theorem triDiagOneMatrix_zero_diag_eq_two {n : ℕ} (hn : 0 < n) {K : Type*} [Field K]
    (hchar : ringChar K = 0 ∨ 2 < ringChar K) :
    Odd ((⟨0, hn⟩ : Fin n).val + 1) ∧
      triDiagOneMatrix n K ⟨⟨0, hn⟩, 0⟩ ⟨⟨0, hn⟩, 0⟩ = 2 ∧
      triDiagOneMatrix n K ⟨⟨0, hn⟩, 0⟩ ⟨⟨0, hn⟩, 0⟩ ≠ 1 ∧
      triDiagOneMatrix n K ⟨⟨0, hn⟩, 0⟩ ⟨⟨0, hn⟩, 0⟩ ≠ 0 := by
  have h2 : triDiagOneMatrix n K ⟨⟨0, hn⟩, 0⟩ ⟨⟨0, hn⟩, 0⟩ = 2 := by
    rw [triDiagOneMatrix, triBlockMatrix_apply_same]
    simp [one_add_one_eq_two]
  have h2_ne_one : (2 : K) ≠ 1 := fun h ↦ one_ne_zero (by linear_combination h)
  have h2_ne_zero : (2 : K) ≠ 0 := by
    simpa using natCast_ne_zero_of_ringChar (K := K) (m := 2) (by omega) hchar
  exact ⟨by simp, h2, h2.symm ▸ h2_ne_one, h2.symm ▸ h2_ne_zero⟩

end TriangularZoo

end IdempotentGeneratedIdeals

end Papers.arxiv_2505_01444
