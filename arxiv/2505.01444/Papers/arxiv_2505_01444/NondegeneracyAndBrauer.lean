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
public import PaperLib.Algebra.EvolutionAlgebra.Structure
public import PaperLib.RingTheory.TwoSidedIdeal.Prime
public import Mathlib.Algebra.Field.ZMod

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.FinCases

/-!
# Nondegeneracy, Semiprimeness, Minimal Ideals, and Brauer's Theorem

This module formalizes the first half of Section 4.1 (lines 648–756) of Alejandro González
Nevado's *Order Structures around Evolution Algebras* (`arXiv:2505.01444v1`) under standard Lean
axioms.

## Main declarations

- **Projections and nondegeneracy**: `basisProj`, `IsSemiprimeAlg`, `IsLeftNondegenerate`,
  `HasNonDegenerateNaturalBasis`, `hasNonDegenerateNaturalBasis_iff_isNonDegenerate`,
  `span_mul_eq_top_of_isSimple`, `isSemiprimeRing_iff_isSemiprimeAlg_int`,
  `isSemiprimeAlg_iff_isLeftNondegenerate`,
  `structureMatrix_diag_ne_zero_of_isLeftNondegenerate`,
  `evolutionAlgebra_nondegeneracy_implications`, `nonDegenerateNotSemiprime_witness`,
  `semiprimeNotLeftNondegenerate_witness`.
- **Minimal ideals, minimal idempotents, and Brauer's theorem**: `IsMinimalIdeal`,
  `IsMinimalLeftIdeal`, `IsLeftIdealRing`, `IsMinimalLeftIdealRing`, `IsMinimalIdempotent`,
  `IsMinimalElement`, `exists_idempotent_of_isMinimalLeftIdeal_ring`,
  `exists_idempotent_of_isMinimalLeftIdeal_int`, `exists_idempotent_of_isMinimalLeftIdeal`,
  `matrix_fin2_rat_tidSpan_ne_leftIdeal`, `prod_matrix_fin2_zmod2_zmod3_brauer_witness`,
  `exaMatrix`, `isSimple_ofMatrix_exaMatrix`, `isLeftNondegenerate_ofMatrix_exaMatrix`,
  `eq_zero_of_mul_self_ofMatrix_exaMatrix`.

## Source correspondence

`main.tex`, Section 4.1 (lines 648–756): Def 36 L652 (`basisProj`);
Def 37 L656 (`IsSemiprimeAlg`, `IsLeftNondegenerate`, `HasNonDegenerateNaturalBasis`);
Prop 38 L662 (`span_mul_eq_top_of_isSimple`);
Prop 39 L673 (`isSemiprimeAlg_iff_isLeftNondegenerate`);
Prop 40 L679 (`structureMatrix_diag_ne_zero_of_isLeftNondegenerate`); Prop 41 L689 &
L702 (`evolutionAlgebra_nondegeneracy_implications`, `nonDegenerateNotSemiprime_witness`,
`semiprimeNotLeftNondegenerate_witness`); Def 42 L706 (`IsMinimalIdeal`,
`IsMinimalLeftIdeal`, `IsMinimalIdempotent`, `IsMinimalElement`); Thm 43 L714
(`exists_idempotent_of_isMinimalLeftIdeal_ring`, `exists_idempotent_of_isMinimalLeftIdeal`,
`matrix_fin2_rat_tidSpan_ne_leftIdeal`); Ex 44 L720 (`exaMatrix`,
`isSimple_ofMatrix_exaMatrix`, `isLeftNondegenerate_ofMatrix_exaMatrix`,
`eq_zero_of_mul_self_ofMatrix_exaMatrix`).

## Formalization notes

- Theorem 43 (line 715): the conclusion `I = Re = \mathrm{id}(\{e\})` uses `\mathrm{id}`
  (two-sided ideal, line 366), which fails for the minimal left ideal of matrices with zero second
  column in `M₂(ℚ)`, where `\mathrm{tid}(\{E_{00}\}) = M₂(ℚ) ≠ I`; replacing `\mathrm{id}(\{e\})`
  with `\mathrm{lid}(\{e\})` yields the valid theorem for arbitrary semiprime associative rings
  (`exists_idempotent_of_isMinimalLeftIdeal_ring`, `exists_idempotent_of_isMinimalLeftIdeal`, and
  `matrix_fin2_rat_tidSpan_ne_leftIdeal`).
-/

public section


open scoped NonUnitalAlgEquiv
namespace Papers.arxiv_2505_01444

/-! ### 1. Basis projections, semiprimeness, nondegeneracy, and simplicity -/

section Projections

variable {ι K A : Type*} [Semiring K] [AddCommMonoid A] [Module K A]

/-- The coordinate projection extracting the coefficient of `b j` in the basis expansion of `a`. -/
def basisProj (b : Module.Basis ι K A) (j : ι) (a : A) : K := b.repr a j

theorem basisProj_def (b : Module.Basis ι K A) (j : ι) (a : A) :
    basisProj b j a = b.repr a j := by rfl
@[simp, grind =] theorem basisProj_apply (b : Module.Basis ι K A) (j : ι) (a : A) :
    basisProj b j a = b.repr a j := by rfl
theorem basisProj_self [DecidableEq ι] (b : Module.Basis ι K A) (i j : ι) :
    basisProj b j (b i) = if i = j then 1 else 0 := by
  simp only [basisProj_apply, b.repr_self, Finsupp.single_apply]
theorem basisProj_zero (b : Module.Basis ι K A) (j : ι) : basisProj b j (0 : A) = 0 := by
  simp [basisProj_apply]
theorem basisProj_add (b : Module.Basis ι K A) (j : ι) (x y : A) :
    basisProj b j (x + y) = basisProj b j x + basisProj b j y := by
  simp [basisProj_apply]
theorem basisProj_smul (b : Module.Basis ι K A) (j : ι) (c : K) (x : A) :
    basisProj b j (c • x) = c * basisProj b j x := by
  simp [basisProj_apply]
theorem basisProj_ext {b : Module.Basis ι K A} {x y : A}
    (h : ∀ j : ι, basisProj b j x = basisProj b j y) : x = y :=
  b.repr.injective (Finsupp.ext h)

end Projections

section NondegeneracyDefs

/-- A non-associative `K`-algebra `A` is semiprime if no nonzero two-sided ideal `I` satisfies
`I * I = ⊥`. -/
def IsSemiprimeAlg (K A : Type*) [CommSemiring K] [NonUnitalNonAssocSemiring A] [Module K A] :
    Prop :=
  ∀ I : Submodule K A, NonAssocAlgebra.IsTwoSidedIdealSubmodule K I →
    NonAssocAlgebra.mulSubmodule K I I = ⊥ → I = ⊥

theorem isSemiprimeAlg_def (K A : Type*) [CommSemiring K] [NonUnitalNonAssocSemiring A]
    [Module K A] :
    IsSemiprimeAlg K A = (∀ I : Submodule K A, NonAssocAlgebra.IsTwoSidedIdealSubmodule K I →
      NonAssocAlgebra.mulSubmodule K I I = ⊥ → I = ⊥) := by rfl
@[grind =] theorem isSemiprimeAlg_iff (K A : Type*) [CommSemiring K]
    [NonUnitalNonAssocSemiring A] [Module K A] :
    IsSemiprimeAlg K A ↔ ∀ I : Submodule K A, NonAssocAlgebra.IsTwoSidedIdealSubmodule K I →
      NonAssocAlgebra.mulSubmodule K I I = ⊥ → I = ⊥ := Iff.rfl

theorem isSemiprimeAlg_congr {K A B : Type*} [CommSemiring K] [NonUnitalNonAssocSemiring A]
    [NonUnitalNonAssocSemiring B] [Module K A] [Module K B] (e : A ≃ₙₐ[K] B) :
    IsSemiprimeAlg K A ↔ IsSemiprimeAlg K B := by
  let φ := Submodule.orderIsoMapComap (NonAssocAlgebra.toLinearEquiv e)
  refine ⟨fun hA J hJ hJsq ↦ ?_, fun hB I hI hIsq ↦ ?_⟩
  · have hpre : NonAssocAlgebra.IsTwoSidedIdealSubmodule K (φ.symm J) := by
      rw [← NonAssocAlgebra.isTwoSidedIdealSubmodule_map_iff e]
      change NonAssocAlgebra.IsTwoSidedIdealSubmodule K (φ (φ.symm J))
      rwa [φ.apply_symm_apply]
    have hsqA : NonAssocAlgebra.mulSubmodule K (φ.symm J) (φ.symm J) = ⊥ := by
      rw [← Submodule.map_eq_bot_iff (e := NonAssocAlgebra.toLinearEquiv e),
        NonAssocAlgebra.mulSubmodule_map]
      change NonAssocAlgebra.mulSubmodule K (φ (φ.symm J)) (φ (φ.symm J)) = ⊥
      rwa [φ.apply_symm_apply]
    have hbot := hA _ hpre hsqA
    rw [← φ.apply_symm_apply J, hbot]; simp [φ]
  · have hmap : NonAssocAlgebra.IsTwoSidedIdealSubmodule K (φ I) :=
      (NonAssocAlgebra.isTwoSidedIdealSubmodule_map_iff e I).mpr hI
    have hsqB : NonAssocAlgebra.mulSubmodule K (φ I) (φ I) = ⊥ := by
      change NonAssocAlgebra.mulSubmodule K (I.map _) (I.map _) = ⊥
      rw [← NonAssocAlgebra.mulSubmodule_map e, hIsq, Submodule.map_bot]
    have hbot := hB _ hmap hsqB
    rw [← φ.symm_apply_apply I, hbot]; simp [φ]

/-- An algebra `A` is nondegenerate by the left if `a * (b * a) = 0` for all `b : A` implies
`a = 0`. -/
def IsLeftNondegenerate (A : Type*) [Mul A] [Zero A] : Prop :=
  ∀ a : A, (∀ b : A, a * (b * a) = 0) → a = 0

theorem isLeftNondegenerate_def (A : Type*) [Mul A] [Zero A] :
    IsLeftNondegenerate A = (∀ a : A, (∀ b : A, a * (b * a) = 0) → a = 0) := by rfl
@[grind =] theorem isLeftNondegenerate_iff (A : Type*) [Mul A] [Zero A] :
    IsLeftNondegenerate A ↔ ∀ a : A, (∀ b : A, a * (b * a) = 0) → a = 0 := Iff.rfl

theorem isLeftNondegenerate_congr {K A B : Type*} [NonUnitalNonAssocSemiring A]
    [NonUnitalNonAssocSemiring B] [SMul K A] [SMul K B] (e : A ≃ₙₐ[K] B) :
    IsLeftNondegenerate A ↔ IsLeftNondegenerate B := by
  refine ⟨fun hA b hb ↦ ?_, fun hB a ha ↦ ?_⟩
  · exact e.symm.injective (by
      simpa using hA (e.symm b) fun x ↦ e.injective <| by
        simpa [map_mul, e.apply_symm_apply] using hb (e x))
  · exact e.injective (by
      simpa using hB (e a) fun y ↦ by
        simpa [map_mul, e.symm_apply_apply] using congrArg e (ha (e.symm y)))

/-- An evolution `K`-algebra `A` is non-degenerate if it admits a natural basis `b` such that
`b i * b i ≠ 0` for every basis element `b i`. -/
def HasNonDegenerateNaturalBasis (K A : Type*) [CommSemiring K] [NonUnitalNonAssocSemiring A]
    [Module K A] : Prop :=
  ∃ (s : Set A) (b : Module.Basis s K A), EvolutionAlgebra.IsNaturalBasis b ∧ ∀ i : s, b i * b i ≠ 0

theorem hasNonDegenerateNaturalBasis_def (K A : Type*) [CommSemiring K]
    [NonUnitalNonAssocSemiring A] [Module K A] :
    HasNonDegenerateNaturalBasis K A = (∃ (s : Set A) (b : Module.Basis s K A),
      EvolutionAlgebra.IsNaturalBasis b ∧ ∀ i : s, b i * b i ≠ 0) := by rfl
theorem HasNonDegenerateNaturalBasis.isEvolutionAlgebra {K A : Type*} [CommSemiring K]
    [NonUnitalNonAssocSemiring A] [Module K A] (h : HasNonDegenerateNaturalBasis K A) :
    EvolutionAlgebra.IsEvolutionAlgebra K A :=
  let ⟨s, b, hb, _⟩ := h; ⟨s, b, hb⟩
theorem HasNonDegenerateNaturalBasis.of_basis {ι K A : Type*} [CommSemiring K]
    [NonUnitalNonAssocSemiring A] [Module K A] (b : Module.Basis ι K A)
    (hb : EvolutionAlgebra.IsNaturalBasis b) (hsq : ∀ i : ι, b i * b i ≠ 0) :
    HasNonDegenerateNaturalBasis K A := by
  by_cases hK : Nontrivial K
  · refine ⟨Set.range b, b.reindex (Equiv.ofInjective b b.injective), fun i j hij ↦ ?_,
      fun i ↦ ?_⟩
    · simp only [Module.Basis.reindex_apply]
      exact hb _ _ fun heq ↦ hij ((Equiv.ofInjective b b.injective).symm.injective heq)
    · simp only [Module.Basis.reindex_apply]; exact hsq _
  · rw [not_nontrivial_iff_subsingleton] at hK
    have : Subsingleton A := Module.subsingleton K A
    exact ⟨∅, Module.Basis.empty A, fun i ↦ i.2.elim, fun i ↦ i.2.elim⟩
theorem hasNonDegenerateNaturalBasis_iff_isNonDegenerate {K A : Type*} [CommRing K]
    [NoZeroDivisors K] [Nontrivial K] [NonUnitalNonAssocRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] (hA : EvolutionAlgebra.IsEvolutionAlgebra K A) :
    HasNonDegenerateNaturalBasis K A ↔ NonAssocAlgebra.IsNonDegenerate K A := by
  refine ⟨fun ⟨_, b, hb, hsq⟩ ↦ ?_, fun hnd ↦ ?_⟩
  · exact (EvolutionAlgebra.isNonDegenerate_iff_forall_mul_self_ne_zero b hb).mpr hsq
  · rcases hA with ⟨s, b, hb⟩
    exact ⟨s, b, hb, (EvolutionAlgebra.isNonDegenerate_iff_forall_mul_self_ne_zero b hb).mp hnd⟩
theorem hasNonDegenerateNaturalBasis_iff_forall_mul_self_ne_zero {ι K A : Type*} [CommRing K]
    [NoZeroDivisors K] [Nontrivial K] [NonUnitalNonAssocRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] (b : Module.Basis ι K A)
    (hb : EvolutionAlgebra.IsNaturalBasis b) :
    HasNonDegenerateNaturalBasis K A ↔ ∀ i : ι, b i * b i ≠ 0 := by
  rw [hasNonDegenerateNaturalBasis_iff_isNonDegenerate
      (EvolutionAlgebra.IsEvolutionAlgebra.of_basis b hb),
    EvolutionAlgebra.isNonDegenerate_iff_forall_mul_self_ne_zero b hb]

end NondegeneracyDefs

section SemiprimeRingBridges

private def twoSidedIdealOfSubmodule {K R : Type*} [Ring K] [NonUnitalNonAssocRing R]
    [Module K R] {I : Submodule K R} (hI : NonAssocAlgebra.IsTwoSidedIdealSubmodule K I) :
    TwoSidedIdeal R :=
  TwoSidedIdeal.mk' (I : Set R) I.zero_mem (fun hx hy ↦ I.add_mem hx hy) (fun hx ↦ I.neg_mem hx)
    (fun hy ↦ hI.1 _ _ hy) (fun hx ↦ hI.2 _ hx _)

@[simp] private lemma mem_twoSidedIdealOfSubmodule {K R : Type*} [Ring K]
    [NonUnitalNonAssocRing R] [Module K R] {I : Submodule K R}
    (hI : NonAssocAlgebra.IsTwoSidedIdealSubmodule K I) {x : R} :
    x ∈ twoSidedIdealOfSubmodule hI ↔ x ∈ I :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _

/-- Every semiprime associative ring (`IsSemiprimeRing R`) is semiprime as a `K`-algebra for any
commutative ring `K`. -/
theorem isSemiprimeAlg_of_isSemiprimeRing {K R : Type*} [CommRing K] [NonUnitalRing R]
    [Module K R] [IsSemiprimeRing R] : IsSemiprimeAlg K R := by
  intro I hI hIsq
  let J : TwoSidedIdeal R := twoSidedIdealOfSubmodule hI
  have hJJ : J * J ≤ ⊥ := TwoSidedIdeal.mul_le.mpr fun x hx y hy ↦ by
    have hx' : x ∈ I := (mem_twoSidedIdealOfSubmodule hI).mp hx
    have hy' : y ∈ I := (mem_twoSidedIdealOfSubmodule hI).mp hy
    have hxy : x * y = 0 :=
      (Submodule.mem_bot K).mp (hIsq ▸ NonAssocAlgebra.mul_mem_mulSubmodule hx' hy')
    exact (TwoSidedIdeal.mem_bot R).mpr hxy
  have hJle := IsSemiprimeRing.isSemiprime_bot.le_of_mul_self_le hJJ
  rw [← le_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  have hxJ : x ∈ (⊥ : TwoSidedIdeal R) := hJle ((mem_twoSidedIdealOfSubmodule hI).mpr hx)
  exact (TwoSidedIdeal.mem_bot R).mp hxJ

/-- A `K`-algebra satisfying `IsSemiprimeAlg K R` is a semiprime ring (`IsSemiprimeRing R`). -/
theorem isSemiprimeRing_of_isSemiprimeAlg {K R : Type*} [CommSemiring K] [NonUnitalRing R]
    [Module K R] [IsScalarTower K R R] [SMulCommClass K R R] (hsemi : IsSemiprimeAlg K R) :
    IsSemiprimeRing R := by
  refine ⟨⟨fun {J} hJJ ↦ ?_⟩⟩
  let I : Submodule K R := Submodule.span K (J : Set R)
  have hI_ts : NonAssocAlgebra.IsTwoSidedIdealSubmodule K I := by
    refine ⟨fun a x hx ↦ ?_, fun x hx a ↦ ?_⟩
    · refine Submodule.span_induction (p := fun u _ ↦ a * u ∈ I)
        (fun u hu ↦ Submodule.subset_span (J.mul_mem_left a u hu))
        (by rw [mul_zero]; exact I.zero_mem)
        (fun u v _ _ hu hv ↦ by rw [mul_add]; exact I.add_mem hu hv)
        (fun c u _ hu ↦ by rw [mul_smul_comm]; exact I.smul_mem c hu) hx
    · refine Submodule.span_induction (p := fun u _ ↦ u * a ∈ I)
        (fun u hu ↦ Submodule.subset_span (J.mul_mem_right u a hu))
        (by rw [zero_mul]; exact I.zero_mem)
        (fun u v _ _ hu hv ↦ by rw [add_mul]; exact I.add_mem hu hv)
        (fun c u _ hu ↦ by rw [smul_mul_assoc]; exact I.smul_mem c hu) hx
  have hIsq : NonAssocAlgebra.mulSubmodule K I I = ⊥ := by
    rw [← le_bot_iff, NonAssocAlgebra.mulSubmodule_le_iff]
    intro x hx y hy
    rw [Submodule.mem_bot]
    refine Submodule.span_induction (p := fun u _ ↦ u * y = 0)
      (fun u hu ↦ ?_) (zero_mul y)
      (fun u₁ u₂ _ _ h1 h2 ↦ by rw [add_mul, h1, h2, add_zero])
      (fun c u _ h1 ↦ by rw [smul_mul_assoc, h1, smul_zero]) hx
    refine Submodule.span_induction (p := fun v _ ↦ u * v = 0)
      (fun v hv ↦ (TwoSidedIdeal.mem_bot R).mp (hJJ (TwoSidedIdeal.mul_mem_mul hu hv)))
      (mul_zero u)
      (fun v₁ v₂ _ _ h1 h2 ↦ by rw [mul_add, h1, h2, add_zero])
      (fun c v _ h1 ↦ by rw [mul_smul_comm, h1, smul_zero]) hy
  have hIbot := hsemi I hI_ts hIsq
  intro x hxJ
  exact (TwoSidedIdeal.mem_bot R).mpr
    ((Submodule.mem_bot K).mp (hIbot ▸ Submodule.subset_span hxJ))

/-- For any associative ring `R`, `IsSemiprimeRing R` is equivalent to `IsSemiprimeAlg ℤ R`. -/
theorem isSemiprimeRing_iff_isSemiprimeAlg_int {R : Type*} [NonUnitalRing R] :
    IsSemiprimeRing R ↔ IsSemiprimeAlg ℤ R :=
  ⟨fun _ ↦ isSemiprimeAlg_of_isSemiprimeRing, isSemiprimeRing_of_isSemiprimeAlg⟩

end SemiprimeRingBridges

section SemiprimeSimplicityNondegeneracy

/-- Every simple algebra (in arbitrary dimension) satisfies `span {a * b | a, b ∈ A} = ⊤`. -/
theorem span_mul_eq_top_of_isSimple {K A : Type*} [Semiring K] [NonUnitalNonAssocSemiring A]
    [Module K A] (hS : NonAssocAlgebra.IsSimple K A) :
    Submodule.span K {z : A | ∃ a b : A, z = a * b} = ⊤ := by
  let S : Submodule K A := Submodule.span K {z : A | ∃ a b : A, z = a * b}
  have hSI : NonAssocAlgebra.IsTwoSidedIdealSubmodule K S :=
    ⟨fun a x _ ↦ Submodule.subset_span ⟨a, x, rfl⟩,
     fun x _ a ↦ Submodule.subset_span ⟨x, a, rfl⟩⟩
  obtain ⟨a, b, hab⟩ := hS.1
  have hne : S ≠ ⊥ := fun hbot ↦ hab <| (Submodule.mem_bot K).mp <|
    hbot ▸ Submodule.subset_span ⟨a, b, rfl⟩
  exact (hS.2 S hSI).resolve_left hne

theorem isPerfect_of_isSimple {K A : Type*} [CommSemiring K] [NonUnitalNonAssocSemiring A]
    [Module K A] (hS : NonAssocAlgebra.IsSimple K A) : NonAssocAlgebra.IsPerfect K A := by
  rw [NonAssocAlgebra.isPerfect_iff, NonAssocAlgebra.squareSubmodule_def,
    NonAssocAlgebra.mulSubmodule_def]
  convert span_mul_eq_top_of_isSimple hS using 2
  ext z; simp

theorem isSemiprimeAlg_of_isSimple {K A : Type*} [CommSemiring K] [NonUnitalNonAssocSemiring A]
    [Module K A] (hS : NonAssocAlgebra.IsSimple K A) : IsSemiprimeAlg K A := by
  intro I hI hIsq
  rcases hS.2 I hI with rfl | rfl
  · rfl
  · exfalso; obtain ⟨a, b, hab⟩ := hS.1
    exact hab ((Submodule.mem_bot K).mp (hIsq ▸
      NonAssocAlgebra.mul_mem_mulSubmodule (Submodule.mem_top : a ∈ ⊤) Submodule.mem_top))

private lemma eq_bot_of_isLeftIdeal_mul_eq_bot {K A : Type*} [CommSemiring K] [NonUnitalRing A]
    [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    (hsemi : IsSemiprimeAlg K A) {M : Submodule K A}
    (hMleft : NonAssocAlgebra.IsLeftIdealSubmodule K M)
    (hMsq : NonAssocAlgebra.mulSubmodule K M M = ⊥) : M = ⊥ := by
  have hmulM : ∀ x ∈ M, ∀ y ∈ M, x * y = 0 := fun x hx y hy ↦
    (Submodule.mem_bot K).mp (hMsq ▸ NonAssocAlgebra.mul_mem_mulSubmodule hx hy)
  let R : Submodule K A := NonAssocAlgebra.mulSubmodule K M ⊤
  let I : Submodule K A := M ⊔ R
  have hR_def : R = Submodule.span K
      {z | ∃ x ∈ M, ∃ y ∈ (⊤ : Submodule K A), z = x * y} :=
    NonAssocAlgebra.mulSubmodule_def M ⊤
  have hRleft : NonAssocAlgebra.IsLeftIdealSubmodule K R := fun c w hw ↦ by
    rw [hR_def] at hw
    refine Submodule.span_induction (p := fun u _ ↦ c * u ∈ R)
      (fun u hu ↦ ?_) (by rw [mul_zero]; exact R.zero_mem)
      (fun u v _ _ hu hv ↦ by rw [mul_add]; exact R.add_mem hu hv)
      (fun r u _ hu ↦ by rw [mul_smul_comm]; exact R.smul_mem r hu) hw
    rcases hu with ⟨x, hx, y, _, rfl⟩
    rw [← mul_assoc]; exact NonAssocAlgebra.mul_mem_mulSubmodule (hMleft c x hx) Submodule.mem_top
  have hRright : NonAssocAlgebra.IsRightIdealSubmodule K R := fun w hw c ↦ by
    rw [hR_def] at hw
    refine Submodule.span_induction (p := fun u _ ↦ u * c ∈ R)
      (fun u hu ↦ ?_) (by rw [zero_mul]; exact R.zero_mem)
      (fun u v _ _ hu hv ↦ by rw [add_mul]; exact R.add_mem hu hv)
      (fun r u _ hu ↦ by rw [smul_mul_assoc]; exact R.smul_mem r hu) hw
    rcases hu with ⟨x, hx, y, _, rfl⟩
    rw [mul_assoc]; exact NonAssocAlgebra.mul_mem_mulSubmodule hx Submodule.mem_top
  have hI : NonAssocAlgebra.IsTwoSidedIdealSubmodule K I :=
    ⟨isLeftIdealSubmodule_sup hMleft hRleft, fun z hz c ↦ by
       obtain ⟨m, hm, w, hw, rfl⟩ := Submodule.mem_sup.mp hz; rw [add_mul]
       exact Submodule.add_mem _
         (Submodule.mem_sup_right (NonAssocAlgebra.mul_mem_mulSubmodule hm Submodule.mem_top))
         (Submodule.mem_sup_right (hRright w hw c))⟩
  have hMR : ∀ m ∈ M, ∀ w ∈ R, m * w = 0 := fun m hm w hw ↦ by
    rw [hR_def] at hw
    refine Submodule.span_induction (p := fun u _ ↦ m * u = 0)
      (fun u hu ↦ ?_) (mul_zero m)
      (fun u v _ _ hu hv ↦ by rw [mul_add, hu, hv, add_zero])
      (fun r u _ hu ↦ by rw [mul_smul_comm, hu, smul_zero]) hw
    rcases hu with ⟨x, hx, y, _, rfl⟩
    rw [← mul_assoc, hmulM m hm x hx, zero_mul]
  have hMI : ∀ m ∈ M, ∀ v ∈ I, m * v = 0 := fun m hm v hv ↦ by
    obtain ⟨m₂, hm₂, w₂, hw₂, rfl⟩ := Submodule.mem_sup.mp hv
    rw [mul_add, hmulM m hm m₂ hm₂, hMR m hm w₂ hw₂, add_zero]
  have hRI : ∀ w ∈ R, ∀ v ∈ I, w * v = 0 := fun w hw v hv ↦ by
    rw [hR_def] at hw
    refine Submodule.span_induction (p := fun u _ ↦ u * v = 0)
      (fun u hu ↦ ?_) (zero_mul v)
      (fun u₁ u₂ _ _ hu₁ hu₂ ↦ by rw [add_mul, hu₁, hu₂, add_zero])
      (fun r u _ hu ↦ by rw [smul_mul_assoc, hu, smul_zero]) hw
    rcases hu with ⟨x, hx, y, _, rfl⟩
    rw [mul_assoc, hMI x hx (y * v) (hI.1 y v hv)]
  have hIsq : NonAssocAlgebra.mulSubmodule K I I = ⊥ := by
    rw [← le_bot_iff, NonAssocAlgebra.mulSubmodule_le_iff]
    intro u hu v hv; rw [Submodule.mem_bot]
    obtain ⟨m, hm, w, hw, rfl⟩ := Submodule.mem_sup.mp hu
    rw [add_mul, hMI m hm v hv, hRI w hw v hv, add_zero]
  exact le_bot_iff.mp (hsemi I hI hIsq ▸ le_sup_left)

theorem isLeftNondegenerate_isSemiprimeAlg {K A : Type*} [CommSemiring K]
    [NonUnitalNonAssocSemiring A] [Module K A] (hnd : IsLeftNondegenerate A) :
    IsSemiprimeAlg K A := fun I hI hIsq ↦ by
  rw [← le_bot_iff]; intro a ha; rw [Submodule.mem_bot]
  exact hnd a fun b ↦ (Submodule.mem_bot K).mp
    (hIsq ▸ NonAssocAlgebra.mul_mem_mulSubmodule ha (hI.1 b a ha))

/-- For any associative `K`-algebra `A` (in arbitrary dimension), semiprimeness is equivalent to
left-nondegeneracy. -/
theorem isSemiprimeAlg_iff_isLeftNondegenerate {K A : Type*} [CommSemiring K] [NonUnitalRing A]
    [Module K A] [IsScalarTower K A A] [SMulCommClass K A A] :
    IsSemiprimeAlg K A ↔ IsLeftNondegenerate A := by
  refine ⟨fun hsemi a ha ↦ ?_, isLeftNondegenerate_isSemiprimeAlg⟩
  let M : Submodule K A := Submodule.span K (Set.range fun b : A ↦ b * a)
  have hMleft : NonAssocAlgebra.IsLeftIdealSubmodule K M := fun c x hx ↦ by
    refine Submodule.span_induction (p := fun u _ ↦ c * u ∈ M)
      (fun u hu ↦ ?_) (by rw [mul_zero]; exact M.zero_mem)
      (fun u v _ _ hu hv ↦ by rw [mul_add]; exact M.add_mem hu hv)
      (fun r u _ hu ↦ by rw [mul_smul_comm]; exact M.smul_mem r hu) hx
    rcases hu with ⟨b, rfl⟩; rw [← mul_assoc]; exact Submodule.subset_span ⟨c * b, rfl⟩
  have hMsq : NonAssocAlgebra.mulSubmodule K M M = ⊥ := by
    rw [← le_bot_iff, NonAssocAlgebra.mulSubmodule_le_iff]; intro x hx y hy; rw [Submodule.mem_bot]
    refine Submodule.span_induction (p := fun u _ ↦ u * y = 0) (fun u hu ↦ ?_) (zero_mul y)
      (fun u₁ u₂ _ _ hu₁ hu₂ ↦ by rw [add_mul, hu₁, hu₂, add_zero])
      (fun r u _ hu ↦ by rw [smul_mul_assoc, hu, smul_zero]) hx
    rcases hu with ⟨b, rfl⟩
    refine Submodule.span_induction (p := fun v _ ↦ (b * a) * v = 0) (fun v hv ↦ ?_) (mul_zero _)
      (fun v₁ v₂ _ _ hv₁ hv₂ ↦ by rw [mul_add, hv₁, hv₂, add_zero])
      (fun r v _ hv ↦ by rw [mul_smul_comm, hv, smul_zero]) hy
    rcases hv with ⟨c, rfl⟩; rw [mul_assoc, ha c, mul_zero]
  have hMbot := eq_bot_of_isLeftIdeal_mul_eq_bot hsemi hMleft hMsq
  have hmul_zero : ∀ b : A, b * a = 0 := fun b ↦
    (Submodule.mem_bot K).mp (hMbot ▸ Submodule.subset_span ⟨b, rfl⟩)
  let N : Submodule K A := K ∙ a
  have hNleft : NonAssocAlgebra.IsLeftIdealSubmodule K N := fun c x hx ↦ by
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [mul_smul_comm, hmul_zero c, smul_zero]; exact N.zero_mem
  have hNsq : NonAssocAlgebra.mulSubmodule K N N = ⊥ := by
    rw [← le_bot_iff, NonAssocAlgebra.mulSubmodule_le_iff]; intro x hx y hy
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [Submodule.mem_bot, smul_mul_assoc, mul_smul_comm, hmul_zero a, smul_zero, smul_zero]
  exact (Submodule.mem_bot K).mp
    (eq_bot_of_isLeftIdeal_mul_eq_bot hsemi hNleft hNsq ▸
      Submodule.subset_span (Set.mem_singleton a))

/-- In any left-nondegenerate evolution algebra with natural basis `b` (over any index type `ι`),
every diagonal structure constant `structureMatrix b i i` is nonzero. -/
theorem structureMatrix_diag_ne_zero_of_isLeftNondegenerate {ι K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    (hnd : IsLeftNondegenerate A) {b : Module.Basis ι K A}
    (hb : EvolutionAlgebra.IsNaturalBasis b) (i : ι) :
    EvolutionAlgebra.structureMatrix b i i ≠ 0 := by
  intro h0; apply b.ne_zero i; refine hnd (b i) fun a ↦ ?_
  have h1 : a * b i = b.repr a i • (b i * b i) := hb.mul_basis_eq_smul_mul_self a i
  have h2 : (b i * b i) * b i = 0 := by
    rw [hb.mul_basis_eq_smul_mul_self (b i * b i) i,
      ← EvolutionAlgebra.structureMatrix_apply b i i, h0, zero_smul]
  rw [h1, mul_smul_comm, hb.comm (b i) (b i * b i), h2, smul_zero]

theorem isSemiprimeAlg_iff_forall_isEvolutionIdeal {K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] :
    IsSemiprimeAlg K A ↔ ∀ I : Submodule K A, IsEvolutionIdeal K I →
      NonAssocAlgebra.mulSubmodule K I I = ⊥ → I = ⊥ := by
  refine ⟨fun hsemi I hI hIsq ↦ hsemi I hI.toIsTwoSidedIdealSubmodule hIsq, fun hEv I hI hIsq ↦ ?_⟩
  refine hEv I ((isEvolutionIdeal_iff I).mpr ⟨hI, Module.Basis.ofVectorSpaceIndex K I,
    Module.Basis.ofVectorSpace K I, fun i j _ ↦ ?_⟩) hIsq
  exact (Submodule.mem_bot K).mp (hIsq ▸
    NonAssocAlgebra.mul_mem_mulSubmodule (Module.Basis.ofVectorSpace K I i).2
      (Module.Basis.ofVectorSpace K I j).2)

theorem isSemiprimeAlg_hasNonDegenerateNaturalBasis {K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    (hA : EvolutionAlgebra.IsEvolutionAlgebra K A) (hsemi : IsSemiprimeAlg K A) :
    HasNonDegenerateNaturalBasis K A := by
  rcases hA with ⟨s, b, hb⟩
  refine ⟨s, b, hb, fun i hi ↦ b.ne_zero i ?_⟩
  let I : Submodule K A := Submodule.span K {b i}
  have hI : NonAssocAlgebra.IsTwoSidedIdealSubmodule K I := by
    rw [NonAssocAlgebra.isTwoSidedIdealSubmodule_span_singleton_iff]
    have hmul : ∀ a : A, a * b i = 0 := fun a ↦ by
      rw [hb.mul_basis_eq_smul_mul_self a i, hi, smul_zero]
    exact ⟨fun a ↦ by rw [hmul a]; exact I.zero_mem,
      fun a ↦ by rw [hb.comm, hmul a]; exact I.zero_mem⟩
  have hIsq : NonAssocAlgebra.mulSubmodule K I I = ⊥ := by
    rw [← le_bot_iff, NonAssocAlgebra.mulSubmodule_le_iff]; intro x hx y hy
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [Submodule.mem_bot, smul_mul_assoc, mul_smul_comm, hi, smul_zero, smul_zero]
  exact (Submodule.mem_bot K).mp (hsemi I hI hIsq ▸ Submodule.subset_span (Set.mem_singleton _))

/-- In an evolution algebra with nonzero multiplication, left-nondegeneracy implies semiprimeness,
semiprimeness is equivalent to having no nonzero square-zero evolution ideal, and semiprimeness
implies having a non-degenerate natural basis (`1 ⇒ 2 ⇔ 3 ⇒ 4`). -/
theorem evolutionAlgebra_nondegeneracy_implications {K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    (hA : EvolutionAlgebra.IsEvolutionAlgebra K A) :
    NonAssocAlgebra.IsNonZeroMul A →
      (IsLeftNondegenerate A → IsSemiprimeAlg K A) ∧
        (IsSemiprimeAlg K A ↔
          ∀ I : Submodule K A, IsEvolutionIdeal K I →
            NonAssocAlgebra.mulSubmodule K I I = ⊥ → I = ⊥) ∧
        ((∀ I : Submodule K A, IsEvolutionIdeal K I →
            NonAssocAlgebra.mulSubmodule K I I = ⊥ → I = ⊥) →
          HasNonDegenerateNaturalBasis K A) := fun _ ↦
  ⟨isLeftNondegenerate_isSemiprimeAlg, isSemiprimeAlg_iff_forall_isEvolutionIdeal,
    fun hEv ↦ isSemiprimeAlg_hasNonDegenerateNaturalBasis hA
      (isSemiprimeAlg_iff_forall_isEvolutionIdeal.mpr hEv)⟩

/-! #### Sharpness witnesses: `4 ↛ 3` and `2 ↛ 1` -/

/-- Structure matrix `e₀² = e₁, e₁² = e₀ + e₁` over `ℚ` (`2 ↛ 1` counterexample). -/
def simpleNotLeftNondegenerateMatrix : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 0 else 1

@[simp] theorem simpleNotLeftNondegenerateMatrix_apply (i j : Fin 2) :
    simpleNotLeftNondegenerateMatrix i j = if i = 0 ∧ j = 0 then 0 else 1 := by rfl

private lemma muMatrix_basis_mul :
    let ω := nonExtEvolIdealMatrix
    let e₀ := EvolutionAlgebra.stdBasis ω 0
    let e₁ := EvolutionAlgebra.stdBasis ω 1
    e₀ * e₀ = e₀ + e₁ ∧ e₁ * e₁ = -(e₀ + e₁) := by
  constructor <;> funext j <;>
  · rw [EvolutionAlgebra.stdBasis_mul_self]
    fin_cases j <;> simp [EvolutionAlgebra.ofMatrix_add_apply, EvolutionAlgebra.ofMatrix_neg_apply,
      EvolutionAlgebra.stdBasis_apply]

/-- Sharpness witness for `4 ↛ 3`: `OfMatrix nonExtEvolIdealMatrix` is non-degenerate with
nonzero product, yet `nonExtEvolIdeal` is a nonzero square-zero evolution ideal. -/
theorem nonDegenerateNotSemiprime_witness :
    let A := EvolutionAlgebra.OfMatrix nonExtEvolIdealMatrix
    EvolutionAlgebra.IsEvolutionAlgebra ℚ A ∧ NonAssocAlgebra.IsNonZeroMul A ∧
      HasNonDegenerateNaturalBasis ℚ A ∧
      (∃ I : Submodule ℚ A, IsEvolutionIdeal ℚ I ∧ I ≠ ⊥ ∧
        NonAssocAlgebra.mulSubmodule ℚ I I = ⊥) ∧
      ¬ IsSemiprimeAlg ℚ A := by
  let ω := nonExtEvolIdealMatrix
  let A := EvolutionAlgebra.OfMatrix ω
  let e₀ := EvolutionAlgebra.stdBasis ω 0
  let e₁ := EvolutionAlgebra.stdBasis ω 1
  obtain ⟨h00, h11⟩ := muMatrix_basis_mul
  have hne0 : e₀ * e₀ ≠ 0 := fun h ↦ by
    have := congrFun h 0
    rw [h00, EvolutionAlgebra.ofMatrix_add_apply, EvolutionAlgebra.stdBasis_apply,
      EvolutionAlgebra.stdBasis_apply, EvolutionAlgebra.ofMatrix_zero_apply] at this
    norm_num at this
  have hne1 : e₁ * e₁ ≠ 0 := fun h ↦ by
    have := congrFun h 0
    rw [h11, EvolutionAlgebra.ofMatrix_neg_apply, EvolutionAlgebra.ofMatrix_add_apply,
      EvolutionAlgebra.stdBasis_apply, EvolutionAlgebra.stdBasis_apply,
      EvolutionAlgebra.ofMatrix_zero_apply] at this
    norm_num at this
  have hnd : HasNonDegenerateNaturalBasis ℚ A :=
    HasNonDegenerateNaturalBasis.of_basis (EvolutionAlgebra.stdBasis ω)
      (EvolutionAlgebra.isNaturalBasis_stdBasis ω) fun i ↦ by fin_cases i <;> assumption
  have hIev : IsEvolutionIdeal ℚ nonExtEvolIdeal := isEvolutionIdeal_nonExtEvolIdeal
  have hIne : nonExtEvolIdeal ≠ ⊥ := fun hbot ↦ by
    have hv : e₀ + e₁ ∈ nonExtEvolIdeal :=
      nonExtEvolIdeal_def ▸ Submodule.subset_span (Set.mem_singleton _)
    rw [hbot, Submodule.mem_bot] at hv
    exact hne0 (by rw [h00, hv])
  have hIsq : NonAssocAlgebra.mulSubmodule ℚ nonExtEvolIdeal nonExtEvolIdeal = ⊥ := by
    rw [← le_bot_iff, NonAssocAlgebra.mulSubmodule_le_iff]; intro x hx y hy
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp (nonExtEvolIdeal_def ▸ hx)
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp (nonExtEvolIdeal_def ▸ hy)
    rw [Submodule.mem_bot, smul_mul_assoc, mul_smul_comm]
    have hsum_sq : (e₀ + e₁) * (e₀ + e₁) = 0 := by
      have h01 := EvolutionAlgebra.isNaturalBasis_stdBasis ω 0 1 (by decide)
      have h10 := EvolutionAlgebra.isNaturalBasis_stdBasis ω 1 0 (by decide)
      rw [add_mul, mul_add, mul_add, h01, h10, h00, h11, add_zero, zero_add, add_neg_cancel]
    rw [hsum_sq, smul_zero, smul_zero]
  refine ⟨EvolutionAlgebra.isEvolutionAlgebra_ofMatrix ω, ⟨e₀, e₀, hne0⟩, hnd,
    ⟨nonExtEvolIdeal, hIev, hIne, hIsq⟩, fun hsemi ↦
      hIne (hsemi nonExtEvolIdeal hIev.toIsTwoSidedIdealSubmodule hIsq)⟩

/-- Sharpness witness for `2 ↛ 1`: `OfMatrix simpleNotLeftNondegenerateMatrix` is a simple
(hence semiprime) evolution algebra over `ℚ` that is not left-nondegenerate. -/
theorem semiprimeNotLeftNondegenerate_witness :
    let A := EvolutionAlgebra.OfMatrix simpleNotLeftNondegenerateMatrix
    EvolutionAlgebra.IsEvolutionAlgebra ℚ A ∧ NonAssocAlgebra.IsNonZeroMul A ∧
      NonAssocAlgebra.IsSimple ℚ A ∧ IsSemiprimeAlg ℚ A ∧ ¬ IsLeftNondegenerate A := by
  let ω := simpleNotLeftNondegenerateMatrix
  let A := EvolutionAlgebra.OfMatrix ω
  have hdet : ω.det ≠ 0 := by rw [Matrix.det_fin_two]; simp [ω]
  have hsc : (EvolutionAlgebra.matrixDigraph ω).IsStronglyConnected := fun i j ↦ by
    by_cases h : i = 0 ∧ j = 0
    · rcases h with ⟨rfl, rfl⟩; exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single (by simp [ω, h])
  have hsimp : NonAssocAlgebra.IsSimple ℚ A :=
    (EvolutionAlgebra.isSimple_ofMatrix_iff ω).mpr ⟨inferInstance, hdet, hsc⟩
  have hnlnd : ¬ IsLeftNondegenerate A := fun hnd ↦ by
    let e₀ := EvolutionAlgebra.stdBasis ω 0
    have h00 : e₀ * (e₀ * e₀) = 0 := funext fun k ↦ by
      rw [EvolutionAlgebra.ofMatrix_mul_apply, Fin.sum_univ_two,
        EvolutionAlgebra.ofMatrix_zero_apply, EvolutionAlgebra.stdBasis_mul_self,
        EvolutionAlgebra.stdBasis_mul_self]
      simp only [e₀, EvolutionAlgebra.stdBasis_apply]
      fin_cases k <;> simp [ω]
    have he₀ : e₀ = 0 := hnd e₀ fun b ↦ by
      rw [(EvolutionAlgebra.isNaturalBasis_stdBasis ω).mul_basis_eq_smul_mul_self b 0,
        mul_smul_comm, h00, smul_zero]
    exact (EvolutionAlgebra.stdBasis ω).ne_zero 0 he₀
  exact ⟨EvolutionAlgebra.isEvolutionAlgebra_ofMatrix ω, hsimp.1, hsimp,
    isSemiprimeAlg_of_isSimple hsimp, hnlnd⟩

end SemiprimeSimplicityNondegeneracy

/-! ### 2. Minimal ideals, minimal idempotents, Brauer's theorem, and `M₂(ℚ)` / `ℤ₃` examples -/

section MinimalIdempotents

section MinimalDefs

variable (K : Type*) {A : Type*} [Semiring K] [NonUnitalNonAssocSemiring A] [Module K A]

/-- A submodule `I` is a minimal two-sided ideal if it is nonzero, two-sided, and minimal among
nonzero two-sided ideals. -/
def IsMinimalIdeal (I : Submodule K A) : Prop :=
  I ≠ ⊥ ∧ NonAssocAlgebra.IsTwoSidedIdealSubmodule K I ∧
    ∀ J : Submodule K A, NonAssocAlgebra.IsTwoSidedIdealSubmodule K J → J ≠ ⊥ → J ≤ I → J = I

/-- A submodule `I` is a minimal left ideal if it is nonzero, a left ideal, and minimal among
nonzero left ideals. -/
def IsMinimalLeftIdeal (I : Submodule K A) : Prop :=
  I ≠ ⊥ ∧ NonAssocAlgebra.IsLeftIdealSubmodule K I ∧
    ∀ J : Submodule K A, NonAssocAlgebra.IsLeftIdealSubmodule K J → J ≠ ⊥ → J ≤ I → J = I

/-- An idempotent `e` (`e * e = e`) is minimal if `tidSpan K {e}` is a minimal two-sided ideal. -/
def IsMinimalIdempotent (e : A) : Prop := e * e = e ∧ IsMinimalIdeal K (tidSpan K {e})

/-- An element `a : A` is minimal if `tidSpan K {a}` is a minimal two-sided ideal. -/
def IsMinimalElement (a : A) : Prop := IsMinimalIdeal K (tidSpan K {a})

theorem isMinimalIdeal_def (I : Submodule K A) :
    IsMinimalIdeal K I = (I ≠ ⊥ ∧ NonAssocAlgebra.IsTwoSidedIdealSubmodule K I ∧
      ∀ J : Submodule K A, NonAssocAlgebra.IsTwoSidedIdealSubmodule K J →
        J ≠ ⊥ → J ≤ I → J = I) := by rfl
@[grind =] theorem isMinimalIdeal_iff (I : Submodule K A) :
    IsMinimalIdeal K I ↔ I ≠ ⊥ ∧ NonAssocAlgebra.IsTwoSidedIdealSubmodule K I ∧
      ∀ J : Submodule K A, NonAssocAlgebra.IsTwoSidedIdealSubmodule K J →
        J ≠ ⊥ → J ≤ I → J = I := Iff.rfl
theorem isMinimalLeftIdeal_def (I : Submodule K A) :
    IsMinimalLeftIdeal K I = (I ≠ ⊥ ∧ NonAssocAlgebra.IsLeftIdealSubmodule K I ∧
      ∀ J : Submodule K A, NonAssocAlgebra.IsLeftIdealSubmodule K J →
        J ≠ ⊥ → J ≤ I → J = I) := by rfl
@[grind =] theorem isMinimalLeftIdeal_iff (I : Submodule K A) :
    IsMinimalLeftIdeal K I ↔ I ≠ ⊥ ∧ NonAssocAlgebra.IsLeftIdealSubmodule K I ∧
      ∀ J : Submodule K A, NonAssocAlgebra.IsLeftIdealSubmodule K J →
        J ≠ ⊥ → J ≤ I → J = I := Iff.rfl
theorem isMinimalIdempotent_def (e : A) :
    IsMinimalIdempotent K e = (e * e = e ∧ IsMinimalIdeal K (tidSpan K {e})) := by rfl
@[grind =] theorem isMinimalIdempotent_iff (e : A) :
    IsMinimalIdempotent K e ↔ e * e = e ∧ IsMinimalIdeal K (tidSpan K {e}) := Iff.rfl
theorem isMinimalElement_def (a : A) :
    IsMinimalElement K a = IsMinimalIdeal K (tidSpan K {a}) := by rfl
@[simp, grind =] theorem isMinimalElement_iff (a : A) :
    IsMinimalElement K a ↔ IsMinimalIdeal K (tidSpan K {a}) := Iff.rfl

end MinimalDefs

section RingLeftIdealDefs

variable {R : Type*} [NonUnitalNonAssocRing R]

/-- An additive subgroup `I : AddSubgroup R` is a left ideal of the ring `R` if it absorbs left
multiplication by arbitrary elements of `R`. -/
def IsLeftIdealRing (I : AddSubgroup R) : Prop :=
  ∀ r : R, ∀ x ∈ I, r * x ∈ I

/-- An additive subgroup `I : AddSubgroup R` is a minimal left ideal of `R` if it is a nonzero
left ideal with no proper nonzero left ideals of `R` contained in `I`. -/
def IsMinimalLeftIdealRing (I : AddSubgroup R) : Prop :=
  I ≠ ⊥ ∧ IsLeftIdealRing I ∧ ∀ J : AddSubgroup R, IsLeftIdealRing J → J ≠ ⊥ → J ≤ I → J = I

theorem isLeftIdealRing_def (I : AddSubgroup R) :
    IsLeftIdealRing I = (∀ r : R, ∀ x ∈ I, r * x ∈ I) := by rfl
@[grind =] theorem isLeftIdealRing_iff (I : AddSubgroup R) :
    IsLeftIdealRing I ↔ ∀ r : R, ∀ x ∈ I, r * x ∈ I := Iff.rfl
theorem isMinimalLeftIdealRing_def (I : AddSubgroup R) :
    IsMinimalLeftIdealRing I = (I ≠ ⊥ ∧ IsLeftIdealRing I ∧
      ∀ J : AddSubgroup R, IsLeftIdealRing J → J ≠ ⊥ → J ≤ I → J = I) := by rfl
@[grind =] theorem isMinimalLeftIdealRing_iff (I : AddSubgroup R) :
    IsMinimalLeftIdealRing I ↔ I ≠ ⊥ ∧ IsLeftIdealRing I ∧
      ∀ J : AddSubgroup R, IsLeftIdealRing J → J ≠ ⊥ → J ≤ I → J = I := Iff.rfl

theorem isLeftIdealRing_iff_isLeftIdealSubmodule_int (I : AddSubgroup R) :
    IsLeftIdealRing I ↔ NonAssocAlgebra.IsLeftIdealSubmodule ℤ I.toIntSubmodule :=
  Iff.rfl

theorem isMinimalLeftIdealRing_iff_isMinimalLeftIdeal_int (I : AddSubgroup R) :
    IsMinimalLeftIdealRing I ↔ IsMinimalLeftIdeal ℤ I.toIntSubmodule := by
  let e : AddSubgroup R ≃o Submodule ℤ R := AddSubgroup.toIntSubmodule
  constructor
  · rintro ⟨hne, hl, hmin⟩
    refine ⟨fun hbot ↦ hne (e.injective (hbot.trans e.map_bot.symm)), hl, fun J hJl hJne hJI ↦ ?_⟩
    have hEq := hmin (e.symm J) hJl
      (fun hbot ↦ hJne (e.symm.injective (hbot.trans e.symm.map_bot.symm)))
      (e.symm_apply_le.mpr hJI)
    exact (e.apply_symm_apply J).symm.trans (congrArg e hEq)
  · rintro ⟨hne, hl, hmin⟩
    refine ⟨fun hbot ↦ hne (hbot ▸ e.map_bot), hl, fun J hJl hJne hJI ↦ ?_⟩
    have hEq := hmin (e J) hJl (fun hbot ↦ hJne (e.injective (hbot.trans e.map_bot.symm)))
      (e.map_rel_iff.mpr hJI)
    exact e.injective hEq

end RingLeftIdealDefs

section MinimalLemmas

variable {K A : Type*} [Semiring K] [NonUnitalNonAssocSemiring A] [Module K A]

@[simp] theorem tidSpan_singleton_zero : tidSpan K ({(0 : A)} : Set A) = ⊥ :=
  le_bot_iff.mp (tidSpan_le (NonAssocAlgebra.isTwoSidedIdealSubmodule_bot K)
    (Set.singleton_subset_iff.mpr (Submodule.zero_mem ⊥)))

theorem IsMinimalElement.ne_zero {a : A} (h : IsMinimalElement K a) : a ≠ 0 := by
  rintro rfl; exact h.1 tidSpan_singleton_zero

theorem IsMinimalIdempotent.ne_zero {e : A} (h : IsMinimalIdempotent K e) : e ≠ 0 :=
  IsMinimalElement.ne_zero h.2

theorem tidSpan_singleton_eq_of_isMinimalIdeal {I : Submodule K A} (hI : IsMinimalIdeal K I)
    {a : A} (haI : a ∈ I) (ha0 : a ≠ 0) : tidSpan K {a} = I :=
  hI.2.2 (tidSpan K {a}) (isTwoSidedIdealSubmodule_tidSpan {a})
    (fun hbot ↦ ha0 ((Submodule.mem_bot K).mp (hbot ▸ mem_tidSpan_of_mem (Set.mem_singleton a))))
    (tidSpan_le hI.2.1 (Set.singleton_subset_iff.mpr haI))

theorem isMinimalIdeal_top_iff_isSimple (hmul : NonAssocAlgebra.IsNonZeroMul A) :
    IsMinimalIdeal K (⊤ : Submodule K A) ↔ NonAssocAlgebra.IsSimple K A := by
  refine ⟨fun hmin ↦ ⟨hmul, fun J hJ ↦ ?_⟩, fun hS ↦ ⟨?_, ?_, fun J hJ hJne _ ↦ ?_⟩⟩
  · by_cases hbot : J = ⊥
    · exact Or.inl hbot
    · exact Or.inr (hmin.2.2 J hJ hbot le_top)
  · intro htop; obtain ⟨a, b, hab⟩ := hmul
    exact hab ((Submodule.mem_bot K).mp (htop ▸ (Submodule.mem_top : a * b ∈ ⊤)))
  · exact NonAssocAlgebra.isTwoSidedIdealSubmodule_top K
  · exact (hS.2 J hJ).resolve_left hJne

theorem isMinimalIdempotent_of_isSimple_of_isNonzeroIdempotent
    (hS : NonAssocAlgebra.IsSimple K A) {e : A} (he : NonAssocAlgebra.IsNonzeroIdempotent e) :
    IsMinimalIdempotent K e ∧ tidSpan K {e} = ⊤ := by
  have hminTop : IsMinimalIdeal K (⊤ : Submodule K A) :=
    (isMinimalIdeal_top_iff_isSimple hS.1).mpr hS
  have htid : tidSpan K {e} = ⊤ :=
    tidSpan_singleton_eq_of_isMinimalIdeal hminTop Submodule.mem_top he.1
  exact ⟨⟨he.2, htid ▸ hminTop⟩, htid⟩

end MinimalLemmas

section BrauerTheorem

/-- Brauer's theorem for semiprime associative `K`-algebras (`[CommRing K]`): every minimal
left ideal `I` is generated as a left ideal `I = R * e = lidSpan K {e}` by a nonzero idempotent
`e ∈ I`. -/
theorem exists_idempotent_of_isMinimalLeftIdeal {K R : Type*} [CommRing K] [NonUnitalRing R]
    [Module K R] [IsScalarTower K R R] [SMulCommClass K R R]
    (hsemi : IsSemiprimeAlg K R) {I : Submodule K R} (hI : IsMinimalLeftIdeal K I) :
    ∃ e ∈ I, e * e = e ∧ e ≠ 0 ∧ (I : Set R) = {z : R | ∃ r : R, z = r * e} ∧
      I = lidSpan K {e} := by
  have hIsq : NonAssocAlgebra.mulSubmodule K I I ≠ ⊥ := fun hbot ↦
    hI.1 (eq_bot_of_isLeftIdeal_mul_eq_bot hsemi hI.2.1 hbot)
  have hex : ∃ x ∈ I, ∃ a ∈ I, x * a ≠ 0 := by
    by_contra hall; push Not at hall
    exact hIsq (le_bot_iff.mp (NonAssocAlgebra.mulSubmodule_le_iff.mpr fun x hx y hy ↦
      (Submodule.mem_bot K).mpr (hall x hx y hy)))
  obtain ⟨x, hxI, a, haI, hxa⟩ := hex
  have ha0 : a ≠ 0 := fun ha ↦ hxa (by rw [ha, mul_zero])
  let Ia : Submodule K R :=
    { carrier := {z : R | ∃ y ∈ I, z = y * a}
      add_mem' := by rintro _ _ ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, rfl⟩
                     exact ⟨y₁ + y₂, I.add_mem hy₁ hy₂, (add_mul y₁ y₂ a).symm⟩
      zero_mem' := ⟨0, I.zero_mem, (zero_mul a).symm⟩
      smul_mem' := by rintro c _ ⟨y, hy, rfl⟩
                      exact ⟨c • y, I.smul_mem c hy, (smul_mul_assoc c y a).symm⟩ }
  have hIaLeft : NonAssocAlgebra.IsLeftIdealSubmodule K Ia := by
    rintro r _ ⟨y, hy, rfl⟩; exact ⟨r * y, hI.2.1 r y hy, (mul_assoc r y a).symm⟩
  have hIaLe : Ia ≤ I := by rintro _ ⟨y, hy, rfl⟩; exact hI.2.1 y a haI
  have hIaNe : Ia ≠ ⊥ := fun hbot ↦
    hxa ((Submodule.mem_bot K).mp (hbot ▸ (⟨x, hxI, rfl⟩ : x * a ∈ Ia)))
  have hIaEq : Ia = I := hI.2.2 Ia hIaLeft hIaNe hIaLe
  obtain ⟨e, heI, hea⟩ : ∃ e ∈ I, e * a = a := by
    rcases (hIaEq ▸ haI : a ∈ Ia) with ⟨e, heI, heEq⟩; exact ⟨e, heI, heEq.symm⟩
  let Kann : Submodule K R :=
    { carrier := {y : R | y ∈ I ∧ y * a = 0}
      add_mem' := fun ⟨hy₁, hy₁a⟩ ⟨hy₂, hy₂a⟩ ↦
        ⟨I.add_mem hy₁ hy₂, by rw [add_mul, hy₁a, hy₂a, add_zero]⟩
      zero_mem' := ⟨I.zero_mem, zero_mul a⟩
      smul_mem' := fun c _ ⟨hy, hya⟩ ↦ ⟨I.smul_mem c hy, by rw [smul_mul_assoc, hya, smul_zero]⟩ }
  have hKannLeft : NonAssocAlgebra.IsLeftIdealSubmodule K Kann := fun r _ ⟨hy, hya⟩ ↦
    ⟨hI.2.1 r _ hy, by rw [mul_assoc, hya, mul_zero]⟩
  have hKannBot : Kann = ⊥ := by
    by_contra hne
    exact ha0 (hea ▸ (hI.2.2 Kann hKannLeft hne (fun _ hy ↦ hy.1) ▸ heI : e ∈ Kann).2)
  have heeSub : e * e - e ∈ Kann :=
    ⟨I.sub_mem (hI.2.1 e e heI) heI, by rw [sub_mul, mul_assoc, hea, hea, sub_self]⟩
  have hee : e * e = e := sub_eq_zero.mp ((Submodule.mem_bot K).mp (hKannBot ▸ heeSub))
  have he0 : e ≠ 0 := fun h0 ↦ ha0 (by rw [← hea, h0, zero_mul])
  let Re : Submodule K R :=
    { carrier := {z : R | ∃ r : R, z = r * e}
      add_mem' := by rintro _ _ ⟨r₁, rfl⟩ ⟨r₂, rfl⟩; exact ⟨r₁ + r₂, (add_mul r₁ r₂ e).symm⟩
      zero_mem' := ⟨0, (zero_mul e).symm⟩
      smul_mem' := by rintro c _ ⟨r, rfl⟩; exact ⟨c • r, (smul_mul_assoc c r e).symm⟩ }
  have hReLeft : NonAssocAlgebra.IsLeftIdealSubmodule K Re := by
    rintro s _ ⟨r, rfl⟩; exact ⟨s * r, (mul_assoc s r e).symm⟩
  have hReLe : Re ≤ I := by rintro _ ⟨r, rfl⟩; exact hI.2.1 r e heI
  have hReNe : Re ≠ ⊥ := fun hbot ↦
    he0 ((Submodule.mem_bot K).mp (hbot ▸ (⟨e, hee.symm⟩ : e ∈ Re)))
  have hReEq : Re = I := hI.2.2 Re hReLeft hReNe hReLe
  have hILid : I = lidSpan K {e} := by
    refine le_antisymm (hReEq ▸ ?_) (lidSpan_le hI.2.1 (Set.singleton_subset_iff.mpr heI))
    rintro _ ⟨r, rfl⟩
    exact (isLeftIdealSubmodule_lidSpan {e}) r e (mem_lidSpan_of_mem (Set.mem_singleton e))
  exact ⟨e, heI, hee, he0, congrArg SetLike.coe hReEq.symm, hILid⟩

/-- Brauer's theorem (Theorem 43, repaired conclusion) directly under `IsSemiprimeRing` for
a `K`-algebra `R`. -/
theorem exists_idempotent_of_isMinimalLeftIdeal_of_isSemiprimeRing {K R : Type*} [CommRing K]
    [NonUnitalRing R] [Module K R] [IsScalarTower K R R] [SMulCommClass K R R]
    [IsSemiprimeRing R] {I : Submodule K R} (hI : IsMinimalLeftIdeal K I) :
    ∃ e ∈ I, e * e = e ∧ e ≠ 0 ∧ (I : Set R) = {z : R | ∃ r : R, z = r * e} ∧
      I = lidSpan K {e} :=
  exists_idempotent_of_isMinimalLeftIdeal isSemiprimeAlg_of_isSemiprimeRing hI

/-- Brauer's theorem (Theorem 43, repaired conclusion) for arbitrary semiprime associative
rings `[NonUnitalRing R] [IsSemiprimeRing R]` on `Submodule ℤ R` left ideals (without any base
field assumption). -/
theorem exists_idempotent_of_isMinimalLeftIdeal_int {R : Type*} [NonUnitalRing R]
    [IsSemiprimeRing R] {I : Submodule ℤ R} (hI : IsMinimalLeftIdeal ℤ I) :
    ∃ e ∈ I, e * e = e ∧ e ≠ 0 ∧ (I : Set R) = {z : R | ∃ r : R, z = r * e} ∧
      I = lidSpan ℤ {e} :=
  exists_idempotent_of_isMinimalLeftIdeal isSemiprimeAlg_of_isSemiprimeRing hI

/-- Brauer's theorem (Theorem 43, repaired conclusion) for arbitrary semiprime associative
rings `[NonUnitalRing R] [IsSemiprimeRing R]` on `AddSubgroup R` minimal left ideals. -/
theorem exists_idempotent_of_isMinimalLeftIdeal_ring {R : Type*} [NonUnitalRing R]
    [IsSemiprimeRing R] {I : AddSubgroup R} (hI : IsMinimalLeftIdealRing I) :
    ∃ e ∈ I, e * e = e ∧ e ≠ 0 ∧ (I : Set R) = {z : R | ∃ r : R, z = r * e} ∧
      I.toIntSubmodule = lidSpan ℤ {e} := by
  obtain ⟨e, heI, hesq, he0, hset, hlid⟩ :=
    exists_idempotent_of_isMinimalLeftIdeal_int
      ((isMinimalLeftIdealRing_iff_isMinimalLeftIdeal_int I).mp hI)
  exact ⟨e, heI, hesq, he0, hset, hlid⟩

end BrauerTheorem

section Matrix2Counterexample

/-- Matrix unit `E_{ij}` in `M₂(ℚ)`. -/
def mat2BasisUnit (i j : Fin 2) : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.of fun r c ↦ if r = i ∧ c = j then 1 else 0

@[simp] theorem mat2BasisUnit_apply (i j r c : Fin 2) :
    mat2BasisUnit i j r c = if r = i ∧ c = j then 1 else 0 := by rfl

private lemma matrix_mul_mat2BasisUnit (A : Matrix (Fin 2) (Fin 2) ℚ) (j i r c : Fin 2) :
    (A * mat2BasisUnit j i) r c = if c = i then A r j else 0 := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases j <;> fin_cases c <;> simp [mat2BasisUnit_apply]

/-- The minimal left ideal of `M₂(ℚ)` consisting of matrices with zero second column. -/
def mat2LeftColIdeal : Submodule ℚ (Matrix (Fin 2) (Fin 2) ℚ) where
  carrier := {M | ∀ i : Fin 2, M i 1 = 0}
  add_mem' {A B} hA hB i := by change A i 1 + B i 1 = 0; rw [hA i, hB i, add_zero]
  zero_mem' _ := rfl
  smul_mem' c {A} hA i := by change c * A i 1 = 0; rw [hA i, mul_zero]

@[simp] theorem mem_mat2LeftColIdeal_iff {M : Matrix (Fin 2) (Fin 2) ℚ} :
    M ∈ mat2LeftColIdeal ↔ ∀ i : Fin 2, M i 1 = 0 := Iff.rfl

theorem isSemiprimeAlg_matrix_fin2_rat : IsSemiprimeAlg ℚ (Matrix (Fin 2) (Fin 2) ℚ) := by
  intro J hJ hJsq; rw [← le_bot_iff]; intro A hA; rw [Submodule.mem_bot]; by_contra hAne
  have hex : ∃ i₀ j₀ : Fin 2, A i₀ j₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hAne (Matrix.ext fun i j ↦ hall i j)
  obtain ⟨i₀, j₀, hij⟩ := hex
  let B := A * mat2BasisUnit j₀ i₀
  have hBJ : B ∈ J := hJ.2 A hA (mat2BasisUnit j₀ i₀)
  have hBB : B * B = 0 :=
    (Submodule.mem_bot ℚ).mp (hJsq ▸ NonAssocAlgebra.mul_mem_mulSubmodule hBJ hBJ)
  have hentry := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ ↦ M i₀ i₀) hBB
  rw [Matrix.mul_apply, Finset.sum_eq_single i₀] at hentry
  · simp only [B, matrix_mul_mat2BasisUnit, ↓reduceIte, Matrix.zero_apply,
      mul_self_eq_zero] at hentry
    exact hij hentry
  · intro k _ hki; simp [B, matrix_mul_mat2BasisUnit, hki]
  · intro h; exact (h (Finset.mem_univ i₀)).elim

theorem isSemiprimeRing_matrix_fin2_rat : IsSemiprimeRing (Matrix (Fin 2) (Fin 2) ℚ) :=
  isSemiprimeRing_of_isSemiprimeAlg isSemiprimeAlg_matrix_fin2_rat

theorem isMinimalLeftIdeal_mat2LeftColIdeal : IsMinimalLeftIdeal ℚ mat2LeftColIdeal := by
  refine ⟨?_, ?_, ?_⟩
  · intro hbot
    have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ ↦ M 0 0)
      ((Submodule.mem_bot ℚ).mp (hbot ▸ show mat2BasisUnit 0 0 ∈ mat2LeftColIdeal from by
        intro i; fin_cases i <;> simp))
    simp at h0
  · intro A M hM i
    rw [Matrix.mul_apply, Fin.sum_univ_two, hM 0, hM 1, mul_zero, mul_zero, add_zero]
  · intro J hJ hJne _; refine le_antisymm ‹_› fun N hN ↦ ?_
    have hexM : ∃ M ∈ J, M ≠ 0 := by
      by_contra hall; push Not at hall
      exact hJne (le_bot_iff.mp fun M hM ↦ (Submodule.mem_bot ℚ).mpr (hall M hM))
    obtain ⟨M, hMJ, hMne⟩ := hexM
    have hMJ' : M ∈ mat2LeftColIdeal := ‹J ≤ mat2LeftColIdeal› hMJ
    have hex0 : ∃ i₀ : Fin 2, M i₀ 0 ≠ 0 := by
      by_contra hall; push Not at hall
      refine hMne (Matrix.ext fun i j ↦ ?_)
      fin_cases j
      · exact hall i
      · exact hMJ' i
    obtain ⟨i₀, hi₀⟩ := hex0
    let B : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun r c ↦ if c = i₀ then (M i₀ 0)⁻¹ * N r 0 else 0
    have hN_eq : N = B * M := Matrix.ext fun r c ↦ by
      have hc0 : (B * M) r 0 = N r 0 := by
        rw [Matrix.mul_apply, Finset.sum_eq_single i₀]
        · simp only [B, Matrix.of_apply, ↓reduceIte]
          rw [mul_assoc, mul_comm (N r 0), ← mul_assoc, inv_mul_cancel₀ hi₀, one_mul]
        · intro k _ hki; simp [B, hki]
        · intro h; exact (h (Finset.mem_univ i₀)).elim
      have hc1 : (B * M) r 1 = N r 1 := by
        rw [Matrix.mul_apply, Finset.sum_eq_single i₀]
        · simp only [B, Matrix.of_apply, ↓reduceIte, hMJ' i₀, mul_zero, hN r]
        · intro k _ hki; simp [B, hki]
        · intro h; exact (h (Finset.mem_univ i₀)).elim
      fin_cases c
      · exact hc0.symm
      · exact hc1.symm
    exact hN_eq ▸ hJ B M hMJ

theorem mat2LeftColIdeal_eq_lidSpan : mat2LeftColIdeal = lidSpan ℚ {mat2BasisUnit 0 0} := by
  refine le_antisymm (fun N hN ↦ ?_)
    (lidSpan_le isMinimalLeftIdeal_mat2LeftColIdeal.2.1
      (Set.singleton_subset_iff.mpr fun i ↦ by fin_cases i <;> simp))
  let B : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun r c ↦ if c = 0 then N r 0 else 0
  have hN_eq : N = B * mat2BasisUnit 0 0 := Matrix.ext fun r c ↦ by
    rw [matrix_mul_mat2BasisUnit]; fin_cases c
    · simp [B]
    · simp [B, mem_mat2LeftColIdeal_iff.mp hN r]
  exact hN_eq ▸ (isLeftIdealSubmodule_lidSpan {mat2BasisUnit 0 0}) B _
    (mem_lidSpan_of_mem (Set.mem_singleton _))

theorem tidSpan_mat2BasisUnit_zero_zero :
    tidSpan ℚ ({mat2BasisUnit 0 0} : Set (Matrix (Fin 2) (Fin 2) ℚ)) = ⊤ := by
  rw [eq_top_iff]; intro A _
  let T := tidSpan ℚ ({mat2BasisUnit 0 0} : Set (Matrix (Fin 2) (Fin 2) ℚ))
  have hT := isTwoSidedIdealSubmodule_tidSpan (K := ℚ)
    ({mat2BasisUnit 0 0} : Set (Matrix (Fin 2) (Fin 2) ℚ))
  have h00 : mat2BasisUnit 0 0 ∈ T := mem_tidSpan_of_mem (Set.mem_singleton _)
  have h11 : mat2BasisUnit 1 1 ∈ T := by
    have hmul : mat2BasisUnit 1 1 =
        (mat2BasisUnit 1 0 * mat2BasisUnit 0 0) * mat2BasisUnit 0 1 := Matrix.ext fun r c ↦ by
      rw [matrix_mul_mat2BasisUnit, Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases r <;> fin_cases c <;> simp [mat2BasisUnit_apply]
    exact hmul ▸ hT.2 _ (hT.1 _ _ h00) _
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℚ) ∈ T := by
    have hone : (1 : Matrix (Fin 2) (Fin 2) ℚ) = mat2BasisUnit 0 0 + mat2BasisUnit 1 1 :=
      Matrix.ext fun r c ↦ by fin_cases r <;> fin_cases c <;> simp [mat2BasisUnit_apply]
    rw [hone]; exact T.add_mem h00 h11
  simpa using hT.1 A 1 h1

/-- Counterexample witness for the `M₂(ℚ)` notation discrepancy: `mat2LeftColIdeal` is a minimal
left ideal of `M₂(ℚ)` generated as a left ideal by `E₀₀`, while `tidSpan ℚ {E₀₀} = ⊤ ≠ I`. -/
theorem matrix_fin2_rat_tidSpan_ne_leftIdeal :
    IsSemiprimeRing (Matrix (Fin 2) (Fin 2) ℚ) ∧
      IsSemiprimeAlg ℚ (Matrix (Fin 2) (Fin 2) ℚ) ∧
      IsMinimalLeftIdeal ℚ mat2LeftColIdeal ∧
      mat2BasisUnit 0 0 ∈ mat2LeftColIdeal ∧
      mat2BasisUnit 0 0 * mat2BasisUnit 0 0 = mat2BasisUnit 0 0 ∧ mat2BasisUnit 0 0 ≠ 0 ∧
      mat2LeftColIdeal = lidSpan ℚ {mat2BasisUnit 0 0} ∧
      tidSpan ℚ ({mat2BasisUnit 0 0} : Set (Matrix (Fin 2) (Fin 2) ℚ)) = ⊤ ∧
      tidSpan ℚ ({mat2BasisUnit 0 0} : Set (Matrix (Fin 2) (Fin 2) ℚ)) ≠ mat2LeftColIdeal := by
  have hne :
      tidSpan ℚ ({mat2BasisUnit 0 0} : Set (Matrix (Fin 2) (Fin 2) ℚ)) ≠ mat2LeftColIdeal := by
    rw [tidSpan_mat2BasisUnit_zero_zero]; intro htop
    have h1 := mem_mat2LeftColIdeal_iff.mp
      (htop ▸ (Submodule.mem_top : (1 : Matrix (Fin 2) (Fin 2) ℚ) ∈ ⊤)) 1
    simp at h1
  refine ⟨isSemiprimeRing_matrix_fin2_rat, isSemiprimeAlg_matrix_fin2_rat,
    isMinimalLeftIdeal_mat2LeftColIdeal, fun i ↦ by fin_cases i <;> simp, Matrix.ext fun r c ↦ ?_,
    fun h0 ↦ ?_, mat2LeftColIdeal_eq_lidSpan, tidSpan_mat2BasisUnit_zero_zero, hne⟩
  · rw [matrix_mul_mat2BasisUnit]; fin_cases r <;> fin_cases c <;> simp
  · have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ ↦ M 0 0) h0; simp at h00

private lemma isSemiprimeRing_prod {R₁ R₂ : Type*} [Ring R₁] [Ring R₂]
    [IsSemiprimeRing R₁] [IsSemiprimeRing R₂] : IsSemiprimeRing (R₁ × R₂) := by
  rw [isSemiprimeRing_iff_forall_mul_mul_eq_zero]
  intro a ha
  have h1 : a.1 = 0 := (isSemiprimeRing_iff_forall_mul_mul_eq_zero.mp ‹_›) a.1 fun r₁ ↦
    congrArg Prod.fst (ha (r₁, 0))
  have h2 : a.2 = 0 := (isSemiprimeRing_iff_forall_mul_mul_eq_zero.mp ‹_›) a.2 fun r₂ ↦
    congrArg Prod.snd (ha (0, r₂))
  exact Prod.ext h1 h2

/-- Non-field-algebra semiprime associative ring witness (`M₂(ℤ/2ℤ) × M₂(ℤ/3ℤ)`): Brauer's
ring-level theorem applies directly to minimal left ideals of mixed-characteristic rings. -/
theorem prod_matrix_fin2_zmod2_zmod3_brauer_witness :
    let R := Matrix (Fin 2) (Fin 2) (ZMod 2) × Matrix (Fin 2) (Fin 2) (ZMod 3)
    let I : AddSubgroup R :=
      { carrier := {p : R | (∀ i : Fin 2, p.1 i 1 = 0) ∧ p.2 = 0}
        add_mem' := fun {a b} ⟨ha1, ha2⟩ ⟨hb1, hb2⟩ ↦
          ⟨fun i ↦ by change a.1 i 1 + b.1 i 1 = 0; rw [ha1 i, hb1 i, add_zero],
           by change a.2 + b.2 = 0; rw [ha2, hb2, add_zero]⟩
        zero_mem' := ⟨fun _ ↦ rfl, rfl⟩
        neg_mem' := fun {a} ⟨ha1, ha2⟩ ↦
          ⟨fun i ↦ by change -a.1 i 1 = 0; rw [ha1 i, neg_zero],
           by change -a.2 = 0; rw [ha2, neg_zero]⟩ }
    IsSemiprimeRing R ∧ IsMinimalLeftIdealRing I ∧
      ∃ e ∈ I, e * e = e ∧ e ≠ 0 ∧ (I : Set R) = {z : R | ∃ r : R, z = r * e} := by
  intro R I
  have hsemi1 : IsSemiprimeRing (Matrix (Fin 2) (Fin 2) (ZMod 2)) :=
    matrix_isSemiprimeRing_iff.mpr inferInstance
  have hsemi2 : IsSemiprimeRing (Matrix (Fin 2) (Fin 2) (ZMod 3)) :=
    matrix_isSemiprimeRing_iff.mpr inferInstance
  have hsemi : IsSemiprimeRing R := isSemiprimeRing_prod
  have hI : IsMinimalLeftIdealRing I := by
    refine ⟨?_, ?_, ?_⟩
    · intro hbot
      let u : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
        Matrix.of fun r c ↦ if r = 0 ∧ c = 0 then 1 else 0
      have hu : (u, (0 : Matrix (Fin 2) (Fin 2) (ZMod 3))) ∈ I :=
        ⟨fun i ↦ by fin_cases i <;> simp [u], rfl⟩
      rw [hbot, AddSubgroup.mem_bot] at hu
      have h00 := congrArg (fun p : R ↦ p.1 0 0) hu
      simp [u] at h00
    · intro r x hx
      refine ⟨fun i ↦ ?_, by change r.2 * x.2 = 0; rw [hx.2, mul_zero]⟩
      change (r.1 * x.1) i 1 = 0
      rw [Matrix.mul_apply, Fin.sum_univ_two, hx.1 0, hx.1 1, mul_zero, mul_zero, add_zero]
    · intro J hJl hJne hJI
      refine le_antisymm hJI fun p hp ↦ ?_
      have hex : ∃ q ∈ J, q ≠ 0 := by
        by_contra hall; push Not at hall
        exact hJne (le_bot_iff.mp fun q hq ↦ (AddSubgroup.mem_bot).mpr (hall q hq))
      obtain ⟨q, hqJ, hq0⟩ := hex
      have hqI : q ∈ I := hJI hqJ
      have hex0 : ∃ i₀ : Fin 2, q.1 i₀ 0 ≠ 0 := by
        by_contra hall; push Not at hall
        apply hq0; apply Prod.ext _ hqI.2
        ext i j; fin_cases j
        · exact hall i
        · exact hqI.1 i
      obtain ⟨i₀, hi₀⟩ := hex0
      have hi₀1 : q.1 i₀ 0 = 1 := by
        have h : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
        exact h _ hi₀
      let B : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
        Matrix.of fun r c ↦ if c = i₀ then p.1 r 0 else 0
      have hp_eq : p = (B, 0) * q := by
        apply Prod.ext _ (by change p.2 = 0 * q.2; rw [hp.2, zero_mul])
        ext r c; fin_cases c
        · rw [Prod.fst_mul, Matrix.mul_apply, Finset.sum_eq_single i₀]
          · simp [B, hi₀1]
          · intro k _ hki; simp [B, hki]
          · intro h; exact (h (Finset.mem_univ i₀)).elim
        · rw [Prod.fst_mul, Matrix.mul_apply, Finset.sum_eq_single i₀]
          · simp [B, hqI.1 i₀, hp.1 r]
          · intro k _ hki; simp [B, hki]
          · intro h; exact (h (Finset.mem_univ i₀)).elim
      exact hp_eq ▸ hJl (B, 0) q hqJ
  obtain ⟨e, heI, hesq, he0, hset, _⟩ := exists_idempotent_of_isMinimalLeftIdeal_ring hI
  exact ⟨hsemi, hI, e, heI, hesq, he0, hset⟩

end Matrix2Counterexample

section ZMod3Example

/-- Structure matrix `[[1, 2], [1, 1]]` over `ℤ₃` for the simple left-nondegenerate evolution
algebra having no nonzero idempotent. -/
def exaMatrix : Matrix (Fin 2) (Fin 2) (ZMod 3) :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 2 else 1

@[simp] theorem exaMatrix_apply (i j : Fin 2) :
    exaMatrix i j = if i = 0 ∧ j = 1 then 2 else 1 := by rfl

theorem isSimple_ofMatrix_exaMatrix :
    NonAssocAlgebra.IsSimple (ZMod 3) (EvolutionAlgebra.OfMatrix exaMatrix) := by
  refine (EvolutionAlgebra.isSimple_ofMatrix_iff exaMatrix).mpr ⟨inferInstance, ?_, ?_⟩
  · rw [Matrix.det_fin_two]; decide
  · intro i j; refine Relation.ReflTransGen.single ?_
    rw [EvolutionAlgebra.matrixDigraph_adj]
    fin_cases i <;> fin_cases j <;> decide

theorem isLeftNondegenerate_ofMatrix_exaMatrix :
    IsLeftNondegenerate (EvolutionAlgebra.OfMatrix exaMatrix) := by
  intro x hx
  have h0 := hx (EvolutionAlgebra.stdBasis exaMatrix 0)
  have h1 := hx (EvolutionAlgebra.stdBasis exaMatrix 1)
  have h00 := congrFun h0 0; have h01 := congrFun h0 1
  have h10 := congrFun h1 0; have h11 := congrFun h1 1
  simp only [EvolutionAlgebra.ofMatrix_mul_apply, Fin.sum_univ_two, EvolutionAlgebra.stdBasis_apply,
    exaMatrix_apply, EvolutionAlgebra.ofMatrix_zero_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq,
    one_mul, zero_mul, mul_zero, add_zero, zero_add] at h00 h01 h10 h11
  have hclaim : ∀ a b : ZMod 3,
      a * a + b * (2 * a) = 0 → 2 * (a * a) + b * (2 * a) = 0 →
      a * b + b * b = 0 → 2 * (a * b) + b * b = 0 → a = 0 ∧ b = 0 := by decide
  obtain ⟨hx0, hx1⟩ := hclaim (x 0) (x 1) (by simpa using h00) (by simpa using h01)
    (by simpa using h10) (by simpa using h11)
  funext j; fin_cases j <;> assumption

theorem eq_zero_of_mul_self_ofMatrix_exaMatrix :
    ∀ u : EvolutionAlgebra.OfMatrix exaMatrix, u * u = u → u = 0 := by
  intro u hu
  have hu0 := congrFun hu 0
  have hu1 := congrFun hu 1
  simp only [EvolutionAlgebra.ofMatrix_mul_apply, Fin.sum_univ_two, exaMatrix_apply] at hu0 hu1
  have hclaim : ∀ a b : ZMod 3,
      a * a + b * b = a → 2 * (a * a) + b * b = b → a = 0 ∧ b = 0 := by decide
  obtain ⟨h0, h1⟩ := hclaim (u 0) (u 1) (by simpa using hu0) (by simpa using hu1)
  funext j; fin_cases j <;> assumption

theorem not_exists_isMinimalIdempotent_ofMatrix_exaMatrix :
    ¬ ∃ e : EvolutionAlgebra.OfMatrix exaMatrix, IsMinimalIdempotent (ZMod 3) e := by
  rintro ⟨e, he⟩
  exact he.ne_zero (eq_zero_of_mul_self_ofMatrix_exaMatrix e he.1)

end ZMod3Example

end MinimalIdempotents

end Papers.arxiv_2505_01444
