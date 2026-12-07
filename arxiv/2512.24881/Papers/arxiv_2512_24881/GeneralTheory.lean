module

/- Source paper attribution (adapted work):
   Adapted from: Mykola Khrypchenko, "Totally compatible structures on the
   radical of an incidence algebra", arXiv:2512.24881 (v4),
   https://arxiv.org/abs/2512.24881 (JoNAS 1(1), 2026, jonas:17219,
   DOI: 10.46298/jonas.17219). Copyright (c) 2026 Mykola Khrypchenko, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4
   formalization adapted from the source paper; no endorsement by the original
   author or licensor is implied.
-/

public import PaperLib.Algebra.NonAssoc.Compatible

/-!
# General Theory of Compatible, Matching, and Proper Structures

Paper-level recall of the coordinate-free theory of $\sigma$-matching, interchangeable, totally
compatible, mutually annihilating, centroid-determined, annihilator-valued, and proper totally
compatible bilinear structures from `PaperLib.Algebra.NonAssoc.Compatible`, accompanied by
explicit field-level counterexamples and witnesses:

1. **Matching compatibilities, interchangeability, and mutations** (Introduction, Subsection 1.1):
   linearized compatibility of associative sums (`isAssociative_add_iff_isCompatibleAssoc`,
   `isAssociative_smul_add_smul_of_isCompatibleAssoc`), compatibility of $\sigma$-matching products
   (`isCompatibleAssoc_of_isSigmaMatching`), total compatibility via $\sigma$-matching and
   interchangeability, the four-dimensional interchangeable-yet-incompatible witness over fields
   with $2 \neq 0$ (`exists_isInterchangeable_associative_not_isCompatibleAssoc`), mutations
   $a \cdot_x b = a \cdot x \cdot b$, and central-mutation classification on unital associative
   algebras.
2. **Isomorphism and anti-isomorphism transport** (Subsection 1.2):
   isomorphic and anti-isomorphic pushed-forward structures (`areIsomorphicStructures_mapBilin`,
   `areAntiIsomorphicStructures_antiMapBilin`) and invariance of $\sigma$-matching,
   interchangeable, and totally compatible structures under algebra automorphisms and
   anti-automorphisms.
3. **Finite linear combinations and additive criteria** (Section 2):
   closure of interchangeability, $\sigma$-matching, and total compatibility under finite linear
   combinations, the field-level counterexample over $K \times K$ for distinct-index pairwise
   compatible families (`exists_pairwise_totallyCompatible_linComb_not_compatible`), additive
   associativity criteria, and total compatibility of mutually annihilating products
   (`isTotallyCompatible_of_areMutuallyAnnihilating`).
4. **Centroid-determined, annihilator-valued, and proper structures** (Section 3, Remark 4.2,
   Lemma 5.7): centroid products $*_\varphi$, annihilator-valued bilinear maps and structures,
   concrete non-associative annihilator-valued witness on the null algebra $K \times K$
   (`exists_isAnnihilatorValuedBilin_not_isAssociative`), subspace-complement parameterization,
   mutual annihilation with centroid products, unital and null algebra criteria
   (`annihilator_eq_top_of_squareSubmodule_eq_bot`,
   `isAnnihilatorValuedStructure_of_squareSubmodule_eq_bot`), isomorphism and anti-isomorphism
   closure of properness, annihilator-valued centroid maps, and zero products under
   interchangeability.
-/

public section

namespace Papers.arxiv_2512_24881

open Finset

universe u

/-! ### 1. Core Definitions -/

/-- Linearized associative compatibility
`(a ·₁ b) ·₂ c + (a ·₂ b) ·₁ c = a ·₁ (b ·₂ c) + a ·₂ (b ·₁ c)` for `μ₁, μ₂`. -/
abbrev IsCompatibleAssoc {R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]
    (μ₁ μ₂ : V →ₗ[R] V →ₗ[R] V) : Prop :=
  LinearMap.IsCompatibleAssoc μ₁ μ₂

/-- Two `R`-bilinear multiplications `μ₁, μ₂` are `σ`-matching (`σ : Equiv.Perm (Fin 2)`). -/
abbrev IsSigmaMatching {R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]
    (σ : Equiv.Perm (Fin 2)) (μ₁ μ₂ : V →ₗ[R] V →ₗ[R] V) : Prop :=
  LinearMap.IsSigmaMatching σ μ₁ μ₂

/-- Two `R`-bilinear multiplications `μ₁, μ₂` are interchangeable. -/
abbrev IsInterchangeable {R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]
    (μ₁ μ₂ : V →ₗ[R] V →ₗ[R] V) : Prop :=
  LinearMap.IsInterchangeable μ₁ μ₂

/-- Two `R`-bilinear multiplications `μ₁, μ₂` are totally compatible. -/
abbrev IsTotallyCompatible {R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]
    (μ₁ μ₂ : V →ₗ[R] V →ₗ[R] V) : Prop :=
  LinearMap.IsTotallyCompatible μ₁ μ₂

/-- Two `R`-bilinear multiplications `μ₁, μ₂` are mutually annihilating. -/
abbrev AreMutuallyAnnihilating {R V : Type*} [CommSemiring R] [AddCommMonoid V]
    [Module R V] (μ₁ μ₂ : V →ₗ[R] V →ₗ[R] V) : Prop :=
  LinearMap.AreMutuallyAnnihilating μ₁ μ₂

/-- An associative `R`-bilinear product `star` on `(A, ·)` that is `σ`-matching with `·`. -/
abbrev IsSigmaMatchingStructure (R : Type*) {A : Type*} [CommRing R] [NonUnitalRing A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    (σ : Equiv.Perm (Fin 2)) (star : A →ₗ[R] A →ₗ[R] A) : Prop :=
  NonAssocAlgebra.IsSigmaMatchingStructure R σ star

/-- An associative `R`-bilinear product `star` on `(A, ·)` interchangeable with `·`. -/
abbrev IsInterchangeableStructure (R : Type*) {A : Type*} [CommRing R] [NonUnitalRing A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] (star : A →ₗ[R] A →ₗ[R] A) : Prop :=
  NonAssocAlgebra.IsInterchangeableStructure R star

/-- An associative `R`-bilinear product `star` on `(A, ·)` totally compatible with `·`. -/
abbrev IsTotallyCompatibleStructure (R : Type*) {A : Type*} [CommRing R]
    [NonUnitalRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    (star : A →ₗ[R] A →ₗ[R] A) : Prop :=
  NonAssocAlgebra.IsTotallyCompatibleStructure R star

/-- The `x`-mutation product `a ·_x b = (a * x) * b` on a non-associative `R`-algebra `A`. -/
abbrev mutationMul (R : Type*) {A : Type*} [CommSemiring R]
    [NonUnitalNonAssocSemiring A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    (x : A) : A →ₗ[R] A →ₗ[R] A :=
  NonAssocAlgebra.mutationMul R x

/-- An `R`-linear equivalence `ϕ : A ≃ₗ[R] B` is an anti-isomorphism if
`ϕ (a * b) = ϕ b * ϕ a`. -/
abbrev IsAntiAut (R : Type*) [CommSemiring R] {A B : Type*}
    [NonUnitalNonAssocSemiring A] [NonUnitalNonAssocSemiring B] [Module R A] [Module R B]
    (ϕ : A ≃ₗ[R] B) : Prop :=
  NonAssocAlgebra.IsAntiAut R ϕ

/-- Pushforward `(a, b) ↦ ϕ (star (ϕ.symm a) (ϕ.symm b))` of a bilinear product along `ϕ`. -/
abbrev mapBilin {R A B : Type*} [CommSemiring R] [AddCommMonoid A] [AddCommMonoid B]
    [Module R A] [Module R B] (ϕ : A ≃ₗ[R] B) (star : A →ₗ[R] A →ₗ[R] A) :
    B →ₗ[R] B →ₗ[R] B :=
  NonAssocAlgebra.mapBilin ϕ star

/-- Opposite pushforward `(a, b) ↦ ϕ (star (ϕ.symm b) (ϕ.symm a))` along `ϕ : A ≃ₗ[R] B`. -/
abbrev antiMapBilin {R A B : Type*} [CommSemiring R] [AddCommMonoid A] [AddCommMonoid B]
    [Module R A] [Module R B] (ϕ : A ≃ₗ[R] B) (star : A →ₗ[R] A →ₗ[R] A) :
    B →ₗ[R] B →ₗ[R] B :=
  NonAssocAlgebra.antiMapBilin ϕ star

/-- Two bilinear structures `star₁, star₂` on `(A, ·)` are isomorphic via `ϕ : A ≃ₙₐ[R] A`. -/
abbrev AreIsomorphicStructures (R : Type*) {A : Type*} [CommSemiring R]
    [NonUnitalNonAssocSemiring A] [Module R A] (star₁ star₂ : A →ₗ[R] A →ₗ[R] A) : Prop :=
  NonAssocAlgebra.AreIsomorphicStructures R star₁ star₂

/-- Two bilinear structures `star₁, star₂` on `(A, ·)` are anti-isomorphic via an
`IsAntiAut`. -/
abbrev AreAntiIsomorphicStructures (R : Type*) {A : Type*} [CommSemiring R]
    [NonUnitalNonAssocSemiring A] [Module R A] (star₁ star₂ : A →ₗ[R] A →ₗ[R] A) : Prop :=
  NonAssocAlgebra.AreAntiIsomorphicStructures R star₁ star₂

/-- The `R`-bilinear multiplication `a *_{φ} b = φ (a * b)` determined by `φ : A →ₗ[R] A`. -/
abbrev centroidMul (R : Type*) {A : Type*} [CommSemiring R]
    [NonUnitalNonAssocSemiring A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    (φ : A →ₗ[R] A) : A →ₗ[R] A →ₗ[R] A :=
  NonAssocAlgebra.centroidMul R φ

/-- An `R`-bilinear product `bl` on `(A, ·)` mutually annihilating with `LinearMap.mul R A`. -/
abbrev IsAnnihilatorValuedBilin (R : Type*) {A : Type*} [CommSemiring R]
    [NonUnitalNonAssocSemiring A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    (bl : A →ₗ[R] A →ₗ[R] A) : Prop :=
  NonAssocAlgebra.IsAnnihilatorValuedBilin R bl

/-- An associative annihilator-valued bilinear product on an associative `R`-algebra `(A, ·)`. -/
abbrev IsAnnihilatorValuedStructure (R : Type*) {A : Type*} [CommRing R]
    [NonUnitalRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    (bl : A →ₗ[R] A →ₗ[R] A) : Prop :=
  NonAssocAlgebra.IsAnnihilatorValuedStructure R bl

/-- A bilinear product `star` on `(A, ·)` of the form `centroidMul R φ + bl` with
`IsCentroidMap φ` and `IsAnnihilatorValuedStructure R bl`. -/
abbrev IsProperTotallyCompatibleStructure (R : Type*) {A : Type*} [CommRing R]
    [NonUnitalRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    (star : A →ₗ[R] A →ₗ[R] A) : Prop :=
  NonAssocAlgebra.IsProperTotallyCompatibleStructure R star

/-- An `R`-linear endomorphism `φ : A →ₗ[R] A` with `range φ ≤ annihilator R A` and
`squareSubmodule R A ≤ ker φ`. -/
abbrev IsAnnihilatorValuedMap (R : Type*) {A : Type*} [CommSemiring R]
    [NonUnitalNonAssocSemiring A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    (φ : A →ₗ[R] A) : Prop :=
  NonAssocAlgebra.IsAnnihilatorValuedMap R φ

/-! ### 2. Matching Compatibilities, Interchangeability, and Mutations -/

section BilinCompatibility
variable {R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]
  {μ₁ μ₂ : V →ₗ[R] V →ₗ[R] V}

/-- Total compatibility holds iff `σ`-matching holds for all `σ : Equiv.Perm (Fin 2)`. -/
theorem isTotallyCompatible_iff_forall_isSigmaMatching :
    IsTotallyCompatible μ₁ μ₂ ↔ ∀ σ : Equiv.Perm (Fin 2), IsSigmaMatching σ μ₁ μ₂ :=
  LinearMap.isTotallyCompatible_iff_forall_isSigmaMatching

/-- Total compatibility holds iff interchangeability and some `σ`-matching hold. -/
theorem isTotallyCompatible_iff_isInterchangeable_and_exists_isSigmaMatching :
    IsTotallyCompatible μ₁ μ₂ ↔
      IsInterchangeable μ₁ μ₂ ∧ ∃ σ : Equiv.Perm (Fin 2), IsSigmaMatching σ μ₁ μ₂ :=
  LinearMap.isTotallyCompatible_iff_isInterchangeable_and_exists_isSigmaMatching

/-- Every `σ`-matching pair of bilinear multiplications satisfies `IsCompatibleAssoc`. -/
theorem isCompatibleAssoc_of_isSigmaMatching {σ : Equiv.Perm (Fin 2)}
    (h : IsSigmaMatching σ μ₁ μ₂) : IsCompatibleAssoc μ₁ μ₂ :=
  h.isCompatibleAssoc

/-- Every pair of mutually annihilating bilinear multiplications is totally compatible. -/
theorem isTotallyCompatible_of_areMutuallyAnnihilating
    (h : AreMutuallyAnnihilating μ₁ μ₂) : IsTotallyCompatible μ₁ μ₂ :=
  h.isTotallyCompatible

end BilinCompatibility

section BilinCompatibilityRing
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  {μ₁ μ₂ : V →ₗ[R] V →ₗ[R] V}

/-- Two associative `R`-bilinear products have an associative sum iff they satisfy
`IsCompatibleAssoc`. -/
theorem isAssociative_add_iff_isCompatibleAssoc
    (h₁ : LinearMap.IsAssociative μ₁) (h₂ : LinearMap.IsAssociative μ₂) :
    LinearMap.IsAssociative (μ₁ + μ₂) ↔ IsCompatibleAssoc μ₁ μ₂ :=
  LinearMap.isAssociative_add_iff_isCompatibleAssoc h₁ h₂

/-- Any `R`-linear combination of two `IsCompatibleAssoc` associative `R`-bilinear products is
associative. -/
theorem isAssociative_smul_add_smul_of_isCompatibleAssoc
    (h₁ : LinearMap.IsAssociative μ₁) (h₂ : LinearMap.IsAssociative μ₂)
    (h₁₂ : IsCompatibleAssoc μ₁ μ₂) (α β : R) :
    LinearMap.IsAssociative (α • μ₁ + β • μ₂) :=
  LinearMap.isAssociative_smul_add_smul_of_isCompatibleAssoc h₁ h₂ h₁₂ α β

end BilinCompatibilityRing

/-- Over any field $K$ with $2 \neq 0$, there exist associative $K$-bilinear products on
$K \times K \times K \times K$ that are interchangeable yet fail `IsCompatibleAssoc`. -/
theorem exists_isInterchangeable_associative_not_isCompatibleAssoc
    (K : Type u) [Field K] (h2 : (2 : K) ≠ 0) :
    ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module K V) (μ₁ μ₂ : V →ₗ[K] V →ₗ[K] V),
      LinearMap.IsAssociative μ₁ ∧ LinearMap.IsAssociative μ₂ ∧
        IsInterchangeable μ₁ μ₂ ∧ ¬ IsCompatibleAssoc μ₁ μ₂ :=
  ⟨K × K × K × K, inferInstance, inferInstance,
    LinearMap.interchangeableNonCompatMul₁ K, LinearMap.interchangeableNonCompatMul₂ K,
    LinearMap.interchangeableNonCompatMul_properties h2⟩

/-- `LinearMap.mul R A` is a totally compatible structure on `(A, ·)`. -/
theorem isTotallyCompatibleStructure_mul
    (R A : Type*) [CommRing R] [NonUnitalRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] :
    IsTotallyCompatibleStructure R (LinearMap.mul R A) :=
  NonAssocAlgebra.isTotallyCompatibleStructure_mul R A

/-- Every mutation `mutationMul R x` on an associative `R`-algebra is a `1`-matching structure. -/
theorem isSigmaMatchingStructure_one_mutationMul
    (R : Type*) {A : Type*} [CommRing R] [NonUnitalRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] (x : A) :
    IsSigmaMatchingStructure R 1 (mutationMul R x) :=
  NonAssocAlgebra.isSigmaMatchingStructure_one_mutationMul R x

/-- Every mutation by `x ∈ NonAssocRing.commCenter R A` is a totally compatible structure. -/
theorem isTotallyCompatibleStructure_mutationMul_of_mem_commCenter
    {R A : Type*} [CommRing R] [NonUnitalRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A]
    {x : A} (hx : x ∈ NonAssocRing.commCenter R A) :
    IsTotallyCompatibleStructure R (mutationMul R x) :=
  NonAssocAlgebra.isTotallyCompatibleStructure_mutationMul_of_mem_commCenter hx

section UnitalAlgebra
variable {R A : Type*} [CommRing R] [Ring A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A] {star : A →ₗ[R] A →ₗ[R] A}

/-- On a unital associative `R`-algebra, `1`-matching structures are mutations `mutationMul R x`. -/
theorem isSigmaMatchingStructure_one_iff_exists_mutationMul :
    IsSigmaMatchingStructure R 1 star ↔ ∃ x : A, star = mutationMul R x :=
  NonAssocAlgebra.isSigmaMatchingStructure_one_iff_exists_mutationMul

/-- On a unital associative `R`-algebra, every `(swap 0 1)`-matching map is a central mutation and
totally compatible structure. -/
theorem eq_mutationMul_and_mem_commCenter_of_swap
    (h : IsSigmaMatching (Equiv.swap 0 1) (LinearMap.mul R A) star) :
    star = mutationMul R (star 1 1) ∧
      star 1 1 ∈ NonAssocRing.commCenter R A ∧ IsTotallyCompatibleStructure R star :=
  NonAssocAlgebra.eq_mutationMul_and_mem_commCenter_of_swap h

/-- On a unital associative `R`-algebra, every interchangeable map is a central mutation and
totally compatible structure. -/
theorem eq_mutationMul_and_mem_commCenter_of_isInterchangeable
    (h : IsInterchangeable (LinearMap.mul R A) star) :
    star = mutationMul R (star 1 1) ∧
      star 1 1 ∈ NonAssocRing.commCenter R A ∧ IsTotallyCompatibleStructure R star :=
  NonAssocAlgebra.eq_mutationMul_and_mem_commCenter_of_isInterchangeable h

/-- On a unital associative `R`-algebra, totally compatible structures are central mutations. -/
theorem isTotallyCompatibleStructure_iff_exists_mutationMul_mem_commCenter :
    IsTotallyCompatibleStructure R star ↔
      ∃ x ∈ NonAssocRing.commCenter R A, star = mutationMul R x :=
  NonAssocAlgebra.isTotallyCompatibleStructure_iff_exists_mutationMul_mem_commCenter

/-- On any unital associative `R`-algebra `A`, every totally compatible structure is proper. -/
theorem isProperTotallyCompatibleStructure_of_unital
    (h : IsTotallyCompatibleStructure R star) :
    IsProperTotallyCompatibleStructure R star :=
  NonAssocAlgebra.isProperTotallyCompatibleStructure_of_unital h

end UnitalAlgebra

/-! ### 3. Isomorphism and Anti-Isomorphism Transport -/

section Transport
variable {R A B : Type*} [CommRing R] [NonUnitalRing A] [NonUnitalRing B]
  [Module R A] [Module R B] [IsScalarTower R A A] [SMulCommClass R A A]
  [IsScalarTower R B B] [SMulCommClass R B B]
  {σ : Equiv.Perm (Fin 2)} {star : A →ₗ[R] A →ₗ[R] A}

/-- Transport of a `σ`-matching structure along `e : A ≃ₙₐ[R] B`. -/
theorem isSigmaMatchingStructure_mapBilin
    (e : A ≃ₙₐ[R] B) (h : IsSigmaMatchingStructure R σ star) :
    IsSigmaMatchingStructure R σ (mapBilin (NonAssocAlgebra.toLinearEquiv e) star) :=
  h.mapBilin e

/-- Transport of a `σ`-matching structure along an anti-isomorphism `ϕ : A ≃ₗ[R] B`. -/
theorem isSigmaMatchingStructure_antiMapBilin
    {ϕ : A ≃ₗ[R] B} (hϕ : IsAntiAut R ϕ) (h : IsSigmaMatchingStructure R σ star) :
    IsSigmaMatchingStructure R σ (antiMapBilin ϕ star) :=
  h.antiMapBilin hϕ

/-- Transport of an interchangeable structure along `e : A ≃ₙₐ[R] B`. -/
theorem isInterchangeableStructure_mapBilin
    (e : A ≃ₙₐ[R] B) (h : IsInterchangeableStructure R star) :
    IsInterchangeableStructure R (mapBilin (NonAssocAlgebra.toLinearEquiv e) star) :=
  h.mapBilin e

/-- Transport of an interchangeable structure along an anti-isomorphism `ϕ : A ≃ₗ[R] B`. -/
theorem isInterchangeableStructure_antiMapBilin
    {ϕ : A ≃ₗ[R] B} (hϕ : IsAntiAut R ϕ) (h : IsInterchangeableStructure R star) :
    IsInterchangeableStructure R (antiMapBilin ϕ star) :=
  h.antiMapBilin hϕ

/-- Transport of a totally compatible structure along `e : A ≃ₙₐ[R] B`. -/
theorem isTotallyCompatibleStructure_mapBilin
    (e : A ≃ₙₐ[R] B) (h : IsTotallyCompatibleStructure R star) :
    IsTotallyCompatibleStructure R (mapBilin (NonAssocAlgebra.toLinearEquiv e) star) :=
  h.mapBilin e

/-- Transport of a totally compatible structure along an anti-isomorphism `ϕ : A ≃ₗ[R] B`. -/
theorem isTotallyCompatibleStructure_antiMapBilin
    {ϕ : A ≃ₗ[R] B} (hϕ : IsAntiAut R ϕ) (h : IsTotallyCompatibleStructure R star) :
    IsTotallyCompatibleStructure R (antiMapBilin ϕ star) :=
  h.antiMapBilin hϕ

end Transport

section TransportStructures
variable {R A : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]

/-- For any automorphism `ϕ : A ≃ₙₐ[R] A`, the pushforward `mapBilin` yields a structure
isomorphic to `star`. -/
theorem areIsomorphicStructures_mapBilin
    (ϕ : A ≃ₙₐ[R] A) (star : A →ₗ[R] A →ₗ[R] A) :
    AreIsomorphicStructures R star (mapBilin (NonAssocAlgebra.toLinearEquiv ϕ) star) :=
  NonAssocAlgebra.areIsomorphicStructures_mapBilin R ϕ star

/-- For any anti-automorphism `ϕ : A ≃ₗ[R] A`, the opposite pushforward `antiMapBilin` yields
a structure anti-isomorphic to `star`. -/
theorem areAntiIsomorphicStructures_antiMapBilin
    {ϕ : A ≃ₗ[R] A} (hϕ : IsAntiAut R ϕ) (star : A →ₗ[R] A →ₗ[R] A) :
    AreAntiIsomorphicStructures R star (antiMapBilin ϕ star) :=
  NonAssocAlgebra.areAntiIsomorphicStructures_antiMapBilin R hϕ star

end TransportStructures

/-! ### 4. Finite Linear Combinations and Additive Criteria -/

section FiniteSumsSemiring
variable {ι R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]
  (s₁ s₂ : Finset ι) (α β : ι → R) (μ : ι → V →ₗ[R] V →ₗ[R] V)

/-- Any two finite linear combinations of a `Pairwise`-interchangeable family are
interchangeable. -/
theorem isInterchangeable_sum_of_pairwise
    (h : Pairwise fun i j ↦ IsInterchangeable (μ i) (μ j)) :
    IsInterchangeable (∑ i ∈ s₁, α i • μ i) (∑ j ∈ s₂, β j • μ j) :=
  LinearMap.isInterchangeable_sum_of_pairwise s₁ s₂ α β μ h

/-- Finite linear combinations of bilinear multiplications that are `σ`-matching on all index
pairs `(i, j) ∈ s₁ ×ˢ s₂` are `σ`-matching. -/
theorem isSigmaMatching_sum_of_forall {σ : Equiv.Perm (Fin 2)}
    (h : ∀ i ∈ s₁, ∀ j ∈ s₂, IsSigmaMatching σ (μ i) (μ j)) :
    IsSigmaMatching σ (∑ i ∈ s₁, α i • μ i) (∑ j ∈ s₂, β j • μ j) :=
  LinearMap.isSigmaMatching_sum_of_forall s₁ s₂ α β μ h

/-- Finite linear combinations of bilinear multiplications that are totally compatible on all index
pairs `(i, j) ∈ s₁ ×ˢ s₂` are totally compatible. -/
theorem isTotallyCompatible_sum_of_forall
    (h : ∀ i ∈ s₁, ∀ j ∈ s₂, IsTotallyCompatible (μ i) (μ j)) :
    IsTotallyCompatible (∑ i ∈ s₁, α i • μ i) (∑ j ∈ s₂, β j • μ j) :=
  LinearMap.isTotallyCompatible_sum_of_forall s₁ s₂ α β μ h

end FiniteSumsSemiring

section FiniteSumsRing
variable {ι R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  (s₁ s₂ : Finset ι) (α β : ι → R) (μ : ι → V →ₗ[R] V →ₗ[R] V)

/-- Finite linear combinations of bilinear multiplications that are pairwise `σ`-matching on
distinct indices and associative on overlapping nonzero-coefficient indices are `σ`-matching. -/
theorem isSigmaMatching_sum_of_pairwise {σ : Equiv.Perm (Fin 2)}
    (hpair : ∀ i ∈ s₁, ∀ j ∈ s₂, i ≠ j → IsSigmaMatching σ (μ i) (μ j))
    (hdiag : ∀ i ∈ s₁, i ∈ s₂ → α i ≠ 0 → β i ≠ 0 → LinearMap.IsAssociative (μ i)) :
    IsSigmaMatching σ (∑ i ∈ s₁, α i • μ i) (∑ j ∈ s₂, β j • μ j) :=
  LinearMap.isSigmaMatching_sum_of_pairwise s₁ s₂ α β μ hpair hdiag

/-- Finite linear combinations of bilinear multiplications that are pairwise totally compatible on
distinct indices and associative on overlapping nonzero-coefficient indices are totally
compatible. -/
theorem isTotallyCompatible_sum_of_pairwise
    (hpair : ∀ i ∈ s₁, ∀ j ∈ s₂, i ≠ j → IsTotallyCompatible (μ i) (μ j))
    (hdiag : ∀ i ∈ s₁, i ∈ s₂ → α i ≠ 0 → β i ≠ 0 → LinearMap.IsAssociative (μ i)) :
    IsTotallyCompatible (∑ i ∈ s₁, α i • μ i) (∑ j ∈ s₂, β j • μ j) :=
  LinearMap.isTotallyCompatible_sum_of_pairwise s₁ s₂ α β μ hpair hdiag

end FiniteSumsRing

/-- Over any field $K$, there exist a family
$\mu : \mathrm{Fin}\,2 \to ((K \times K) \to_K (K \times K) \to_K (K \times K))$ of bilinear
products on $K \times K$ and scalar weights $\alpha, \beta : \mathrm{Fin}\,2 \to K$ such that the
members of $\mu$ are pairwise totally compatible (and pairwise $\sigma$-matching for every
$\sigma \in S_2$) on distinct indices, while the finite linear combinations
$\sum_i \alpha_i \mu_i$ and $\sum_j \beta_j \mu_j$ are neither $\sigma$-matching for any
$\sigma \in S_2$ nor totally compatible. -/
theorem exists_pairwise_totallyCompatible_linComb_not_compatible (K : Type*) [Field K] :
    ∃ (μ : Fin 2 → (K × K) →ₗ[K] (K × K) →ₗ[K] (K × K)) (α β : Fin 2 → K),
      Pairwise (fun i j ↦ IsTotallyCompatible (μ i) (μ j)) ∧
        (∀ σ : Equiv.Perm (Fin 2), Pairwise fun i j ↦ IsSigmaMatching σ (μ i) (μ j)) ∧
        (∀ σ : Equiv.Perm (Fin 2),
          ¬ IsSigmaMatching σ (∑ i : Fin 2, α i • μ i) (∑ j : Fin 2, β j • μ j)) ∧
        ¬ IsTotallyCompatible (∑ i : Fin 2, α i • μ i) (∑ j : Fin 2, β j • μ j) := by
  refine ⟨![0, LinearMap.nonAssocBilinProd2 K], ![0, 1], ![0, 1],
    (LinearMap.pairwise_nonAssocBilinProd2_not_self_compatible K 1).1,
    fun σ ↦ (LinearMap.pairwise_nonAssocBilinProd2_not_self_compatible K σ).2.1, ?_, ?_⟩
  · intro σ
    simpa [Fin.sum_univ_two] using
      (LinearMap.pairwise_nonAssocBilinProd2_not_self_compatible K σ).2.2.1
  · simpa [Fin.sum_univ_two] using
      (LinearMap.pairwise_nonAssocBilinProd2_not_self_compatible K 1).2.2.2

/-! ### 5. Centroid-Determined, Annihilator-Valued, and Proper Structures -/

/-- The centroid multiplication determined by the identity map coincides with `LinearMap.mul`. -/
theorem centroidMul_id
    (R A : Type*) [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] :
    centroidMul R (LinearMap.id : A →ₗ[R] A) = LinearMap.mul R A :=
  NonAssocAlgebra.centroidMul_id R A

section NonUnitalSemiringAlgebra
variable {R A : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- Submodule characterization: `mulSpan bl ≤ annihilator R A` and
`squareSubmodule R A ≤ bilinAnnihilator bl`. -/
theorem isAnnihilatorValuedBilin_iff_submodules {bl : A →ₗ[R] A →ₗ[R] A} :
    IsAnnihilatorValuedBilin R bl ↔
      LinearMap.mulSpan bl ≤ NonAssocAlgebra.annihilator R A ∧
        NonAssocAlgebra.squareSubmodule R A ≤ LinearMap.bilinAnnihilator bl :=
  NonAssocAlgebra.isAnnihilatorValuedBilin_iff_submodules

/-- Every annihilator-valued bilinear product is totally compatible with multiplication. -/
theorem isTotallyCompatible_of_isAnnihilatorValuedBilin
    {bl : A →ₗ[R] A →ₗ[R] A} (h : IsAnnihilatorValuedBilin R bl) :
    IsTotallyCompatible (LinearMap.mul R A) bl :=
  h.isTotallyCompatible

/-- On a null algebra (`squareSubmodule R A = ⊥`), the two-sided annihilator is `⊤`. -/
theorem annihilator_eq_top_of_squareSubmodule_eq_bot
    (hnull : NonAssocAlgebra.squareSubmodule R A = ⊥) :
    NonAssocAlgebra.annihilator R A = ⊤ := by
  refine eq_top_iff.mpr fun x _ ↦ NonAssocAlgebra.mem_annihilator_iff.mpr fun y ↦ ?_
  have hbot := (Submodule.eq_bot_iff _).mp hnull
  exact ⟨hbot _ (NonAssocAlgebra.mul_mem_squareSubmodule x y),
    hbot _ (NonAssocAlgebra.mul_mem_squareSubmodule y x)⟩

/-- On a null algebra (`squareSubmodule R A = ⊥`), every bilinear product is
annihilator-valued. -/
theorem isAnnihilatorValuedBilin_of_squareSubmodule_eq_bot
    (hnull : NonAssocAlgebra.squareSubmodule R A = ⊥) (bl : A →ₗ[R] A →ₗ[R] A) :
    IsAnnihilatorValuedBilin R bl :=
  NonAssocAlgebra.isAnnihilatorValuedBilin_of_squareSubmodule_eq_bot hnull bl

/-- For any centroid map `φ` and annihilator-valued `bl`, `centroidMul R φ` and `bl` are mutually
annihilating. -/
theorem areMutuallyAnnihilating_centroidMul_of_isAnnihilatorValuedBilin
    {φ : A →ₗ[R] A} {bl : A →ₗ[R] A →ₗ[R] A}
    (hφ : NonAssocRing.IsCentroidMap φ) (hbl : IsAnnihilatorValuedBilin R bl) :
    AreMutuallyAnnihilating (centroidMul R φ) bl :=
  NonAssocAlgebra.areMutuallyAnnihilating_centroidMul_of_isAnnihilatorValuedBilin hφ hbl

/-- For any centroid map `φ` and annihilator-valued `bl`, `centroidMul R φ` and `bl` are totally
compatible. -/
theorem isTotallyCompatible_centroidMul_of_isAnnihilatorValuedBilin
    {φ : A →ₗ[R] A} {bl : A →ₗ[R] A →ₗ[R] A}
    (hφ : NonAssocRing.IsCentroidMap φ) (hbl : IsAnnihilatorValuedBilin R bl) :
    IsTotallyCompatible (centroidMul R φ) bl :=
  (areMutuallyAnnihilating_centroidMul_of_isAnnihilatorValuedBilin hφ hbl).isTotallyCompatible

/-- Every annihilator-valued linear map belongs to the centroid of `A`. -/
theorem isCentroidMap_of_isAnnihilatorValuedMap
    {φ : A →ₗ[R] A} (h : IsAnnihilatorValuedMap R φ) :
    NonAssocRing.IsCentroidMap φ :=
  h.isCentroidMap

/-- If `star` is interchangeable with multiplication on `(A, ·)`, then `a * b = 0` forces
`star a b ∈ annihilator R A`. -/
theorem mem_annihilator_of_isInterchangeable_of_mul_eq_zero
    {star : A →ₗ[R] A →ₗ[R] A} (h : IsInterchangeable (LinearMap.mul R A) star)
    {a b : A} (hab : a * b = 0) :
    star a b ∈ NonAssocAlgebra.annihilator R A :=
  NonAssocAlgebra.mem_annihilator_of_isInterchangeable_of_mul_eq_zero h hab

end NonUnitalSemiringAlgebra

section NullProd2Witness

private structure NullProd2 (K : Type*) where
  toProd : K × K

private instance instZeroNullProd2 (K : Type*) [Zero K] : Zero (NullProd2 K) :=
  ⟨⟨0⟩⟩

private instance instAddNullProd2 (K : Type*) [Add K] : Add (NullProd2 K) :=
  ⟨fun x y ↦ ⟨x.toProd + y.toProd⟩⟩

private instance instNegNullProd2 (K : Type*) [Neg K] : Neg (NullProd2 K) :=
  ⟨fun x ↦ ⟨-x.toProd⟩⟩

private instance instSubNullProd2 (K : Type*) [Sub K] : Sub (NullProd2 K) :=
  ⟨fun x y ↦ ⟨x.toProd - y.toProd⟩⟩

private instance instSMulNullProd2 {R K : Type*} [SMul R K] : SMul R (NullProd2 K) :=
  ⟨fun r x ↦ ⟨r • x.toProd⟩⟩

private instance instAddCommGroupNullProd2 (K : Type*) [Field K] : AddCommGroup (NullProd2 K) :=
  Function.Injective.addCommGroup NullProd2.toProd (fun ⟨_⟩ ⟨_⟩ h ↦ congrArg NullProd2.mk h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

private instance instNonUnitalRingNullProd2 (K : Type*) [Field K] :
    NonUnitalRing (NullProd2 K) where
  mul _ _ := 0
  left_distrib _ _ _ := (add_zero 0).symm
  right_distrib _ _ _ := (add_zero 0).symm
  zero_mul _ := rfl
  mul_zero _ := rfl
  mul_assoc _ _ _ := rfl

private instance instModuleNullProd2 (K : Type*) [Field K] : Module K (NullProd2 K) :=
  Function.Injective.module K
    { toFun := NullProd2.toProd, map_add' := fun _ _ ↦ rfl, map_zero' := rfl }
    (fun ⟨_⟩ ⟨_⟩ h ↦ congrArg NullProd2.mk h) (fun _ _ ↦ rfl)

private instance instIsScalarTowerNullProd2 (K : Type*) [Field K] :
    IsScalarTower K (NullProd2 K) (NullProd2 K) :=
  ⟨fun a _ _ ↦ by
    change NullProd2.mk 0 = NullProd2.mk (a • (0 : K × K))
    rw [smul_zero]⟩

private instance instSMulCommClassNullProd2 (K : Type*) [Field K] :
    SMulCommClass K (NullProd2 K) (NullProd2 K) :=
  ⟨fun a _ _ ↦ by
    change NullProd2.mk (a • (0 : K × K)) = NullProd2.mk 0
    rw [smul_zero]⟩

/-- Over any field $K$, the null associative $K$-algebra $K \times K$ (with zero multiplication)
admits an annihilator-valued $K$-bilinear product that is not associative. -/
theorem exists_isAnnihilatorValuedBilin_not_isAssociative (K : Type u) [Field K] :
    ∃ (A : Type u) (_ : NonUnitalRing A) (_ : Module K A)
      (_ : IsScalarTower K A A) (_ : SMulCommClass K A A)
      (bl : A →ₗ[K] A →ₗ[K] A),
      (∀ x y : A, x * y = 0) ∧
        IsAnnihilatorValuedBilin K bl ∧ ¬ LinearMap.IsAssociative bl := by
  let e : NullProd2 K ≃ₗ[K] K × K :=
    { toFun := NullProd2.toProd
      invFun := NullProd2.mk
      left_inv := fun ⟨_⟩ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let bl : NullProd2 K →ₗ[K] NullProd2 K →ₗ[K] NullProd2 K :=
    mapBilin e.symm (LinearMap.nonAssocBilinProd2 K)
  have hzero : ∀ x y : NullProd2 K, x * y = 0 := fun _ _ ↦ rfl
  have hnull : NonAssocAlgebra.squareSubmodule K (NullProd2 K) = ⊥ := by
    rw [← LinearMap.mulSpan_mul_eq_squareSubmodule, eq_bot_iff, LinearMap.mulSpan_le_iff]
    intro x y
    exact hzero x y
  refine ⟨NullProd2 K, inferInstance, inferInstance, inferInstance, inferInstance, bl,
    hzero, isAnnihilatorValuedBilin_of_squareSubmodule_eq_bot hnull bl, fun hassoc ↦ ?_⟩
  have hprod : LinearMap.IsAssociative (LinearMap.nonAssocBilinProd2 K) := by
    have hmap := NonAssocAlgebra.isAssociative_mapBilin (ϕ := e) hassoc
    have heq : mapBilin e bl = LinearMap.nonAssocBilinProd2 K := by
      ext <;> simp [bl]
    exact heq ▸ hmap
  exact LinearMap.not_isAssociative_nonAssocBilinProd2 K hprod

end NullProd2Witness

/-- If `annihilator R A ≤ squareSubmodule R A`, then every annihilator-valued bilinear product on
`A` satisfies `mulSpan bl ≤ bilinAnnihilator bl`. -/
theorem mulSpan_le_bilinAnnihilator_of_annihilator_le_squareSubmodule
    {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] {bl : A →ₗ[R] A →ₗ[R] A}
    (h : IsAnnihilatorValuedBilin R bl)
    (hle : NonAssocAlgebra.annihilator R A ≤ NonAssocAlgebra.squareSubmodule R A) :
    LinearMap.mulSpan bl ≤ LinearMap.bilinAnnihilator bl :=
  let hsub := isAnnihilatorValuedBilin_iff_submodules.mp h
  hsub.1.trans (hle.trans hsub.2)

/-- If `annihilator R A ≤ squareSubmodule R A`, then every annihilator-valued bilinear product on
`A` is associative. -/
theorem isAssociative_of_annihilator_le_squareSubmodule
    {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] {bl : A →ₗ[R] A →ₗ[R] A}
    (h : IsAnnihilatorValuedBilin R bl)
    (hle : NonAssocAlgebra.annihilator R A ≤ NonAssocAlgebra.squareSubmodule R A) :
    LinearMap.IsAssociative bl :=
  h.isAssociative_of_annihilator_le_squareSubmodule hle

/-- Given `IsCompl (squareSubmodule R A) V`, `bl` is annihilator-valued iff there exists
`μ : V →ₗ[R] V →ₗ[R] annihilator R A` with `bl (a₁ + a₂) (b₁ + b₂) = μ a₂ b₂`. -/
theorem isAnnihilatorValuedBilin_iff_exists_compl_bilin
    {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] {V : Submodule R A}
    (hV : IsCompl (NonAssocAlgebra.squareSubmodule R A) V) {bl : A →ₗ[R] A →ₗ[R] A} :
    IsAnnihilatorValuedBilin R bl ↔
      ∃ μ : V →ₗ[R] V →ₗ[R] NonAssocAlgebra.annihilator R A,
        ∀ (a₁ b₁ : A), a₁ ∈ NonAssocAlgebra.squareSubmodule R A →
          b₁ ∈ NonAssocAlgebra.squareSubmodule R A →
          ∀ (a₂ b₂ : V), bl (a₁ + a₂) (b₁ + b₂) = (μ a₂ b₂ : A) :=
  NonAssocAlgebra.isAnnihilatorValuedBilin_iff_exists_compl_bilin hV

section NonUnitalRingStructures
variable {R A : Type*} [CommRing R] [NonUnitalRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- When `·`, `star₁`, `star₂` are pairwise `σ`-matching and `star₁` is associative,
`star₁ + star₂` is a `σ`-matching structure iff `star₂` is associative. -/
theorem isSigmaMatchingStructure_add_iff_isAssociative
    {σ : Equiv.Perm (Fin 2)} {star₁ star₂ : A →ₗ[R] A →ₗ[R] A}
    (h₁ : IsSigmaMatchingStructure R σ star₁)
    (hm₂ : IsSigmaMatching σ (LinearMap.mul R A) star₂)
    (hm₁₂ : IsSigmaMatching σ star₁ star₂) :
    IsSigmaMatchingStructure R σ (star₁ + star₂) ↔ LinearMap.IsAssociative star₂ :=
  NonAssocAlgebra.isSigmaMatchingStructure_add_iff_isAssociative h₁ hm₂ hm₁₂

/-- When `·`, `star₁`, `star₂` are pairwise totally compatible and `star₁` is associative,
`star₁ + star₂` is a totally compatible structure iff `star₂` is associative. -/
theorem isTotallyCompatibleStructure_add_iff_isAssociative
    {star₁ star₂ : A →ₗ[R] A →ₗ[R] A}
    (h₁ : IsTotallyCompatibleStructure R star₁)
    (hm₂ : IsTotallyCompatible (LinearMap.mul R A) star₂)
    (hm₁₂ : IsTotallyCompatible star₁ star₂) :
    IsTotallyCompatibleStructure R (star₁ + star₂) ↔ LinearMap.IsAssociative star₂ :=
  NonAssocAlgebra.isTotallyCompatibleStructure_add_iff_isAssociative h₁ hm₂ hm₁₂

/-- For an associative `R`-algebra `(A, ·)`, `centroidMul R φ` determined by any centroid map `φ`
is a totally compatible structure on `(A, ·)`. -/
theorem isTotallyCompatibleStructure_centroidMul
    {φ : A →ₗ[R] A} (hφ : NonAssocRing.IsCentroidMap φ) :
    IsTotallyCompatibleStructure R (centroidMul R φ) :=
  hφ.isTotallyCompatibleStructure_centroidMul

/-- For `IsCentroidMap φ` and annihilator-valued `bl`, `centroidMul R φ + bl` is a totally
compatible structure iff `bl` is associative. -/
theorem isTotallyCompatibleStructure_centroidMul_add_iff
    {φ : A →ₗ[R] A} {bl : A →ₗ[R] A →ₗ[R] A}
    (hφ : NonAssocRing.IsCentroidMap φ) (hbl : IsAnnihilatorValuedBilin R bl) :
    IsTotallyCompatibleStructure R (centroidMul R φ + bl) ↔ LinearMap.IsAssociative bl :=
  NonAssocAlgebra.isTotallyCompatibleStructure_centroidMul_add_iff hφ hbl

/-- On a null associative `R`-algebra (`squareSubmodule R A = ⊥`), every totally compatible
structure is an annihilator-valued structure. -/
theorem isAnnihilatorValuedStructure_of_squareSubmodule_eq_bot
    {star : A →ₗ[R] A →ₗ[R] A} (hnull : NonAssocAlgebra.squareSubmodule R A = ⊥)
    (h : IsTotallyCompatibleStructure R star) :
    IsAnnihilatorValuedStructure R star :=
  ⟨h.1, isAnnihilatorValuedBilin_of_squareSubmodule_eq_bot hnull star⟩

/-- On a null associative `R`-algebra (`squareSubmodule R A = ⊥`), every totally compatible
structure is proper. -/
theorem isProperTotallyCompatibleStructure_of_squareSubmodule_eq_bot
    {star : A →ₗ[R] A →ₗ[R] A} (hnull : NonAssocAlgebra.squareSubmodule R A = ⊥)
    (h : IsTotallyCompatibleStructure R star) :
    IsProperTotallyCompatibleStructure R star :=
  NonAssocAlgebra.isProperTotallyCompatibleStructure_of_squareSubmodule_eq_bot hnull h

/-- Closure of `IsProperTotallyCompatibleStructure` under structure isomorphisms on `(A, ·)`. -/
theorem isProperTotallyCompatibleStructure_of_areIsomorphicStructures
    {star₁ star₂ : A →ₗ[R] A →ₗ[R] A}
    (h : IsProperTotallyCompatibleStructure R star₁)
    (hiso : AreIsomorphicStructures R star₁ star₂) :
    IsProperTotallyCompatibleStructure R star₂ :=
  h.of_areIsomorphicStructures hiso

/-- Closure of `IsProperTotallyCompatibleStructure` under structure anti-isomorphisms on `A`. -/
theorem isProperTotallyCompatibleStructure_of_areAntiIsomorphicStructures
    {star₁ star₂ : A →ₗ[R] A →ₗ[R] A}
    (h : IsProperTotallyCompatibleStructure R star₁)
    (hanti : AreAntiIsomorphicStructures R star₁ star₂) :
    IsProperTotallyCompatibleStructure R star₂ :=
  h.of_areAntiIsomorphicStructures hanti

end NonUnitalRingStructures

end Papers.arxiv_2512_24881
