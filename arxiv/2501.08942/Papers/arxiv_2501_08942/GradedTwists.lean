module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuri Bazlov, Runyang Chen, "Quantum Segre
   maps via cocycle twists", arXiv:2501.08942 (v1), https://arxiv.org/abs/2501.08942v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.GradedAlgebra.Equiv
public import Papers.arxiv_2501_08942.MonoidCohomology

open scoped GradedAlgebra

/-!
# Cocycle Twists of Graded Algebras and Grade-Compatible Morphisms

This module develops under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) the
theory of normalized 2-cocycle twists of monoid-graded associative algebras, graded algebra
isomorphisms from cohomologous cocycles, and twisting of graded and grade-compatible algebra
homomorphisms across different grading monoids.

## Main declarations

* `gradedLinearMap_ext`, `gradedBilinear_ext`, `gradedTrilinear_ext`: Homogeneous extensionality
  for `F`-linear, bilinear, and trilinear maps on monoid-graded algebras.
* `CocycleTwist`, `CocycleTwist.grade`, `twistLinearEquiv`, `ofUntwisted_mul_ofUntwisted`,
  `cocycleTwistOneGradedAlgEquiv`, `iteratedCocycleTwistGradedAlgEquiv`: Cocycle twist `A_μ` of
  `(A, 𝒜)` by `μ ∈ Z²(S, Fˣ)` and graded equivalences `A_1 ≃ₐᵍ[F] A` and `(A_μ)_ν ≃ₐᵍ[F] A_{μ * ν}`.
* `coboundaryGradedAlgEquiv`, `nonempty_gradedAlgEquiv_of_isCohomologous`: Explicit `S`-graded
  isomorphism `A_μ ≃ₐᵍ[F] A_ν` when `μ = (δh) ν` (deducing `h 1 = 1`), and invariance on `H²`.
* `twistGradedAlgHom`, `twistGradedAlgEquiv`, `IsGradeCompatible`, `twistCompatibleAlgHom`,
  `coboundaryGradedAlgEquiv_comp_twistCompatibleAlgHom`: Twisting of `S`-graded and
  `f`-compatible algebra morphisms `A_{μ^f} →ₐ[F] B_μ` with coboundary naturality.

## Source correspondence (`arXiv:2501.08942v1`)

* Section 3.1, Definition 3.1 & Eq. (3.1) (`Segre_maps_via_twists.tex:546–564`) — `CocycleTwist`,
  `CocycleTwist.grade`, `twistLinearEquiv`, `ofUntwisted_mul_ofUntwisted`.
* Lemma 3.2 (`Segre_maps_via_twists.tex:572–577`) — `coboundaryGradedAlgEquiv`,
  `coboundaryGradedAlgEquiv_ofUntwisted`, `nonempty_gradedAlgEquiv_of_isCohomologous`.
* Lemma 3.3 & Lemma 3.5 (`Segre_maps_via_twists.tex:586–626`) — `twistGradedAlgHom`,
  `IsGradeCompatible`, `twistCompatibleAlgHom`, `isGradeCompatible_twistCompatibleAlgHom`.

## Formalization Notes

None.
-/

public section

open DirectSum

namespace Papers.arxiv_2501_08942

/-! ### Homogeneous linear map extensionality helpers -/

/-- Two `F`-linear maps out of `(A, 𝒜)` agree if they agree on all homogeneous components. -/
theorem gradedLinearMap_ext {F A N S : Type*} [CommSemiring F] [Semiring A] [Algebra F A]
    [AddCommMonoid N] [Module F N] [DecidableEq S]
    (𝒜 : Additive S → Submodule F A) [DirectSum.Decomposition 𝒜] {f g : A →ₗ[F] N}
    (h : ∀ (s : S) ⦃a : A⦄, a ∈ 𝒜 (Additive.ofMul s) → f a = g a) : f = g :=
  DirectSum.decompose_lhom_ext 𝒜 fun i ↦ LinearMap.ext fun a ↦ h i.toMul a.2

/-- Two `F`-bilinear maps on `(A, 𝒜)` agree if they agree on homogeneous elements. -/
theorem gradedBilinear_ext {F A N S : Type*} [CommSemiring F] [Semiring A] [Algebra F A]
    [AddCommMonoid N] [Module F N] [DecidableEq S]
    (𝒜 : Additive S → Submodule F A) [DirectSum.Decomposition 𝒜] {f g : A →ₗ[F] A →ₗ[F] N}
    (h : ∀ (x y : S) ⦃a b : A⦄,
      a ∈ 𝒜 (Additive.ofMul x) → b ∈ 𝒜 (Additive.ofMul y) → f a b = g a b) : f = g :=
  gradedLinearMap_ext 𝒜 fun x _ ha ↦ gradedLinearMap_ext 𝒜 fun y _ hb ↦ h x y ha hb

/-- Two `F`-trilinear maps on `(A, 𝒜)` agree if they agree on homogeneous elements. -/
theorem gradedTrilinear_ext {F A N S : Type*} [CommSemiring F] [Semiring A] [Algebra F A]
    [AddCommMonoid N] [Module F N] [DecidableEq S]
    (𝒜 : Additive S → Submodule F A) [DirectSum.Decomposition 𝒜]
    {f g : A →ₗ[F] A →ₗ[F] A →ₗ[F] N}
    (h : ∀ (x y z : S) ⦃a b c : A⦄,
      a ∈ 𝒜 (Additive.ofMul x) → b ∈ 𝒜 (Additive.ofMul y) → c ∈ 𝒜 (Additive.ofMul z) →
        f a b c = g a b c) : f = g :=
  gradedLinearMap_ext 𝒜 fun x _ ha ↦ gradedBilinear_ext 𝒜 fun y z _ _ hb hc ↦ h x y z ha hb hc

/-! ### Cocycle twist of an `S`-graded algebra -/

/-- The cocycle twist `A_μ` of an `S`-graded `F`-algebra `(A, 𝒜)` by a normalized 2-cocycle
`μ ∈ Z²(S, Fˣ)`. Elements are constructed from `A` via `ofUntwisted` (`a ↦ a'`). -/
@[ext]
structure CocycleTwist {F A S : Type*} [CommSemiring F] [Semiring A] [Algebra F A]
    [DecidableEq S] [Monoid S] (𝒜 : Additive S → Submodule F A)
    (μ : MonoidTwoCocycle S Fˣ) where
  /-- The canonical linear twist map `a ↦ a'` from `A` to `CocycleTwist 𝒜 μ`. -/
  ofUntwisted ::
  /-- The underlying element in the untwisted algebra `A`. -/
  toUntwisted : A

namespace CocycleTwist

section SemiringCarrier

variable {F A S : Type*} [CommSemiring F] [DecidableEq S] [Monoid S]
  [Semiring A] [Algebra F A] (𝒜 : Additive S → Submodule F A) (μ : MonoidTwoCocycle S Fˣ)

/-- Additive commutative monoid structure on `CocycleTwist 𝒜 μ` inherited from `A`. -/
instance instAddCommMonoid : AddCommMonoid (CocycleTwist 𝒜 μ) where
  zero := ofUntwisted 0
  add x y := ofUntwisted (x.toUntwisted + y.toUntwisted)
  nsmul n x := ofUntwisted (n • x.toUntwisted)
  add_assoc x y z := by exact CocycleTwist.ext (add_assoc x.toUntwisted y.toUntwisted z.toUntwisted)
  zero_add x := by exact CocycleTwist.ext (zero_add x.toUntwisted)
  add_zero x := by exact CocycleTwist.ext (add_zero x.toUntwisted)
  nsmul_zero x := by exact CocycleTwist.ext (zero_smul ℕ x.toUntwisted)
  nsmul_succ n x := by exact CocycleTwist.ext (succ_nsmul x.toUntwisted n)
  add_comm x y := by exact CocycleTwist.ext (add_comm x.toUntwisted y.toUntwisted)

/-- `F`-module structure on `CocycleTwist 𝒜 μ` inherited from `A`. -/
instance instModule : Module F (CocycleTwist 𝒜 μ) where
  smul r x := ofUntwisted (r • x.toUntwisted)
  one_smul x := by exact CocycleTwist.ext (one_smul F x.toUntwisted)
  mul_smul r s x := by exact CocycleTwist.ext (mul_smul r s x.toUntwisted)
  smul_zero r := by exact CocycleTwist.ext (smul_zero r)
  smul_add r x y := by exact CocycleTwist.ext (smul_add r x.toUntwisted y.toUntwisted)
  add_smul r s x := by exact CocycleTwist.ext (add_smul r s x.toUntwisted)
  zero_smul x := by exact CocycleTwist.ext (zero_smul F x.toUntwisted)

variable {𝒜 μ}

/-- The twist map sends `0` to `0`. -/
@[simp, grind =] theorem ofUntwisted_zero : (ofUntwisted 0 : CocycleTwist 𝒜 μ) = 0 := rfl
/-- The twist map preserves addition. -/
@[simp, grind =] theorem ofUntwisted_add (a b : A) :
    (ofUntwisted (a + b) : CocycleTwist 𝒜 μ) = ofUntwisted a + ofUntwisted b := rfl
/-- The twist map preserves scalar multiplication. -/
@[simp, grind =] theorem ofUntwisted_smul (r : F) (a : A) :
    (ofUntwisted (r • a) : CocycleTwist 𝒜 μ) = r • ofUntwisted a := rfl
/-- The underlying element of `0` in `CocycleTwist 𝒜 μ` is `0`. -/
@[simp, grind =] theorem toUntwisted_zero : (0 : CocycleTwist 𝒜 μ).toUntwisted = 0 := rfl
/-- Addition in `CocycleTwist 𝒜 μ` corresponds to addition in `A` under `toUntwisted`. -/
@[simp, grind =] theorem toUntwisted_add (x y : CocycleTwist 𝒜 μ) :
    (x + y).toUntwisted = x.toUntwisted + y.toUntwisted := rfl
/-- Scalar multiplication in `CocycleTwist 𝒜 μ` corresponds to scalar multiplication in `A`. -/
@[simp, grind =] theorem toUntwisted_smul (r : F) (x : CocycleTwist 𝒜 μ) :
    (r • x).toUntwisted = r • x.toUntwisted := rfl

variable (𝒜 μ) in
/-- The canonical `F`-linear isomorphism `A ≃ₗ[F] CocycleTwist 𝒜 μ` given by `ofUntwisted`. -/
@[expose]
def twistLinearEquiv : A ≃ₗ[F] CocycleTwist 𝒜 μ :=
  { toFun := ofUntwisted, invFun := toUntwisted, map_add' := fun _ _ ↦ rfl,
    map_smul' := fun _ _ ↦ rfl, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- Applying `twistLinearEquiv 𝒜 μ` sends `a` to `ofUntwisted a`. -/
@[simp, grind =] theorem twistLinearEquiv_apply (a : A) :
    twistLinearEquiv 𝒜 μ a = ofUntwisted a := rfl
/-- Applying `(twistLinearEquiv 𝒜 μ).symm` extracts `x.toUntwisted`. -/
@[simp, grind =] theorem twistLinearEquiv_symm_apply (x : CocycleTwist 𝒜 μ) :
    (twistLinearEquiv 𝒜 μ).symm x = x.toUntwisted := rfl

/-- The `i`-th homogeneous submodule of `CocycleTwist 𝒜 μ`. -/
@[expose]
def grade (𝒜 : Additive S → Submodule F A) (μ : MonoidTwoCocycle S Fˣ)
    (i : Additive S) : Submodule F (CocycleTwist 𝒜 μ) :=
  (𝒜 i).comap (twistLinearEquiv 𝒜 μ).symm.toLinearMap

/-- Membership in `CocycleTwist.grade 𝒜 μ i` is equivalent to `toUntwisted` lying in `𝒜 i`. -/
theorem mem_grade_iff {i : Additive S} {x : CocycleTwist 𝒜 μ} :
    x ∈ grade 𝒜 μ i ↔ x.toUntwisted ∈ 𝒜 i := Iff.rfl

/-- `ofUntwisted a` belongs to `CocycleTwist.grade 𝒜 μ i` if and only if `a ∈ 𝒜 i`. -/
@[simp, grind =] theorem ofUntwisted_mem_grade_iff {i : Additive S} {a : A} :
    ofUntwisted a ∈ grade 𝒜 μ i ↔ a ∈ 𝒜 i := Iff.rfl

/-- Componentwise `F`-linear equivalence `𝒜 i ≃ₗ[F] CocycleTwist.grade 𝒜 μ i`. -/
@[expose]
def gradeLinearEquiv (𝒜 : Additive S → Submodule F A) (μ : MonoidTwoCocycle S Fˣ)
    (i : Additive S) : 𝒜 i ≃ₗ[F] grade 𝒜 μ i :=
  { toFun := fun a ↦ ⟨ofUntwisted a.1, a.2⟩, invFun := fun x ↦ ⟨x.1.toUntwisted, x.2⟩,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

section GradedAlgebraStructure

variable (𝒜 μ) [GradedAlgebra 𝒜]

/-- The `F`-bilinear twisted multiplication map `A →ₗ[F] A →ₗ[F] A` sending homogeneous
`a ∈ 𝒜 (ofMul x)` and `b ∈ 𝒜 (ofMul y)` to `(μ x y : F) • (a * b)`. -/
@[expose] def twistMulLinear : A →ₗ[F] A →ₗ[F] A :=
  DirectSum.toModule F (Additive S) (A →ₗ[F] A)
    (fun i ↦ LinearMap.flip
      (DirectSum.toModule F (Additive S) (𝒜 i →ₗ[F] A)
        (fun j ↦ LinearMap.flip (((μ i.toMul j.toMul : F) • LinearMap.mul F A).compl₂
          (𝒜 j).subtype ∘ₗ (𝒜 i).subtype)) ∘ₗ
        (DirectSum.decomposeLinearEquiv 𝒜).toLinearMap)) ∘ₗ
    (DirectSum.decomposeLinearEquiv 𝒜).toLinearMap

/-- Evaluation of `twistMulLinear 𝒜 μ` on homogeneous elements of degrees `x` and `y`. -/
theorem twistMulLinear_of_mem {x y : S} {a b : A}
    (ha : a ∈ 𝒜 (Additive.ofMul x)) (hb : b ∈ 𝒜 (Additive.ofMul y)) :
    twistMulLinear 𝒜 μ a b = (μ x y : F) • (a * b) := by
  lift a to 𝒜 (Additive.ofMul x) using ha; lift b to 𝒜 (Additive.ofMul y) using hb
  simp [twistMulLinear]

/-- Associativity of the bilinear twisted multiplication `twistMulLinear 𝒜 μ`. -/
theorem twistMulLinear_assoc (a b c : A) :
    twistMulLinear 𝒜 μ (twistMulLinear 𝒜 μ a b) c =
      twistMulLinear 𝒜 μ a (twistMulLinear 𝒜 μ b c) := by
  let L := LinearMap.compr₂ (twistMulLinear 𝒜 μ) (twistMulLinear 𝒜 μ)
  let R : A →ₗ[F] A →ₗ[F] A →ₗ[F] A :=
    { toFun := fun a₀ ↦ LinearMap.compr₂ (twistMulLinear 𝒜 μ) (twistMulLinear 𝒜 μ a₀)
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
  suffices hLR : L = R from congr($hLR a b c)
  refine gradedTrilinear_ext 𝒜 fun x y z a₀ b₀ c₀ ha hb hc ↦ ?_
  have hab : a₀ * b₀ ∈ 𝒜 (Additive.ofMul (x * y)) := by
    rw [ofMul_mul]; exact SetLike.GradedMul.mul_mem ha hb
  have hbc : b₀ * c₀ ∈ 𝒜 (Additive.ofMul (y * z)) := by
    rw [ofMul_mul]; exact SetLike.GradedMul.mul_mem hb hc
  change twistMulLinear 𝒜 μ (twistMulLinear 𝒜 μ a₀ b₀) c₀ =
    twistMulLinear 𝒜 μ a₀ (twistMulLinear 𝒜 μ b₀ c₀)
  rw [twistMulLinear_of_mem 𝒜 μ ha hb, map_smul, LinearMap.smul_apply,
    twistMulLinear_of_mem 𝒜 μ hab hc, twistMulLinear_of_mem 𝒜 μ hb hc, map_smul,
    twistMulLinear_of_mem 𝒜 μ ha hbc, smul_smul, smul_smul, mul_assoc a₀ b₀ c₀]
  have hcoc : ((μ x y : F) * (μ (x * y) z : F)) = (μ y z : F) * (μ x (y * z) : F) := by
    have h := congrArg (Units.val : Fˣ → F) (μ.cocycle x y z)
    simpa only [Units.val_mul, mul_comm (μ x (y * z) : F)] using h.symm
  rw [hcoc]

/-- Left unitality of `twistMulLinear 𝒜 μ` at `1 : A`. -/
theorem twistMulLinear_one_left (b : A) : twistMulLinear 𝒜 μ 1 b = b := by
  suffices h : twistMulLinear 𝒜 μ 1 = LinearMap.id from congr($h b)
  refine gradedLinearMap_ext 𝒜 fun y b₀ hb ↦ ?_
  have h1 : (1 : A) ∈ 𝒜 (Additive.ofMul 1) := by rw [ofMul_one]; exact SetLike.one_mem_graded 𝒜
  rw [twistMulLinear_of_mem 𝒜 μ h1 hb, μ.apply_one_left, Units.val_one, one_smul, one_mul,
    LinearMap.id_apply]

/-- Right unitality of `twistMulLinear 𝒜 μ` at `1 : A`. -/
theorem twistMulLinear_one_right (a : A) : twistMulLinear 𝒜 μ a 1 = a := by
  suffices h : (twistMulLinear 𝒜 μ).flip 1 = LinearMap.id from congr($h a)
  refine gradedLinearMap_ext 𝒜 fun x a₀ ha ↦ ?_
  have h1 : (1 : A) ∈ 𝒜 (Additive.ofMul 1) := by rw [ofMul_one]; exact SetLike.one_mem_graded 𝒜
  change twistMulLinear 𝒜 μ a₀ 1 = a₀
  rw [twistMulLinear_of_mem 𝒜 μ ha h1, μ.apply_one_right, Units.val_one, one_smul, mul_one]

/-- Associative unital semiring structure on `CocycleTwist 𝒜 μ` with twisted multiplication. -/
instance instSemiring : Semiring (CocycleTwist 𝒜 μ) where
  __ := instAddCommMonoid 𝒜 μ
  one := ofUntwisted 1
  mul x y := ofUntwisted (twistMulLinear 𝒜 μ x.toUntwisted y.toUntwisted)
  natCast n := ofUntwisted n
  natCast_zero := by exact CocycleTwist.ext Nat.cast_zero
  natCast_succ n := by exact CocycleTwist.ext (Nat.cast_succ n)
  left_distrib a b c := by
    exact CocycleTwist.ext (map_add (twistMulLinear 𝒜 μ a.toUntwisted) b.toUntwisted c.toUntwisted)
  right_distrib a b c := by
    exact CocycleTwist.ext
      (LinearMap.map_add₂ (twistMulLinear 𝒜 μ) a.toUntwisted b.toUntwisted c.toUntwisted)
  zero_mul a := by exact CocycleTwist.ext (LinearMap.map_zero₂ (twistMulLinear 𝒜 μ) a.toUntwisted)
  mul_zero a := by exact CocycleTwist.ext (map_zero (twistMulLinear 𝒜 μ a.toUntwisted))
  mul_assoc a b c := by
    exact CocycleTwist.ext (twistMulLinear_assoc 𝒜 μ a.toUntwisted b.toUntwisted c.toUntwisted)
  one_mul a := by exact CocycleTwist.ext (twistMulLinear_one_left 𝒜 μ a.toUntwisted)
  mul_one a := by exact CocycleTwist.ext (twistMulLinear_one_right 𝒜 μ a.toUntwisted)

variable {𝒜 μ} in
/-- The twist map sends `1 : A` to `1 : CocycleTwist 𝒜 μ`. -/
@[simp, grind =] theorem ofUntwisted_one : (ofUntwisted 1 : CocycleTwist 𝒜 μ) = 1 := rfl
variable {𝒜 μ} in
/-- The underlying element of `1 : CocycleTwist 𝒜 μ` is `1 : A`. -/
@[simp, grind =] theorem toUntwisted_one : (1 : CocycleTwist 𝒜 μ).toUntwisted = 1 := rfl
/-- Multiplication in `CocycleTwist 𝒜 μ` unfolds via `twistMulLinear 𝒜 μ`. -/
theorem toUntwisted_mul (x y : CocycleTwist 𝒜 μ) :
    (x * y).toUntwisted = twistMulLinear 𝒜 μ x.toUntwisted y.toUntwisted := rfl

variable {𝒜 μ} in
/-- Twisted product formula `a' * b' = μ(x, y) (a * b)'` for `a ∈ 𝒜 (ofMul x)` and
`b ∈ 𝒜 (ofMul y)`. -/
theorem ofUntwisted_mul_ofUntwisted {x y : S} {a b : A}
    (ha : a ∈ 𝒜 (Additive.ofMul x)) (hb : b ∈ 𝒜 (Additive.ofMul y)) :
    (ofUntwisted a : CocycleTwist 𝒜 μ) * ofUntwisted b = (μ x y : F) • ofUntwisted (a * b) :=
  CocycleTwist.ext (twistMulLinear_of_mem 𝒜 μ ha hb)

/-- `F`-algebra structure on `CocycleTwist 𝒜 μ` compatible with the `Module F` action. -/
instance instAlgebra : Algebra F (CocycleTwist 𝒜 μ) where
  smul := (· • ·)
  algebraMap :=
    { toFun := fun r ↦ ofUntwisted (algebraMap F A r)
      map_one' := by exact CocycleTwist.ext (map_one (algebraMap F A))
      map_mul' := fun r s ↦ by
        have hr : algebraMap F A r ∈ 𝒜 (Additive.ofMul 1) := by
          rw [ofMul_one]; exact SetLike.algebraMap_mem_graded 𝒜 r
        have hs : algebraMap F A s ∈ 𝒜 (Additive.ofMul 1) := by
          rw [ofMul_one]; exact SetLike.algebraMap_mem_graded 𝒜 s
        rw [ofUntwisted_mul_ofUntwisted hr hs, μ.apply_one_left, Units.val_one, one_smul, map_mul]
      map_zero' := by exact CocycleTwist.ext (map_zero (algebraMap F A))
      map_add' := fun r s ↦ by exact CocycleTwist.ext (map_add (algebraMap F A) r s) }
  commutes' r x := by
    apply CocycleTwist.ext
    change twistMulLinear 𝒜 μ (algebraMap F A r) x.toUntwisted =
      twistMulLinear 𝒜 μ x.toUntwisted (algebraMap F A r)
    rw [Algebra.algebraMap_eq_smul_one, map_smul, LinearMap.smul_apply, map_smul,
      twistMulLinear_one_left, twistMulLinear_one_right]
  smul_def' r x := by
    apply CocycleTwist.ext
    change r • x.toUntwisted = twistMulLinear 𝒜 μ (algebraMap F A r) x.toUntwisted
    rw [Algebra.algebraMap_eq_smul_one, map_smul, LinearMap.smul_apply, twistMulLinear_one_left]

variable {𝒜 μ} in
/-- The twist map commutes with `algebraMap`. -/
@[simp, grind =] theorem ofUntwisted_algebraMap (r : F) :
    (ofUntwisted (algebraMap F A r) : CocycleTwist 𝒜 μ) = algebraMap F (CocycleTwist 𝒜 μ) r := rfl
variable {𝒜 μ} in
/-- `toUntwisted` commutes with `algebraMap`. -/
@[simp, grind =] theorem toUntwisted_algebraMap (r : F) :
    (algebraMap F (CocycleTwist 𝒜 μ) r).toUntwisted = algebraMap F A r := rfl

/-- Graded monoid instance on `CocycleTwist.grade 𝒜 μ`. -/
instance instGradedMonoidGrade : SetLike.GradedMonoid (grade 𝒜 μ) where
  one_mem := SetLike.one_mem_graded 𝒜
  mul_mem i j x y hx hy := by
    have hmul : x * y = (μ i.toMul j.toMul : F) • ofUntwisted (x.toUntwisted * y.toUntwisted) :=
      ofUntwisted_mul_ofUntwisted (x := i.toMul) (y := j.toMul) hx hy
    rw [hmul]; exact Submodule.smul_mem _ _ (SetLike.GradedMul.mul_mem hx hy)

/-- Internal direct-sum decomposition of `CocycleTwist 𝒜 μ` into `CocycleTwist.grade 𝒜 μ`. -/
instance instDecompositionGrade : DirectSum.Decomposition (grade 𝒜 μ) :=
  DirectSum.Decomposition.ofLinearMap (grade 𝒜 μ)
    ((DirectSum.lmap fun i ↦ (gradeLinearEquiv 𝒜 μ i).toLinearMap) ∘ₗ
      (DirectSum.decomposeLinearEquiv 𝒜).toLinearMap ∘ₗ (twistLinearEquiv 𝒜 μ).symm.toLinearMap)
    (by
      have hcomp : DirectSum.coeLinearMap (grade 𝒜 μ) ∘ₗ
          DirectSum.lmap (fun i ↦ (gradeLinearEquiv 𝒜 μ i).toLinearMap) =
          (twistLinearEquiv 𝒜 μ).toLinearMap ∘ₗ DirectSum.coeLinearMap 𝒜 :=
        DirectSum.linearMap_ext F fun i ↦ LinearMap.ext fun a ↦ by simp [gradeLinearEquiv]
      refine LinearMap.ext fun x ↦ CocycleTwist.ext ?_
      have h := congrArg toUntwisted
        congr($hcomp (DirectSum.decomposeLinearEquiv 𝒜 x.toUntwisted))
      simpa using h.trans (DirectSum.Decomposition.left_inv x.toUntwisted))
    (by
      refine DirectSum.linearMap_ext F fun i ↦ LinearMap.ext fun y ↦ ?_
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearEquiv.coe_coe,
        twistLinearEquiv_symm_apply]
      have hy : y.1.toUntwisted = (⟨y.1.toUntwisted, y.2⟩ : 𝒜 i) := rfl
      rw [hy, DirectSum.decomposeLinearEquiv_apply_coe, DirectSum.lmap_lof]; rfl)

/-- `CocycleTwist 𝒜 μ` is an internally `S`-graded `F`-algebra via `CocycleTwist.grade 𝒜 μ`. -/
instance instGradedAlgebraGrade : GradedAlgebra (grade 𝒜 μ) where

end GradedAlgebraStructure

end SemiringCarrier

section RingCarrier

variable {F R S : Type*} [CommSemiring F] [DecidableEq S] [Monoid S]
  [Ring R] [Algebra F R] (𝒜 : Additive S → Submodule F R) (μ : MonoidTwoCocycle S Fˣ)

/-- Additive commutative group structure on `CocycleTwist 𝒜 μ` when `R` is a ring. -/
instance instAddCommGroup : AddCommGroup (CocycleTwist 𝒜 μ) where
  __ := instAddCommMonoid 𝒜 μ
  neg x := ofUntwisted (-x.toUntwisted)
  sub x y := ofUntwisted (x.toUntwisted - y.toUntwisted)
  zsmul z x := ofUntwisted (z • x.toUntwisted)
  sub_eq_add_neg x y := by exact CocycleTwist.ext (sub_eq_add_neg x.toUntwisted y.toUntwisted)
  zsmul_zero' x := by exact CocycleTwist.ext (zero_smul ℤ x.toUntwisted)
  zsmul_succ' n x := by exact CocycleTwist.ext (SubNegMonoid.zsmul_succ' n x.toUntwisted)
  zsmul_neg' n x := by exact CocycleTwist.ext (SubNegMonoid.zsmul_neg' n x.toUntwisted)
  neg_add_cancel x := by exact CocycleTwist.ext (neg_add_cancel x.toUntwisted)

/-- Associative ring structure on `CocycleTwist 𝒜 μ` when `R` is an `S`-graded `F`-algebra ring. -/
instance instRing [GradedAlgebra 𝒜] : Ring (CocycleTwist 𝒜 μ) where
  __ := instSemiring 𝒜 μ
  neg x := ofUntwisted (-x.toUntwisted)
  sub x y := ofUntwisted (x.toUntwisted - y.toUntwisted)
  zsmul z x := ofUntwisted (z • x.toUntwisted)
  intCast z := ofUntwisted z
  sub_eq_add_neg x y := by exact CocycleTwist.ext (sub_eq_add_neg x.toUntwisted y.toUntwisted)
  zsmul_zero' x := by exact CocycleTwist.ext (zero_smul ℤ x.toUntwisted)
  zsmul_succ' n x := by exact CocycleTwist.ext (SubNegMonoid.zsmul_succ' n x.toUntwisted)
  zsmul_neg' n x := by exact CocycleTwist.ext (SubNegMonoid.zsmul_neg' n x.toUntwisted)
  neg_add_cancel x := by exact CocycleTwist.ext (neg_add_cancel x.toUntwisted)
  intCast_ofNat n := by exact CocycleTwist.ext (Int.cast_natCast n)
  intCast_negSucc n := by exact CocycleTwist.ext (Int.cast_negSucc n)

variable {𝒜 μ}

/-- The twist map preserves negation. -/
@[simp, grind =] theorem ofUntwisted_neg (a : R) :
    (ofUntwisted (-a) : CocycleTwist 𝒜 μ) = -ofUntwisted a := rfl
/-- The twist map preserves subtraction. -/
@[simp, grind =] theorem ofUntwisted_sub (a b : R) :
    (ofUntwisted (a - b) : CocycleTwist 𝒜 μ) = ofUntwisted a - ofUntwisted b := rfl
/-- Negation in `CocycleTwist 𝒜 μ` corresponds to negation in `R` under `toUntwisted`. -/
@[simp, grind =] theorem toUntwisted_neg (x : CocycleTwist 𝒜 μ) :
    (-x).toUntwisted = -x.toUntwisted := rfl
/-- Subtraction in `CocycleTwist 𝒜 μ` corresponds to subtraction in `R` under `toUntwisted`. -/
@[simp, grind =] theorem toUntwisted_sub (x y : CocycleTwist 𝒜 μ) :
    (x - y).toUntwisted = x.toUntwisted - y.toUntwisted := rfl

end RingCarrier

end CocycleTwist

export CocycleTwist (twistLinearEquiv twistMulLinear ofUntwisted_zero ofUntwisted_add
  ofUntwisted_smul ofUntwisted_neg ofUntwisted_sub ofUntwisted_one ofUntwisted_algebraMap
  ofUntwisted_mul_ofUntwisted ofUntwisted_mem_grade_iff)

/-! ### Trivial and iterated cocycle twists -/

section TrivialAndIteratedTwists

variable {F A S : Type*} [CommSemiring F] [Semiring A] [Algebra F A]
  [DecidableEq S] [Monoid S] (𝒜 : Additive S → Submodule F A) [GradedAlgebra 𝒜]

/-- Twisting `(A, 𝒜)` by the trivial cocycle `1` recovers `(A, 𝒜)` via `ofUntwisted a ↦ a`. -/
@[expose] def cocycleTwistOneGradedAlgEquiv :
    CocycleTwist.grade 𝒜 (1 : MonoidTwoCocycle S Fˣ) ≃ₐᵍ[F] 𝒜 where
  toFun x := x.toUntwisted
  invFun := CocycleTwist.ofUntwisted
  left_inv _ := rfl; right_inv _ := rfl
  map_one' := rfl; map_zero' := rfl; map_add' _ _ := rfl; commutes' _ := rfl; map_mem hx := hx
  map_mul' := by
    suffices h : LinearMap.compr₂ (twistMulLinear 𝒜 (1 : MonoidTwoCocycle S Fˣ))
        (LinearMap.id : A →ₗ[F] A) = LinearMap.mul F A from
      fun x y ↦ congr($h x.toUntwisted y.toUntwisted)
    refine gradedBilinear_ext 𝒜 fun s t a b ha hb ↦ ?_
    change twistMulLinear 𝒜 (1 : MonoidTwoCocycle S Fˣ) a b = a * b
    rw [CocycleTwist.twistMulLinear_of_mem 𝒜 1 ha hb, MonoidTwoCocycle.one_apply,
      Units.val_one, one_smul]

/-- `cocycleTwistOneGradedAlgEquiv 𝒜` sends `ofUntwisted a` to `a`. -/
@[simp, grind =] theorem cocycleTwistOneGradedAlgEquiv_ofUntwisted (a : A) :
    cocycleTwistOneGradedAlgEquiv 𝒜 (CocycleTwist.ofUntwisted a) = a := rfl
/-- The inverse of `cocycleTwistOneGradedAlgEquiv 𝒜` is `ofUntwisted`. -/
@[simp, grind =] theorem cocycleTwistOneGradedAlgEquiv_symm_apply (a : A) :
    GradedAlgEquiv.symm (cocycleTwistOneGradedAlgEquiv 𝒜) a = CocycleTwist.ofUntwisted a := rfl

/-- Iterated cocycle twist `(A_μ)_ν` is isomorphic as an `S`-graded `F`-algebra to `A_{μ * ν}`. -/
@[expose]
def iteratedCocycleTwistGradedAlgEquiv (μ ν : MonoidTwoCocycle S Fˣ) :
    CocycleTwist.grade (CocycleTwist.grade 𝒜 μ) ν ≃ₐᵍ[F] CocycleTwist.grade 𝒜 (μ * ν) where
  toFun x := CocycleTwist.ofUntwisted x.toUntwisted.toUntwisted
  invFun y := CocycleTwist.ofUntwisted (CocycleTwist.ofUntwisted y.toUntwisted)
  left_inv _ := rfl; right_inv _ := rfl
  map_one' := rfl; map_zero' := rfl; map_add' _ _ := rfl; commutes' _ := rfl; map_mem hx := hx
  map_mul' := by
    let Φ : CocycleTwist (CocycleTwist.grade 𝒜 μ) ν →ₗ[F] CocycleTwist 𝒜 (μ * ν) :=
      (twistLinearEquiv 𝒜 (μ * ν)).toLinearMap ∘ₗ (twistLinearEquiv 𝒜 μ).symm.toLinearMap ∘ₗ
        (twistLinearEquiv (CocycleTwist.grade 𝒜 μ) ν).symm.toLinearMap
    let L : A →ₗ[F] A →ₗ[F] CocycleTwist 𝒜 (μ * ν) :=
      LinearMap.compr₂ ((twistMulLinear (CocycleTwist.grade 𝒜 μ) ν).compl₂
        (twistLinearEquiv 𝒜 μ).toLinearMap ∘ₗ (twistLinearEquiv 𝒜 μ).toLinearMap)
        (Φ ∘ₗ (twistLinearEquiv (CocycleTwist.grade 𝒜 μ) ν).toLinearMap)
    let R : A →ₗ[F] A →ₗ[F] CocycleTwist 𝒜 (μ * ν) :=
      LinearMap.compr₂ (twistMulLinear 𝒜 (μ * ν)) (twistLinearEquiv 𝒜 (μ * ν)).toLinearMap
    suffices hLR : L = R from fun x y ↦
      congr($hLR x.toUntwisted.toUntwisted y.toUntwisted.toUntwisted)
    refine gradedBilinear_ext 𝒜 fun s t a b ha hb ↦ ?_
    have ha' : (CocycleTwist.ofUntwisted a : CocycleTwist 𝒜 μ) ∈
        CocycleTwist.grade 𝒜 μ (Additive.ofMul s) := ha
    have hb' : (CocycleTwist.ofUntwisted b : CocycleTwist 𝒜 μ) ∈
        CocycleTwist.grade 𝒜 μ (Additive.ofMul t) := hb
    change Φ (CocycleTwist.ofUntwisted (twistMulLinear (CocycleTwist.grade 𝒜 μ) ν
      (CocycleTwist.ofUntwisted a) (CocycleTwist.ofUntwisted b))) =
      CocycleTwist.ofUntwisted (twistMulLinear 𝒜 (μ * ν) a b)
    rw [CocycleTwist.twistMulLinear_of_mem (CocycleTwist.grade 𝒜 μ) ν ha' hb',
      CocycleTwist.twistMulLinear_of_mem 𝒜 (μ * ν) ha hb, ofUntwisted_mul_ofUntwisted ha hb]
    apply CocycleTwist.ext; simp [Φ, smul_smul, mul_comm (ν s t : F) (μ s t : F)]

/-- `iteratedCocycleTwistGradedAlgEquiv` unwraps nested `ofUntwisted` constructors into one. -/
@[simp, grind =] theorem iteratedCocycleTwistGradedAlgEquiv_ofUntwisted
    (μ ν : MonoidTwoCocycle S Fˣ) (a : A) :
    iteratedCocycleTwistGradedAlgEquiv 𝒜 μ ν
      (CocycleTwist.ofUntwisted (CocycleTwist.ofUntwisted a)) = CocycleTwist.ofUntwisted a := rfl
/-- The inverse of `iteratedCocycleTwistGradedAlgEquiv` wraps `ofUntwisted` twice. -/
@[simp, grind =] theorem iteratedCocycleTwistGradedAlgEquiv_symm_ofUntwisted
    (μ ν : MonoidTwoCocycle S Fˣ) (a : A) :
    GradedAlgEquiv.symm (iteratedCocycleTwistGradedAlgEquiv 𝒜 μ ν) (CocycleTwist.ofUntwisted a) =
      CocycleTwist.ofUntwisted (CocycleTwist.ofUntwisted a) := rfl

end TrivialAndIteratedTwists

/-! ### Coboundary isomorphism -/

section CoboundaryIsomorphism

variable {F A S : Type*} [CommSemiring F] [Semiring A] [Algebra F A]
  [DecidableEq S] [Monoid S] (𝒜 : Additive S → Submodule F A) [GradedAlgebra 𝒜]

/-- Componentwise `F`-linear scaling map on `(A, 𝒜)` multiplying `𝒜 (ofMul s)` by `h(s)`. -/
@[expose] def gradedScaleLinearMap (h : S → Fˣ) : A →ₗ[F] A :=
  DirectSum.toModule F (Additive S) A (fun i ↦ (h i.toMul : F) • (𝒜 i).subtype) ∘ₗ
    (DirectSum.decomposeLinearEquiv 𝒜).toLinearMap

/-- `gradedScaleLinearMap 𝒜 h` multiplies homogeneous elements of degree `s` by `h(s)`. -/
theorem gradedScaleLinearMap_of_mem (h : S → Fˣ) {s : S} {a : A}
    (ha : a ∈ 𝒜 (Additive.ofMul s)) :
    gradedScaleLinearMap 𝒜 h a = (h s : F) • a := by
  lift a to 𝒜 (Additive.ofMul s) using ha; simp [gradedScaleLinearMap]

private lemma gradedScaleLinearMap_one : gradedScaleLinearMap 𝒜 (1 : S → Fˣ) = LinearMap.id :=
  gradedLinearMap_ext 𝒜 fun s a ha ↦ by
    rw [gradedScaleLinearMap_of_mem 𝒜 1 ha, Pi.one_apply, Units.val_one, one_smul,
      LinearMap.id_apply]

private lemma gradedScaleLinearMap_mul (h₁ h₂ : S → Fˣ) :
    gradedScaleLinearMap 𝒜 (h₁ * h₂) =
      gradedScaleLinearMap 𝒜 h₁ ∘ₗ gradedScaleLinearMap 𝒜 h₂ :=
  gradedLinearMap_ext 𝒜 fun s a ha ↦ by
    have ha₂ : (h₂ s : F) • a ∈ 𝒜 (Additive.ofMul s) := Submodule.smul_mem _ _ ha
    rw [gradedScaleLinearMap_of_mem 𝒜 (h₁ * h₂) ha, LinearMap.comp_apply,
      gradedScaleLinearMap_of_mem 𝒜 h₂ ha, gradedScaleLinearMap_of_mem 𝒜 h₁ ha₂,
      smul_smul, Pi.mul_apply, Units.val_mul]

private lemma gradedScaleLinearMap_mem (h : S → Fˣ) {i : Additive S} {a : A} (ha : a ∈ 𝒜 i) :
    gradedScaleLinearMap 𝒜 h a ∈ 𝒜 i := by
  have hi : i = Additive.ofMul i.toMul := rfl
  rw [hi, gradedScaleLinearMap_of_mem 𝒜 h ha]; exact Submodule.smul_mem _ _ ha

/-- Explicit `S`-graded `F`-algebra isomorphism `A_μ ≃ₐᵍ[F] A_ν` induced by a 1-cochain
`h : S → Fˣ` satisfying `μ(x, y) = (h(x) h(y) / h(x * y)) * ν(x, y)` for all `x, y ∈ S`.
The normalization `h 1 = 1` is deduced automatically via `eq_one_of_coboundary_mul`. -/
@[expose]
def coboundaryGradedAlgEquiv {μ ν : MonoidTwoCocycle S Fˣ} (h : S → Fˣ)
    (hh : ∀ x y : S, μ x y = (h x * h y / h (x * y)) * ν x y) :
    CocycleTwist.grade 𝒜 μ ≃ₐᵍ[F] CocycleTwist.grade 𝒜 ν where
  toFun x := CocycleTwist.ofUntwisted (gradedScaleLinearMap 𝒜 h x.toUntwisted)
  invFun y := CocycleTwist.ofUntwisted (gradedScaleLinearMap 𝒜 h⁻¹ y.toUntwisted)
  left_inv x := by
    apply CocycleTwist.ext
    have hc : gradedScaleLinearMap 𝒜 h⁻¹ ∘ₗ gradedScaleLinearMap 𝒜 h = LinearMap.id := by
      rw [← gradedScaleLinearMap_mul 𝒜 h⁻¹ h, inv_mul_cancel, gradedScaleLinearMap_one 𝒜]
    exact congr($hc x.toUntwisted)
  right_inv y := by
    apply CocycleTwist.ext
    have hc : gradedScaleLinearMap 𝒜 h ∘ₗ gradedScaleLinearMap 𝒜 h⁻¹ = LinearMap.id := by
      rw [← gradedScaleLinearMap_mul 𝒜 h h⁻¹, mul_inv_cancel, gradedScaleLinearMap_one 𝒜]
    exact congr($hc y.toUntwisted)
  map_one' := by
    apply CocycleTwist.ext
    have honemem : (1 : A) ∈ 𝒜 (Additive.ofMul 1) := by
      rw [ofMul_one]; exact SetLike.one_mem_graded 𝒜
    change gradedScaleLinearMap 𝒜 h 1 = 1
    rw [gradedScaleLinearMap_of_mem 𝒜 h honemem, eq_one_of_coboundary_mul hh,
      Units.val_one, one_smul]
  map_zero' := by exact CocycleTwist.ext (map_zero (gradedScaleLinearMap 𝒜 h))
  map_add' x y := by
    exact CocycleTwist.ext (map_add (gradedScaleLinearMap 𝒜 h) x.toUntwisted y.toUntwisted)
  map_mul' := by
    let L : A →ₗ[F] A →ₗ[F] A := LinearMap.compr₂ (twistMulLinear 𝒜 μ) (gradedScaleLinearMap 𝒜 h)
    let R : A →ₗ[F] A →ₗ[F] A :=
      (twistMulLinear 𝒜 ν).compl₂ (gradedScaleLinearMap 𝒜 h) ∘ₗ gradedScaleLinearMap 𝒜 h
    suffices hLR : L = R from fun x y ↦ CocycleTwist.ext congr($hLR x.toUntwisted y.toUntwisted)
    refine gradedBilinear_ext 𝒜 fun s t a b ha hb ↦ ?_
    have hab : a * b ∈ 𝒜 (Additive.ofMul (s * t)) := by
      rw [ofMul_mul]; exact SetLike.GradedMul.mul_mem ha hb
    change gradedScaleLinearMap 𝒜 h (twistMulLinear 𝒜 μ a b) =
      twistMulLinear 𝒜 ν (gradedScaleLinearMap 𝒜 h a) (gradedScaleLinearMap 𝒜 h b)
    rw [CocycleTwist.twistMulLinear_of_mem 𝒜 μ ha hb, map_smul,
      gradedScaleLinearMap_of_mem 𝒜 h hab, gradedScaleLinearMap_of_mem 𝒜 h ha,
      gradedScaleLinearMap_of_mem 𝒜 h hb, LinearMap.map_smul₂, map_smul,
      CocycleTwist.twistMulLinear_of_mem 𝒜 ν ha hb, smul_smul, smul_smul, smul_smul]
    have hrel : (μ s t * h (s * t) : Fˣ) = h s * h t * ν s t := by
      rw [hh s t, mul_right_comm, div_mul_cancel]
    simpa only [Units.val_mul] using congrArg (· • (a * b)) (congrArg (Units.val : Fˣ → F) hrel)
  commutes' r := by
    apply CocycleTwist.ext
    have hr : algebraMap F A r ∈ 𝒜 (Additive.ofMul 1) := by
      rw [ofMul_one]; exact SetLike.algebraMap_mem_graded 𝒜 r
    change gradedScaleLinearMap 𝒜 h (algebraMap F A r) = algebraMap F A r
    rw [gradedScaleLinearMap_of_mem 𝒜 h hr, eq_one_of_coboundary_mul hh, Units.val_one, one_smul]
  map_mem hx := by exact gradedScaleLinearMap_mem 𝒜 h hx

variable {𝒜} in
/-- On homogeneous `a ∈ 𝒜 (ofMul s)`, `coboundaryGradedAlgEquiv` sends `ofUntwisted a` to
`h(s) • ofUntwisted a`. -/
theorem coboundaryGradedAlgEquiv_ofUntwisted {μ ν : MonoidTwoCocycle S Fˣ} (h : S → Fˣ)
    (hh : ∀ x y : S, μ x y = (h x * h y / h (x * y)) * ν x y) {s : S} {a : A}
    (ha : a ∈ 𝒜 (Additive.ofMul s)) :
    coboundaryGradedAlgEquiv 𝒜 h hh (CocycleTwist.ofUntwisted a) =
      (h s : F) • CocycleTwist.ofUntwisted a :=
  CocycleTwist.ext (gradedScaleLinearMap_of_mem 𝒜 h ha)

variable {𝒜} in
/-- On homogeneous `a ∈ 𝒜 (ofMul s)`, `(coboundaryGradedAlgEquiv 𝒜 h hh).symm` sends
`ofUntwisted a` to `(h s)⁻¹ • ofUntwisted a`. -/
theorem coboundaryGradedAlgEquiv_symm_ofUntwisted {μ ν : MonoidTwoCocycle S Fˣ} (h : S → Fˣ)
    (hh : ∀ x y : S, μ x y = (h x * h y / h (x * y)) * ν x y) {s : S} {a : A}
    (ha : a ∈ 𝒜 (Additive.ofMul s)) :
    GradedAlgEquiv.symm (coboundaryGradedAlgEquiv 𝒜 h hh) (CocycleTwist.ofUntwisted a) =
      (((h s)⁻¹ : Fˣ) : F) • CocycleTwist.ofUntwisted a :=
  CocycleTwist.ext (gradedScaleLinearMap_of_mem 𝒜 h⁻¹ ha)

/-- Cohomologous 2-cocycles `μ, ν ∈ Z²(S, Fˣ)` produce isomorphic `S`-graded `F`-algebras
`A_μ ≃ₐᵍ[F] A_ν`. -/
theorem nonempty_gradedAlgEquiv_of_isCohomologous {μ ν : MonoidTwoCocycle S Fˣ}
    (h : IsCohomologous μ ν) :
    Nonempty (CocycleTwist.grade 𝒜 μ ≃ₐᵍ[F] CocycleTwist.grade 𝒜 ν) := by
  obtain ⟨f, hf⟩ := isCohomologous_iff_exists.mp h; exact ⟨coboundaryGradedAlgEquiv 𝒜 f hf⟩

end CoboundaryIsomorphism

/-! ### Twisting graded and grade-compatible algebra morphisms -/

section TwistingMorphisms

/-- An `F`-algebra homomorphism `φ : A →ₐ[F] B` between `(A, 𝒜)` and `(B, ℬ)` is compatible with
`f : S →* T` if `φ (𝒜 s) ⊆ ℬ (f s)` for all `s ∈ S`. -/
@[expose]
def IsGradeCompatible {F A B S T : Type*} [CommSemiring F] [Semiring A] [Semiring B]
    [Algebra F A] [Algebra F B] [Monoid S] [Monoid T]
    (𝒜 : Additive S → Submodule F A) (ℬ : Additive T → Submodule F B)
    (f : S →* T) (φ : A →ₐ[F] B) : Prop :=
  ∀ (s : S) ⦃a : A⦄, a ∈ 𝒜 (Additive.ofMul s) → φ a ∈ ℬ (Additive.ofMul (f s))

/-- Definitional unfolding of `IsGradeCompatible`. -/
theorem isGradeCompatible_def {F A B S T : Type*} [CommSemiring F] [Semiring A] [Semiring B]
    [Algebra F A] [Algebra F B] [Monoid S] [Monoid T]
    (𝒜 : Additive S → Submodule F A) (ℬ : Additive T → Submodule F B)
    (f : S →* T) (φ : A →ₐ[F] B) :
    IsGradeCompatible 𝒜 ℬ f φ =
      (∀ (s : S) ⦃a : A⦄, a ∈ 𝒜 (Additive.ofMul s) → φ a ∈ ℬ (Additive.ofMul (f s))) := rfl

/-- The subalgebra range of any `f`-compatible `F`-algebra homomorphism is homogeneous. -/
theorem IsGradeCompatible.isHomogeneous_range {F A B S T : Type*} [CommSemiring F]
    [Semiring A] [Semiring B] [Algebra F A] [Algebra F B]
    [DecidableEq S] [DecidableEq T] [Monoid S] [Monoid T]
    {𝒜 : Additive S → Submodule F A} {ℬ : Additive T → Submodule F B}
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] {f : S →* T} {φ : A →ₐ[F] B}
    (hφ : IsGradeCompatible 𝒜 ℬ f φ) :
    DirectSum.SetLike.IsHomogeneous ℬ φ.range := by
  rintro j _ ⟨a, rfl⟩
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero =>
    change (DirectSum.decompose ℬ (φ 0) j : B) ∈ φ.range
    rw [map_zero, DirectSum.decompose_zero, DirectSum.zero_apply, Submodule.coe_zero]
    exact zero_mem _
  | @homogeneous i x =>
    change (DirectSum.decompose ℬ (φ x) j : B) ∈ φ.range
    have hmem : φ x ∈ ℬ (Additive.ofMul (f i.toMul)) := hφ i.toMul x.2
    by_cases hj : Additive.ofMul (f i.toMul) = j
    · subst hj; rw [DirectSum.decompose_of_mem_same ℬ hmem]; exact ⟨x, rfl⟩
    · rw [DirectSum.decompose_of_mem_ne ℬ hmem hj]; exact zero_mem _
  | add a₁ a₂ ih₁ ih₂ =>
    change (DirectSum.decompose ℬ (φ (a₁ + a₂)) j : B) ∈ φ.range
    rw [map_add, DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add]
    exact add_mem ih₁ ih₂

section DifferentMonoids

variable {F A B C R S T : Type*} [CommSemiring F]
  [Semiring A] [Semiring B] [Semiring C] [Algebra F A] [Algebra F B] [Algebra F C]
  [DecidableEq R] [DecidableEq S] [DecidableEq T] [Monoid R] [Monoid S] [Monoid T]

/-- Twisting an `f`-compatible `F`-algebra homomorphism `φ : A →ₐ[F] B` by `μ ∈ Z²(T, Fˣ)`
produces `φ' : A_{μ^f} →ₐ[F] B_μ` coinciding with `φ` on the underlying `F`-modules. -/
@[expose] def twistCompatibleAlgHom
    (𝒜 : Additive S → Submodule F A) (ℬ : Additive T → Submodule F B)
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] (f : S →* T) (φ : A →ₐ[F] B)
    (hφ : IsGradeCompatible 𝒜 ℬ f φ) (μ : MonoidTwoCocycle T Fˣ) :
    CocycleTwist 𝒜 (μ.comap f) →ₐ[F] CocycleTwist ℬ μ where
  toFun x := CocycleTwist.ofUntwisted (φ x.toUntwisted)
  map_one' := by exact CocycleTwist.ext (map_one φ)
  map_zero' := by exact CocycleTwist.ext (map_zero φ)
  map_add' x y := by exact CocycleTwist.ext (map_add φ x.toUntwisted y.toUntwisted)
  commutes' r := by exact CocycleTwist.ext (φ.commutes r)
  map_mul' := by
    let L : A →ₗ[F] A →ₗ[F] B := LinearMap.compr₂ (twistMulLinear 𝒜 (μ.comap f)) φ.toLinearMap
    let R : A →ₗ[F] A →ₗ[F] B := (twistMulLinear ℬ μ).compl₂ φ.toLinearMap ∘ₗ φ.toLinearMap
    suffices hLR : L = R from fun x y ↦ CocycleTwist.ext congr($hLR x.toUntwisted y.toUntwisted)
    refine gradedBilinear_ext 𝒜 fun s₁ s₂ a₁ a₂ ha₁ ha₂ ↦ ?_
    change φ (twistMulLinear 𝒜 (μ.comap f) a₁ a₂) = twistMulLinear ℬ μ (φ a₁) (φ a₂)
    rw [CocycleTwist.twistMulLinear_of_mem 𝒜 (μ.comap f) ha₁ ha₂, map_smul, map_mul,
      CocycleTwist.twistMulLinear_of_mem ℬ μ (hφ s₁ ha₁) (hφ s₂ ha₂), MonoidTwoCocycle.comap_apply]

/-- `twistCompatibleAlgHom` acts as `ofUntwisted a ↦ ofUntwisted (φ a)`. -/
@[simp, grind =] theorem twistCompatibleAlgHom_ofUntwisted (𝒜 : Additive S → Submodule F A)
    (ℬ : Additive T → Submodule F B) [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
    (f : S →* T) (φ : A →ₐ[F] B) (hφ : IsGradeCompatible 𝒜 ℬ f φ)
    (μ : MonoidTwoCocycle T Fˣ) (a : A) :
    twistCompatibleAlgHom 𝒜 ℬ f φ hφ μ (CocycleTwist.ofUntwisted a) =
      CocycleTwist.ofUntwisted (φ a) := rfl

/-- `twistCompatibleAlgHom` remains `f`-compatible with respect to the twisted gradings. -/
theorem isGradeCompatible_twistCompatibleAlgHom (𝒜 : Additive S → Submodule F A)
    (ℬ : Additive T → Submodule F B) [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
    (f : S →* T) (φ : A →ₐ[F] B) (hφ : IsGradeCompatible 𝒜 ℬ f φ) (μ : MonoidTwoCocycle T Fˣ) :
    IsGradeCompatible (CocycleTwist.grade 𝒜 (μ.comap f)) (CocycleTwist.grade ℬ μ)
      f (twistCompatibleAlgHom 𝒜 ℬ f φ hφ μ) :=
  fun s _ ha ↦ hφ s ha

/-- `twistCompatibleAlgHom` is uniquely determined by its action on `ofUntwisted`. -/
theorem twistCompatibleAlgHom_unique (𝒜 : Additive S → Submodule F A)
    (ℬ : Additive T → Submodule F B) [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
    (f : S →* T) (φ : A →ₐ[F] B) (hφ : IsGradeCompatible 𝒜 ℬ f φ) (μ : MonoidTwoCocycle T Fˣ)
    (ψ : CocycleTwist 𝒜 (μ.comap f) →ₐ[F] CocycleTwist ℬ μ)
    (hψ : ∀ a : A, ψ (CocycleTwist.ofUntwisted a) = CocycleTwist.ofUntwisted (φ a)) :
    ψ = twistCompatibleAlgHom 𝒜 ℬ f φ hφ μ :=
  AlgHom.ext fun x ↦ hψ x.toUntwisted

/-- Functoriality of `twistCompatibleAlgHom` on the identity morphism. -/
@[simp] theorem twistCompatibleAlgHom_id (𝒜 : Additive S → Submodule F A) [GradedAlgebra 𝒜]
    (μ : MonoidTwoCocycle S Fˣ) :
    twistCompatibleAlgHom 𝒜 𝒜 (MonoidHom.id S) (AlgHom.id F A) (fun _ _ ha ↦ ha) μ =
      AlgHom.id F (CocycleTwist 𝒜 μ) :=
  AlgHom.ext fun _ ↦ rfl

/-- Composition functoriality of `twistCompatibleAlgHom`. -/
theorem twistCompatibleAlgHom_comp (𝒜 : Additive R → Submodule F A)
    (ℬ : Additive S → Submodule F B) (𝒞 : Additive T → Submodule F C)
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] [GradedAlgebra 𝒞]
    (g : R →* S) (f : S →* T) (ψ : A →ₐ[F] B) (φ : B →ₐ[F] C)
    (hψ : IsGradeCompatible 𝒜 ℬ g ψ) (hφ : IsGradeCompatible ℬ 𝒞 f φ)
    (μ : MonoidTwoCocycle T Fˣ) :
    twistCompatibleAlgHom 𝒜 𝒞 (f.comp g) (φ.comp ψ) (fun r _ ha ↦ hφ (g r) (hψ r ha)) μ =
      (twistCompatibleAlgHom ℬ 𝒞 f φ hφ μ).comp
        (twistCompatibleAlgHom 𝒜 ℬ g ψ hψ (μ.comap f)) :=
  AlgHom.ext fun _ ↦ rfl

/-- Naturality of `twistCompatibleAlgHom` with respect to coboundary isomorphisms. -/
theorem coboundaryGradedAlgEquiv_comp_twistCompatibleAlgHom
    (𝒜 : Additive S → Submodule F A) (ℬ : Additive T → Submodule F B)
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] (f : S →* T) (φ : A →ₐ[F] B)
    (hφ : IsGradeCompatible 𝒜 ℬ f φ) {μ₁ μ₂ : MonoidTwoCocycle T Fˣ} (h : T → Fˣ)
    (hh : ∀ x y : T, μ₁ x y = (h x * h y / h (x * y)) * μ₂ x y) :
    (coboundaryGradedAlgEquiv ℬ h hh).toAlgEquiv.toAlgHom.comp
        (twistCompatibleAlgHom 𝒜 ℬ f φ hφ μ₁) =
      (twistCompatibleAlgHom 𝒜 ℬ f φ hφ μ₂).comp
        (coboundaryGradedAlgEquiv 𝒜 (h ∘ f)
          (fun s₁ s₂ ↦ by simpa [Function.comp_apply, map_mul] using hh (f s₁) (f s₂))
          ).toAlgEquiv.toAlgHom := by
  have hhf : ∀ s₁ s₂ : S, μ₁.comap f s₁ s₂ =
      ((h ∘ f) s₁ * (h ∘ f) s₂ / (h ∘ f) (s₁ * s₂)) * μ₂.comap f s₁ s₂ :=
    fun s₁ s₂ ↦ by simpa [Function.comp_apply, map_mul] using hh (f s₁) (f s₂)
  let L : A →ₗ[F] CocycleTwist ℬ μ₂ :=
    ((coboundaryGradedAlgEquiv ℬ h hh).toAlgEquiv.toAlgHom.comp
      (twistCompatibleAlgHom 𝒜 ℬ f φ hφ μ₁)).toLinearMap ∘ₗ
      (twistLinearEquiv 𝒜 (μ₁.comap f)).toLinearMap
  let R : A →ₗ[F] CocycleTwist ℬ μ₂ :=
    ((twistCompatibleAlgHom 𝒜 ℬ f φ hφ μ₂).comp
      (coboundaryGradedAlgEquiv 𝒜 (h ∘ f) hhf).toAlgEquiv.toAlgHom).toLinearMap ∘ₗ
      (twistLinearEquiv 𝒜 (μ₁.comap f)).toLinearMap
  suffices hLR : L = R from AlgHom.ext fun x ↦ congr($hLR x.toUntwisted)
  refine gradedLinearMap_ext 𝒜 fun s a ha ↦ ?_
  change coboundaryGradedAlgEquiv ℬ h hh (CocycleTwist.ofUntwisted (φ a)) =
    twistCompatibleAlgHom 𝒜 ℬ f φ hφ μ₂
      (coboundaryGradedAlgEquiv 𝒜 (h ∘ f) hhf (CocycleTwist.ofUntwisted a))
  rw [coboundaryGradedAlgEquiv_ofUntwisted h hh (hφ s ha),
    coboundaryGradedAlgEquiv_ofUntwisted (h ∘ f) hhf ha,
    map_smul, twistCompatibleAlgHom_ofUntwisted, Function.comp_apply]

end DifferentMonoids

section SameMonoid

variable {F A B C S : Type*} [CommSemiring F] [Semiring A] [Semiring B] [Semiring C]
  [Algebra F A] [Algebra F B] [Algebra F C] [DecidableEq S] [Monoid S]
  {𝒜 : Additive S → Submodule F A} {ℬ : Additive S → Submodule F B}
  {𝒞 : Additive S → Submodule F C} [GradedAlgebra 𝒜] [GradedAlgebra ℬ] [GradedAlgebra 𝒞]

/-- Any `S`-graded `F`-algebra homomorphism `φ : 𝒜 →ₐᵍ[F] ℬ` is `MonoidHom.id S`-compatible. -/
theorem isGradeCompatible_id_of_gradedAlgHom (φ : 𝒜 →ₐᵍ[F] ℬ) :
    IsGradeCompatible 𝒜 ℬ (MonoidHom.id S) φ.toAlgHom :=
  fun _ _ ha ↦ GradedFunLike.map_mem φ ha

/-- Twisting `φ : 𝒜 →ₐᵍ[F] ℬ` by `μ ∈ Z²(S, Fˣ)` yields `φ' : A_μ →ₐᵍ[F] B_μ`. -/
@[expose]
def twistGradedAlgHom (φ : 𝒜 →ₐᵍ[F] ℬ) (μ : MonoidTwoCocycle S Fˣ) :
    CocycleTwist.grade 𝒜 μ →ₐᵍ[F] CocycleTwist.grade ℬ μ where
  toAlgHom := twistCompatibleAlgHom 𝒜 ℬ (MonoidHom.id S) φ.toAlgHom
    (isGradeCompatible_id_of_gradedAlgHom φ) μ
  map_mem hx := by exact GradedFunLike.map_mem φ hx

/-- `twistGradedAlgHom φ μ` acts as `ofUntwisted a ↦ ofUntwisted (φ a)`. -/
@[simp, grind =] theorem twistGradedAlgHom_ofUntwisted (φ : 𝒜 →ₐᵍ[F] ℬ)
    (μ : MonoidTwoCocycle S Fˣ) (a : A) :
    twistGradedAlgHom φ μ (CocycleTwist.ofUntwisted a) = CocycleTwist.ofUntwisted (φ a) := rfl
/-- Twisting the identity graded algebra homomorphism gives the identity on `A_μ`. -/
@[simp] theorem twistGradedAlgHom_id (μ : MonoidTwoCocycle S Fˣ) :
    twistGradedAlgHom (GradedAlgHom.id F 𝒜) μ = GradedAlgHom.id F (CocycleTwist.grade 𝒜 μ) :=
  GradedAlgHom.ext fun _ ↦ rfl
/-- `twistGradedAlgHom` preserves composition of `S`-graded `F`-algebra homomorphisms. -/
@[simp] theorem twistGradedAlgHom_comp (ψ : ℬ →ₐᵍ[F] 𝒞) (φ : 𝒜 →ₐᵍ[F] ℬ)
    (μ : MonoidTwoCocycle S Fˣ) :
    twistGradedAlgHom (ψ.comp φ) μ = (twistGradedAlgHom ψ μ).comp (twistGradedAlgHom φ μ) :=
  GradedAlgHom.ext fun _ ↦ rfl

/-- Twisting `e : 𝒜 ≃ₐᵍ[F] ℬ` by `μ ∈ Z²(S, Fˣ)` yields `A_μ ≃ₐᵍ[F] B_μ`. -/
@[expose]
def twistGradedAlgEquiv (e : 𝒜 ≃ₐᵍ[F] ℬ) (μ : MonoidTwoCocycle S Fˣ) :
    CocycleTwist.grade 𝒜 μ ≃ₐᵍ[F] CocycleTwist.grade ℬ μ where
  __ := (twistGradedAlgHom e.toGradedAlgHom μ).toAlgHom
  invFun := twistGradedAlgHom (GradedAlgEquiv.symm e).toGradedAlgHom μ
  left_inv x := by exact CocycleTwist.ext (GradedAlgEquiv.symm_apply_apply e x.toUntwisted)
  right_inv y := by exact CocycleTwist.ext (GradedAlgEquiv.apply_symm_apply e y.toUntwisted)
  map_mem hx := by exact GradedFunLike.map_mem e hx

/-- `twistGradedAlgEquiv e μ` acts as `ofUntwisted a ↦ ofUntwisted (e a)`. -/
@[simp, grind =] theorem twistGradedAlgEquiv_ofUntwisted (e : 𝒜 ≃ₐᵍ[F] ℬ)
    (μ : MonoidTwoCocycle S Fˣ) (a : A) :
    twistGradedAlgEquiv e μ (CocycleTwist.ofUntwisted a) = CocycleTwist.ofUntwisted (e a) := rfl
/-- The inverse of `twistGradedAlgEquiv e μ` is `twistGradedAlgEquiv e.symm μ`. -/
@[simp, grind =] theorem twistGradedAlgEquiv_symm (e : 𝒜 ≃ₐᵍ[F] ℬ) (μ : MonoidTwoCocycle S Fˣ) :
    GradedAlgEquiv.symm (twistGradedAlgEquiv e μ) =
      twistGradedAlgEquiv (GradedAlgEquiv.symm e) μ := rfl

end SameMonoid

end TwistingMorphisms

end Papers.arxiv_2501_08942
