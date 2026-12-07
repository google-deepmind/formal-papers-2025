module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Imed Basdouri, Mariem Jendoubi, Ahmed
   Zahari Abdou Damdji, "Related Hom-rhizaform algebras and Rota-Baxter Operators, Hom-Rhizaform
   Family Algebras", arXiv:2512.06798, https://arxiv.org/abs/2512.06798. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Basis.Defs
public import Papers.arxiv_2512_06798.Basic

import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Basis Structure Constants, 2-Dimensional Classification, and 2D Connes Cocycles

This module formalizes the basis structure-constant equations and the 2-dimensional classification
of Hom-rhizaform algebras and their vector-valued Connes cocycles from Section 7 of Basdouri,
Jendoubi, and Damdji (`arXiv:2512.06798`), building on `Papers.arxiv_2512_06798.Basic`.

## Main declarations

- `HomSplitAlgebra.ofStructureConstants`, `isMultiplicativeSplit_basis_iff`,
  `isWeakHomRhizaform_basis_iff`, `not_source_basis_mult_eq`, `not_source_basis_rhizaform_eqs`:
  constructor from structure constants on `ι → R`, exact basis characterizations of
  multiplicativity and the weak Hom-rhizaform axioms, and counterexamples to the source
  basis-equation typos.
- `IsVectorConnesCocycle`, `isVectorConnesCocycle_def`, `isVectorConnesCocycle_iff`,
  `connesCocycleSubmodule`, `HomSplitEquiv.isVectorConnesCocycle_iff`,
  `isVectorConnesCocycle_basis_iff`: vector-valued Connes cocycles on a `HomMagma`, their
  submodule, basis characterization, and transfer along split Hom-algebra isomorphisms.
- `twoDimA1` .. `twoDimA7`, `twoDimA5EquivTwoDimA6`, `twoDim_pairwise_nonEquiv`,
  `twoDimExtraUntwisted`, `twoDimExtraZeroTwist`, `twoDimExtraUntwisted_not_equiv_classified`,
  `twoDimExtraZeroTwist_not_equiv_classified`: the seven 2-dimensional algebras of the source
  list, proof that `twoDimA4` is multiplicative, isomorphism `twoDimA5 ≃ twoDimA6`, pairwise
  non-isomorphism of the six distinct representatives, and two multiplicative Hom-rhizaform
  algebras omitted from the classification.
- `twoDimA1Cocycle` .. `twoDimA7Cocycle`,
  `isVectorConnesCocycle_twoDimA1_iff` .. `isVectorConnesCocycle_twoDimA7_iff`: exact
  characterizations of all vector-valued Connes cocycles on `twoDimA1` .. `twoDimA7` over any
  field of characteristic `0`.

## Source correspondence

- `HomRhizaformAlgebras.tex`:
  - Section 7 basis structure-constant equations: `HomSplitAlgebra.ofStructureConstants`,
    `isMultiplicativeSplit_basis_iff`, `isWeakHomRhizaform_basis_iff`,
    `not_source_basis_mult_eq`, `not_source_basis_rhizaform_eqs`.
  - Section 7 classification of 2-dimensional Hom-rhizaform algebras: `twoDimA1` .. `twoDimA7`,
    `twoDimA5EquivTwoDimA6`, `twoDim_pairwise_nonEquiv`, `twoDimExtraUntwisted`,
    `twoDimExtraZeroTwist`.
  - Section 7 classification of 2-dimensional Connes cocycles: `IsVectorConnesCocycle`,
    `twoDimA1Cocycle` .. `twoDimA7Cocycle`,
    `isVectorConnesCocycle_twoDimA1_iff` .. `isVectorConnesCocycle_twoDimA7_iff`.

## Formalization Notes

- In Section 7's basis multiplicativity equations, the factor `\alpha_{jp}` has swapped indices
  relative to `\alpha(e_j) = \sum_p \alpha_{pj} e_p`; replacing `\alpha_{pj}` by `\alpha_{jp}`
  fails even on `twoDimA1` (`not_source_basis_mult_eq`).
- In Section 7's basis Hom-rhizaform equations, several `\gamma`/`\delta` symbols and contraction
  indices are mixed up (e.g. omitting `\alpha_{pi} \delta_{jk}^q \delta_{pq}^r`); the printed
  equations fail on a genuine 2-dimensional untwisted Hom-rhizaform algebra
  (`not_source_basis_rhizaform_eqs`) and are also satisfied by non-rhizaform split Hom-algebras
  (`not_weakHomRhizaform_of_source_basis_rhizaform_eqs`).
- In the 2-dimensional classification list:
  1. `twoDimA4` has duplicate printing `e₂ ≺ e₁ = e₁` and is labeled `(nm)`, whereas `twoDimA4`
     is multiplicative (`instIsHomRhizaform_twoDimA4`).
  2. `twoDimA5` and `twoDimA6` are isomorphic via swapping `e₀ ↔ e₁` (`twoDimA5EquivTwoDimA6`),
     and both satisfy `IsWeakHomRhizaform` while failing `IsMultiplicativeSplit`.
  3. The list omits genuine multiplicative 2-dimensional Hom-rhizaform algebras such as
     `twoDimExtraUntwisted` (`e₀ ≻ e₀ = e₁`, `≺ = 0`, `α = id`) and `twoDimExtraZeroTwist`
     (`e₀ ≻ e₀ = e₀`, `≺ = 0`, `α = 0`).
-/

public section

namespace Papers.arxiv_2512_06798

universe u v w

/-! ### 1. Basis Structure-Constant Characterization and Errata Witnesses -/

section StructureConstants

namespace HomSplitAlgebra

variable {R : Type u} [CommRing R] {ι : Type w} [Fintype ι]

/-- Bilinear multiplication on `ι → R` defined by structure constants `C i j k`. -/
@[expose] def structureConstantsMul (C : ι → ι → ι → R) : (ι → R) →ₗ[R] (ι → R) →ₗ[R] (ι → R) where
  toFun x :=
    { toFun := fun y k ↦ ∑ i : ι, ∑ j : ι, x i * y j * C i j k
      map_add' := fun y₁ y₂ ↦ by
        ext k; simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r y ↦ by
        ext k; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        ring }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ by
    ext k; simp only [Pi.add_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
      add_mul, Finset.sum_add_distrib]
  map_smul' r x := LinearMap.ext fun y ↦ by
    ext k; simp only [Pi.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
      smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring

/-- Construct a `HomSplitAlgebra R (ι → R)` from twist matrix entries `αMat k i`
(`α(e_i) = ∑ k, αMat k i • e_k`) and structure constants `precC i j k`, `succC i j k`
(`e_i ≺ e_j = ∑ k, precC i j k • e_k`, `e_i ≻ e_j = ∑ k, succC i j k • e_k`). -/
@[expose] def ofStructureConstants (αMat : ι → ι → R) (precC succC : ι → ι → ι → R) :
    HomSplitAlgebra R (ι → R) where
  twist :=
    { toFun := fun x k ↦ ∑ i : ι, αMat k i * x i
      map_add' := fun x y ↦ by
        ext k; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r x ↦ by
        ext k; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_; ring }
  prec := structureConstantsMul precC
  succ := structureConstantsMul succC

/-- Coordinate evaluation of the twisting map on `ofStructureConstants`. -/
@[simp, grind =]
theorem ofStructureConstants_twist_apply (αMat : ι → ι → R) (precC succC : ι → ι → ι → R)
    (x : ι → R) (k : ι) :
    (ofStructureConstants αMat precC succC).twist x k = ∑ i : ι, αMat k i * x i := rfl

/-- Coordinate evaluation of `prec` on `ofStructureConstants`. -/
@[simp, grind =]
theorem ofStructureConstants_prec_apply (αMat : ι → ι → R) (precC succC : ι → ι → ι → R)
    (x y : ι → R) (k : ι) :
    (ofStructureConstants αMat precC succC).prec x y k =
      ∑ i : ι, ∑ j : ι, x i * y j * precC i j k := rfl

/-- Coordinate evaluation of `succ` on `ofStructureConstants`. -/
@[simp, grind =]
theorem ofStructureConstants_succ_apply (αMat : ι → ι → R) (precC succC : ι → ι → ι → R)
    (x y : ι → R) (k : ι) :
    (ofStructureConstants αMat precC succC).succ x y k =
      ∑ i : ι, ∑ j : ι, x i * y j * succC i j k := rfl

/-- Action of `ofStructureConstants.twist` on the `i`-th standard basis vector `Pi.single i 1`. -/
theorem ofStructureConstants_twist_single [DecidableEq ι] (αMat : ι → ι → R)
    (precC succC : ι → ι → ι → R) (i k : ι) :
    (ofStructureConstants αMat precC succC).twist (Pi.single i (1 : R)) k = αMat k i := by
  simp [Pi.single_apply]

/-- Action of `ofStructureConstants.prec` on standard basis vectors `Pi.single i 1`,
`Pi.single j 1`. -/
theorem ofStructureConstants_prec_single [DecidableEq ι] (αMat : ι → ι → R)
    (precC succC : ι → ι → ι → R) (i j k : ι) :
    (ofStructureConstants αMat precC succC).prec
      (Pi.single i (1 : R)) (Pi.single j (1 : R)) k = precC i j k := by
  simp [Pi.single_apply]

/-- Action of `ofStructureConstants.succ` on standard basis vectors `Pi.single i 1`,
`Pi.single j 1`. -/
theorem ofStructureConstants_succ_single [DecidableEq ι] (αMat : ι → ι → R)
    (precC succC : ι → ι → ι → R) (i j k : ι) :
    (ofStructureConstants αMat precC succC).succ
      (Pi.single i (1 : R)) (Pi.single j (1 : R)) k = succC i j k := by
  simp [Pi.single_apply]

end HomSplitAlgebra

section BasisIff

variable {R : Type u} [CommRing R] {A : Type v} [AddCommGroup A] [Module R A] {ι : Type w}

private theorem basis_bilin_forall_iff (b : Module.Basis ι R A) (L Rhs : A →ₗ[R] A →ₗ[R] A) :
    (∀ x y : A, L x y = Rhs x y) ↔ ∀ i j : ι, L (b i) (b j) = Rhs (b i) (b j) := by
  constructor
  · intro h i j; exact h (b i) (b j)
  · intro h x y
    have hx : ∀ j : ι, L x (b j) = Rhs x (b j) := fun j ↦
      LinearMap.congr_fun (b.ext fun i ↦ by simpa using h i j : L.flip (b j) = Rhs.flip (b j)) x
    exact LinearMap.congr_fun (b.ext hx) y

private theorem basis_trilin_zero_iff (b : Module.Basis ι R A)
    (T : A →ₗ[R] A →ₗ[R] A →ₗ[R] A) :
    (∀ x y z : A, T x y z = 0) ↔ ∀ i j k : ι, T (b i) (b j) (b k) = 0 := by
  constructor
  · intro h i j k; exact h (b i) (b j) (b k)
  · intro h x y z
    have h₁ : ∀ j k : ι, T x (b j) (b k) = 0 := fun j k ↦ by
      let f : A →ₗ[R] A :=
        { toFun := fun a ↦ T a (b j) (b k)
          map_add' := fun a₁ a₂ ↦ by simp
          map_smul' := fun r a ↦ by simp }
      have hf : f = 0 := b.ext fun i ↦ by simpa [f] using h i j k
      exact LinearMap.congr_fun hf x
    have h₂ : ∀ k : ι, T x y (b k) = 0 := fun k ↦ by
      let g : A →ₗ[R] A :=
        { toFun := fun a ↦ T x a (b k)
          map_add' := fun a₁ a₂ ↦ by simp
          map_smul' := fun r a ↦ by simp }
      have hg : g = 0 := b.ext fun j ↦ by simpa [g] using h₁ j k
      exact LinearMap.congr_fun hg y
    have h₃ : T x y = 0 := b.ext fun k ↦ by simpa using h₂ k
    exact LinearMap.congr_fun h₃ z

private def trilinLeft (op₁ op₂ : A →ₗ[R] A →ₗ[R] A) (f : A →ₗ[R] A) :
    A →ₗ[R] A →ₗ[R] A →ₗ[R] A where
  toFun x :=
    { toFun := fun y ↦ (op₂ (op₁ x y)).comp f
      map_add' := fun y₁ y₂ ↦ LinearMap.ext fun z ↦ by simp
      map_smul' := fun r y ↦ LinearMap.ext fun z ↦ by simp }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ LinearMap.ext fun z ↦ by simp
  map_smul' r x := LinearMap.ext fun y ↦ LinearMap.ext fun z ↦ by simp

private def trilinRight (op₁ op₂ : A →ₗ[R] A →ₗ[R] A) (f : A →ₗ[R] A) :
    A →ₗ[R] A →ₗ[R] A →ₗ[R] A where
  toFun x :=
    { toFun := fun y ↦
        { toFun := fun z ↦ op₂ (f x) (op₁ y z)
          map_add' := fun z₁ z₂ ↦ by simp
          map_smul' := fun r z ↦ by simp }
      map_add' := fun y₁ y₂ ↦ LinearMap.ext fun z ↦ by simp
      map_smul' := fun r y ↦ LinearMap.ext fun z ↦ by simp }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ LinearMap.ext fun z ↦ by simp
  map_smul' r x := LinearMap.ext fun y ↦ LinearMap.ext fun z ↦ by simp

private def trilinCyclic (op₁ op₂ : A →ₗ[R] A →ₗ[R] A) (f : A →ₗ[R] A) :
    A →ₗ[R] A →ₗ[R] A →ₗ[R] A where
  toFun a :=
    { toFun := fun b ↦
        { toFun := fun c ↦
            op₂ (op₁ a b) (f c) + op₂ (op₁ b c) (f a) + op₂ (op₁ c a) (f b)
          map_add' := fun c₁ c₂ ↦ by simp only [map_add, LinearMap.add_apply]; abel
          map_smul' := fun r c ↦ by simp only [map_smul, LinearMap.smul_apply, smul_add]; rfl }
      map_add' := fun b₁ b₂ ↦ LinearMap.ext fun c ↦ by
        simp only [map_add, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]; abel
      map_smul' := fun r b ↦ LinearMap.ext fun c ↦ by
        simp only [map_smul, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk,
          RingHom.id_apply, smul_add] }
  map_add' a₁ a₂ := LinearMap.ext fun b ↦ LinearMap.ext fun c ↦ by
    simp only [map_add, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]; abel
  map_smul' r a := LinearMap.ext fun b ↦ LinearMap.ext fun c ↦ by
    simp only [map_smul, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk,
      RingHom.id_apply, smul_add]

private theorem basis_repr_twist_op [Fintype ι] (f : A →ₗ[R] A)
    (op : A →ₗ[R] A →ₗ[R] A) (b : Module.Basis ι R A) (i j q : ι) :
    b.repr (f (op (b i) (b j))) q =
      ∑ k : ι, b.repr (op (b i) (b j)) k * b.repr (f (b k)) q := by
  conv_lhs => rw [← b.sum_repr (op (b i) (b j))]
  simp only [map_sum, map_smul, Finset.sum_apply', Finsupp.smul_apply, smul_eq_mul]

private theorem basis_repr_bilin [Fintype ι] (op : A →ₗ[R] A →ₗ[R] A)
    (b : Module.Basis ι R A) (u v : A) (r : ι) :
    b.repr (op u v) r =
      ∑ p : ι, ∑ q : ι, b.repr u p * b.repr v q * b.repr (op (b p) (b q)) r := by
  conv_lhs => rw [← b.sum_repr u, ← b.sum_repr v]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply',
    Finsupp.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  ring

private theorem basis_map_op_eq_iff [Fintype ι] (f : A →ₗ[R] A)
    (op : A →ₗ[R] A →ₗ[R] A) (b : Module.Basis ι R A) :
    (∀ x y : A, f (op x y) = op (f x) (f y)) ↔
      ∀ i j q : ι,
        ∑ k : ι, b.repr (op (b i) (b j)) k * b.repr (f (b k)) q =
          ∑ k : ι, ∑ p : ι,
            b.repr (f (b i)) k * b.repr (f (b j)) p * b.repr (op (b k) (b p)) q := by
  let L : A →ₗ[R] A →ₗ[R] A :=
    { toFun := fun x ↦ f.comp (op x)
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by simp
      map_smul' := fun r x ↦ LinearMap.ext fun y ↦ by simp }
  let Rhs : A →ₗ[R] A →ₗ[R] A :=
    { toFun := fun x ↦ (op (f x)).comp f
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by simp
      map_smul' := fun r x ↦ LinearMap.ext fun y ↦ by simp }
  change (∀ x y : A, L x y = Rhs x y) ↔ _
  rw [basis_bilin_forall_iff b L Rhs]
  constructor
  · intro h i j q
    have hq := congrArg (fun v ↦ b.repr v q) (h i j)
    change b.repr (f (op (b i) (b j))) q = b.repr (op (f (b i)) (f (b j))) q at hq
    rwa [basis_repr_twist_op, basis_repr_bilin] at hq
  · intro h i j
    refine b.ext_elem fun q ↦ ?_
    change b.repr (f (op (b i) (b j))) q = b.repr (op (f (b i)) (f (b j))) q
    rw [basis_repr_twist_op, basis_repr_bilin]
    exact h i j q

/-- Basis structure-constant characterization of `IsMultiplicativeSplit` for any
`HomSplitAlgebra R A` and basis `b : Module.Basis ι R A`, with `α(e_i) = ∑ j, αMat j i • e_j`,
`e_i ≻ e_j = ∑ k, γ i j k • e_k`, and `e_i ≺ e_j = ∑ k, δ i j k • e_k`. -/
theorem isMultiplicativeSplit_basis_iff [Fintype ι]
    (D : HomSplitAlgebra R A) (b : Module.Basis ι R A) :
    D.IsMultiplicativeSplit ↔
      let αMat : ι → ι → R := fun j i ↦ b.repr (D.twist (b i)) j
      let γ : ι → ι → ι → R := fun i j k ↦ b.repr (D.succ (b i) (b j)) k
      let δ : ι → ι → ι → R := fun i j k ↦ b.repr (D.prec (b i) (b j)) k
      (∀ i j q : ι,
        ∑ k : ι, γ i j k * αMat q k =
          ∑ k : ι, ∑ p : ι, αMat k i * αMat p j * γ k p q) ∧
      (∀ i j q : ι,
        ∑ k : ι, δ i j k * αMat q k =
          ∑ k : ι, ∑ p : ι, αMat k i * αMat p j * δ k p q) := by
  rw [HomSplitAlgebra.isMultiplicativeSplit_iff, basis_map_op_eq_iff D.twist D.prec b,
    basis_map_op_eq_iff D.twist D.succ b, and_comm]

private theorem basis_repr_trilinLeft [Fintype ι] (op₁ op₂ : A →ₗ[R] A →ₗ[R] A)
    (f : A →ₗ[R] A) (b : Module.Basis ι R A) (i j k r : ι) :
    b.repr (trilinLeft op₁ op₂ f (b i) (b j) (b k)) r =
      ∑ p : ι, ∑ q : ι,
        b.repr (op₁ (b i) (b j)) p * b.repr (f (b k)) q * b.repr (op₂ (b p) (b q)) r :=
  basis_repr_bilin op₂ b (op₁ (b i) (b j)) (f (b k)) r

private theorem basis_repr_trilinRight [Fintype ι] (op₁ op₂ : A →ₗ[R] A →ₗ[R] A)
    (f : A →ₗ[R] A) (b : Module.Basis ι R A) (i j k r : ι) :
    b.repr (trilinRight op₁ op₂ f (b i) (b j) (b k)) r =
      ∑ p : ι, ∑ q : ι,
        b.repr (f (b i)) p * b.repr (op₁ (b j) (b k)) q * b.repr (op₂ (b p) (b q)) r :=
  basis_repr_bilin op₂ b (f (b i)) (op₁ (b j) (b k)) r

private theorem basis_trilin_add_iff (b : Module.Basis ι R A)
    (T₁ T₂ : A →ₗ[R] A →ₗ[R] A →ₗ[R] A) :
    (∀ i j k : ι, (T₁ + T₂) (b i) (b j) (b k) = 0) ↔
      ∀ i j k r : ι,
        b.repr (T₁ (b i) (b j) (b k)) r + b.repr (T₂ (b i) (b j) (b k)) r = 0 := by
  constructor
  · intro h i j k r
    have hr := congrArg (fun v ↦ b.repr v r) (h i j k)
    simpa only [LinearMap.add_apply, map_add, Finsupp.add_apply, map_zero,
      Finsupp.zero_apply] using hr
  · intro h i j k
    refine b.ext_elem fun r ↦ ?_
    simpa only [LinearMap.add_apply, map_add, Finsupp.add_apply, map_zero,
      Finsupp.zero_apply] using h i j k r

/-- Basis structure-constant characterization of `IsWeakHomRhizaform` for any
`HomSplitAlgebra R A` and basis `b : Module.Basis ι R A`. -/
theorem isWeakHomRhizaform_basis_iff [Fintype ι]
    (D : HomSplitAlgebra R A) (b : Module.Basis ι R A) :
    D.IsWeakHomRhizaform ↔
      let αMat : ι → ι → R := fun j i ↦ b.repr (D.twist (b i)) j
      let γ : ι → ι → ι → R := fun i j k ↦ b.repr (D.succ (b i) (b j)) k
      let δ : ι → ι → ι → R := fun i j k ↦ b.repr (D.prec (b i) (b j)) k
      (∀ i j k r : ι,
        ∑ p : ι, ∑ q : ι,
          ((γ i j p + δ i j p) * αMat q k * γ p q r + αMat p i * γ j k q * γ p q r) = 0) ∧
      (∀ i j k r : ι,
        ∑ p : ι, ∑ q : ι,
          (αMat p i * (γ j k q + δ j k q) * δ p q r + δ i j p * αMat q k * δ p q r) = 0) ∧
      (∀ i j k r : ι,
        ∑ p : ι, ∑ q : ι,
          (αMat p i * δ j k q * γ p q r + γ i j p * αMat q k * δ p q r) = 0) := by
  let T₁ := trilinLeft D.totalMul D.succ D.twist + trilinRight D.succ D.succ D.twist
  let T₂ := trilinRight D.totalMul D.prec D.twist + trilinLeft D.prec D.prec D.twist
  let T₃ := trilinRight D.prec D.succ D.twist + trilinLeft D.succ D.prec D.twist
  have h1 :
      (∀ x y z : A,
        D.succ (D.succ x y + D.prec x y) (D.twist z) = -D.succ (D.twist x) (D.succ y z)) ↔
        ∀ x y z : A, T₁ x y z = 0 := forall₃_congr fun _ _ _ ↦ eq_neg_iff_add_eq_zero
  have h2 :
      (∀ x y z : A,
        D.prec (D.twist x) (D.succ y z + D.prec y z) = -D.prec (D.prec x y) (D.twist z)) ↔
        ∀ x y z : A, T₂ x y z = 0 := forall₃_congr fun _ _ _ ↦ eq_neg_iff_add_eq_zero
  have h3 :
      (∀ x y z : A, D.succ (D.twist x) (D.prec y z) = -D.prec (D.succ x y) (D.twist z)) ↔
        ∀ x y z : A, T₃ x y z = 0 := forall₃_congr fun _ _ _ ↦ eq_neg_iff_add_eq_zero
  rw [HomSplitAlgebra.isWeakHomRhizaform_iff, h1, h2, h3,
    basis_trilin_zero_iff b T₁, basis_trilin_zero_iff b T₂, basis_trilin_zero_iff b T₃,
    basis_trilin_add_iff, basis_trilin_add_iff, basis_trilin_add_iff]
  simp_rw [basis_repr_trilinLeft, basis_repr_trilinRight, HomSplitAlgebra.totalMul_apply,
    map_add, Finsupp.add_apply, ← Finset.sum_add_distrib]

end BasisIff

end StructureConstants

/-! ### 2. Vector-Valued Connes Cocycles -/

section VectorConnesCocycles

variable {R : Type u} [CommRing R] {A : Type v} [AddCommGroup A] [Module R A]

/-- A vector-valued *Connes cocycle* on a Hom-magma `H = (A, *, α)` is an `R`-bilinear map
`ω : A →ₗ[R] A →ₗ[R] A` satisfying twist equivariance `α(ω(x, y)) = ω(α(x), α(y))` and the
cyclic cocycle identity `ω(a * b, α(c)) + ω(b * c, α(a)) + ω(c * a, α(b)) = 0`. -/
@[expose] def IsVectorConnesCocycle (H : HomMagma R A) (ω : A →ₗ[R] A →ₗ[R] A) : Prop :=
  (∀ x y : A, H.twist (ω x y) = ω (H.twist x) (H.twist y)) ∧
  (∀ a b c : A,
    ω (H.mul a b) (H.twist c) + ω (H.mul b c) (H.twist a) + ω (H.mul c a) (H.twist b) = 0)

/-- Definitional unfolding of `IsVectorConnesCocycle`. -/
theorem isVectorConnesCocycle_def (H : HomMagma R A) (ω : A →ₗ[R] A →ₗ[R] A) :
    IsVectorConnesCocycle H ω =
      ((∀ x y : A, H.twist (ω x y) = ω (H.twist x) (H.twist y)) ∧
       (∀ a b c : A,
         ω (H.mul a b) (H.twist c) + ω (H.mul b c) (H.twist a) +
           ω (H.mul c a) (H.twist b) = 0)) := rfl

/-- Characterization of `IsVectorConnesCocycle`. -/
@[simp, grind =]
theorem isVectorConnesCocycle_iff (H : HomMagma R A) (ω : A →ₗ[R] A →ₗ[R] A) :
    IsVectorConnesCocycle H ω ↔
      (∀ x y : A, H.twist (ω x y) = ω (H.twist x) (H.twist y)) ∧
      (∀ a b c : A,
        ω (H.mul a b) (H.twist c) + ω (H.mul b c) (H.twist a) +
          ω (H.mul c a) (H.twist b) = 0) :=
  Iff.rfl

/-- The `R`-submodule of all vector-valued Connes cocycles on a Hom-magma `H`. -/
@[expose] def connesCocycleSubmodule (H : HomMagma R A) : Submodule R (A →ₗ[R] A →ₗ[R] A) where
  carrier := {ω | IsVectorConnesCocycle H ω}
  zero_mem' := ⟨fun _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩
  add_mem' {ω₁ ω₂} h₁ h₂ := by
    refine ⟨fun x y ↦ ?_, fun a b c ↦ ?_⟩
    · simp only [LinearMap.add_apply, map_add, h₁.1 x y, h₂.1 x y]
    · have hc₁ := h₁.2 a b c
      have hc₂ := h₂.2 a b c
      simp only [LinearMap.add_apply]
      calc
        _ = (ω₁ (H.mul a b) (H.twist c) + ω₁ (H.mul b c) (H.twist a) +
              ω₁ (H.mul c a) (H.twist b)) +
            (ω₂ (H.mul a b) (H.twist c) + ω₂ (H.mul b c) (H.twist a) +
              ω₂ (H.mul c a) (H.twist b)) := by abel
        _ = 0 := by rw [hc₁, hc₂, add_zero]
  smul_mem' r {ω} h := by
    refine ⟨fun x y ↦ ?_, fun a b c ↦ ?_⟩
    · simp only [LinearMap.smul_apply, map_smul, h.1 x y]
    · have hc := h.2 a b c
      simp only [LinearMap.smul_apply]
      rw [← smul_add, ← smul_add, hc, smul_zero]

/-- Membership characterization for `connesCocycleSubmodule`. -/
@[simp, grind =]
theorem mem_connesCocycleSubmodule (H : HomMagma R A) (ω : A →ₗ[R] A →ₗ[R] A) :
    ω ∈ connesCocycleSubmodule H ↔ IsVectorConnesCocycle H ω :=
  Iff.rfl

/-- Basis characterization of `IsVectorConnesCocycle` for a Hom-magma `H` and basis `b`. -/
theorem isVectorConnesCocycle_basis_iff {ι : Type w}
    (H : HomMagma R A) (b : Module.Basis ι R A) (ω : A →ₗ[R] A →ₗ[R] A) :
    IsVectorConnesCocycle H ω ↔
      (∀ i j : ι, H.twist (ω (b i) (b j)) = ω (H.twist (b i)) (H.twist (b j))) ∧
      (∀ i j k : ι,
        ω (H.mul (b i) (b j)) (H.twist (b k)) +
        ω (H.mul (b j) (b k)) (H.twist (b i)) +
        ω (H.mul (b k) (b i)) (H.twist (b j)) = 0) := by
  let L : A →ₗ[R] A →ₗ[R] A :=
    { toFun := fun x ↦ H.twist.comp (ω x)
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by simp
      map_smul' := fun r x ↦ LinearMap.ext fun y ↦ by simp }
  let Rhs : A →ₗ[R] A →ₗ[R] A :=
    { toFun := fun x ↦ (ω (H.twist x)).comp H.twist
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by simp
      map_smul' := fun r x ↦ LinearMap.ext fun y ↦ by simp }
  have h1 : (∀ x y : A, H.twist (ω x y) = ω (H.twist x) (H.twist y)) ↔
      ∀ i j : ι, H.twist (ω (b i) (b j)) = ω (H.twist (b i)) (H.twist (b j)) :=
    basis_bilin_forall_iff b L Rhs
  have h2 : (∀ a b' c : A,
      ω (H.mul a b') (H.twist c) + ω (H.mul b' c) (H.twist a) +
        ω (H.mul c a) (H.twist b') = 0) ↔
      ∀ i j k : ι,
        ω (H.mul (b i) (b j)) (H.twist (b k)) +
        ω (H.mul (b j) (b k)) (H.twist (b i)) +
        ω (H.mul (b k) (b i)) (H.twist (b j)) = 0 :=
    basis_trilin_zero_iff b (trilinCyclic H.mul ω H.twist)
  rw [isVectorConnesCocycle_iff, h1, h2]

namespace HomSplitEquiv

variable {B : Type w} [AddCommGroup B] [Module R B]
  {D₁ : HomSplitAlgebra R A} {D₂ : HomSplitAlgebra R B}

/-- An equivalence of split Hom-algebras preserves the total multiplication. -/
theorem map_totalMagma_mul (e : HomSplitEquiv D₁ D₂) (x y : A) :
    e (D₁.totalMagma.mul x y) = D₂.totalMagma.mul (e x) (e y) := by
  simp only [HomSplitAlgebra.totalMagma_mul, e.map_add, e.map_succ, e.map_prec]

/-- Transport an `R`-bilinear map `ω : A →ₗ[R] A →ₗ[R] A` along a split Hom-algebra equivalence
`e : HomSplitEquiv D₁ D₂` via `x ↦ y ↦ e (ω (e.symm x) (e.symm y))`. -/
@[expose] def mapBilinear (e : HomSplitEquiv D₁ D₂) (ω : A →ₗ[R] A →ₗ[R] A) :
    B →ₗ[R] B →ₗ[R] B where
  toFun x :=
    e.toLinearEquiv.toLinearMap.comp ((ω (e.symm x)).comp e.symm.toLinearEquiv.toLinearMap)
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ by simp
  map_smul' r x := LinearMap.ext fun y ↦ by simp

/-- Evaluation of `HomSplitEquiv.mapBilinear`. -/
@[simp, grind =]
theorem mapBilinear_apply (e : HomSplitEquiv D₁ D₂) (ω : A →ₗ[R] A →ₗ[R] A) (x y : B) :
    e.mapBilinear ω x y = e (ω (e.symm x) (e.symm y)) := rfl

private theorem isVectorConnesCocycle_forward {C₁ : Type*} [AddCommGroup C₁] [Module R C₁]
    {C₂ : Type*} [AddCommGroup C₂] [Module R C₂]
    {E₁ : HomSplitAlgebra R C₁} {E₂ : HomSplitAlgebra R C₂}
    (e : HomSplitEquiv E₁ E₂) (ω : C₁ →ₗ[R] C₁ →ₗ[R] C₁)
    (h : IsVectorConnesCocycle E₁.totalMagma ω) :
    IsVectorConnesCocycle E₂.totalMagma (e.mapBilinear ω) := by
  refine ⟨fun x y ↦ ?_, fun a b c ↦ ?_⟩
  · have h1 := congrArg e (h.1 (e.symm x) (e.symm y))
    simpa only [HomSplitAlgebra.totalMagma_twist, e.map_twist, e.symm.map_twist,
      e.apply_symm_apply, mapBilinear_apply] using h1
  · have h2 := congrArg e (h.2 (e.symm a) (e.symm b) (e.symm c))
    simp only [e.map_add, e.map_zero, HomSplitAlgebra.totalMagma_twist] at h2
    simpa only [mapBilinear_apply, HomSplitAlgebra.totalMagma_twist, e.symm.map_twist,
      e.symm.map_totalMagma_mul] using h2

/-- Transfer of `IsVectorConnesCocycle` along a split Hom-algebra equivalence. -/
theorem isVectorConnesCocycle_iff (e : HomSplitEquiv D₁ D₂) (ω : A →ₗ[R] A →ₗ[R] A) :
    IsVectorConnesCocycle D₁.totalMagma ω ↔
      IsVectorConnesCocycle D₂.totalMagma (e.mapBilinear ω) := by
  refine ⟨isVectorConnesCocycle_forward e ω, fun h ↦ ?_⟩
  have hω : e.symm.mapBilinear (e.mapBilinear ω) = ω :=
    LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ by simp [mapBilinear_apply]
  simpa only [hω] using isVectorConnesCocycle_forward e.symm (e.mapBilinear ω) h

end HomSplitEquiv

end VectorConnesCocycles

/-! ### 3. 2-Dimensional Hom-Rhizaform Algebras and Classification Analysis -/

section TwoDimAlgebras

section Helpers

variable (R : Type u) [CommRing R]

/-- Build an `R`-linear endomorphism of `Fin 2 → R` from its matrix entries `a₀₀, a₀₁, a₁₀, a₁₁`
(`x ↦ ![a₀₀ * x 0 + a₀₁ * x 1, a₁₀ * x 0 + a₁₁ * x 1]`). -/
@[expose] def twoDimLinearMap (a₀₀ a₀₁ a₁₀ a₁₁ : R) : (Fin 2 → R) →ₗ[R] (Fin 2 → R) where
  toFun x := ![a₀₀ * x 0 + a₀₁ * x 1, a₁₀ * x 0 + a₁₁ * x 1]
  map_add' x y := by ext i; fin_cases i <;> (simp; ring)
  map_smul' r x := by ext i; fin_cases i <;> (simp; ring)

/-- Build an `R`-bilinear multiplication on `Fin 2 → R` from structure constants
`c000 .. c111` where the `0`-th coordinate is
`c000*x0*y0 + c010*x0*y1 + c100*x1*y0 + c110*x1*y1` and the `1`-st coordinate is
`c001*x0*y0 + c011*x0*y1 + c101*x1*y0 + c111*x1*y1`. -/
@[expose] def twoDimBilinMap (c000 c010 c100 c110 c001 c011 c101 c111 : R) :
    (Fin 2 → R) →ₗ[R] (Fin 2 → R) →ₗ[R] (Fin 2 → R) where
  toFun x :=
    { toFun := fun y ↦
        ![c000 * x 0 * y 0 + c010 * x 0 * y 1 + c100 * x 1 * y 0 + c110 * x 1 * y 1,
          c001 * x 0 * y 0 + c011 * x 0 * y 1 + c101 * x 1 * y 0 + c111 * x 1 * y 1]
      map_add' y₁ y₂ := by ext i; fin_cases i <;> (simp; ring)
      map_smul' r y := by ext i; fin_cases i <;> (simp; ring) }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ by ext i; fin_cases i <;> (simp; ring)
  map_smul' r x := LinearMap.ext fun y ↦ by ext i; fin_cases i <;> (simp; ring)

end Helpers

variable (R : Type u) [CommRing R]

/-- Representative `A₁(m)`: `e₁ ≻ e₁ = e₀`, `e₁ ≺ e₁ = e₀`, `α(e₀) = e₀`, `α(e₁) = e₀ + e₁`. -/
@[expose] def twoDimA1 : HomSplitAlgebra R (Fin 2 → R) where
  twist := twoDimLinearMap R 1 1 0 1
  prec := twoDimBilinMap R 0 0 0 1 0 0 0 0
  succ := twoDimBilinMap R 0 0 0 1 0 0 0 0

/-- Representative `A₂(m)`: `e₀ ≻ e₁ = e₀`, `e₁ ≻ e₀ = e₀`, `e₁ ≻ e₁ = e₀`, `e₀ ≺ e₁ = e₀`,
`α(e₀) = 0`, `α(e₁) = e₀`. -/
@[expose] def twoDimA2 : HomSplitAlgebra R (Fin 2 → R) where
  twist := twoDimLinearMap R 0 1 0 0
  prec := twoDimBilinMap R 0 1 0 0 0 0 0 0
  succ := twoDimBilinMap R 0 1 1 1 0 0 0 0

/-- Representative `A₃(m)`: `e₀ ≻ e₁ = e₀`, `e₁ ≻ e₀ = e₀`, `e₁ ≻ e₁ = e₀`, `e₀ ≺ e₁ = e₀`,
`e₁ ≺ e₀ = e₀`, `α(e₀) = 0`, `α(e₁) = e₀`. -/
@[expose] def twoDimA3 : HomSplitAlgebra R (Fin 2 → R) where
  twist := twoDimLinearMap R 0 1 0 0
  prec := twoDimBilinMap R 0 1 1 0 0 0 0 0
  succ := twoDimBilinMap R 0 1 1 1 0 0 0 0

/-- Representative `A₄`: `e₀ ≻ e₁ = e₀`, `e₁ ≻ e₀ = e₀`, `e₁ ≻ e₁ = e₀`, `e₁ ≺ e₀ = e₀`,
`e₁ ≺ e₁ = e₀`, `α(e₀) = 0`, `α(e₁) = e₀`. -/
@[expose] def twoDimA4 : HomSplitAlgebra R (Fin 2 → R) where
  twist := twoDimLinearMap R 0 1 0 0
  prec := twoDimBilinMap R 0 0 1 1 0 0 0 0
  succ := twoDimBilinMap R 0 1 1 1 0 0 0 0

/-- Non-multiplicative representative `A₅(nm)`: `e₀ ≻ e₀ = e₁`, `e₀ ≻ e₁ = e₁`, `e₁ ≻ e₀ = e₁`,
`e₀ ≺ e₀ = e₁`, `e₀ ≺ e₁ = e₁`, `e₁ ≺ e₀ = e₁`, `α(e₀) = 0`, `α(e₁) = e₁`. -/
@[expose] def twoDimA5 : HomSplitAlgebra R (Fin 2 → R) where
  twist := twoDimLinearMap R 0 0 0 1
  prec := twoDimBilinMap R 0 0 0 0 1 1 1 0
  succ := twoDimBilinMap R 0 0 0 0 1 1 1 0

/-- Non-multiplicative representative `A₆(nm)`: `e₀ ≻ e₁ = e₀`, `e₁ ≻ e₀ = e₀`, `e₁ ≻ e₁ = e₀`,
`e₀ ≺ e₁ = e₀`, `e₁ ≺ e₀ = e₀`, `e₁ ≺ e₁ = e₀`, `α(e₀) = e₀`, `α(e₁) = 0`. -/
@[expose] def twoDimA6 : HomSplitAlgebra R (Fin 2 → R) where
  twist := twoDimLinearMap R 1 0 0 0
  prec := twoDimBilinMap R 0 1 1 1 0 0 0 0
  succ := twoDimBilinMap R 0 1 1 1 0 0 0 0

/-- Representative `A₇(m)`: `e₀ ≻ e₀ = e₁`, `e₀ ≺ e₀ = e₁`, `α = id`. -/
@[expose] def twoDimA7 : HomSplitAlgebra R (Fin 2 → R) where
  twist := LinearMap.id
  prec := twoDimBilinMap R 0 0 0 0 1 0 0 0
  succ := twoDimBilinMap R 0 0 0 0 1 0 0 0

/-- Additional untwisted multiplicative 2-dimensional Hom-rhizaform algebra omitted from the
classification: `e₀ ≻ e₀ = e₁`, `≺ = 0`, `α = id`. -/
@[expose] def twoDimExtraUntwisted : HomSplitAlgebra R (Fin 2 → R) where
  twist := LinearMap.id
  prec := 0
  succ := twoDimBilinMap R 0 0 0 0 1 0 0 0

/-- Additional zero-twist multiplicative 2-dimensional Hom-rhizaform algebra omitted from the
classification: `e₀ ≻ e₀ = e₀`, `≺ = 0`, `α = 0`. -/
@[expose] def twoDimExtraZeroTwist : HomSplitAlgebra R (Fin 2 → R) where
  twist := 0
  prec := 0
  succ := twoDimBilinMap R 1 0 0 0 0 0 0 0

variable {R}

@[simp, grind =] theorem twoDimA1_twist (x : Fin 2 → R) :
    (twoDimA1 R).twist x = ![x 0 + x 1, x 1] := by
  ext i; fin_cases i <;> simp [twoDimA1, twoDimLinearMap]

@[simp, grind =] theorem twoDimA1_prec (x y : Fin 2 → R) :
    (twoDimA1 R).prec x y = ![x 1 * y 1, 0] := by
  ext i; fin_cases i <;> simp [twoDimA1, twoDimBilinMap]

@[simp, grind =] theorem twoDimA1_succ (x y : Fin 2 → R) :
    (twoDimA1 R).succ x y = ![x 1 * y 1, 0] := by
  ext i; fin_cases i <;> simp [twoDimA1, twoDimBilinMap]

@[simp, grind =] theorem twoDimA2_twist (x : Fin 2 → R) :
    (twoDimA2 R).twist x = ![x 1, 0] := by
  ext i; fin_cases i <;> simp [twoDimA2, twoDimLinearMap]

@[simp, grind =] theorem twoDimA2_prec (x y : Fin 2 → R) :
    (twoDimA2 R).prec x y = ![x 0 * y 1, 0] := by
  ext i; fin_cases i <;> simp [twoDimA2, twoDimBilinMap]

@[simp, grind =] theorem twoDimA2_succ (x y : Fin 2 → R) :
    (twoDimA2 R).succ x y = ![x 0 * y 1 + x 1 * y 0 + x 1 * y 1, 0] := by
  ext i; fin_cases i <;> simp [twoDimA2, twoDimBilinMap]

@[simp, grind =] theorem twoDimA3_twist (x : Fin 2 → R) :
    (twoDimA3 R).twist x = ![x 1, 0] := by
  ext i; fin_cases i <;> simp [twoDimA3, twoDimLinearMap]

@[simp, grind =] theorem twoDimA3_prec (x y : Fin 2 → R) :
    (twoDimA3 R).prec x y = ![x 0 * y 1 + x 1 * y 0, 0] := by
  ext i; fin_cases i <;> simp [twoDimA3, twoDimBilinMap]

@[simp, grind =] theorem twoDimA3_succ (x y : Fin 2 → R) :
    (twoDimA3 R).succ x y = ![x 0 * y 1 + x 1 * y 0 + x 1 * y 1, 0] := by
  ext i; fin_cases i <;> simp [twoDimA3, twoDimBilinMap]

@[simp, grind =] theorem twoDimA4_twist (x : Fin 2 → R) :
    (twoDimA4 R).twist x = ![x 1, 0] := by
  ext i; fin_cases i <;> simp [twoDimA4, twoDimLinearMap]

@[simp, grind =] theorem twoDimA4_prec (x y : Fin 2 → R) :
    (twoDimA4 R).prec x y = ![x 1 * y 0 + x 1 * y 1, 0] := by
  ext i; fin_cases i <;> simp [twoDimA4, twoDimBilinMap]

@[simp, grind =] theorem twoDimA4_succ (x y : Fin 2 → R) :
    (twoDimA4 R).succ x y = ![x 0 * y 1 + x 1 * y 0 + x 1 * y 1, 0] := by
  ext i; fin_cases i <;> simp [twoDimA4, twoDimBilinMap]

@[simp, grind =] theorem twoDimA5_twist (x : Fin 2 → R) :
    (twoDimA5 R).twist x = ![0, x 1] := by
  ext i; fin_cases i <;> simp [twoDimA5, twoDimLinearMap]

@[simp, grind =] theorem twoDimA5_prec (x y : Fin 2 → R) :
    (twoDimA5 R).prec x y = ![0, x 0 * y 0 + x 0 * y 1 + x 1 * y 0] := by
  ext i; fin_cases i <;> simp [twoDimA5, twoDimBilinMap]

@[simp, grind =] theorem twoDimA5_succ (x y : Fin 2 → R) :
    (twoDimA5 R).succ x y = ![0, x 0 * y 0 + x 0 * y 1 + x 1 * y 0] := by
  ext i; fin_cases i <;> simp [twoDimA5, twoDimBilinMap]

@[simp, grind =] theorem twoDimA6_twist (x : Fin 2 → R) :
    (twoDimA6 R).twist x = ![x 0, 0] := by
  ext i; fin_cases i <;> simp [twoDimA6, twoDimLinearMap]

@[simp, grind =] theorem twoDimA6_prec (x y : Fin 2 → R) :
    (twoDimA6 R).prec x y = ![x 0 * y 1 + x 1 * y 0 + x 1 * y 1, 0] := by
  ext i; fin_cases i <;> simp [twoDimA6, twoDimBilinMap]

@[simp, grind =] theorem twoDimA6_succ (x y : Fin 2 → R) :
    (twoDimA6 R).succ x y = ![x 0 * y 1 + x 1 * y 0 + x 1 * y 1, 0] := by
  ext i; fin_cases i <;> simp [twoDimA6, twoDimBilinMap]

@[simp, grind =] theorem twoDimA7_twist (x : Fin 2 → R) : (twoDimA7 R).twist x = x := rfl

@[simp, grind =] theorem twoDimA7_prec (x y : Fin 2 → R) :
    (twoDimA7 R).prec x y = ![0, x 0 * y 0] := by
  ext i; fin_cases i <;> simp [twoDimA7, twoDimBilinMap]

@[simp, grind =] theorem twoDimA7_succ (x y : Fin 2 → R) :
    (twoDimA7 R).succ x y = ![0, x 0 * y 0] := by
  ext i; fin_cases i <;> simp [twoDimA7, twoDimBilinMap]

@[simp, grind =] theorem twoDimExtraUntwisted_twist (x : Fin 2 → R) :
    (twoDimExtraUntwisted R).twist x = x := rfl

@[simp, grind =] theorem twoDimExtraUntwisted_prec (x y : Fin 2 → R) :
    (twoDimExtraUntwisted R).prec x y = 0 := rfl

@[simp, grind =] theorem twoDimExtraUntwisted_succ (x y : Fin 2 → R) :
    (twoDimExtraUntwisted R).succ x y = ![0, x 0 * y 0] := by
  ext i; fin_cases i <;> simp [twoDimExtraUntwisted, twoDimBilinMap]

@[simp, grind =] theorem twoDimExtraZeroTwist_twist (x : Fin 2 → R) :
    (twoDimExtraZeroTwist R).twist x = 0 := rfl

@[simp, grind =] theorem twoDimExtraZeroTwist_prec (x y : Fin 2 → R) :
    (twoDimExtraZeroTwist R).prec x y = 0 := rfl

@[simp, grind =] theorem twoDimExtraZeroTwist_succ (x y : Fin 2 → R) :
    (twoDimExtraZeroTwist R).succ x y = ![x 0 * y 0, 0] := by
  ext i; fin_cases i <;> simp [twoDimExtraZeroTwist, twoDimBilinMap]

/-- `twoDimA1 R` is a multiplicative Hom-rhizaform algebra over any commutative ring `R`. -/
instance instIsHomRhizaform_twoDimA1 : (twoDimA1 R).IsHomRhizaform where
  map_prec x y := by ext i; fin_cases i <;> simp
  map_succ x y := by ext i; fin_cases i <;> simp
  total_succ x y z := by ext i; fin_cases i <;> simp
  prec_total x y z := by ext i; fin_cases i <;> simp
  succ_prec x y z := by ext i; fin_cases i <;> simp

/-- `twoDimA2 R` is a multiplicative Hom-rhizaform algebra over any commutative ring `R`. -/
instance instIsHomRhizaform_twoDimA2 : (twoDimA2 R).IsHomRhizaform where
  map_prec x y := by ext i; fin_cases i <;> simp
  map_succ x y := by ext i; fin_cases i <;> simp
  total_succ x y z := by ext i; fin_cases i <;> simp
  prec_total x y z := by ext i; fin_cases i <;> simp
  succ_prec x y z := by ext i; fin_cases i <;> simp

/-- `twoDimA3 R` is a multiplicative Hom-rhizaform algebra over any commutative ring `R`. -/
instance instIsHomRhizaform_twoDimA3 : (twoDimA3 R).IsHomRhizaform where
  map_prec x y := by ext i; fin_cases i <;> simp
  map_succ x y := by ext i; fin_cases i <;> simp
  total_succ x y z := by ext i; fin_cases i <;> simp
  prec_total x y z := by ext i; fin_cases i <;> simp
  succ_prec x y z := by ext i; fin_cases i <;> simp

/-- `twoDimA4 R` is a multiplicative Hom-rhizaform algebra over any commutative ring `R`
(despite its `(nm)` label in the source). -/
instance instIsHomRhizaform_twoDimA4 : (twoDimA4 R).IsHomRhizaform where
  map_prec x y := by ext i; fin_cases i <;> simp
  map_succ x y := by ext i; fin_cases i <;> simp
  total_succ x y z := by ext i; fin_cases i <;> simp
  prec_total x y z := by ext i; fin_cases i <;> simp
  succ_prec x y z := by ext i; fin_cases i <;> simp

/-- `twoDimA5 R` is a weak Hom-rhizaform algebra over any commutative ring `R`. -/
instance instIsWeakHomRhizaform_twoDimA5 : (twoDimA5 R).IsWeakHomRhizaform where
  total_succ x y z := by ext i; fin_cases i <;> simp
  prec_total x y z := by ext i; fin_cases i <;> simp
  succ_prec x y z := by ext i; fin_cases i <;> simp

/-- `twoDimA6 R` is a weak Hom-rhizaform algebra over any commutative ring `R`. -/
instance instIsWeakHomRhizaform_twoDimA6 : (twoDimA6 R).IsWeakHomRhizaform where
  total_succ x y z := by ext i; fin_cases i <;> simp
  prec_total x y z := by ext i; fin_cases i <;> simp
  succ_prec x y z := by ext i; fin_cases i <;> simp

/-- `twoDimA7 R` is a multiplicative Hom-rhizaform algebra over any commutative ring `R`. -/
instance instIsHomRhizaform_twoDimA7 : (twoDimA7 R).IsHomRhizaform where
  map_prec _ _ := rfl
  map_succ _ _ := rfl
  total_succ x y z := by ext i; fin_cases i <;> simp
  prec_total x y z := by ext i; fin_cases i <;> simp
  succ_prec x y z := by ext i; fin_cases i <;> simp

/-- `twoDimExtraUntwisted R` is a multiplicative Hom-rhizaform algebra over `R`. -/
instance instIsHomRhizaform_twoDimExtraUntwisted : (twoDimExtraUntwisted R).IsHomRhizaform where
  map_prec _ _ := by simp
  map_succ _ _ := rfl
  total_succ x y z := by ext i; fin_cases i <;> simp
  prec_total _ _ _ := by simp
  succ_prec _ _ _ := by simp

/-- `twoDimExtraZeroTwist R` is a multiplicative Hom-rhizaform algebra over `R`. -/
instance instIsHomRhizaform_twoDimExtraZeroTwist : (twoDimExtraZeroTwist R).IsHomRhizaform where
  map_prec _ _ := by simp
  map_succ _ _ := by simp
  total_succ _ _ _ := by simp
  prec_total _ _ _ := by simp
  succ_prec _ _ _ := by simp

/-- `twoDimA5 R` is not multiplicative whenever `R` is nontrivial. -/
theorem twoDimA5_not_isMultiplicativeSplit [Nontrivial R] :
    ¬ (twoDimA5 R).IsMultiplicativeSplit := by
  intro h
  have heq := congrFun (h.map_succ ![1, 0] ![1, 0]) 1
  simp at heq

/-- `twoDimA6 R` is not multiplicative whenever `R` is nontrivial. -/
theorem twoDimA6_not_isMultiplicativeSplit [Nontrivial R] :
    ¬ (twoDimA6 R).IsMultiplicativeSplit := by
  intro h
  have heq := congrFun (h.map_succ ![0, 1] ![0, 1]) 0
  simp at heq

section
variable (R)

/-- Explicit isomorphism `twoDimA5 R ≃ twoDimA6 R` obtained by swapping `e₀ ↔ e₁`. -/
@[expose] def twoDimA5EquivTwoDimA6 :
    HomSplitEquiv (twoDimA5 R) (twoDimA6 R) where
  toLinearEquiv :=
    { toFun := fun x ↦ ![x 1, x 0]
      invFun := fun y ↦ ![y 1, y 0]
      left_inv := fun x ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun y ↦ by ext i; fin_cases i <;> rfl
      map_add' := fun x y ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> rfl }
  map_twist' x := by ext i; fin_cases i <;> simp
  map_prec' x y := by ext i; fin_cases i <;> first | (simp; done) | (simp; ring)
  map_succ' x y := by ext i; fin_cases i <;> first | (simp; done) | (simp; ring)

end

@[simp, grind =]
theorem twoDimA5_equiv_twoDimA6_apply (x : Fin 2 → R) :
    twoDimA5EquivTwoDimA6 R x = ![x 1, x 0] := rfl

@[simp, grind =]
theorem twoDimA5_equiv_twoDimA6_symm_apply (y : Fin 2 → R) :
    (twoDimA5EquivTwoDimA6 R).symm y = ![y 1, y 0] := rfl

section NonEquivInvariants

private theorem not_equiv_of_twist_id {A B : Type*} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] {D₁ : HomSplitAlgebra R A} {D₂ : HomSplitAlgebra R B}
    (h₁ : D₁.twist = LinearMap.id) (h₂ : D₂.twist ≠ LinearMap.id) :
    ¬ Nonempty (HomSplitEquiv D₁ D₂) := by
  rintro ⟨e⟩
  apply h₂
  ext y
  have hy := congrArg e (LinearMap.congr_fun h₁ (e.symm y))
  simpa [e.map_twist, e.apply_symm_apply] using hy

private theorem not_equiv_of_twist_zero {A B : Type*} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] {D₁ : HomSplitAlgebra R A} {D₂ : HomSplitAlgebra R B}
    (h₁ : D₁.twist = 0) (h₂ : D₂.twist ≠ 0) :
    ¬ Nonempty (HomSplitEquiv D₁ D₂) := by
  rintro ⟨e⟩
  apply h₂
  ext y
  have hy := congrArg e (LinearMap.congr_fun h₁ (e.symm y))
  simpa [e.map_twist, e.apply_symm_apply] using hy

private theorem not_equiv_of_twist_inj {A B : Type*} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] {D₁ : HomSplitAlgebra R A} {D₂ : HomSplitAlgebra R B}
    (h₁ : Function.Injective D₁.twist) (h₂ : ¬ Function.Injective D₂.twist) :
    ¬ Nonempty (HomSplitEquiv D₁ D₂) := by
  rintro ⟨e⟩
  apply h₂
  intro y₁ y₂ heq
  have h' : e (D₁.twist (e.symm y₁)) = e (D₁.twist (e.symm y₂)) := by
    simpa [e.map_twist, e.apply_symm_apply] using heq
  simpa [e.apply_symm_apply] using congrArg e (h₁ (e.toLinearEquiv.injective h'))

private theorem not_equiv_of_twist_sq {A B : Type*} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] {D₁ : HomSplitAlgebra R A} {D₂ : HomSplitAlgebra R B}
    (h₁ : ∀ x : A, D₁.twist (D₁.twist x) = 0) (h₂ : ¬ ∀ y : B, D₂.twist (D₂.twist y) = 0) :
    ¬ Nonempty (HomSplitEquiv D₁ D₂) := by
  rintro ⟨e⟩
  apply h₂
  intro y
  simpa [e.map_twist, e.apply_symm_apply] using congrArg e (h₁ (e.symm y))

private theorem not_equiv_of_prec_comm {A B : Type*} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] {D₁ : HomSplitAlgebra R A} {D₂ : HomSplitAlgebra R B}
    (h₁ : ∀ x y : A, D₁.prec x y = D₁.prec y x)
    (h₂ : ¬ ∀ x y : B, D₂.prec x y = D₂.prec y x) :
    ¬ Nonempty (HomSplitEquiv D₁ D₂) := by
  rintro ⟨e⟩
  apply h₂
  intro y₁ y₂
  simpa [e.map_prec, e.apply_symm_apply] using congrArg e (h₁ (e.symm y₁) (e.symm y₂))

private theorem not_equiv_of_prec_twist {A B : Type*} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] {D₁ : HomSplitAlgebra R A} {D₂ : HomSplitAlgebra R B}
    (h₁ : ∀ x y : A, D₁.prec x (D₁.twist y) = 0)
    (h₂ : ¬ ∀ x y : B, D₂.prec x (D₂.twist y) = 0) :
    ¬ Nonempty (HomSplitEquiv D₁ D₂) := by
  rintro ⟨e⟩
  apply h₂
  intro y₁ y₂
  simpa [e.map_prec, e.map_twist, e.apply_symm_apply] using
    congrArg e (h₁ (e.symm y₁) (e.symm y₂))

section
variable (R)

/-- The six distinct 2-dimensional classified representatives
`twoDimA1, twoDimA2, twoDimA3, twoDimA4, twoDimA5, twoDimA7` indexed by `Fin 6`. -/
@[expose] def twoDimClassifiedRep :
    Fin 6 → HomSplitAlgebra R (Fin 2 → R)
  | 0 => twoDimA1 R
  | 1 => twoDimA2 R
  | 2 => twoDimA3 R
  | 3 => twoDimA4 R
  | 4 => twoDimA5 R
  | 5 => twoDimA7 R

/-- The seven 2-dimensional algebras `twoDimA1 .. twoDimA7` indexed by `Fin 7`. -/
@[expose] def twoDimAllRep :
    Fin 7 → HomSplitAlgebra R (Fin 2 → R)
  | 0 => twoDimA1 R
  | 1 => twoDimA2 R
  | 2 => twoDimA3 R
  | 3 => twoDimA4 R
  | 4 => twoDimA5 R
  | 5 => twoDimA6 R
  | 6 => twoDimA7 R

end

private theorem twoDimA1_twist_inj : Function.Injective (twoDimA1 R).twist := by
  intro x y heq
  have h0 : x 0 + x 1 = y 0 + y 1 := by simpa using congrFun heq 0
  have h1 : x 1 = y 1 := by simpa using congrFun heq 1
  have h0' : x 0 + x 1 = y 0 + x 1 := by simpa [h1] using h0
  ext i; fin_cases i
  · exact add_right_cancel h0'
  · exact h1

private theorem twoDimA1_twist_ne_id [Nontrivial R] : (twoDimA1 R).twist ≠ LinearMap.id := by
  intro h; have heq := congrFun (LinearMap.congr_fun h ![0, 1]) 0; simp at heq

private theorem twoDimA2_twist_not_inj [Nontrivial R] :
    ¬ Function.Injective (twoDimA2 R).twist := by
  intro hinj
  have heq : (twoDimA2 R).twist ![1, 0] = (twoDimA2 R).twist 0 := by ext i; fin_cases i <;> simp
  have h0 := congrFun (hinj heq) 0; simp at h0

private theorem twoDimA5_twist_not_inj [Nontrivial R] :
    ¬ Function.Injective (twoDimA5 R).twist := by
  intro hinj
  have heq : (twoDimA5 R).twist ![1, 0] = (twoDimA5 R).twist 0 := by ext i; fin_cases i <;> simp
  have h0 := congrFun (hinj heq) 0; simp at h0

private theorem twoDimA5_twist_sq_ne_zero [Nontrivial R] :
    ¬ ∀ x : Fin 2 → R, (twoDimA5 R).twist ((twoDimA5 R).twist x) = 0 := by
  intro h; have h1 := congrFun (h ![0, 1]) 1; simp at h1

private theorem twoDimA7_twist_sq_ne_zero [Nontrivial R] :
    ¬ ∀ x : Fin 2 → R, (twoDimA7 R).twist ((twoDimA7 R).twist x) = 0 := by
  intro h; have h1 := congrFun (h ![1, 0]) 0; simp at h1

private theorem twoDim_classified_not_equiv_lt [Nontrivial R] {i j : Fin 6} (hij : i < j) :
    ¬ Nonempty (HomSplitEquiv (twoDimClassifiedRep R i) (twoDimClassifiedRep R j)) := by
  fin_cases i <;> fin_cases j <;> simp at hij
  all_goals dsimp [twoDimClassifiedRep]
  · exact not_equiv_of_twist_inj twoDimA1_twist_inj twoDimA2_twist_not_inj
  · exact not_equiv_of_twist_inj twoDimA1_twist_inj twoDimA2_twist_not_inj
  · exact not_equiv_of_twist_inj twoDimA1_twist_inj twoDimA2_twist_not_inj
  · exact not_equiv_of_twist_inj twoDimA1_twist_inj twoDimA5_twist_not_inj
  · exact fun ⟨e⟩ ↦ not_equiv_of_twist_id rfl (twoDimA1_twist_ne_id (R := R)) ⟨e.symm⟩
  · refine fun ⟨e⟩ ↦ not_equiv_of_prec_comm (fun x y ↦ ?_) (fun hc ↦ ?_) ⟨e.symm⟩
    · ext k; fin_cases k <;> first | (simp; done) | (simp; ring)
    · have h0 := congrFun (hc ![1, 0] ![0, 1]) 0; simp at h0
  · refine not_equiv_of_prec_twist (fun x y ↦ ?_) (fun hpt ↦ ?_)
    · ext k; fin_cases k <;> simp
    · have h0 := congrFun (hpt ![0, 1] ![0, 1]) 0; simp at h0
  · exact not_equiv_of_twist_sq (fun x ↦ by ext k; fin_cases k <;> simp) twoDimA5_twist_sq_ne_zero
  · exact not_equiv_of_twist_sq (fun x ↦ by ext k; fin_cases k <;> simp) twoDimA7_twist_sq_ne_zero
  · refine not_equiv_of_prec_comm (fun x y ↦ ?_) (fun hc ↦ ?_)
    · ext k; fin_cases k <;> first | (simp; done) | (simp; ring)
    · have h0 := congrFun (hc ![0, 1] ![1, 0]) 0; simp at h0
  · exact not_equiv_of_twist_sq (fun x ↦ by ext k; fin_cases k <;> simp) twoDimA5_twist_sq_ne_zero
  · exact not_equiv_of_twist_sq (fun x ↦ by ext k; fin_cases k <;> simp) twoDimA7_twist_sq_ne_zero
  · exact not_equiv_of_twist_sq (fun x ↦ by ext k; fin_cases k <;> simp) twoDimA5_twist_sq_ne_zero
  · exact not_equiv_of_twist_sq (fun x ↦ by ext k; fin_cases k <;> simp) twoDimA7_twist_sq_ne_zero
  · exact fun ⟨e⟩ ↦ not_equiv_of_twist_inj (fun _ _ h ↦ h) twoDimA5_twist_not_inj ⟨e.symm⟩

/-- Pairwise non-isomorphism among the six distinct representatives
`twoDimA1, twoDimA2, twoDimA3, twoDimA4, twoDimA5, twoDimA7` over any nontrivial commutative
ring `R`. -/
theorem twoDim_pairwise_nonEquiv [Nontrivial R] {i j : Fin 6} (hij : i ≠ j) :
    ¬ Nonempty (HomSplitEquiv (twoDimClassifiedRep R i) (twoDimClassifiedRep R j)) := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact twoDim_classified_not_equiv_lt hlt
  · exact fun ⟨e⟩ ↦ twoDim_classified_not_equiv_lt hgt ⟨e.symm⟩

/-- `twoDimExtraUntwisted R` is not isomorphic to any of `twoDimA1 .. twoDimA7`. -/
theorem twoDimExtraUntwisted_not_equiv_classified [Nontrivial R] (i : Fin 7) :
    ¬ Nonempty (HomSplitEquiv (twoDimExtraUntwisted R) (twoDimAllRep R i)) := by
  fin_cases i <;> dsimp [twoDimAllRep]
  · exact not_equiv_of_twist_id rfl twoDimA1_twist_ne_id
  · refine not_equiv_of_twist_id rfl fun h ↦ ?_
    have h0 := congrFun (LinearMap.congr_fun h ![1, 0]) 0; simp at h0
  · refine not_equiv_of_twist_id rfl fun h ↦ ?_
    have h0 := congrFun (LinearMap.congr_fun h ![1, 0]) 0; simp at h0
  · refine not_equiv_of_twist_id rfl fun h ↦ ?_
    have h0 := congrFun (LinearMap.congr_fun h ![1, 0]) 0; simp at h0
  · refine not_equiv_of_twist_id rfl fun h ↦ ?_
    have h0 := congrFun (LinearMap.congr_fun h ![1, 0]) 0; simp at h0
  · refine not_equiv_of_twist_id rfl fun h ↦ ?_
    have h1 := congrFun (LinearMap.congr_fun h ![0, 1]) 1; simp at h1
  · rintro ⟨e⟩
    have h0 : (twoDimExtraUntwisted R).prec (e.symm ![1, 0]) (e.symm ![1, 0]) = 0 := rfl
    have h1 := congrArg e h0
    simp only [e.map_prec, e.apply_symm_apply, e.map_zero] at h1
    have h1' := congrFun h1 1; simp at h1'

/-- `twoDimExtraZeroTwist R` is not isomorphic to any of `twoDimA1 .. twoDimA7`. -/
theorem twoDimExtraZeroTwist_not_equiv_classified [Nontrivial R] (i : Fin 7) :
    ¬ Nonempty (HomSplitEquiv (twoDimExtraZeroTwist R) (twoDimAllRep R i)) := by
  fin_cases i <;> dsimp [twoDimAllRep] <;> refine not_equiv_of_twist_zero rfl fun h ↦ ?_
  · have h0 := congrFun (LinearMap.congr_fun h ![1, 0]) 0; simp at h0
  · have h0 := congrFun (LinearMap.congr_fun h ![0, 1]) 0; simp at h0
  · have h0 := congrFun (LinearMap.congr_fun h ![0, 1]) 0; simp at h0
  · have h0 := congrFun (LinearMap.congr_fun h ![0, 1]) 0; simp at h0
  · have h1 := congrFun (LinearMap.congr_fun h ![0, 1]) 1; simp at h1
  · have h0 := congrFun (LinearMap.congr_fun h ![1, 0]) 0; simp at h0
  · have h0 := congrFun (LinearMap.congr_fun h ![1, 0]) 0; simp at h0

end NonEquivInvariants

end TwoDimAlgebras

/-! ### 4. Counterexamples to Source Basis Structure-Constant Equations -/

section SourceBasisErrata

/-- Counterexample showing that the source basis multiplicativity formula (with `α_{jp}` in place
of `α_{pj}`) fails on the genuine 2-dimensional Hom-rhizaform algebra `twoDimA1 ℚ`. -/
theorem not_source_basis_mult_eq :
    ∃ (D : HomSplitAlgebra ℚ (Fin 2 → ℚ)) (b : Module.Basis (Fin 2) ℚ (Fin 2 → ℚ)),
      D.IsHomRhizaform ∧
      ¬ (let αMat : Fin 2 → Fin 2 → ℚ := fun j i ↦ b.repr (D.twist (b i)) j
         let γ : Fin 2 → Fin 2 → Fin 2 → ℚ := fun i j k ↦ b.repr (D.succ (b i) (b j)) k
         let δ : Fin 2 → Fin 2 → Fin 2 → ℚ := fun i j k ↦ b.repr (D.prec (b i) (b j)) k
         (∀ i j q : Fin 2,
           ∑ k : Fin 2, γ i j k * αMat q k -
             ∑ k : Fin 2, ∑ p : Fin 2, αMat k i * αMat j p * γ k p q = 0) ∧
         (∀ i j q : Fin 2,
           ∑ k : Fin 2, δ i j k * αMat q k -
             ∑ k : Fin 2, ∑ p : Fin 2, αMat k i * αMat j p * δ k p q = 0)) := by
  let b : Module.Basis (Fin 2) ℚ (Fin 2 → ℚ) :=
    Module.Basis.ofEquivFun (LinearEquiv.refl ℚ (Fin 2 → ℚ))
  refine ⟨twoDimA1 ℚ, b, instIsHomRhizaform_twoDimA1, fun ⟨hm1, _⟩ ↦ ?_⟩
  have h100 := hm1 1 0 0
  have hb0 : b 0 = ![1, 0] := by ext i; fin_cases i <;> simp [b]
  have hb1 : b 1 = ![0, 1] := by ext i; fin_cases i <;> simp [b]
  simp only [Fin.sum_univ_two, hb0, hb1, b, Module.Basis.ofEquivFun_repr_apply,
    LinearEquiv.refl_apply, twoDimA1_succ, twoDimA1_twist] at h100
  norm_num at h100

/-- Counterexample showing that the source mixed `γ`/`δ` basis equations fail on a genuine
2-dimensional untwisted Hom-rhizaform algebra over `ℚ` (`α = id`, `prec = 0`,
`x ≻ y = (x₀ + x₁)(y₀ + y₁)(e₀ - e₁)`). -/
theorem not_source_basis_rhizaform_eqs :
    ∃ (D : HomSplitAlgebra ℚ (Fin 2 → ℚ)) (b : Module.Basis (Fin 2) ℚ (Fin 2 → ℚ)),
      D.IsHomRhizaform ∧
      ¬ (let αMat : Fin 2 → Fin 2 → ℚ := fun j i ↦ b.repr (D.twist (b i)) j
         let γ : Fin 2 → Fin 2 → Fin 2 → ℚ := fun i j k ↦ b.repr (D.succ (b i) (b j)) k
         let δ : Fin 2 → Fin 2 → Fin 2 → ℚ := fun i j k ↦ b.repr (D.prec (b i) (b j)) k
         (∀ i j k r : Fin 2,
           ∑ p : Fin 2, ∑ q : Fin 2,
             (δ i j p * αMat q k * δ p q r + γ i j p * αMat q k * γ p q r +
               αMat p i * γ j k q * δ p q r) = 0) ∧
         (∀ i j k r : Fin 2,
           ∑ p : Fin 2, ∑ q : Fin 2,
             (αMat p i * δ j k q * γ p q r + αMat p i * γ j k p * γ p q r +
               γ i j p * αMat q k * γ p q r) = 0) ∧
         (∀ i j k r : Fin 2,
           ∑ p : Fin 2, ∑ q : Fin 2,
             (αMat p i * γ j k q * δ p q r + δ i j p * αMat q k * γ p q r) = 0)) := by
  let D : HomSplitAlgebra ℚ (Fin 2 → ℚ) :=
    { twist := LinearMap.id
      prec := 0
      succ := twoDimBilinMap ℚ 1 1 1 1 (-1) (-1) (-1) (-1) }
  have hD : D.IsHomRhizaform :=
    { map_prec := fun _ _ ↦ by simp [D]
      map_succ := fun _ _ ↦ rfl
      total_succ := fun x y z ↦ by ext i; fin_cases i <;> (simp [D, twoDimBilinMap]; ring)
      prec_total := fun _ _ _ ↦ by simp [D]
      succ_prec := fun _ _ _ ↦ by simp [D] }
  let b : Module.Basis (Fin 2) ℚ (Fin 2 → ℚ) :=
    Module.Basis.ofEquivFun (LinearEquiv.refl ℚ (Fin 2 → ℚ))
  refine ⟨D, b, hD, fun ⟨_, he2, _⟩ ↦ ?_⟩
  have h0000 := he2 0 0 0 0
  have hb0 : b 0 = ![1, 0] := by ext i; fin_cases i <;> simp [b]
  have hb1 : b 1 = ![0, 1] := by ext i; fin_cases i <;> simp [b]
  simp only [Fin.sum_univ_two, hb0, hb1, b, Module.Basis.ofEquivFun_repr_apply,
    LinearEquiv.refl_apply, D, LinearMap.id_apply, LinearMap.zero_apply, twoDimBilinMap,
    LinearMap.coe_mk, AddHom.coe_mk] at h0000
  norm_num at h0000

/-- Conversely, a 2-dimensional split Hom-algebra can satisfy all three source basis equations
without being a weak Hom-rhizaform algebra (witnessed by `e₁ ≺ e₀ = e₀`, `≻ = 0`, `α = id`). -/
theorem not_weakHomRhizaform_of_source_basis_rhizaform_eqs :
    ∃ (D : HomSplitAlgebra ℚ (Fin 2 → ℚ)) (b : Module.Basis (Fin 2) ℚ (Fin 2 → ℚ)),
      (let αMat : Fin 2 → Fin 2 → ℚ := fun j i ↦ b.repr (D.twist (b i)) j
       let γ : Fin 2 → Fin 2 → Fin 2 → ℚ := fun i j k ↦ b.repr (D.succ (b i) (b j)) k
       let δ : Fin 2 → Fin 2 → Fin 2 → ℚ := fun i j k ↦ b.repr (D.prec (b i) (b j)) k
       (∀ i j k r : Fin 2,
         ∑ p : Fin 2, ∑ q : Fin 2,
           (δ i j p * αMat q k * δ p q r + γ i j p * αMat q k * γ p q r +
             αMat p i * γ j k q * δ p q r) = 0) ∧
       (∀ i j k r : Fin 2,
         ∑ p : Fin 2, ∑ q : Fin 2,
           (αMat p i * δ j k q * γ p q r + αMat p i * γ j k p * γ p q r +
             γ i j p * αMat q k * γ p q r) = 0) ∧
       (∀ i j k r : Fin 2,
         ∑ p : Fin 2, ∑ q : Fin 2,
           (αMat p i * γ j k q * δ p q r + δ i j p * αMat q k * γ p q r) = 0)) ∧
      ¬ D.IsWeakHomRhizaform := by
  let D : HomSplitAlgebra ℚ (Fin 2 → ℚ) :=
    { twist := LinearMap.id, prec := twoDimBilinMap ℚ 0 0 1 0 0 0 0 0, succ := 0 }
  let b : Module.Basis (Fin 2) ℚ (Fin 2 → ℚ) :=
    Module.Basis.ofEquivFun (LinearEquiv.refl ℚ (Fin 2 → ℚ))
  have hb0 : b 0 = ![1, 0] := by ext i; fin_cases i <;> simp [b]
  have hb1 : b 1 = ![0, 1] := by ext i; fin_cases i <;> simp [b]
  have hγ : ∀ i j k : Fin 2, b.repr (D.succ (b i) (b j)) k = 0 := fun _ _ _ ↦ by simp [D]
  have hδ : ∀ i j k : Fin 2,
      b.repr (D.prec (b i) (b j)) k = if i = 1 ∧ j = 0 ∧ k = 0 then 1 else 0 := by
    intro i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [b, D, twoDimBilinMap, hb0, hb1]
  refine ⟨D, b, ⟨?_, fun _ _ _ _ ↦ by simp [hγ], fun _ _ _ _ ↦ by simp [hγ]⟩, ?_⟩
  · intro i j k r
    simp only [hγ, hδ, mul_zero, zero_mul, add_zero]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases r <;> simp [Fin.sum_univ_two]
  · intro h
    have heq := congrFun (h.prec_total ![0, 1] ![0, 1] ![1, 0]) 0
    simp [D, twoDimBilinMap] at heq

end SourceBasisErrata

/-! ### 5. Parametric 2-Dimensional Connes Cocycle Families and Characterizations -/

section TwoDimConnesCocycles

section Families

variable (R : Type u) [CommRing R]

/-- Parametric family of vector-valued Connes cocycles for `twoDimA1`:
`ω(e₁, e₀) = c₂₁ e₀`, `ω(e₁, e₁) = c₂₂ e₀ + c₂₁ e₁`. -/
@[expose] def twoDimA1Cocycle (c21 c22 : R) :
    (Fin 2 → R) →ₗ[R] (Fin 2 → R) →ₗ[R] (Fin 2 → R) :=
  twoDimBilinMap R 0 0 c21 c22 0 0 0 c21

/-- Parametric family of vector-valued Connes cocycles for `twoDimA2`:
`ω(e₀, e₁) = c₁₂ e₀`, `ω(e₁, e₀) = c₂₁ e₀`, `ω(e₁, e₁) = c₂₂ e₀`. -/
@[expose] def twoDimA2Cocycle (c12 c21 c22 : R) :
    (Fin 2 → R) →ₗ[R] (Fin 2 → R) →ₗ[R] (Fin 2 → R) :=
  twoDimBilinMap R 0 c12 c21 c22 0 0 0 0

/-- Parametric family of vector-valued Connes cocycles for `twoDimA3`:
`ω(e₀, e₁) = c₁₂ e₀`, `ω(e₁, e₀) = c₂₁ e₀`, `ω(e₁, e₁) = c₂₂ e₀`. -/
@[expose] def twoDimA3Cocycle (c12 c21 c22 : R) :
    (Fin 2 → R) →ₗ[R] (Fin 2 → R) →ₗ[R] (Fin 2 → R) :=
  twoDimA2Cocycle R c12 c21 c22

/-- Parametric family of vector-valued Connes cocycles for `twoDimA4`:
`ω(e₀, e₁) = c₁₂ e₀`, `ω(e₁, e₀) = c₂₁ e₀`, `ω(e₁, e₁) = c₂₂ e₀`. -/
@[expose] def twoDimA4Cocycle (c12 c21 c22 : R) :
    (Fin 2 → R) →ₗ[R] (Fin 2 → R) →ₗ[R] (Fin 2 → R) :=
  twoDimA2Cocycle R c12 c21 c22

/-- Parametric family of vector-valued Connes cocycles for `twoDimA5`:
`ω(e₀, e₀) = c₁₁ e₀`, `ω(e₀, e₁) = c₁₂ e₀`, `ω(e₁, e₀) = c₂₁ e₀`. -/
@[expose] def twoDimA5Cocycle (c11 c12 c21 : R) :
    (Fin 2 → R) →ₗ[R] (Fin 2 → R) →ₗ[R] (Fin 2 → R) :=
  twoDimBilinMap R c11 c12 c21 0 0 0 0 0

/-- Parametric family of vector-valued Connes cocycles for `twoDimA6`:
`ω(e₀, e₁) = c₁₂ e₁`, `ω(e₁, e₀) = c₂₁ e₁`, `ω(e₁, e₁) = c₂₂ e₁`. -/
@[expose] def twoDimA6Cocycle (c12 c21 c22 : R) :
    (Fin 2 → R) →ₗ[R] (Fin 2 → R) →ₗ[R] (Fin 2 → R) :=
  twoDimBilinMap R 0 0 0 0 0 c12 c21 c22

/-- Parametric family of vector-valued Connes cocycles for `twoDimA7`:
`ω(e₀, e₀) = c₁₁¹ e₀ + c₁₁² e₁`, `ω(e₀, e₁) = c₁₂¹ e₀ + c₁₂² e₁`. -/
@[expose] def twoDimA7Cocycle (c111 c112 c121 c122 : R) :
    (Fin 2 → R) →ₗ[R] (Fin 2 → R) →ₗ[R] (Fin 2 → R) :=
  twoDimBilinMap R c111 c121 0 0 c112 c122 0 0

variable {R}

@[simp, grind =] theorem twoDimA1Cocycle_apply (c21 c22 : R) (x y : Fin 2 → R) :
    twoDimA1Cocycle R c21 c22 x y =
      ![c21 * x 1 * y 0 + c22 * x 1 * y 1, c21 * x 1 * y 1] := by
  ext i; fin_cases i <;> simp [twoDimA1Cocycle, twoDimBilinMap]

@[simp, grind =] theorem twoDimA2Cocycle_apply (c12 c21 c22 : R) (x y : Fin 2 → R) :
    twoDimA2Cocycle R c12 c21 c22 x y =
      ![c12 * x 0 * y 1 + c21 * x 1 * y 0 + c22 * x 1 * y 1, 0] := by
  ext i; fin_cases i <;> simp [twoDimA2Cocycle, twoDimBilinMap]

@[simp, grind =] theorem twoDimA3Cocycle_apply (c12 c21 c22 : R) (x y : Fin 2 → R) :
    twoDimA3Cocycle R c12 c21 c22 x y =
      ![c12 * x 0 * y 1 + c21 * x 1 * y 0 + c22 * x 1 * y 1, 0] := by simp [twoDimA3Cocycle]

@[simp, grind =] theorem twoDimA4Cocycle_apply (c12 c21 c22 : R) (x y : Fin 2 → R) :
    twoDimA4Cocycle R c12 c21 c22 x y =
      ![c12 * x 0 * y 1 + c21 * x 1 * y 0 + c22 * x 1 * y 1, 0] := by simp [twoDimA4Cocycle]

@[simp, grind =] theorem twoDimA5Cocycle_apply (c11 c12 c21 : R) (x y : Fin 2 → R) :
    twoDimA5Cocycle R c11 c12 c21 x y =
      ![c11 * x 0 * y 0 + c12 * x 0 * y 1 + c21 * x 1 * y 0, 0] := by
  ext i; fin_cases i <;> simp [twoDimA5Cocycle, twoDimBilinMap]

@[simp, grind =] theorem twoDimA6Cocycle_apply (c12 c21 c22 : R) (x y : Fin 2 → R) :
    twoDimA6Cocycle R c12 c21 c22 x y =
      ![0, c12 * x 0 * y 1 + c21 * x 1 * y 0 + c22 * x 1 * y 1] := by
  ext i; fin_cases i <;> simp [twoDimA6Cocycle, twoDimBilinMap]

@[simp, grind =] theorem twoDimA7Cocycle_apply (c111 c112 c121 c122 : R) (x y : Fin 2 → R) :
    twoDimA7Cocycle R c111 c112 c121 c122 x y =
      ![c111 * x 0 * y 0 + c121 * x 0 * y 1, c112 * x 0 * y 0 + c122 * x 0 * y 1] := by
  ext i; fin_cases i <;> simp [twoDimA7Cocycle, twoDimBilinMap]

end Families

section Characterizations

private theorem fin2_bilin_ext {R : Type u} [CommRing R]
    {ω₁ ω₂ : (Fin 2 → R) →ₗ[R] (Fin 2 → R) →ₗ[R] (Fin 2 → R)}
    (h00 : ω₁ ![1, 0] ![1, 0] = ω₂ ![1, 0] ![1, 0])
    (h01 : ω₁ ![1, 0] ![0, 1] = ω₂ ![1, 0] ![0, 1])
    (h10 : ω₁ ![0, 1] ![1, 0] = ω₂ ![0, 1] ![1, 0])
    (h11 : ω₁ ![0, 1] ![0, 1] = ω₂ ![0, 1] ![0, 1]) : ω₁ = ω₂ := by
  refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_
  have hx : x = x 0 • ![1, 0] + x 1 • ![0, 1] := by ext i; fin_cases i <;> simp
  have hy : y = y 0 • ![1, 0] + y 1 • ![0, 1] := by ext i; fin_cases i <;> simp
  rw [hx, hy]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, h00, h01, h10, h11]

private theorem vec2_zero {R : Type u} [CommRing R] : (![0, 0] : Fin 2 → R) = 0 := by
  ext i; fin_cases i <;> rfl

private theorem mapBilinear_twoDimA5EquivTwoDimA6 {R : Type u} [CommRing R]
    (c12 c21 c22 : R) :
    (twoDimA5EquivTwoDimA6 R).mapBilinear (twoDimA5Cocycle R c22 c21 c12) =
      twoDimA6Cocycle R c12 c21 c22 := by
  refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_
  ext i
  fin_cases i <;> first | (simp [HomSplitEquiv.mapBilinear_apply]; done) |
    (simp [HomSplitEquiv.mapBilinear_apply]; ring)

private theorem eq_zero_of_three_two_mul {F : Type u} [Field F] [CharZero F] {x : F}
    (h : 2 * x + 2 * x + 2 * x = 0) : x = 0 := by
  have h6 : (6 : F) * x = 0 := by calc
    (6 : F) * x = 2 * x + 2 * x + 2 * x := by ring
    _ = 0 := h
  exact (mul_eq_zero.mp h6).resolve_left (by norm_num)

private theorem eq_zero_of_two_two_mul {F : Type u} [Field F] [CharZero F] {x : F}
    (h : 2 * x + 2 * x = 0) : x = 0 := by
  have h4 : (4 : F) * x = 0 := by calc
    (4 : F) * x = 2 * x + 2 * x := by ring
    _ = 0 := h
  exact (mul_eq_zero.mp h4).resolve_left (by norm_num)

variable {F : Type u} [Field F] [CharZero F]

/-- Exact characterization of vector-valued Connes cocycles on `twoDimA1`. -/
theorem isVectorConnesCocycle_twoDimA1_iff
    (ω : (Fin 2 → F) →ₗ[F] (Fin 2 → F) →ₗ[F] (Fin 2 → F)) :
    IsVectorConnesCocycle (twoDimA1 F).totalMagma ω ↔
      ∃ c21 c22 : F, ω = twoDimA1Cocycle F c21 c22 := by
  constructor
  · rintro ⟨htw, hcoc⟩
    have h00 := htw ![1, 0] ![1, 0]
    have h01 := htw ![1, 0] ![0, 1]
    have h10 := htw ![0, 1] ![1, 0]
    have h11 := htw ![0, 1] ![0, 1]
    have hsum : (![1, 1] : Fin 2 → F) = ![1, 0] + ![0, 1] := by ext i; fin_cases i <;> simp
    simp only [HomSplitAlgebra.totalMagma_twist, twoDimA1_twist, Matrix.cons_val_zero,
      Matrix.cons_val_one, add_zero, zero_add] at h00 h01 h10 h11
    rw [hsum] at h01 h10 h11
    simp only [map_add, LinearMap.add_apply] at h01 h10 h11
    have hc00_1 : ω ![1, 0] ![1, 0] 1 = 0 := by
      have h := congrFun h00 0; simp only [Matrix.cons_val_zero] at h; exact add_eq_left.mp h
    have hc01_1 : ω ![1, 0] ![0, 1] 1 = ω ![1, 0] ![1, 0] 0 := by
      have h := congrFun h01 0; simp only [Matrix.cons_val_zero, Pi.add_apply] at h
      exact add_left_cancel (a := ω ![1, 0] ![0, 1] 0) (by rw [h, add_comm])
    have hc10_1 : ω ![0, 1] ![1, 0] 1 = ω ![1, 0] ![1, 0] 0 := by
      have h := congrFun h10 0; simp only [Matrix.cons_val_zero, Pi.add_apply] at h
      exact add_left_cancel (a := ω ![0, 1] ![1, 0] 0) (by rw [h, add_comm])
    have hc00_0 : ω ![1, 0] ![1, 0] 0 = 0 := by
      have h : ω ![0, 1] ![0, 1] 1 =
          ω ![1, 0] ![1, 0] 0 + ω ![1, 0] ![1, 0] 0 + ω ![0, 1] ![0, 1] 1 := by
        simpa [hc00_1, hc01_1, hc10_1, add_assoc] using congrFun h11 1
      have h2 : (2 : F) * ω ![1, 0] ![1, 0] 0 = 0 :=
        add_right_cancel (b := ω ![0, 1] ![0, 1] 1) (by rw [two_mul, zero_add]; exact h.symm)
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
    have hc01_1' : ω ![1, 0] ![0, 1] 1 = 0 := by rw [hc01_1, hc00_0]
    have hc10_1' : ω ![0, 1] ![1, 0] 1 = 0 := by rw [hc10_1, hc00_0]
    have hmul := hcoc ![0, 1] ![0, 1] ![0, 1]
    have hm2 : (twoDimA1 F).totalMagma.mul ![0, 1] ![0, 1] = (2 : F) • ![1, 0] := by
      ext i; fin_cases i <;> first | (simp; done) | (simp; ring)
    rw [hm2] at hmul
    simp only [HomSplitAlgebra.totalMagma_twist, twoDimA1_twist, Matrix.cons_val_zero,
      Matrix.cons_val_one, zero_add, hsum, map_smul, map_add, LinearMap.smul_apply] at hmul
    have hc01_0 : ω ![1, 0] ![0, 1] 0 = 0 := by
      have h := congrFun hmul 0
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hc00_0, mul_zero,
        zero_add] at h
      exact eq_zero_of_three_two_mul h
    have hc11_1 : ω ![0, 1] ![0, 1] 1 = ω ![0, 1] ![1, 0] 0 := by
      have h := congrFun h11 0
      simp only [Matrix.cons_val_zero, Pi.add_apply, hc00_0, hc01_0, zero_add] at h
      exact add_left_cancel (a := ω ![0, 1] ![0, 1] 0) (by rw [h, add_comm])
    refine ⟨ω ![0, 1] ![1, 0] 0, ω ![0, 1] ![0, 1] 0, ?_⟩
    refine fin2_bilin_ext ?_ ?_ ?_ ?_ <;> ext i <;> fin_cases i <;>
      simp [hc00_0, hc00_1, hc01_0, hc01_1', hc10_1', hc11_1]
  · rintro ⟨c21, c22, rfl⟩
    refine ⟨fun x y ↦ ?_, fun a b c ↦ ?_⟩
    · ext i; fin_cases i <;> first | (simp; done) | (simp; ring)
    · ext i; fin_cases i <;> simp

private theorem twoDimA234_cocycle_imp (D : HomSplitAlgebra F (Fin 2 → F))
    (htw_eq : ∀ x, D.twist x = ![x 1, 0])
    (hmul_eq : ∃ m : F, m ≠ 0 ∧ D.totalMagma.mul ![0, 1] ![0, 1] = m • ![1, 0])
    (ω : (Fin 2 → F) →ₗ[F] (Fin 2 → F) →ₗ[F] (Fin 2 → F))
    (hcoc : IsVectorConnesCocycle D.totalMagma ω) :
    ∃ c12 c21 c22 : F, ω = twoDimA2Cocycle F c12 c21 c22 := by
  have hc00_1 : ω ![1, 0] ![1, 0] 1 = 0 := by
    simpa [htw_eq, vec2_zero] using congrFun (hcoc.1 ![1, 0] ![1, 0]) 0
  have hc01_1 : ω ![1, 0] ![0, 1] 1 = 0 := by
    simpa [htw_eq, vec2_zero] using congrFun (hcoc.1 ![1, 0] ![0, 1]) 0
  have hc10_1 : ω ![0, 1] ![1, 0] 1 = 0 := by
    simpa [htw_eq, vec2_zero] using congrFun (hcoc.1 ![0, 1] ![1, 0]) 0
  have hc11_1 : ω ![0, 1] ![0, 1] 1 = ω ![1, 0] ![1, 0] 0 := by
    simpa [htw_eq] using congrFun (hcoc.1 ![0, 1] ![0, 1]) 0
  rcases hmul_eq with ⟨m, hm, hm11⟩
  have hmul := hcoc.2 ![0, 1] ![0, 1] ![0, 1]
  simp only [HomSplitAlgebra.totalMagma_twist, htw_eq, Matrix.cons_val_one, hm11,
    map_smul, LinearMap.smul_apply] at hmul
  have hmul0 := congrFun hmul 0
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hmul0
  have hc00_0 : ω ![1, 0] ![1, 0] 0 = 0 := by
    have h3m : ((3 : F) * m) * ω ![1, 0] ![1, 0] 0 = 0 := by
      calc
        ((3 : F) * m) * ω ![1, 0] ![1, 0] 0 =
            m * ω ![1, 0] ![1, 0] 0 + m * ω ![1, 0] ![1, 0] 0 +
              m * ω ![1, 0] ![1, 0] 0 := by ring
        _ = 0 := hmul0
    exact (mul_eq_zero.mp h3m).resolve_left (mul_ne_zero (by norm_num) hm)
  have hc11_1' : ω ![0, 1] ![0, 1] 1 = 0 := by rw [hc11_1, hc00_0]
  refine ⟨ω ![1, 0] ![0, 1] 0, ω ![0, 1] ![1, 0] 0, ω ![0, 1] ![0, 1] 0, ?_⟩
  refine fin2_bilin_ext ?_ ?_ ?_ ?_ <;> ext i <;> fin_cases i <;>
    simp [hc00_0, hc00_1, hc01_1, hc10_1, hc11_1']

/-- Exact characterization of vector-valued Connes cocycles on `twoDimA2`. -/
theorem isVectorConnesCocycle_twoDimA2_iff
    (ω : (Fin 2 → F) →ₗ[F] (Fin 2 → F) →ₗ[F] (Fin 2 → F)) :
    IsVectorConnesCocycle (twoDimA2 F).totalMagma ω ↔
      ∃ c12 c21 c22 : F, ω = twoDimA2Cocycle F c12 c21 c22 := by
  constructor
  · refine twoDimA234_cocycle_imp (twoDimA2 F) (fun x ↦ twoDimA2_twist x)
      ⟨1, one_ne_zero, by ext i; fin_cases i <;> simp⟩ ω
  · rintro ⟨c12, c21, c22, rfl⟩
    exact ⟨fun x y ↦ by ext i; fin_cases i <;> simp, fun a b c ↦ by ext i; fin_cases i <;> simp⟩

/-- Exact characterization of vector-valued Connes cocycles on `twoDimA3`. -/
theorem isVectorConnesCocycle_twoDimA3_iff
    (ω : (Fin 2 → F) →ₗ[F] (Fin 2 → F) →ₗ[F] (Fin 2 → F)) :
    IsVectorConnesCocycle (twoDimA3 F).totalMagma ω ↔
      ∃ c12 c21 c22 : F, ω = twoDimA3Cocycle F c12 c21 c22 := by
  constructor
  · refine twoDimA234_cocycle_imp (twoDimA3 F) (fun x ↦ twoDimA3_twist x)
      ⟨1, one_ne_zero, by ext i; fin_cases i <;> simp⟩ ω
  · rintro ⟨c12, c21, c22, rfl⟩
    exact ⟨fun x y ↦ by ext i; fin_cases i <;> simp, fun a b c ↦ by ext i; fin_cases i <;> simp⟩

/-- Exact characterization of vector-valued Connes cocycles on `twoDimA4`. -/
theorem isVectorConnesCocycle_twoDimA4_iff
    (ω : (Fin 2 → F) →ₗ[F] (Fin 2 → F) →ₗ[F] (Fin 2 → F)) :
    IsVectorConnesCocycle (twoDimA4 F).totalMagma ω ↔
      ∃ c12 c21 c22 : F, ω = twoDimA4Cocycle F c12 c21 c22 := by
  constructor
  · refine twoDimA234_cocycle_imp (twoDimA4 F) (fun x ↦ twoDimA4_twist x)
      ⟨2, two_ne_zero, by ext i; fin_cases i <;> first | (simp; done) | (simp; ring)⟩ ω
  · rintro ⟨c12, c21, c22, rfl⟩
    exact ⟨fun x y ↦ by ext i; fin_cases i <;> simp, fun a b c ↦ by ext i; fin_cases i <;> simp⟩

/-- Exact characterization of vector-valued Connes cocycles on `twoDimA5`. -/
theorem isVectorConnesCocycle_twoDimA5_iff
    (ω : (Fin 2 → F) →ₗ[F] (Fin 2 → F) →ₗ[F] (Fin 2 → F)) :
    IsVectorConnesCocycle (twoDimA5 F).totalMagma ω ↔
      ∃ c11 c12 c21 : F, ω = twoDimA5Cocycle F c11 c12 c21 := by
  constructor
  · rintro ⟨htw, hcoc⟩
    have hc00_1 : ω ![1, 0] ![1, 0] 1 = 0 := by
      simpa [vec2_zero] using congrFun (htw ![1, 0] ![1, 0]) 1
    have hc01_1 : ω ![1, 0] ![0, 1] 1 = 0 := by
      simpa [vec2_zero] using congrFun (htw ![1, 0] ![0, 1]) 1
    have hc10_1 : ω ![0, 1] ![1, 0] 1 = 0 := by
      simpa [vec2_zero] using congrFun (htw ![0, 1] ![1, 0]) 1
    have hc11_0 : ω ![0, 1] ![0, 1] 0 = 0 := by
      simpa using (congrFun (htw ![0, 1] ![0, 1]) 0).symm
    have hmul := hcoc ![1, 0] ![0, 1] ![0, 1]
    have h01m : (twoDimA5 F).totalMagma.mul ![1, 0] ![0, 1] = (2 : F) • ![0, 1] := by
      ext i; fin_cases i <;> first | (simp; done) | (simp; ring)
    have h11m : (twoDimA5 F).totalMagma.mul ![0, 1] ![0, 1] = 0 := by ext i; fin_cases i <;> simp
    have h10m : (twoDimA5 F).totalMagma.mul ![0, 1] ![1, 0] = (2 : F) • ![0, 1] := by
      ext i; fin_cases i <;> first | (simp; done) | (simp; ring)
    rw [h01m, h11m, h10m] at hmul
    simp only [HomSplitAlgebra.totalMagma_twist, twoDimA5_twist, Matrix.cons_val_zero,
      Matrix.cons_val_one, vec2_zero, map_zero, map_smul, LinearMap.smul_apply,
      add_zero] at hmul
    have hc11_1 : ω ![0, 1] ![0, 1] 1 = 0 := by
      have h := congrFun hmul 1
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
      exact eq_zero_of_two_two_mul h
    refine ⟨ω ![1, 0] ![1, 0] 0, ω ![1, 0] ![0, 1] 0, ω ![0, 1] ![1, 0] 0, ?_⟩
    refine fin2_bilin_ext ?_ ?_ ?_ ?_ <;> ext i <;> fin_cases i <;>
      simp [hc00_1, hc01_1, hc10_1, hc11_0, hc11_1]
  · rintro ⟨c11, c12, c21, rfl⟩
    exact ⟨fun x y ↦ by ext i; fin_cases i <;> simp, fun a b c ↦ by ext i; fin_cases i <;> simp⟩

/-- Exact characterization of vector-valued Connes cocycles on `twoDimA6`, transported from
`twoDimA5` via `twoDimA5EquivTwoDimA6`. -/
theorem isVectorConnesCocycle_twoDimA6_iff
    (ω : (Fin 2 → F) →ₗ[F] (Fin 2 → F) →ₗ[F] (Fin 2 → F)) :
    IsVectorConnesCocycle (twoDimA6 F).totalMagma ω ↔
      ∃ c12 c21 c22 : F, ω = twoDimA6Cocycle F c12 c21 c22 := by
  let e := twoDimA5EquivTwoDimA6 F
  have hω : ω = e.mapBilinear (e.symm.mapBilinear ω) :=
    LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ by simp [HomSplitEquiv.mapBilinear_apply]
  constructor
  · intro h
    have h5 : IsVectorConnesCocycle (twoDimA5 F).totalMagma (e.symm.mapBilinear ω) :=
      (e.symm.isVectorConnesCocycle_iff ω).mp h
    obtain ⟨c22, c21, c12, hc⟩ := (isVectorConnesCocycle_twoDimA5_iff (e.symm.mapBilinear ω)).mp h5
    refine ⟨c12, c21, c22, ?_⟩
    rw [hω, hc, mapBilinear_twoDimA5EquivTwoDimA6]
  · rintro ⟨c12, c21, c22, rfl⟩
    rw [← mapBilinear_twoDimA5EquivTwoDimA6 c12 c21 c22]
    exact (e.isVectorConnesCocycle_iff _).mp
      ((isVectorConnesCocycle_twoDimA5_iff _).mpr ⟨c22, c21, c12, rfl⟩)

/-- Exact characterization of vector-valued Connes cocycles on `twoDimA7`. -/
theorem isVectorConnesCocycle_twoDimA7_iff
    (ω : (Fin 2 → F) →ₗ[F] (Fin 2 → F) →ₗ[F] (Fin 2 → F)) :
    IsVectorConnesCocycle (twoDimA7 F).totalMagma ω ↔
      ∃ c111 c112 c121 c122 : F, ω = twoDimA7Cocycle F c111 c112 c121 c122 := by
  constructor
  · rintro ⟨_, hcoc⟩
    have h00m : (twoDimA7 F).totalMagma.mul ![1, 0] ![1, 0] = (2 : F) • ![0, 1] := by
      ext i; fin_cases i <;> first | (simp; done) | (simp; ring)
    have h01m : (twoDimA7 F).totalMagma.mul ![1, 0] ![0, 1] = 0 := by ext i; fin_cases i <;> simp
    have h10m : (twoDimA7 F).totalMagma.mul ![0, 1] ![1, 0] = 0 := by ext i; fin_cases i <;> simp
    have hmul0 := hcoc ![1, 0] ![1, 0] ![1, 0]
    have hmul1 := hcoc ![1, 0] ![1, 0] ![0, 1]
    simp only [HomSplitAlgebra.totalMagma_twist, twoDimA7_twist, h00m, h01m, h10m,
      map_smul, map_zero, LinearMap.smul_apply, LinearMap.zero_apply, add_zero] at hmul0 hmul1
    have hc10 : ∀ k : Fin 2, ω ![0, 1] ![1, 0] k = 0 := fun k ↦ by
      have h := congrFun hmul0 k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
      exact eq_zero_of_three_two_mul h
    have hc11 : ∀ k : Fin 2, ω ![0, 1] ![0, 1] k = 0 := fun k ↦ by
      have h := congrFun hmul1 k
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
      exact (mul_eq_zero.mp h).resolve_left two_ne_zero
    refine ⟨ω ![1, 0] ![1, 0] 0, ω ![1, 0] ![1, 0] 1,
      ω ![1, 0] ![0, 1] 0, ω ![1, 0] ![0, 1] 1, ?_⟩
    refine fin2_bilin_ext ?_ ?_ ?_ ?_ <;> ext i <;> fin_cases i <;> simp [hc10, hc11]
  · rintro ⟨c111, c112, c121, c122, rfl⟩
    exact ⟨fun _ _ ↦ rfl, fun a b c ↦ by ext i; fin_cases i <;> simp⟩

end Characterizations

end TwoDimConnesCocycles

end Papers.arxiv_2512_06798
