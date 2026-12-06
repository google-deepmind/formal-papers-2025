module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darij Grinberg, "Rook sums in the symmetric
   group algebra", arXiv:2507.22386, https://arxiv.org/abs/2507.22386. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.Algebra.NonUnitalHom
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Algebra.Module.TransferInstance
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Fin.Embedding
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Papers.arxiv_2507_22386.Basic
public import Papers.arxiv_2507_22386.ProductRule
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# The Abstract Nabla-Algebra

This module formalizes Section 1.6 (*Aside: The abstract Nabla-algebra*) of Darij Grinberg,
*Rook sums in the symmetric group algebra* (`arXiv:2507.22386`), defining the abstract
nonunital `k`-algebra `AbstractNabla k n` of rank `C(2n, n)` with basis `(Δ_{B,A})_{|A|=|B|}`
and multiplication modeled on the product rule for rectangular rook sums.

Associativity (`thm.Nabla-alg.ass`) is proved conceptually via polynomial extrapolation in `T`:
embedding `Fin n ↪ Fin (n + T)` for `T ≥ n` renders the rook sums `∇_{B⁺,A⁺}` linearly
independent in `ℤ[S_{n+T}]`, and `ω_{B⁺,C⁺} = T! · ωPoly_{B,C}(T)` yields a polynomial
identity on all integers `T ≥ n`, hence identically and at `T = 0`. Concrete examples
(`n = 1, 2, 3`) live in `Papers/arxiv_2507_22386/AbstractNablaExamples.lean`.

## Main declarations

* **Basis index type**: `NablaPair`, `card_nablaPair_eq_sum`, `card_nablaPair`.
* **Abstract Nabla-algebra**: `AbstractNabla`, `AbstractNabla.single`, `AbstractNabla.basis`,
  `AbstractNabla.moduleBasis`, `finrank_abstractNabla`, `mulCoeff`, `basis_mul_basis`,
  `instNonUnitalRing`, `instIsScalarTower`, `instSMulCommClass`.
* **Polynomial extrapolation & associativity (`thm.Nabla-alg.ass`)**: `omegaPoly`,
  `omegaPoly_eval_zero`, `omegaPoly_eval_natCast`, `linearIndependent_nabla_castAdd`,
  `mulCoeffPoly`, `assocLHSPoly`, `assocRHSPoly`, `assocLHSPoly_eq_assocRHSPoly`,
  `mulCoeff_assoc`, `abstractNabla_mul_assoc`.

## Source correspondence

* `rooksn.tex`:
  - Section 1.6, Theorem `thm.Nabla-alg.ass` (`lines 1636–1654`): `NablaPair`,
    `card_nablaPair`, `AbstractNabla`, `AbstractNabla.moduleBasis`, `basis_mul_basis`,
    `instNonUnitalRing`, `instIsScalarTower`, `instSMulCommClass`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_22386

open scoped BigOperators Polynomial

section NablaPairIndex

/-- Indexing pair `(B, A)` of equicardinal subsets of `Fin n` for the basis `Δ_{B,A}`. -/
@[ext]
structure NablaPair (n : ℕ) where
  /-- Left (target) subset `B ⊆ [n]`. -/
  left : Finset (Fin n)
  /-- Right (source) subset `A ⊆ [n]`. -/
  right : Finset (Fin n)
  /-- Equicardinality condition `|A| = |B|`. -/
  card_eq : right.card = left.card

instance (n : ℕ) : DecidableEq (NablaPair n) :=
  fun p q ↦ decidable_of_iff (p.left = q.left ∧ p.right = q.right) <| by
    cases p; cases q; simp [NablaPair.ext_iff]

instance (n : ℕ) : Nonempty (NablaPair n) := ⟨⟨∅, ∅, rfl⟩⟩

/-- Equivalence partitioning `NablaPair n` by common subset cardinality `k : Fin (n + 1)`. -/
def nablaPairEquivSigma (n : ℕ) :
    NablaPair n ≃
      Σ k : Fin (n + 1),
        ↥((Finset.univ : Finset (Fin n)).powersetCard k.1) ×
          ↥((Finset.univ : Finset (Fin n)).powersetCard k.1) where
  toFun p :=
    ⟨⟨p.left.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ p.left)⟩,
      ⟨p.left, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩,
      ⟨p.right, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, p.card_eq⟩⟩⟩
  invFun x :=
    ⟨x.2.1.1, x.2.2.1,
      (Finset.mem_powersetCard.mp x.2.2.2).2.trans (Finset.mem_powersetCard.mp x.2.1.2).2.symm⟩
  left_inv p := by cases p; rfl
  right_inv x := by
    rcases x with ⟨⟨k, hk⟩, ⟨A, hA⟩, ⟨B, hB⟩⟩
    have hAc : A.card = k := (Finset.mem_powersetCard.mp hA).2
    cases hAc; rfl

instance (n : ℕ) : Fintype (NablaPair n) :=
  Fintype.ofEquiv _ (nablaPairEquivSigma n).symm

/-- Number of equicardinal pairs `(B, A)` in `Fin n` expressed as `∑_{k=0}^n C(n, k)^2`. -/
theorem card_nablaPair_eq_sum (n : ℕ) :
    Fintype.card (NablaPair n) = ∑ k ∈ Finset.range (n + 1), (n.choose k) ^ 2 := by
  rw [Fintype.card_congr (nablaPairEquivSigma n), Fintype.card_sigma]
  have hterm :
      ∀ k : Fin (n + 1),
        Fintype.card (↥((Finset.univ : Finset (Fin n)).powersetCard k.1) ×
          ↥((Finset.univ : Finset (Fin n)).powersetCard k.1)) = (n.choose k.1) ^ 2 := fun k ↦ by
    rw [Fintype.card_prod, Fintype.card_coe, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, sq]
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k]
  exact Fin.sum_univ_eq_sum_range (fun k ↦ (n.choose k) ^ 2) (n + 1)

/-- Total number of basis elements `Δ_{B,A}` is `∑_{k=0}^n C(n, k)^2 = C(2n, n)`. -/
theorem card_nablaPair (n : ℕ) : Fintype.card (NablaPair n) = (2 * n).choose n := by
  rw [card_nablaPair_eq_sum, Nat.sum_range_choose_sq]

end NablaPairIndex

section AbstractNablaCarrier

/-- The abstract Nabla-algebra `AbstractNabla k n` over `k`, defined as formal `k`-linear
combinations of equicardinal pairs `NablaPair n`. -/
@[ext]
structure AbstractNabla (k : Type*) [Zero k] (n : ℕ) where ofFinsupp ::
  /-- Underlying finitely supported function on `NablaPair n`. -/
  toFinsupp : NablaPair n →₀ k

namespace AbstractNabla

section AdditiveModule

variable {k : Type*} {n : ℕ}

/-- Coordinate of `x : AbstractNabla k n` at `p : NablaPair n`. -/
@[expose]
def coeff [Zero k] (x : AbstractNabla k n) (p : NablaPair n) : k :=
  x.toFinsupp p

@[simp]
theorem coeff_ofFinsupp [Zero k] (f : NablaPair n →₀ k) (p : NablaPair n) :
    (ofFinsupp f).coeff p = f p := rfl

@[simp]
theorem toFinsupp_ofFinsupp [Zero k] (f : NablaPair n →₀ k) :
    (ofFinsupp f).toFinsupp = f := rfl

@[simp]
theorem ofFinsupp_toFinsupp [Zero k] (x : AbstractNabla k n) :
    ofFinsupp x.toFinsupp = x := rfl

theorem toFinsupp_injective [Zero k] :
    Function.Injective (toFinsupp : AbstractNabla k n → NablaPair n →₀ k) :=
  fun x y h ↦ by cases x; cases y; congr

@[ext]
theorem ext_coeff [Zero k] {x y : AbstractNabla k n} (h : ∀ p, x.coeff p = y.coeff p) :
    x = y :=
  toFinsupp_injective (Finsupp.ext h)

/-- Equivalence between `AbstractNabla k n` and `NablaPair n →₀ k`. -/
@[expose]
def toFinsuppEquiv [Zero k] : AbstractNabla k n ≃ (NablaPair n →₀ k) where
  toFun := toFinsupp
  invFun := ofFinsupp
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance [Zero k] : Zero (AbstractNabla k n) := ⟨⟨0⟩⟩
noncomputable instance [AddZeroClass k] : Add (AbstractNabla k n) :=
  ⟨fun x y ↦ ⟨x.toFinsupp + y.toFinsupp⟩⟩
noncomputable instance [NegZeroClass k] : Neg (AbstractNabla k n) := ⟨fun x ↦ ⟨-x.toFinsupp⟩⟩
noncomputable instance [SubNegZeroMonoid k] : Sub (AbstractNabla k n) :=
  ⟨fun x y ↦ ⟨x.toFinsupp - y.toFinsupp⟩⟩
noncomputable instance [Zero k] : Inhabited (AbstractNabla k n) := ⟨0⟩
instance [Zero k] [DecidableEq k] : DecidableEq (AbstractNabla k n) :=
  toFinsuppEquiv.decidableEq
instance [Zero k] [Nontrivial k] : Nontrivial (AbstractNabla k n) :=
  toFinsuppEquiv.nontrivial

noncomputable instance [AddCommMonoid k] : AddCommMonoid (AbstractNabla k n) :=
  let _ : SMul ℕ (AbstractNabla k n) := ⟨fun m x ↦ ⟨m • x.toFinsupp⟩⟩
  toFinsupp_injective.addCommMonoid _ rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

noncomputable instance [AddCommGroup k] : AddCommGroup (AbstractNabla k n) :=
  let _ : SMul ℕ (AbstractNabla k n) := ⟨fun m x ↦ ⟨m • x.toFinsupp⟩⟩
  let _ : SMul ℤ (AbstractNabla k n) := ⟨fun m x ↦ ⟨m • x.toFinsupp⟩⟩
  toFinsupp_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Additive equivalence between `AbstractNabla k n` and `NablaPair n →₀ k`. -/
@[expose]
noncomputable def toFinsuppAddEquiv [AddCommMonoid k] :
    AbstractNabla k n ≃+ (NablaPair n →₀ k) where
  toEquiv := toFinsuppEquiv
  map_add' _ _ := rfl

noncomputable instance {R : Type*} [Semiring R] [AddCommMonoid k] [Module R k] :
    Module R (AbstractNabla k n) :=
  toFinsuppAddEquiv.module R

@[simp] theorem toFinsupp_zero [Zero k] : (0 : AbstractNabla k n).toFinsupp = 0 := rfl
@[simp] theorem coeff_zero [Zero k] (p : NablaPair n) : (0 : AbstractNabla k n).coeff p = 0 := rfl
@[simp] theorem toFinsupp_add [AddCommMonoid k] (x y : AbstractNabla k n) :
    (x + y).toFinsupp = x.toFinsupp + y.toFinsupp := rfl
@[simp] theorem coeff_add [AddCommMonoid k] (x y : AbstractNabla k n) (p : NablaPair n) :
    (x + y).coeff p = x.coeff p + y.coeff p := rfl
@[simp] theorem toFinsupp_neg [AddCommGroup k] (x : AbstractNabla k n) :
    (-x).toFinsupp = -x.toFinsupp := rfl
@[simp] theorem coeff_neg [AddCommGroup k] (x : AbstractNabla k n) (p : NablaPair n) :
    (-x).coeff p = -x.coeff p := rfl
@[simp] theorem toFinsupp_sub [AddCommGroup k] (x y : AbstractNabla k n) :
    (x - y).toFinsupp = x.toFinsupp - y.toFinsupp := rfl
@[simp] theorem coeff_sub [AddCommGroup k] (x y : AbstractNabla k n) (p : NablaPair n) :
    (x - y).coeff p = x.coeff p - y.coeff p := rfl
@[simp] theorem coeff_nsmul [AddCommMonoid k] (m : ℕ) (x : AbstractNabla k n) (p : NablaPair n) :
    (m • x).coeff p = m • x.coeff p := rfl
@[simp] theorem coeff_zsmul [AddCommGroup k] (m : ℤ) (x : AbstractNabla k n) (p : NablaPair n) :
    (m • x).coeff p = m • x.coeff p := rfl
@[simp] theorem toFinsupp_smul {R : Type*} [Semiring R] [AddCommMonoid k] [Module R k]
    (r : R) (x : AbstractNabla k n) : (r • x).toFinsupp = r • x.toFinsupp := rfl
@[simp] theorem coeff_smul {R : Type*} [Semiring R] [AddCommMonoid k] [Module R k]
    (r : R) (x : AbstractNabla k n) (p : NablaPair n) :
    (r • x).coeff p = r • x.coeff p := rfl

@[simp]
theorem toFinsupp_sum {ι : Type*} [AddCommMonoid k] (s : Finset ι)
    (f : ι → AbstractNabla k n) :
    (∑ i ∈ s, f i).toFinsupp = ∑ i ∈ s, (f i).toFinsupp :=
  map_sum (toFinsuppAddEquiv : AbstractNabla k n ≃+ _) f s

@[simp]
theorem coeff_sum {ι : Type*} [AddCommMonoid k] (s : Finset ι)
    (f : ι → AbstractNabla k n) (p : NablaPair n) :
    (∑ i ∈ s, f i).coeff p = ∑ i ∈ s, (f i).coeff p := by
  rw [coeff, toFinsupp_sum, Finsupp.finsetSum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ (coeff_ofFinsupp (f i).toFinsupp p).symm

/-- Single basis multiple `r • Δ_{p.left, p.right}` in `AbstractNabla k n`. -/
@[expose]
noncomputable def single [Zero k] (p : NablaPair n) (r : k) : AbstractNabla k n :=
  ⟨Finsupp.single p r⟩

@[simp]
theorem toFinsupp_single [Zero k] (p : NablaPair n) (r : k) :
    (single p r).toFinsupp = Finsupp.single p r := rfl

@[simp]
theorem coeff_single [Zero k] (p q : NablaPair n) (r : k) :
    (single p r).coeff q = if p = q then r else 0 := by
  classical
  simp [coeff, Finsupp.single_apply]

/-- The basis vector `Δ_{p.left, p.right}` in `AbstractNabla k n`. -/
@[expose]
noncomputable def basis [Semiring k] (p : NablaPair n) : AbstractNabla k n :=
  single p (1 : k)

theorem basis_def [Semiring k] (p : NablaPair n) :
    basis (k := k) p = single p (1 : k) := rfl

@[simp]
theorem toFinsupp_basis [Semiring k] (p : NablaPair n) :
    (basis (k := k) p).toFinsupp = Finsupp.single p (1 : k) := rfl

@[simp]
theorem coeff_basis [Semiring k] (p q : NablaPair n) :
    (basis (k := k) p).coeff q = if p = q then (1 : k) else 0 :=
  coeff_single p q 1

theorem eq_sum_coeff_smul_basis [Semiring k] (x : AbstractNabla k n) :
    x = ∑ p : NablaPair n, x.coeff p • basis p := by
  ext q
  simp only [coeff_sum, coeff_smul, coeff_basis, smul_eq_mul, mul_ite, mul_one, mul_zero]
  symm
  rw [Finset.sum_eq_single q]
  · simp
  · intro p _ hp; simp [hp]
  · intro hnot; exact absurd (Finset.mem_univ q) hnot

/-- Canonical linear equivalence between `AbstractNabla k n` and `NablaPair n →₀ k`. -/
@[expose]
noncomputable def toFinsuppLinearEquiv (k : Type*) [Semiring k] (n : ℕ) :
    AbstractNabla k n ≃ₗ[k] (NablaPair n →₀ k) :=
  toFinsuppAddEquiv.linearEquiv k

/-- The canonical basis `(Δ_{p.left, p.right})_{p : NablaPair n}` of `AbstractNabla k n`. -/
@[expose]
noncomputable def moduleBasis (k : Type*) [Semiring k] (n : ℕ) :
    Module.Basis (NablaPair n) k (AbstractNabla k n) :=
  Module.Basis.ofRepr (toFinsuppLinearEquiv k n)

@[simp]
theorem moduleBasis_apply (k : Type*) [Semiring k] (n : ℕ) (p : NablaPair n) :
    moduleBasis k n p = basis p := rfl

/-- `AbstractNabla k n` is a free `k`-module of rank `(2 * n).choose n`. -/
theorem finrank_abstractNabla (k : Type*) [CommRing k] [Nontrivial k] (n : ℕ) :
    Module.finrank k (AbstractNabla k n) = (2 * n).choose n := by
  rw [Module.finrank_eq_card_basis (moduleBasis k n), card_nablaPair]

end AdditiveModule

section Multiplication

/-- Integer structure constant for `Δ_{D,C} * Δ_{B,A}` at basis element `Δ_{U,V}`. -/
@[expose]
def mulCoeff (n : ℕ) (p₁ p₂ p : NablaPair n) : ℤ :=
  if p.left ⊆ p₁.left ∧ p.right ⊆ p₂.right then
    (omegaBC p₂.left p₁.right : ℤ) *
      ((Int.negOnePow ((p.left.card : ℤ) - (p₂.left ∩ p₁.right).card) : ℤ) *
        (p.left.card.choose (p₂.left ∩ p₁.right).card : ℤ))
  else 0

theorem mulCoeff_def (n : ℕ) (p₁ p₂ p : NablaPair n) :
    mulCoeff n p₁ p₂ p =
      if p.left ⊆ p₁.left ∧ p.right ⊆ p₂.right then
        (omegaBC p₂.left p₁.right : ℤ) *
          ((Int.negOnePow ((p.left.card : ℤ) - (p₂.left ∩ p₁.right).card) : ℤ) *
            (p.left.card.choose (p₂.left ∩ p₁.right).card : ℤ))
      else 0 := rfl

/-- Bilinear multiplication on `AbstractNabla k n` defined from `mulCoeff`. -/
noncomputable instance instMul {k : Type*} [Ring k] {n : ℕ} : Mul (AbstractNabla k n) where
  mul x y :=
    ⟨Finsupp.equivFunOnFinite.symm fun p ↦
      ∑ p₁ : NablaPair n, ∑ p₂ : NablaPair n,
        (mulCoeff n p₁ p₂ p : k) * x.coeff p₁ * y.coeff p₂⟩

@[simp]
theorem coeff_mul {k : Type*} [Ring k] {n : ℕ} (x y : AbstractNabla k n) (p : NablaPair n) :
    (x * y).coeff p =
      ∑ p₁ : NablaPair n, ∑ p₂ : NablaPair n,
        (mulCoeff n p₁ p₂ p : k) * x.coeff p₁ * y.coeff p₂ :=
  rfl

theorem coeff_basis_mul_basis {k : Type*} [Ring k] {n : ℕ} (p₁ p₂ p : NablaPair n) :
    (basis (k := k) p₁ * basis p₂).coeff p = (mulCoeff n p₁ p₂ p : k) := by
  rw [coeff_mul, Finset.sum_eq_single p₁]
  · rw [Finset.sum_eq_single p₂]
    · simp
    · intro q₂ _ hq₂; simp [hq₂.symm]
    · intro hnot; exact absurd (Finset.mem_univ p₂) hnot
  · intro q₁ _ hq₁
    exact Finset.sum_eq_zero fun q₂ _ ↦ by simp [hq₁.symm]
  · intro hnot; exact absurd (Finset.mem_univ p₁) hnot

theorem basis_mul_basis_eq_sum {k : Type*} [Ring k] {n : ℕ} (p₁ p₂ : NablaPair n) :
    basis (k := k) p₁ * basis p₂ =
      ∑ p : NablaPair n, (mulCoeff n p₁ p₂ p : k) • basis p := by
  ext q
  simp only [coeff_basis_mul_basis, coeff_sum, coeff_smul, coeff_basis, smul_eq_mul, mul_ite,
    mul_one, mul_zero]
  symm
  rw [Finset.sum_eq_single q]
  · simp
  · intro p _ hp; simp [hp]
  · intro hnot; exact absurd (Finset.mem_univ q) hnot

/-- Explicit double-sum multiplication formula on basis elements matching Theorem
`thm.Nabla.prod0` (b) and Theorem `thm.Nabla-alg.ass`. -/
theorem basis_mul_basis {k : Type*} [CommRing k] {n : ℕ} (p₁ p₂ : NablaPair n) :
    basis (k := k) p₁ * basis p₂ =
      omegaBC p₂.left p₁.right •
        ∑ U ∈ p₁.left.powerset,
          ∑ V ∈ p₂.right.powerset.filter (fun V ↦ U.card = V.card),
            if h : V.card = U.card then
              ((Int.negOnePow ((U.card : ℤ) - (p₂.left ∩ p₁.right).card) : ℤ) *
                (U.card.choose (p₂.left ∩ p₁.right).card : ℤ) : ℤ) •
                  basis (k := k) ⟨U, V, h⟩
            else 0 := by
  ext q
  rw [coeff_basis_mul_basis, mulCoeff_def]
  simp only [coeff_nsmul, coeff_sum, nsmul_eq_mul]
  have hinner :
      (∑ U ∈ p₁.left.powerset,
        ∑ V ∈ p₂.right.powerset.filter (fun V ↦ U.card = V.card),
          (if h : V.card = U.card then
            ((Int.negOnePow ((U.card : ℤ) - (p₂.left ∩ p₁.right).card) : ℤ) *
              (U.card.choose (p₂.left ∩ p₁.right).card : ℤ) : ℤ) •
                basis (k := k) ⟨U, V, h⟩
          else 0).coeff q) =
      if q.left ⊆ p₁.left ∧ q.right ⊆ p₂.right then
        (((Int.negOnePow ((q.left.card : ℤ) - (p₂.left ∩ p₁.right).card) : ℤ) *
          (q.left.card.choose (p₂.left ∩ p₁.right).card : ℤ) : ℤ) : k)
      else 0 := by
    by_cases hq : q.left ⊆ p₁.left ∧ q.right ⊆ p₂.right
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hq hn)]
      rw [Finset.sum_eq_single q.left]
      · rw [Finset.sum_eq_single q.right]
        · split_ifs with hqcard
          · simp [coeff_zsmul, coeff_basis]
          · exact absurd q.card_eq hqcard
        · intro V _ hVq
          split_ifs with hV
          · rw [coeff_zsmul, coeff_basis]
            have hne : (⟨q.left, V, hV⟩ : NablaPair n) ≠ q :=
              fun heq ↦ hVq (congrArg NablaPair.right heq)
            simp [hne]
          · simp
        · intro hnot
          exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hq.2, q.card_eq.symm⟩) hnot
      · intro U _ hUq
        refine Finset.sum_eq_zero fun V _ ↦ ?_
        split_ifs with hV
        · rw [coeff_zsmul, coeff_basis]
          have hne : (⟨U, V, hV⟩ : NablaPair n) ≠ q := fun heq ↦ hUq (congrArg NablaPair.left heq)
          simp [hne]
        · simp
      · intro hnot; exact absurd (Finset.mem_powerset.mpr hq.1) hnot
    · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hq)]
      refine Finset.sum_eq_zero fun U hU ↦ Finset.sum_eq_zero fun V hV ↦ ?_
      have hUsub : U ⊆ p₁.left := Finset.mem_powerset.mp hU
      have hVsub : V ⊆ p₂.right := Finset.mem_powerset.mp (Finset.mem_filter.mp hV).1
      split_ifs with hcard
      · rw [coeff_zsmul, coeff_basis]
        have hne : (⟨U, V, hcard⟩ : NablaPair n) ≠ q :=
          fun heq ↦ by subst heq; exact hq ⟨hUsub, hVsub⟩
        simp [hne]
      · simp
  rw [hinner]
  split_ifs <;> simp [Int.cast_mul]

end Multiplication

end AbstractNabla

end AbstractNablaCarrier

section PolynomialAssociativity

open AbstractNabla

/-- Polynomial specialization of `ω_{B,C}` with variable `X` replacing `|[n] \ (B ∪ C)|`
extension size `T`:
`ωPoly_{B,C}(X) = |B ∩ C|! · |B \ C|! · |C \ B|! · ∏_{j=0}^{n - |B ∪ C| - 1} (X + j + 1)`. -/
@[expose]
noncomputable def omegaPoly {n : ℕ} (B C : Finset (Fin n)) : Polynomial ℤ :=
  Polynomial.C
    ((Nat.factorial (B ∩ C).card * Nat.factorial (B \ C).card *
      Nat.factorial (C \ B).card : ℕ) : ℤ) *
    ∏ j ∈ Finset.range (n - (B ∪ C).card), (Polynomial.X + Polynomial.C ((j + 1 : ℕ) : ℤ))

theorem omegaPoly_def {n : ℕ} (B C : Finset (Fin n)) :
    omegaPoly B C =
      Polynomial.C
        ((Nat.factorial (B ∩ C).card * Nat.factorial (B \ C).card *
          Nat.factorial (C \ B).card : ℕ) : ℤ) *
        ∏ j ∈ Finset.range (n - (B ∪ C).card),
          (Polynomial.X + Polynomial.C ((j + 1 : ℕ) : ℤ)) := rfl

@[simp]
theorem omegaPoly_eval_zero {n : ℕ} (B C : Finset (Fin n)) :
    (omegaPoly B C).eval 0 = (omegaBC B C : ℤ) := by
  rw [omegaPoly_def, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  have hprod :
      (∏ j ∈ Finset.range (n - (B ∪ C).card),
          (Polynomial.X + Polynomial.C ((j + 1 : ℕ) : ℤ)).eval 0) =
        ((Nat.factorial (n - (B ∪ C).card) : ℕ) : ℤ) := by
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add]
    norm_cast
    exact Finset.prod_range_add_one_eq_factorial (n - (B ∪ C).card)
  have hcard : (B ∪ C)ᶜ.card = n - (B ∪ C).card := by rw [Finset.card_compl, Fintype.card_fin]
  rw [hprod, omegaBC_def, hcard]
  push_cast; ring

private lemma nat_factorial_mul_prod_range_add (T m : ℕ) :
    Nat.factorial T * ∏ j ∈ Finset.range m, (T + (j + 1)) = Nat.factorial (T + m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih, show T + (m + 1) = (T + m) + 1 by omega,
      Nat.factorial_succ]
    ring

@[simp]
theorem omegaPoly_eval_natCast {n : ℕ} (B C : Finset (Fin n)) (T : ℕ) :
    (omegaPoly B C).eval (T : ℤ) * (Nat.factorial T : ℤ) =
      (omegaBC (B.map (Fin.castAddEmb T)) (C.map (Fin.castAddEmb T)) : ℤ) := by
  let e : Fin n ↪ Fin (n + T) := Fin.castAddEmb T
  have hinter : (B.map e ∩ C.map e).card = (B ∩ C).card := by
    rw [← Finset.map_inter, Finset.card_map]
  have hsdiff1 : (B.map e \ C.map e).card = (B \ C).card := by
    rw [← Finset.map_sdiff, Finset.card_map]
  have hsdiff2 : (C.map e \ B.map e).card = (C \ B).card := by
    rw [← Finset.map_sdiff, Finset.card_map]
  have hcompl : (B.map e ∪ C.map e)ᶜ.card = T + (n - (B ∪ C).card) := by
    rw [Finset.card_compl, Fintype.card_fin, ← Finset.map_union, Finset.card_map]
    have hle : (B ∪ C).card ≤ n := by simpa using Finset.card_le_univ (B ∪ C)
    omega
  rw [omegaPoly_def, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  have hprod :
      (∏ j ∈ Finset.range (n - (B ∪ C).card),
          (Polynomial.X + Polynomial.C ((j + 1 : ℕ) : ℤ)).eval (T : ℤ)) =
        ((∏ j ∈ Finset.range (n - (B ∪ C).card), (T + (j + 1)) : ℕ) : ℤ) := by
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    push_cast; rfl
  have hfac := congrArg (Nat.cast (R := ℤ))
    (nat_factorial_mul_prod_range_add T (n - (B ∪ C).card))
  rw [Nat.cast_mul] at hfac
  rw [hprod, mul_assoc, mul_comm _ (Nat.factorial T : ℤ), hfac, omegaBC_def,
    hinter, hsdiff1, hsdiff2, hcompl]
  push_cast; ring

private def threeBlockDecomp {m : ℕ} (A B : Finset (Fin m)) (h : Disjoint A B) :
    SetDecomp m 3 where
  blocks := ![A, B, (A ∪ B)ᶜ]
  pairwise_disjoint i j hij := by
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij | exact h | exact h.symm
      | exact Finset.disjoint_left.mpr fun z h1 h2 ↦
          (Finset.mem_compl.mp h2) (Finset.mem_union_left _ h1)
      | exact Finset.disjoint_left.mpr fun z h1 h2 ↦
          (Finset.mem_compl.mp h1) (Finset.mem_union_left _ h2)
      | exact Finset.disjoint_left.mpr fun z h1 h2 ↦
          (Finset.mem_compl.mp h2) (Finset.mem_union_right _ h1)
      | exact Finset.disjoint_left.mpr fun z h1 h2 ↦
          (Finset.mem_compl.mp h1) (Finset.mem_union_right _ h2)
  biUnion_eq_univ := by
    ext z
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    by_cases hz : z ∈ A ∪ B
    · rcases Finset.mem_union.mp hz with hzA | hzB
      · exact ⟨0, hzA⟩
      · exact ⟨1, hzB⟩
    · exact ⟨2, Finset.mem_compl.mpr hz⟩

/-- For `T ≥ n`, the shifted rectangular rook sums `(∇_{B⁺, A⁺})_{(B,A) ∈ NablaPair n}`
are `ℤ`-linearly independent in `ℤ[S_{n+T}]`. -/
theorem linearIndependent_nabla_castAdd (n T : ℕ) (hT : n ≤ T) :
    LinearIndependent ℤ (fun p : NablaPair n ↦
      nabla ℤ (p.left.map (Fin.castAddEmb T)) (p.right.map (Fin.castAddEmb T))) := by
  classical
  let e : Fin n ↪ Fin (n + T) := Fin.castAddEmb T
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hne
  push Not at hne
  let S : Finset (NablaPair n) := Finset.univ.filter fun p ↦ c p ≠ 0
  have hS : S.Nonempty := by
    rcases hne with ⟨p, hp⟩
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩⟩
  obtain ⟨p₀, hp₀S, hp₀min⟩ := Finset.exists_min_image S (fun p ↦ p.left.card) hS
  have hc₀ : c p₀ ≠ 0 := (Finset.mem_filter.mp hp₀S).2
  let B₀ : Finset (Fin n) := p₀.left
  let A₀ : Finset (Fin n) := p₀.right
  let X₁ : Finset (Fin (n + T)) := A₀.map e
  let X₂ : Finset (Fin (n + T)) := A₀ᶜ.map e
  let Y₁ : Finset (Fin (n + T)) := B₀.map e
  let M : Finset (Fin (n + T)) := (Finset.univ : Finset (Fin T)).map (Fin.natAddEmb n)
  have hX₂le : X₂.card ≤ M.card := by
    rw [Finset.card_map, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    exact le_trans (by simpa using Finset.card_le_univ A₀ᶜ) hT
  obtain ⟨Y₂, hY₂M, hY₂card⟩ := Finset.exists_subset_card_eq hX₂le
  have hXdisj : Disjoint X₁ X₂ := by rw [Finset.disjoint_map]; exact disjoint_compl_right
  have hYdisj : Disjoint Y₁ Y₂ := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rcases Finset.mem_map.mp hz1 with ⟨x, _, rfl⟩
    rcases Finset.mem_map.mp (hY₂M hz2) with ⟨y, _, hy⟩
    have hxlt : (e x).1 < n := x.isLt
    have hyn : n ≤ (Fin.natAddEmb n y).1 := Nat.le_add_right n y.1
    omega
  let X := threeBlockDecomp X₁ X₂ hXdisj
  let Y := threeBlockDecomp Y₁ Y₂ hYdisj
  have hcards : ∀ i : Fin 3, (X.blocks i).card = (Y.blocks i).card := fun i ↦ by
    fin_cases i
    · change X₁.card = Y₁.card; simp [X₁, Y₁, A₀, B₀, p₀.card_eq]
    · exact hY₂card.symm
    · change (X₁ ∪ X₂)ᶜ.card = (Y₁ ∪ Y₂)ᶜ.card
      rw [Finset.card_compl, Finset.card_compl,
        Finset.card_union_of_disjoint hXdisj, Finset.card_union_of_disjoint hYdisj]
      have h0 : X₁.card = Y₁.card := by simp [X₁, Y₁, A₀, B₀, p₀.card_eq]
      rw [h0, hY₂card]
  have hpos :
      0 < (Finset.univ.filter fun u : Equiv.Perm (Fin (n + T)) ↦ u • X = Y).card := by
    rw [card_perm_smul_eq X Y hcards]
    exact Finset.prod_pos fun i _ ↦ Nat.factorial_pos _
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
  have hwXY : w • X = Y := (Finset.mem_filter.mp hw).2
  have hw0 : (A₀.map e).image w = B₀.map e :=
    congrArg (fun D : SetDecomp (n + T) 3 ↦ D.blocks 0) hwXY
  have hw1 : (A₀ᶜ.map e).image w = Y₂ :=
    congrArg (fun D : SetDecomp (n + T) 3 ↦ D.blocks 1) hwXY
  have hcoeff := congrArg (fun x : MonoidAlgebra ℤ (Equiv.Perm (Fin (n + T))) ↦ x.coeff w) hc
  simp only [MonoidAlgebra.coeff_zero, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    MonoidAlgebra.coeff_smul_apply, smul_eq_mul, coeff_nabla] at hcoeff
  have honly :
      ∀ p : NablaPair n,
        c p * (if (p.right.map e).image w = p.left.map e then (1 : ℤ) else 0) =
          if p = p₀ then c p₀ else 0 := fun p ↦ by
    by_cases hp : p = p₀
    · subst hp; simp [A₀, B₀, hw0]
    · by_cases hcp : c p = 0
      · simp [hcp, hp]
      · have hnot : (p.right.map e).image w ≠ p.left.map e := by
          intro himg
          have hsub : p.right ⊆ A₀ := fun a ha ↦ by
            by_contra ha0
            have ha' : e a ∈ A₀ᶜ.map e := Finset.mem_map.mpr ⟨a, Finset.mem_compl.mpr ha0, rfl⟩
            have hwaM : w (e a) ∈ M := hY₂M (hw1 ▸ Finset.mem_image_of_mem w ha')
            rcases Finset.mem_map.mp hwaM with ⟨y, _, hy⟩
            have hwa2 : w (e a) ∈ p.left.map e :=
              himg ▸ Finset.mem_image_of_mem w (Finset.mem_map.mpr ⟨a, ha, rfl⟩)
            rcases Finset.mem_map.mp hwa2 with ⟨b, _, hb⟩
            have h1 : (w (e a)).1 < n := by rw [← hb]; exact b.isLt
            have h2 : n ≤ (w (e a)).1 := by rw [← hy]; exact Nat.le_add_right n y.1
            omega
          have hmin := hp₀min p (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hcp⟩)
          have hcard_eq : p.right.card = A₀.card :=
            le_antisymm (Finset.card_le_card hsub)
              (by rw [p.card_eq, show A₀.card = p₀.left.card from p₀.card_eq]; exact hmin)
          have hright : p.right = A₀ :=
            Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
          have hleft : p.left = B₀ := Finset.map_injective e (by rw [← himg, hright, hw0])
          exact hp (NablaPair.ext hleft hright)
        simp [hnot, hp]
  rw [Finset.sum_congr rfl fun p _ ↦ honly p] at hcoeff
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hcoeff
  exact hc₀ hcoeff

/-- Polynomial form of `mulCoeff` replacing `ω_{B,C}` by `omegaPoly B C`. -/
noncomputable def mulCoeffPoly {n : ℕ} (p₁ p₂ p : NablaPair n) : Polynomial ℤ :=
  if p.left ⊆ p₁.left ∧ p.right ⊆ p₂.right then
    omegaPoly p₂.left p₁.right *
      Polynomial.C
        ((Int.negOnePow ((p.left.card : ℤ) - (p₂.left ∩ p₁.right).card) : ℤ) *
          (p.left.card.choose (p₂.left ∩ p₁.right).card : ℤ))
  else 0

@[simp]
theorem mulCoeffPoly_eval_zero {n : ℕ} (p₁ p₂ p : NablaPair n) :
    (mulCoeffPoly p₁ p₂ p).eval 0 = mulCoeff n p₁ p₂ p := by
  rw [mulCoeffPoly, mulCoeff_def]
  split_ifs
  · rw [Polynomial.eval_mul, omegaPoly_eval_zero, Polynomial.eval_C]
  · simp

theorem mulCoeffPoly_eval_natCast {n : ℕ} (p₁ p₂ p : NablaPair n) (T : ℕ) :
    (mulCoeffPoly p₁ p₂ p).eval (T : ℤ) * (Nat.factorial T : ℤ) =
      if p.left ⊆ p₁.left ∧ p.right ⊆ p₂.right then
        (omegaBC (p₂.left.map (Fin.castAddEmb T)) (p₁.right.map (Fin.castAddEmb T)) : ℤ) *
          ((Int.negOnePow ((p.left.card : ℤ) - (p₂.left ∩ p₁.right).card) : ℤ) *
            (p.left.card.choose (p₂.left ∩ p₁.right).card : ℤ))
      else 0 := by
  rw [mulCoeffPoly]
  split_ifs
  · rw [Polynomial.eval_mul, Polynomial.eval_C, mul_right_comm, omegaPoly_eval_natCast]
  · simp

private lemma powerset_map_eq {α β : Type*} (e : α ↪ β) (s : Finset α) :
    (s.map e).powerset = s.powerset.map (Finset.mapEmbedding e).toEmbedding := by
  classical
  ext U
  simp only [Finset.mem_powerset, Finset.mem_map, RelEmbedding.coe_toEmbedding]
  constructor
  · intro hU
    refine ⟨s.filter (fun x ↦ e x ∈ U), Finset.filter_subset _ _, ?_⟩
    rw [Finset.mapEmbedding_apply]
    ext y
    simp only [Finset.mem_map, Finset.mem_filter]
    constructor
    · rintro ⟨x, ⟨_, hmem⟩, rfl⟩; exact hmem
    · intro hy; rcases Finset.mem_map.mp (hU hy) with ⟨x, hx, rfl⟩; exact ⟨x, ⟨hx, hy⟩, rfl⟩
  · rintro ⟨V, hV, rfl⟩; exact Finset.map_subset_map.mpr hV

private lemma nabla_castAdd_mul_nabla_castAdd (n T : ℕ) (p₁ p₂ : NablaPair n) :
    nabla ℤ (p₁.left.map (Fin.castAddEmb T)) (p₁.right.map (Fin.castAddEmb T)) *
        nabla ℤ (p₂.left.map (Fin.castAddEmb T)) (p₂.right.map (Fin.castAddEmb T)) =
      ∑ p : NablaPair n,
        ((Nat.factorial T : ℤ) * (mulCoeffPoly p₁ p₂ p).eval (T : ℤ)) •
          nabla ℤ (p.left.map (Fin.castAddEmb T)) (p.right.map (Fin.castAddEmb T)) := by
  let e : Fin n ↪ Fin (n + T) := Fin.castAddEmb T
  have hAB : (p₂.right.map e).card = (p₂.left.map e).card := by simp [p₂.card_eq]
  have hCD : (p₁.right.map e).card = (p₁.left.map e).card := by simp [p₁.card_eq]
  rw [nabla_mul_nabla_eq_sum_nabla hAB hCD, powerset_map_eq e p₁.left, Finset.sum_map]
  simp_rw [powerset_map_eq e p₂.right, Finset.sum_filter, Finset.sum_map]
  have hinter : (p₂.left.map e ∩ p₁.right.map e).card = (p₂.left ∩ p₁.right).card := by
    rw [← Finset.map_inter, Finset.card_map]
  simp only [RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply, Finset.smul_sum]
  trans
      ∑ U ∈ p₁.left.powerset,
        ∑ V ∈ p₂.right.powerset.filter (fun V ↦ U.card = V.card),
          ((omegaBC (p₂.left.map e) (p₁.right.map e) : ℤ) *
            ((Int.negOnePow ((U.card : ℤ) - (p₂.left ∩ p₁.right).card) : ℤ) *
              (U.card.choose (p₂.left ∩ p₁.right).card : ℤ))) •
                nabla ℤ (U.map e) (V.map e)
  · refine Finset.sum_congr rfl fun U _ ↦ ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun V _ ↦ ?_
    simp only [Finset.card_map]
    split_ifs with hcard
    · rw [hinter, ← natCast_zsmul, smul_smul]
    · simp
  symm
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun p : NablaPair n ↦ p.left ⊆ p₁.left ∧ p.right ⊆ p₂.right)]
  have hzero :
      (∑ p ∈ Finset.univ.filter
          (fun p : NablaPair n ↦ ¬(p.left ⊆ p₁.left ∧ p.right ⊆ p₂.right)),
        ((Nat.factorial T : ℤ) * (mulCoeffPoly p₁ p₂ p).eval (T : ℤ)) •
          nabla ℤ (p.left.map e) (p.right.map e)) = 0 := by
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [mul_comm (Nat.factorial T : ℤ), mulCoeffPoly_eval_natCast,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.mem_filter.mp hp).2), zero_smul]
  rw [hzero, add_zero]
  refine Eq.trans ?_ (Finset.sum_sigma' p₁.left.powerset
    (fun U ↦ p₂.right.powerset.filter (fun V ↦ U.card = V.card))
    (fun U V ↦ ((omegaBC (p₂.left.map e) (p₁.right.map e) : ℤ) *
      ((Int.negOnePow ((U.card : ℤ) - (p₂.left ∩ p₁.right).card) : ℤ) *
        (U.card.choose (p₂.left ∩ p₁.right).card : ℤ))) •
          nabla ℤ (U.map e) (V.map e))).symm
  refine Finset.sum_bij (fun p _ ↦ ⟨p.left, p.right⟩) ?_ ?_ ?_ fun p hp ↦ ?_
  · intro p hp
    have hsub := (Finset.mem_filter.mp hp).2
    exact Finset.mem_sigma.mpr ⟨Finset.mem_powerset.mpr hsub.1,
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub.2, p.card_eq.symm⟩⟩
  · intro p q _ _ heq
    exact NablaPair.ext (congrArg Sigma.fst heq)
      (congrArg (fun x : Σ _ : Finset (Fin n), Finset (Fin n) ↦ x.2) heq)
  · intro ⟨U, V⟩ hUV
    rcases Finset.mem_sigma.mp hUV with ⟨hU, hV⟩
    rcases Finset.mem_filter.mp hV with ⟨hVp, hcard⟩
    exact ⟨⟨U, V, hcard.symm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨Finset.mem_powerset.mp hU, Finset.mem_powerset.mp hVp⟩⟩, rfl⟩
  · rw [mul_comm (Nat.factorial T : ℤ), mulCoeffPoly_eval_natCast,
      ite_eq_left_iff.mpr (fun hn ↦ absurd (Finset.mem_filter.mp hp).2 hn)]

/-- Polynomial tracking the `r`-th coefficient of `(Δ_{p₁} * Δ_{p₂}) * Δ_{p₃}` in `T`. -/
noncomputable def assocLHSPoly {n : ℕ} (p₁ p₂ p₃ r : NablaPair n) : Polynomial ℤ :=
  ∑ q : NablaPair n, mulCoeffPoly p₁ p₂ q * mulCoeffPoly q p₃ r

/-- Polynomial tracking the `r`-th coefficient of `Δ_{p₁} * (Δ_{p₂} * Δ_{p₃})` in `T`. -/
noncomputable def assocRHSPoly {n : ℕ} (p₁ p₂ p₃ r : NablaPair n) : Polynomial ℤ :=
  ∑ q : NablaPair n, mulCoeffPoly p₂ p₃ q * mulCoeffPoly p₁ q r

private lemma eval_finset_sum {ι R : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → Polynomial R) (x : R) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  rw [← Polynomial.coe_evalRingHom, map_sum]

/-- Polynomial associativity identity: `assocLHSPoly` and `assocRHSPoly` agree on all
integers `T ≥ n`, hence identically as polynomials in `Polynomial ℤ`. -/
theorem assocLHSPoly_eq_assocRHSPoly {n : ℕ} (p₁ p₂ p₃ r : NablaPair n) :
    assocLHSPoly p₁ p₂ p₃ r = assocRHSPoly p₁ p₂ p₃ r := by
  refine Polynomial.eq_of_infinite_eval_eq _ _ ?_
  have hinf : Set.Infinite (Set.range fun m : ℕ ↦ ((n + m : ℕ) : ℤ)) :=
    Set.infinite_range_of_injective fun a b h ↦ by omega
  refine hinf.mono ?_
  rintro x ⟨m, rfl⟩
  let T : ℕ := n + m
  have hT : n ≤ T := Nat.le_add_right n m
  let e : Fin n ↪ Fin (n + T) := Fin.castAddEmb T
  let f : NablaPair n → MonoidAlgebra ℤ (Equiv.Perm (Fin (n + T))) :=
    fun p ↦ nabla ℤ (p.left.map e) (p.right.map e)
  have hmul : (f p₁ * f p₂) * f p₃ = f p₁ * (f p₂ * f p₃) := mul_assoc (f p₁) (f p₂) (f p₃)
  have hlhs :
      (f p₁ * f p₂) * f p₃ =
        ∑ r' : NablaPair n,
          ((Nat.factorial T : ℤ) ^ 2 * (assocLHSPoly p₁ p₂ p₃ r').eval (T : ℤ)) • f r' := by
    dsimp only [f, e]
    rw [nabla_castAdd_mul_nabla_castAdd n T p₁ p₂, Finset.sum_mul]
    simp_rw [smul_mul_assoc, nabla_castAdd_mul_nabla_castAdd n T _ p₃, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r' _ ↦ ?_
    rw [← Finset.sum_smul]
    congr 1
    simp only [assocLHSPoly, eval_finset_sum, Polynomial.eval_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ by ring
  have hrhs :
      f p₁ * (f p₂ * f p₃) =
        ∑ r' : NablaPair n,
          ((Nat.factorial T : ℤ) ^ 2 * (assocRHSPoly p₁ p₂ p₃ r').eval (T : ℤ)) • f r' := by
    dsimp only [f, e]
    rw [nabla_castAdd_mul_nabla_castAdd n T p₂ p₃, Finset.mul_sum]
    simp_rw [mul_smul_comm, nabla_castAdd_mul_nabla_castAdd n T p₁ _, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r' _ ↦ ?_
    rw [← Finset.sum_smul]
    congr 1
    simp only [assocRHSPoly, eval_finset_sum, Polynomial.eval_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ by ring
  rw [hlhs, hrhs, ← sub_eq_zero, ← Finset.sum_sub_distrib] at hmul
  simp_rw [← sub_smul] at hmul
  have hli := (Fintype.linearIndependent_iff.mp (linearIndependent_nabla_castAdd n T hT)) _ hmul r
  rw [sub_eq_zero] at hli
  have hfac_ne : (Nat.factorial T : ℤ) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.factorial_pos T)))
  exact mul_left_cancel₀ hfac_ne hli

/-- Associativity identity for the integer structure constants `mulCoeff`. -/
theorem mulCoeff_assoc {n : ℕ} (p₁ p₂ p₃ r : NablaPair n) :
    (∑ q : NablaPair n, mulCoeff n p₁ p₂ q * mulCoeff n q p₃ r) =
      ∑ q : NablaPair n, mulCoeff n p₂ p₃ q * mulCoeff n p₁ q r := by
  have hev := congrArg (Polynomial.eval (0 : ℤ)) (assocLHSPoly_eq_assocRHSPoly p₁ p₂ p₃ r)
  simp only [assocLHSPoly, assocRHSPoly, eval_finset_sum, Polynomial.eval_mul,
    mulCoeffPoly_eval_zero] at hev
  exact hev

/-- Theorem `thm.Nabla-alg.ass` (associativity on `AbstractNabla k n`):
`(x * y) * z = x * (y * z)`. -/
theorem abstractNabla_mul_assoc {k : Type*} [Ring k] {n : ℕ}
    (x y z : AbstractNabla k n) : (x * y) * z = x * (y * z) := by
  ext r
  simp only [AbstractNabla.coeff_mul]
  have hcomm_lhs : ∀ (a b : ℤ) (u v w : k),
      (b : k) * ((a : k) * u * v) * w = (a : k) * (b : k) * (u * v * w) := by
    intro a b u v w
    calc
      (b : k) * ((a : k) * u * v) * w = (b : k) * ((a : k) * (u * v * w)) := by
        simp only [mul_assoc]
      _ = ((b : k) * (a : k)) * (u * v * w) := by rw [← mul_assoc]
      _ = (a : k) * (b : k) * (u * v * w) := by
          rw [← Int.cast_mul, mul_comm b a, Int.cast_mul]
  have hcomm_rhs : ∀ (a b : ℤ) (u v w : k),
      (b : k) * u * ((a : k) * v * w) = (a : k) * (b : k) * (u * v * w) := by
    intro a b u v w
    calc
      (b : k) * u * ((a : k) * v * w)
        = (b : k) * ((u * (a : k)) * (v * w)) := by simp only [mul_assoc]
      _ = (b : k) * (((a : k) * u) * (v * w)) := by rw [(Int.cast_commute a u).eq]
      _ = (b : k) * ((a : k) * (u * v * w)) := by simp only [mul_assoc]
      _ = ((b : k) * (a : k)) * (u * v * w) := by rw [← mul_assoc]
      _ = (a : k) * (b : k) * (u * v * w) := by
          rw [← Int.cast_mul, mul_comm b a, Int.cast_mul]
  have hlhs :
      (∑ q : NablaPair n, ∑ p₃ : NablaPair n,
        (mulCoeff n q p₃ r : k) *
          (∑ p₁ : NablaPair n, ∑ p₂ : NablaPair n,
            (mulCoeff n p₁ p₂ q : k) * x.coeff p₁ * y.coeff p₂) * z.coeff p₃) =
      ∑ p₁ : NablaPair n, ∑ p₂ : NablaPair n, ∑ p₃ : NablaPair n,
        (((∑ q : NablaPair n, mulCoeff n p₁ p₂ q * mulCoeff n q p₃ r : ℤ) : k) *
          (x.coeff p₁ * y.coeff p₂ * z.coeff p₃)) := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    have hstep1 :
        ∀ q : NablaPair n,
          (∑ p₃ : NablaPair n, ∑ p₁ : NablaPair n, ∑ p₂ : NablaPair n,
            (mulCoeff n q p₃ r : k) * ((mulCoeff n p₁ p₂ q : k) * x.coeff p₁ * y.coeff p₂) *
              z.coeff p₃) =
          ∑ p₁ : NablaPair n, ∑ p₂ : NablaPair n, ∑ p₃ : NablaPair n,
            (mulCoeff n q p₃ r : k) * ((mulCoeff n p₁ p₂ q : k) * x.coeff p₁ * y.coeff p₂) *
              z.coeff p₃ := fun q ↦ by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p₁ _ ↦ Finset.sum_comm
    simp_rw [hstep1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p₂ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p₃ _ ↦ ?_
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun q _ ↦
      hcomm_lhs (mulCoeff n p₁ p₂ q) (mulCoeff n q p₃ r) (x.coeff p₁) (y.coeff p₂) (z.coeff p₃)
  have hrhs :
      (∑ p₁ : NablaPair n, ∑ q : NablaPair n,
        (mulCoeff n p₁ q r : k) * x.coeff p₁ *
          (∑ p₂ : NablaPair n, ∑ p₃ : NablaPair n,
            (mulCoeff n p₂ p₃ q : k) * y.coeff p₂ * z.coeff p₃)) =
      ∑ p₁ : NablaPair n, ∑ p₂ : NablaPair n, ∑ p₃ : NablaPair n,
        (((∑ q : NablaPair n, mulCoeff n p₂ p₃ q * mulCoeff n p₁ q r : ℤ) : k) *
          (x.coeff p₁ * y.coeff p₂ * z.coeff p₃)) := by
    refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p₂ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p₃ _ ↦ ?_
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun q _ ↦
      hcomm_rhs (mulCoeff n p₂ p₃ q) (mulCoeff n p₁ q r) (x.coeff p₁) (y.coeff p₂) (z.coeff p₃)
  rw [hlhs, hrhs]
  exact Finset.sum_congr rfl fun p₁ _ ↦ Finset.sum_congr rfl fun p₂ _ ↦
    Finset.sum_congr rfl fun p₃ _ ↦ by rw [mulCoeff_assoc p₁ p₂ p₃ r]

namespace AbstractNabla

noncomputable instance instNonUnitalRing {k : Type*} [Ring k] {n : ℕ} :
    NonUnitalRing (AbstractNabla k n) where
  left_distrib x y z := by
    ext p
    simp only [coeff_mul, coeff_add, mul_add, Finset.sum_add_distrib]
  right_distrib x y z := by
    ext p
    simp only [coeff_mul, coeff_add, add_mul, mul_add, Finset.sum_add_distrib]
  zero_mul x := by ext p; simp [coeff_mul]
  mul_zero x := by ext p; simp [coeff_mul]
  mul_assoc := abstractNabla_mul_assoc

noncomputable instance instIsScalarTower {k : Type*} [Ring k] {n : ℕ} :
    IsScalarTower k (AbstractNabla k n) (AbstractNabla k n) where
  smul_assoc r x y := by
    ext p
    simp only [coeff_smul, coeff_mul, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p₁ _ ↦ Finset.sum_congr rfl fun p₂ _ ↦ ?_
    calc
      (mulCoeff n p₁ p₂ p : k) * (r * x.coeff p₁) * y.coeff p₂
        = ((mulCoeff n p₁ p₂ p : k) * r) * x.coeff p₁ * y.coeff p₂ := by simp only [mul_assoc]
      _ = (r * (mulCoeff n p₁ p₂ p : k)) * x.coeff p₁ * y.coeff p₂ := by
          rw [(Int.cast_commute (mulCoeff n p₁ p₂ p) r).eq]
      _ = r * ((mulCoeff n p₁ p₂ p : k) * x.coeff p₁ * y.coeff p₂) := by simp only [mul_assoc]

noncomputable instance instSMulCommClass {k : Type*} [CommRing k] {n : ℕ} :
    SMulCommClass k (AbstractNabla k n) (AbstractNabla k n) where
  smul_comm r x y := by
    ext p
    simp only [coeff_smul, coeff_mul, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p₁ _ ↦ Finset.sum_congr rfl fun p₂ _ ↦ ?_
    ring

end AbstractNabla

end PolynomialAssociativity

end Papers.arxiv_2507_22386
