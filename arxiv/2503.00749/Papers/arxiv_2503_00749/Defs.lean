module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vyacheslav Futorny, Santanu Tantubay,
   "Representations of Hamiltonian Lie algebras", arXiv:2503.00749,
   https://arxiv.org/abs/2503.00749, DOI: https://doi.org/10.1016/j.jalgebra.2026.03.026.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.Semisimple.Defs
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.Derivation.Lie
public import TauCeti.Algebra.Lie.Symplectic.Basic

import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# The Witt and Hamiltonian Lie Algebras, Shen–Larsson Carrier, and Jet Module Classes

This module formalizes the core algebraic carriers and definitions of Section 2 of
Vyacheslav Futorny and Santanu Tantubay, *Representations of Hamiltonian Lie algebras*
(`arXiv:2503.00749v3`, `Type_H.tex`), under standard Lean axioms.

Let `n : ℕ` and set `N = 2n`, indexed by `Fin n ⊕ Fin n` where `Sum.inl i` represents
`i ∈ {1, …, n}` and `Sum.inr i` represents `n + i ∈ {n + 1, …, 2n}`.

1. **Laurent polynomial ring and Witt Lie algebra**:
   `LaurentRing n := AddMonoidAlgebra ℂ (Fin n ⊕ Fin n → ℤ)` is `A_N = ℂ[t₁^{±1}, …, t_N^{±1}]`,
   with monomials `laurentMonomial n r` (`tʳ`) and basis `laurentMonomialBasis n`. Its derivation
   Lie algebra is `WittLie n := Derivation ℂ (LaurentRing n) (LaurentRing n)`, containing
   `wittDeriv n u r` (`D(u, r) = ∑ᵢ uᵢ tʳ dᵢ`), degree derivations `degDeriv n i`, and the
   canonical basis `wittBasis n` (`{tʳ dᵢ}`).
2. **Symplectic bar and Hamiltonian Lie algebra**:
   `sympBar r = (-Matrix.J (Fin n) R) *ᵥ r` maps `(r₁, r₂)` to `(r₂, -r₁)`. The Hamiltonian
   vector fields `hamElem n r = wittDeriv n (intToComplex (sympBar r)) r` satisfy
   `⁅hamElem n r, hamElem n s⁆ = ((sympBar r ⬝ᵥ s : ℤ) : ℂ) • hamElem n (r + s)`.
   `HamiltonianLie n` is the `LieSubalgebra ℂ (WittLie n)` spanned by `{hamElem n r | r ≠ 0}` and
   `{degDeriv n i}`, equipped with its explicit basis `hamiltonianBasis n`.
3. **Rank-one symplectic matrices, Shen–Larsson carrier, and jet module classes**:
   `spRankOne n r ∈ LieAlgebra.Symplectic.sp (Fin n) ℂ` is `r * (sympBar r)ᵀ`. For an
   `sp (Fin n) ℂ`-module `V` and `α, β : Fin n ⊕ Fin n → ℂ`, `ShenLarsson n α β V` wraps
   `V ⊗[ℂ] LaurentRing n` with homogeneous elements `tmulMonomial v s`, coordinates
   `shenLarssonCoord`, and `LaurentRing n`-module structure; `IsGeneralizedJetModule` and
   `IsJetModule` formalize Section 2.4.

## Main declarations

* `Papers.arxiv_2503_00749.LaurentRing`, `Papers.arxiv_2503_00749.laurentMonomial`,
  `Papers.arxiv_2503_00749.laurentMonomialBasis`, `Papers.arxiv_2503_00749.WittLie`,
  `Papers.arxiv_2503_00749.intToComplex`, `Papers.arxiv_2503_00749.sympBar`,
  `Papers.arxiv_2503_00749.wittDeriv`, `Papers.arxiv_2503_00749.degDeriv`,
  `Papers.arxiv_2503_00749.lie_wittDeriv`, `Papers.arxiv_2503_00749.wittBasis`,
  `Papers.arxiv_2503_00749.hamElem`, `Papers.arxiv_2503_00749.lie_hamElem`,
  `Papers.arxiv_2503_00749.lie_degDeriv_hamElem`,
  `Papers.arxiv_2503_00749.lie_degDeriv_degDeriv`.
* `Papers.arxiv_2503_00749.hamiltonianSubalgebra`, `Papers.arxiv_2503_00749.HamiltonianLie`,
  `Papers.arxiv_2503_00749.hamGen`, `Papers.arxiv_2503_00749.degGen`,
  `Papers.arxiv_2503_00749.HamBasisIndex`, `Papers.arxiv_2503_00749.hamiltonianBasis`,
  `Papers.arxiv_2503_00749.spRankOne`, `Papers.arxiv_2503_00749.lie_spRankOne`.
* `Papers.arxiv_2503_00749.ShenLarsson`, `Papers.arxiv_2503_00749.shenLarssonEquiv`,
  `Papers.arxiv_2503_00749.tmulMonomial`, `Papers.arxiv_2503_00749.shenLarssonCoordEquiv`,
  `Papers.arxiv_2503_00749.shenLarssonCoord`, `Papers.arxiv_2503_00749.IsGeneralizedJetModule`,
  `Papers.arxiv_2503_00749.IsJetModule`.

## Source correspondence

In `Type_H.tex` (`arXiv:2503.00749v3`):
* Section 2.2 (lines 115–120): `LaurentRing`, `WittLie`, `sympBar`, `wittDeriv`, `degDeriv`,
  `wittBasis`, `lie_wittDeriv`, `hamElem`, `lie_hamElem`, `hamiltonianSubalgebra`,
  `HamiltonianLie`, `spRankOne`.
* Section 2.3 (lines 122–131): `ShenLarsson`, `shenLarssonEquiv`, `tmulMonomial`,
  `shenLarssonCoord`.
* Section 2.4 (lines 145–153): `IsGeneralizedJetModule`, `IsJetModule`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2503_00749

open Matrix TensorProduct

/-! ### 1. Symplectic Bar Operation and Integer-to-Complex Embedding -/

section SympBar

variable {n : ℕ}

/-- Embed an integer lattice vector `Fin n ⊕ Fin n → ℤ` into `Fin n ⊕ Fin n → ℂ` entrywise. -/
def intToComplex (r : Fin n ⊕ Fin n → ℤ) : Fin n ⊕ Fin n → ℂ := fun i ↦ (r i : ℂ)

@[simp] lemma intToComplex_apply (r : Fin n ⊕ Fin n → ℤ) (i : Fin n ⊕ Fin n) :
    intToComplex r i = (r i : ℂ) := by rfl
@[simp] lemma intToComplex_zero : intToComplex (0 : Fin n ⊕ Fin n → ℤ) = 0 := by ext i; simp
@[simp] lemma intToComplex_add (r s : Fin n ⊕ Fin n → ℤ) :
    intToComplex (r + s) = intToComplex r + intToComplex s := by ext i; simp
@[simp] lemma intToComplex_neg (r : Fin n ⊕ Fin n → ℤ) :
    intToComplex (-r) = -intToComplex r := by ext i; simp
@[simp] lemma intToComplex_sub (r s : Fin n ⊕ Fin n → ℤ) :
    intToComplex (r - s) = intToComplex r - intToComplex s := by ext i; simp
@[simp] lemma intToComplex_single (i : Fin n ⊕ Fin n) (a : ℤ) :
    intToComplex (Pi.single i a) = Pi.single i (a : ℂ) := by
  ext j; by_cases h : j = i <;> simp [h]
lemma intToComplex_injective : Function.Injective (@intToComplex n) := fun _ _ h ↦
  funext fun i ↦ Int.cast_injective (congrFun h i)
@[simp] lemma intToComplex_dotProduct (r s : Fin n ⊕ Fin n → ℤ) :
    intToComplex r ⬝ᵥ intToComplex s = ((r ⬝ᵥ s : ℤ) : ℂ) := by simp [dotProduct]

/-- The symplectic bar operation `r ↦ (r_{n+1}, …, r_{2n}, -r₁, …, -rₙ)` on `Fin n ⊕ Fin n → R`,
realized by left multiplication with `-Matrix.J (Fin n) R`. -/
def sympBar {R : Type*} [CommRing R] (r : Fin n ⊕ Fin n → R) : Fin n ⊕ Fin n → R :=
  (-Matrix.J (Fin n) R) *ᵥ r

lemma sympBar_def {R : Type*} [CommRing R] (r : Fin n ⊕ Fin n → R) :
    sympBar r = (-Matrix.J (Fin n) R) *ᵥ r := by rfl
lemma sympBar_eq_vecMul_J {R : Type*} [CommRing R] (r : Fin n ⊕ Fin n → R) :
    sympBar r = r ᵥ* Matrix.J (Fin n) R := by
  rw [sympBar_def, Matrix.neg_mulVec, Matrix.J_mulVec, neg_neg]
@[simp] lemma sympBar_inl {R : Type*} [CommRing R] (r : Fin n ⊕ Fin n → R) (i : Fin n) :
    sympBar r (.inl i) = r (.inr i) := by
  rw [sympBar_def, Matrix.neg_mulVec, Pi.neg_apply, Matrix.mulVec, dotProduct,
    Fintype.sum_sum_type]
  simp [Matrix.J, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.one_apply]
@[simp] lemma sympBar_inr {R : Type*} [CommRing R] (r : Fin n ⊕ Fin n → R) (i : Fin n) :
    sympBar r (.inr i) = -r (.inl i) := by
  rw [sympBar_def, Matrix.neg_mulVec, Pi.neg_apply, Matrix.mulVec, dotProduct,
    Fintype.sum_sum_type]
  simp [Matrix.J, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
@[simp] lemma sympBar_zero {R : Type*} [CommRing R] : sympBar (0 : Fin n ⊕ Fin n → R) = 0 := by
  ext (i | i) <;> simp
@[simp] lemma sympBar_add {R : Type*} [CommRing R] (r s : Fin n ⊕ Fin n → R) :
    sympBar (r + s) = sympBar r + sympBar s := by ext (i | i) <;> simp [add_comm]
@[simp] lemma sympBar_neg {R : Type*} [CommRing R] (r : Fin n ⊕ Fin n → R) :
    sympBar (-r) = -sympBar r := by ext (i | i) <;> simp
@[simp] lemma sympBar_sub {R : Type*} [CommRing R] (r s : Fin n ⊕ Fin n → R) :
    sympBar (r - s) = sympBar r - sympBar s := by ext (i | i) <;> simp [sub_eq_add_neg, add_comm]
@[simp] lemma sympBar_smul {R : Type*} [CommRing R] (c : R) (r : Fin n ⊕ Fin n → R) :
    sympBar (c • r) = c • sympBar r := by ext (i | i) <;> simp
@[simp] lemma sympBar_sympBar {R : Type*} [CommRing R] (r : Fin n ⊕ Fin n → R) :
    sympBar (sympBar r) = -r := by ext (i | i) <;> simp
lemma sympBar_injective {R : Type*} [CommRing R] :
    Function.Injective (sympBar (n := n) (R := R)) := fun _ _ h ↦
  neg_injective (by simpa only [sympBar_sympBar] using congrArg sympBar h)
@[simp] lemma sympBar_eq_zero_iff {R : Type*} [CommRing R] {r : Fin n ⊕ Fin n → R} :
    sympBar r = 0 ↔ r = 0 :=
  ⟨fun h ↦ sympBar_injective (by simpa using h), fun h ↦ by simp [h]⟩
@[simp] lemma intToComplex_sympBar (r : Fin n ⊕ Fin n → ℤ) :
    intToComplex (sympBar r) = sympBar (intToComplex r) := by ext (i | i) <;> simp

/-- Skew-symmetry of the bilinear pairing `(sympBar r) ⬝ᵥ s = -(sympBar s) ⬝ᵥ r`. -/
lemma dotProduct_sympBar_skew {R : Type*} [CommRing R] (r s : Fin n ⊕ Fin n → R) :
    sympBar r ⬝ᵥ s = -(sympBar s ⬝ᵥ r) := by
  simp only [dotProduct, Fintype.sum_sum_type, sympBar_inl, sympBar_inr, neg_mul,
    Finset.sum_neg_distrib, neg_add, neg_neg]
  rw [add_comm]
  have h1 : ∑ i : Fin n, r (.inr i) * s (.inl i) = ∑ i : Fin n, s (.inl i) * r (.inr i) :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have h2 : ∑ i : Fin n, r (.inl i) * s (.inr i) = ∑ i : Fin n, s (.inr i) * r (.inl i) :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [h1, h2]

@[simp] lemma dotProduct_sympBar_self {R : Type*} [CommRing R] (r : Fin n ⊕ Fin n → R) :
    sympBar r ⬝ᵥ r = 0 := by
  simp only [dotProduct, Fintype.sum_sum_type, sympBar_inl, sympBar_inr, neg_mul,
    Finset.sum_neg_distrib]
  have h : ∑ i : Fin n, r (.inr i) * r (.inl i) = ∑ i : Fin n, r (.inl i) * r (.inr i) :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [h, add_neg_cancel]

end SympBar

/-! ### 2. Laurent Polynomial Ring, Witt Lie Algebra, and Hamiltonian Elements -/

section WittAndHamiltonian

variable (n : ℕ)

/-- The Laurent polynomial ring `A_{2n} = ℂ[t₁^{±1}, …, t_{2n}^{±1}]` modeled canonically as
`AddMonoidAlgebra ℂ (Fin n ⊕ Fin n → ℤ)`. -/
abbrev LaurentRing := AddMonoidAlgebra ℂ (Fin n ⊕ Fin n → ℤ)

/-- The Laurent monomial `tʳ` for an integer exponent vector `r : Fin n ⊕ Fin n → ℤ`. -/
noncomputable def laurentMonomial (r : Fin n ⊕ Fin n → ℤ) : LaurentRing n :=
  AddMonoidAlgebra.single r (1 : ℂ)

lemma laurentMonomial_def (r : Fin n ⊕ Fin n → ℤ) :
    laurentMonomial n r = AddMonoidAlgebra.single r (1 : ℂ) := by rfl

@[simp] lemma laurentMonomial_zero : laurentMonomial n 0 = 1 := by rfl

@[simp] lemma laurentMonomial_mul (r s : Fin n ⊕ Fin n → ℤ) :
    laurentMonomial n r * laurentMonomial n s = laurentMonomial n (r + s) := by
  simp [laurentMonomial]

/-- The standard `ℂ`-basis `{tʳ | r ∈ ℤ^{2n}}` of `LaurentRing n`. -/
noncomputable def laurentMonomialBasis :
    Module.Basis (Fin n ⊕ Fin n → ℤ) ℂ (LaurentRing n) :=
  AddMonoidAlgebra.basis (Fin n ⊕ Fin n → ℤ) ℂ

@[simp] lemma laurentMonomialBasis_apply (r : Fin n ⊕ Fin n → ℤ) :
    laurentMonomialBasis n r = laurentMonomial n r := by rfl

/-- The Witt Lie algebra `W_{2n} = Der_ℂ(A_{2n})` of all `ℂ`-derivations of `LaurentRing n`. -/
abbrev WittLie := Derivation ℂ (LaurentRing n) (LaurentRing n)

private noncomputable def wittLinear (u : Fin n ⊕ Fin n → ℂ) (r : Fin n ⊕ Fin n → ℤ) :
    LaurentRing n →ₗ[ℂ] LaurentRing n :=
  (laurentMonomialBasis n).constr ℂ fun s ↦ (u ⬝ᵥ intToComplex s) • laurentMonomial n (r + s)

private lemma wittLinear_laurentMonomial (u : Fin n ⊕ Fin n → ℂ) (r s : Fin n ⊕ Fin n → ℤ) :
    wittLinear n u r (laurentMonomial n s) =
      (u ⬝ᵥ intToComplex s) • laurentMonomial n (r + s) := by
  rw [← laurentMonomialBasis_apply, wittLinear, Module.Basis.constr_basis]

private lemma wittLinear_leibniz (u : Fin n ⊕ Fin n → ℂ) (r : Fin n ⊕ Fin n → ℤ)
    (a b : LaurentRing n) :
    wittLinear n u r (a * b) = a • wittLinear n u r b + b • wittLinear n u r a := by
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [add_mul, map_add, add_smul, smul_add, hx, hy]; abel
  | single s c =>
    induction b using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [mul_add, map_add, smul_add, add_smul, hx, hy]; abel
    | single t d =>
      have hsc : AddMonoidAlgebra.single s c = c • laurentMonomial n s := by simp [laurentMonomial]
      have htd : AddMonoidAlgebra.single t d = d • laurentMonomial n t := by simp [laurentMonomial]
      rw [hsc, htd, smul_mul_smul_comm, laurentMonomial_mul, map_smul, map_smul, map_smul,
        wittLinear_laurentMonomial, wittLinear_laurentMonomial, wittLinear_laurentMonomial]
      simp only [smul_eq_mul, smul_mul_assoc, mul_smul_comm, laurentMonomial_mul]
      have hadd1 : s + (r + t) = r + (s + t) := by abel
      have hadd2 : t + (r + s) = r + (s + t) := by abel
      rw [hadd1, hadd2, intToComplex_add, dotProduct_add, add_smul, smul_add, add_comm]
      simp only [smul_smul]
      congr 1 <;> (congr 1; ring)

/-- The Witt vector field `D(u, r) = ∑ᵢ uᵢ tʳ dᵢ` acting on `LaurentRing n` by
`D(u, r)(tˢ) = (u, s) • t^{r + s}`. -/
noncomputable def wittDeriv (u : Fin n ⊕ Fin n → ℂ) (r : Fin n ⊕ Fin n → ℤ) : WittLie n :=
  Derivation.mk' (wittLinear n u r) (wittLinear_leibniz n u r)

@[simp] lemma wittDeriv_laurentMonomial (u : Fin n ⊕ Fin n → ℂ) (r s : Fin n ⊕ Fin n → ℤ) :
    wittDeriv n u r (laurentMonomial n s) =
      (u ⬝ᵥ intToComplex s) • laurentMonomial n (r + s) :=
  wittLinear_laurentMonomial n u r s

lemma wittDeriv_ext_laurentMonomial {D₁ D₂ : WittLie n}
    (h : ∀ s : Fin n ⊕ Fin n → ℤ, D₁ (laurentMonomial n s) = D₂ (laurentMonomial n s)) :
    D₁ = D₂ := by
  apply Derivation.ext
  intro a
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single s c =>
    have hsc : AddMonoidAlgebra.single s c = c • laurentMonomial n s := by simp [laurentMonomial]
    rw [hsc, Derivation.map_smul, Derivation.map_smul, h]

@[simp] lemma wittDeriv_zero_left (r : Fin n ⊕ Fin n → ℤ) : wittDeriv n 0 r = 0 :=
  wittDeriv_ext_laurentMonomial n fun s ↦ by simp

@[simp] lemma wittDeriv_add_left (u v : Fin n ⊕ Fin n → ℂ) (r : Fin n ⊕ Fin n → ℤ) :
    wittDeriv n (u + v) r = wittDeriv n u r + wittDeriv n v r :=
  wittDeriv_ext_laurentMonomial n fun s ↦ by simp [add_dotProduct, add_smul]

@[simp] lemma wittDeriv_smul_left (c : ℂ) (u : Fin n ⊕ Fin n → ℂ) (r : Fin n ⊕ Fin n → ℤ) :
    wittDeriv n (c • u) r = c • wittDeriv n u r :=
  wittDeriv_ext_laurentMonomial n fun s ↦ by simp [smul_dotProduct, smul_smul]

/-- The Lie bracket of two Witt vector fields:
`⁅D(u, r), D(v, s)⁆ = D((u, s) • v - (v, r) • u, r + s)`. -/
theorem lie_wittDeriv (u v : Fin n ⊕ Fin n → ℂ) (r s : Fin n ⊕ Fin n → ℤ) :
    ⁅wittDeriv n u r, wittDeriv n v s⁆ =
      wittDeriv n ((u ⬝ᵥ intToComplex s) • v - (v ⬝ᵥ intToComplex r) • u) (r + s) := by
  apply wittDeriv_ext_laurentMonomial
  intro m
  rw [Derivation.commutator_apply, wittDeriv_laurentMonomial, wittDeriv_laurentMonomial,
    wittDeriv_laurentMonomial, Derivation.map_smul, Derivation.map_smul,
    wittDeriv_laurentMonomial, wittDeriv_laurentMonomial]
  have h1 : r + (s + m) = r + s + m := (add_assoc r s m).symm
  have h2 : s + (r + m) = r + s + m := by abel
  rw [h1, h2, smul_smul, smul_smul, ← sub_smul]
  congr 1
  simp only [intToComplex_add, dotProduct_add, sub_dotProduct, smul_dotProduct, smul_eq_mul]
  ring

/-- The degree derivation `dᵢ = tᵢ ∂/∂tᵢ = D(eᵢ, 0)` on `LaurentRing n`. -/
noncomputable def degDeriv (i : Fin n ⊕ Fin n) : WittLie n := wittDeriv n (Pi.single i 1) 0

lemma degDeriv_def (i : Fin n ⊕ Fin n) : degDeriv n i = wittDeriv n (Pi.single i 1) 0 := by rfl

@[simp] lemma degDeriv_laurentMonomial (i : Fin n ⊕ Fin n) (s : Fin n ⊕ Fin n → ℤ) :
    degDeriv n i (laurentMonomial n s) = (s i : ℂ) • laurentMonomial n s := by
  simp [degDeriv, single_dotProduct]

/-- The Hamiltonian vector field `hᵣ = D(\bar{r}, r)` in `WittLie n`. -/
noncomputable def hamElem (r : Fin n ⊕ Fin n → ℤ) : WittLie n :=
  wittDeriv n (intToComplex (sympBar r)) r

lemma hamElem_def (r : Fin n ⊕ Fin n → ℤ) :
    hamElem n r = wittDeriv n (intToComplex (sympBar r)) r := by rfl

@[simp] lemma hamElem_zero : hamElem n 0 = 0 := by simp [hamElem]

@[simp] lemma hamElem_laurentMonomial (r s : Fin n ⊕ Fin n → ℤ) :
    hamElem n r (laurentMonomial n s) =
      ((sympBar r ⬝ᵥ s : ℤ) : ℂ) • laurentMonomial n (r + s) := by
  rw [hamElem, wittDeriv_laurentMonomial, intToComplex_dotProduct]

/-- The Hamiltonian bracket relation `⁅hᵣ, hₛ⁆ = (\bar{r}, s) • h_{r + s}`. -/
theorem lie_hamElem (r s : Fin n ⊕ Fin n → ℤ) :
    ⁅hamElem n r, hamElem n s⁆ = ((sympBar r ⬝ᵥ s : ℤ) : ℂ) • hamElem n (r + s) := by
  rw [hamElem, hamElem, lie_wittDeriv, hamElem, ← wittDeriv_smul_left]
  congr 1
  have hskew : sympBar s ⬝ᵥ r = -(sympBar r ⬝ᵥ s) := dotProduct_sympBar_skew s r
  ext i
  simp only [intToComplex_dotProduct, hskew, Int.cast_neg, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, sympBar_add, intToComplex_add, Pi.add_apply]
  ring

/-- Degree derivations act diagonally on Hamiltonian elements: `⁅dᵢ, hᵣ⁆ = rᵢ • hᵣ`. -/
theorem lie_degDeriv_hamElem (i : Fin n ⊕ Fin n) (r : Fin n ⊕ Fin n → ℤ) :
    ⁅degDeriv n i, hamElem n r⁆ = (r i : ℂ) • hamElem n r := by
  rw [degDeriv, hamElem, lie_wittDeriv, ← wittDeriv_smul_left]
  simp only [single_dotProduct, one_mul, intToComplex_apply, intToComplex_zero, dotProduct_zero,
    zero_smul, sub_zero, zero_add]

/-- Degree derivations pairwise commute: `⁅dᵢ, dⱼ⁆ = 0`. -/
theorem lie_degDeriv_degDeriv (i j : Fin n ⊕ Fin n) : ⁅degDeriv n i, degDeriv n j⁆ = 0 := by
  rw [degDeriv, degDeriv, lie_wittDeriv]; simp

/-- `wittDeriv n (Pi.single i 1) 0` is the degree derivation `degDeriv n i`. -/
lemma wittDeriv_single_one_eq_degDeriv (i : Fin n ⊕ Fin n) :
    wittDeriv n (Pi.single i 1) 0 = degDeriv n i := by rfl

private noncomputable def wittVec :
    (Fin n ⊕ Fin n → ℤ) × (Fin n ⊕ Fin n) → WittLie n :=
  fun p ↦ wittDeriv n (Pi.single p.2 1) p.1

private lemma linearIndependent_wittVec : LinearIndependent ℂ (wittVec n) := by
  rw [linearIndependent_iff']
  intro s c hsum a ha
  classical
  rcases a with ⟨r, i⟩
  have h0 := congrArg (fun D : WittLie n ↦
    ((D : LaurentRing n →ₗ[ℂ] LaurentRing n)
      (laurentMonomial n (Pi.single i 1))).coeff (r + Pi.single i 1)) hsum
  have h1 : (∑ p ∈ s, c p • wittVec n p (laurentMonomial n (Pi.single i 1))).coeff
      (r + Pi.single i 1) = 0 := by
    simpa [Derivation.coe_sum_linearMap, Derivation.coe_smul_linearMap] using h0
  rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply'] at h1
  have hterm : ∀ p ∈ s,
      (c p • wittVec n p (laurentMonomial n (Pi.single i 1))).coeff (r + Pi.single i 1) =
        if p = (r, i) then c (r, i) else 0 := by
    rintro ⟨r', k⟩ _
    dsimp only [wittVec]
    rw [wittDeriv_laurentMonomial, AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_smul,
      Finsupp.smul_apply, Finsupp.smul_apply, laurentMonomial_def, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply, smul_eq_mul, smul_eq_mul, intToComplex_single, Int.cast_one,
      single_dotProduct, one_mul]
    by_cases hrr : r' = r
    · subst hrr
      by_cases hki : k = i
      · subst hki; simp
      · simp [hki]
    · have hne : r' + Pi.single i 1 ≠ r + Pi.single i 1 := fun h ↦ hrr (add_right_cancel h)
      have hne' : (r', k) ≠ (r, i) := fun h ↦ hrr (congrArg Prod.fst h)
      simp [hne, hne']
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' s (r, i),
    ite_eq_left_iff.mpr fun h ↦ absurd ha h] at h1
  exact h1

private lemma derivation_laurentMonomial_single_nat (D : WittLie n) (i : Fin n ⊕ Fin n) :
    ∀ k : ℕ, D (laurentMonomial n (Pi.single i (k : ℤ))) =
      (k : ℂ) • (laurentMonomial n (Pi.single i ((k : ℤ) - 1)) *
        D (laurentMonomial n (Pi.single i 1)))
  | 0 => by
    simp [Derivation.map_one_eq_zero]
  | k + 1 => by
    have ih := derivation_laurentMonomial_single_nat D i k
    rw [Nat.cast_add, Nat.cast_one, Pi.single_add, ← laurentMonomial_mul, Derivation.leibniz,
      smul_eq_mul, smul_eq_mul, ih]
    have hmul : laurentMonomial n (Pi.single i 1) *
        ((k : ℂ) • (laurentMonomial n (Pi.single i ((k : ℤ) - 1)) *
          D (laurentMonomial n (Pi.single i 1)))) =
        (k : ℂ) • (laurentMonomial n (Pi.single i (k : ℤ)) *
          D (laurentMonomial n (Pi.single i 1))) := by
      rw [mul_smul_comm, ← mul_assoc, laurentMonomial_mul, ← Pi.single_add]
      have h1 : (1 : ℤ) + ((k : ℤ) - 1) = (k : ℤ) := by ring
      rw [h1]
    rw [hmul]
    have h1 : laurentMonomial n (Pi.single i (k : ℤ)) * D (laurentMonomial n (Pi.single i 1)) =
        (1 : ℂ) • (laurentMonomial n (Pi.single i (k : ℤ)) *
          D (laurentMonomial n (Pi.single i 1))) := (one_smul ℂ _).symm
    conv_lhs => arg 1; rw [h1]
    rw [← add_smul]
    have hcast : (1 : ℂ) + (k : ℂ) = ((k + 1 : ℕ) : ℂ) := by push_cast; ring
    have hsub : (k : ℤ) + 1 - 1 = (k : ℤ) := add_sub_cancel_right (k : ℤ) 1
    rw [hcast, hsub]

private lemma derivation_laurentMonomial_single_int (D : WittLie n) (i : Fin n ⊕ Fin n)
    (z : ℤ) :
    D (laurentMonomial n (Pi.single i z)) =
      (z : ℂ) • (laurentMonomial n (Pi.single i (z - 1)) *
        D (laurentMonomial n (Pi.single i 1))) := by
  cases z with
  | ofNat k => exact derivation_laurentMonomial_single_nat n D i k
  | negSucc m =>
    let k : ℕ := m + 1
    have hk_int : (Int.negSucc m : ℤ) = -(k : ℤ) := rfl
    rw [hk_int]
    have hprod : laurentMonomial n (Pi.single i (-(k : ℤ))) *
        laurentMonomial n (Pi.single i (k : ℤ)) = 1 := by
      rw [laurentMonomial_mul, ← Pi.single_add, neg_add_cancel, Pi.single_zero,
        laurentMonomial_zero]
    have hleib : (0 : LaurentRing n) =
        laurentMonomial n (Pi.single i (-(k : ℤ))) * D (laurentMonomial n (Pi.single i (k : ℤ))) +
        laurentMonomial n (Pi.single i (k : ℤ)) *
          D (laurentMonomial n (Pi.single i (-(k : ℤ)))) := by
      have h0 : D (1 : LaurentRing n) = 0 := Derivation.map_one_eq_zero D
      rw [← hprod, Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h0
      exact h0.symm
    have hmul0 := congrArg (fun x ↦ laurentMonomial n (Pi.single i (-(k : ℤ))) * x) hleib
    simp only [mul_zero, mul_add] at hmul0
    have hcancel : laurentMonomial n (Pi.single i (-(k : ℤ))) *
        (laurentMonomial n (Pi.single i (k : ℤ)) *
          D (laurentMonomial n (Pi.single i (-(k : ℤ))))) =
        D (laurentMonomial n (Pi.single i (-(k : ℤ)))) := by
      rw [← mul_assoc, hprod, one_mul]
    have hother : laurentMonomial n (Pi.single i (-(k : ℤ))) *
        (laurentMonomial n (Pi.single i (-(k : ℤ))) *
          D (laurentMonomial n (Pi.single i (k : ℤ)))) =
        (k : ℂ) • (laurentMonomial n (Pi.single i (-(k : ℤ) - 1)) *
          D (laurentMonomial n (Pi.single i 1))) := by
      rw [derivation_laurentMonomial_single_nat n D i k, mul_smul_comm, mul_smul_comm,
        ← mul_assoc, ← mul_assoc, laurentMonomial_mul, laurentMonomial_mul,
        ← Pi.single_add, ← Pi.single_add]
      have hexp : -(k : ℤ) + -(k : ℤ) + ((k : ℤ) - 1) = -(k : ℤ) - 1 := by ring
      rw [hexp]
    rw [hcancel, hother] at hmul0
    have hneg : D (laurentMonomial n (Pi.single i (-(k : ℤ)))) =
        -((k : ℂ) • (laurentMonomial n (Pi.single i (-(k : ℤ) - 1)) *
          D (laurentMonomial n (Pi.single i 1)))) :=
      eq_neg_of_add_eq_zero_right hmul0.symm
    rw [hneg, ← neg_smul, Int.cast_neg, Int.cast_natCast]

private lemma derivation_laurentMonomial_sum (D : WittLie n) (s : Fin n ⊕ Fin n → ℤ)
    (S : Finset (Fin n ⊕ Fin n)) :
    D (laurentMonomial n (∑ i ∈ S, Pi.single i (s i))) =
      ∑ i ∈ S, (s i : ℂ) •
        (laurentMonomial n ((∑ j ∈ S, Pi.single j (s j)) - Pi.single i 1) *
          D (laurentMonomial n (Pi.single i 1))) := by
  induction S using Finset.induction with
  | empty => simp [Derivation.map_one_eq_zero]
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, ← laurentMonomial_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      ih, derivation_laurentMonomial_single_int n D a (s a)]
    set r : Fin n ⊕ Fin n → ℤ := ∑ j ∈ S, Pi.single j (s j)
    have h1 : laurentMonomial n (Pi.single a (s a)) *
        (∑ i ∈ S, (s i : ℂ) • (laurentMonomial n (r - Pi.single i 1) *
          D (laurentMonomial n (Pi.single i 1)))) =
        ∑ i ∈ S, (s i : ℂ) • (laurentMonomial n ((Pi.single a (s a) + r) - Pi.single i 1) *
          D (laurentMonomial n (Pi.single i 1))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_smul_comm, ← mul_assoc, laurentMonomial_mul, add_sub_assoc]
    have h2 : laurentMonomial n r *
        ((s a : ℂ) • (laurentMonomial n (Pi.single a (s a - 1)) *
          D (laurentMonomial n (Pi.single a 1)))) =
        (s a : ℂ) • (laurentMonomial n ((Pi.single a (s a) + r) - Pi.single a 1) *
          D (laurentMonomial n (Pi.single a 1))) := by
      rw [mul_smul_comm, ← mul_assoc, laurentMonomial_mul]
      have hexp : r + Pi.single a (s a - 1) = (Pi.single a (s a) + r) - Pi.single a 1 := by
        rw [Pi.single_sub]
        abel
      rw [hexp]
    rw [h1, h2, Finset.sum_insert ha, add_comm]

private lemma top_le_span_wittVec :
    ⊤ ≤ Submodule.span ℂ (Set.range (wittVec n)) := by
  intro D _
  let f : (Fin n ⊕ Fin n) → LaurentRing n := fun i ↦
    laurentMonomial n (-Pi.single i 1) * D (laurentMonomial n (Pi.single i 1))
  have hD : D = ∑ i : Fin n ⊕ Fin n, ∑ r ∈ (f i).coeff.support,
      (f i).coeff r • wittVec n (r, i) := by
    apply wittDeriv_ext_laurentMonomial
    intro s
    have hs := derivation_laurentMonomial_sum n D s Finset.univ
    rw [Finset.univ_sum_single s] at hs
    have hcoe : (∑ i : Fin n ⊕ Fin n, ∑ r ∈ (f i).coeff.support,
          (f i).coeff r • wittVec n (r, i)) (laurentMonomial n s) =
        (((∑ i : Fin n ⊕ Fin n, ∑ r ∈ (f i).coeff.support,
          (f i).coeff r • wittVec n (r, i) : WittLie n) : LaurentRing n →ₗ[ℂ] LaurentRing n)
          (laurentMonomial n s)) := rfl
    rw [hs, hcoe, Derivation.coe_sum_linearMap, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hfi : laurentMonomial n (s - Pi.single i 1) * D (laurentMonomial n (Pi.single i 1)) =
        laurentMonomial n s * f i := by
      dsimp [f]
      rw [← mul_assoc, laurentMonomial_mul, ← sub_eq_add_neg]
    have hsum_fi : f i = ∑ r ∈ (f i).coeff.support, (f i).coeff r • laurentMonomial n r := by
      have h0 := (AddMonoidAlgebra.sum_coeff_single (f i)).symm
      rw [Finsupp.sum] at h0
      refine h0.trans (Finset.sum_congr rfl fun r _ ↦ ?_)
      rw [laurentMonomial_def, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [hfi]
    conv_lhs => rw [hsum_fi]
    rw [Finset.mul_sum, Finset.smul_sum, Derivation.coe_sum_linearMap, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [mul_smul_comm, laurentMonomial_mul, smul_comm, Derivation.coe_smul_linearMap,
      LinearMap.smul_apply]
    congr 1
    simp [wittVec, single_dotProduct, add_comm]
  rw [hD]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun r _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨(r, i), rfl⟩)

/-- The canonical `ℂ`-basis `{tʳ dᵢ | r ∈ ℤ^{2n}, i ∈ Fin n ⊕ Fin n}` of `WittLie n`. -/
noncomputable def wittBasis :
    Module.Basis ((Fin n ⊕ Fin n → ℤ) × (Fin n ⊕ Fin n)) ℂ (WittLie n) :=
  Module.Basis.mk (linearIndependent_wittVec n) (top_le_span_wittVec n)

@[simp] lemma wittBasis_apply (p : (Fin n ⊕ Fin n → ℤ) × (Fin n ⊕ Fin n)) :
    wittBasis n p = wittDeriv n (Pi.single p.2 1) p.1 := by
  rw [wittBasis, Module.Basis.mk_apply]
  rfl

/-! ### 3. The Hamiltonian Lie Algebra `HamiltonianLie n` and Its Basis -/

/-- Index type `{r ∈ ℤ^{2n} | r ≠ 0} ⊕ (Fin n ⊕ Fin n)` for the canonical basis of
`HamiltonianLie n`. -/
abbrev HamBasisIndex := {r : Fin n ⊕ Fin n → ℤ // r ≠ 0} ⊕ (Fin n ⊕ Fin n)

/-- The generating family of `HamiltonianLie n` inside `WittLie n`. -/
noncomputable def hamBasisVec : HamBasisIndex n → WittLie n
  | .inl r => hamElem n r.1
  | .inr i => degDeriv n i

@[simp] lemma hamBasisVec_inl (r : {r : Fin n ⊕ Fin n → ℤ // r ≠ 0}) :
    hamBasisVec n (.inl r) = hamElem n r.1 := by rfl

@[simp] lemma hamBasisVec_inr (i : Fin n ⊕ Fin n) :
    hamBasisVec n (.inr i) = degDeriv n i := by rfl

private lemma hamElem_mem_span_hamBasisVec (r : Fin n ⊕ Fin n → ℤ) :
    hamElem n r ∈ Submodule.span ℂ (Set.range (hamBasisVec n)) := by
  by_cases hr : r = 0
  · subst hr; simp
  · exact Submodule.subset_span ⟨.inl ⟨r, hr⟩, rfl⟩

private lemma degDeriv_mem_span_hamBasisVec (i : Fin n ⊕ Fin n) :
    degDeriv n i ∈ Submodule.span ℂ (Set.range (hamBasisVec n)) :=
  Submodule.subset_span ⟨.inr i, rfl⟩

/-- The Hamiltonian Lie subalgebra `𝔿_{2n} ≤ W_{2n}`, spanned over `ℂ` by `{hᵣ | r ≠ 0}` and
`{dᵢ | i : Fin n ⊕ Fin n}`. -/
noncomputable def hamiltonianSubalgebra : LieSubalgebra ℂ (WittLie n) where
  toSubmodule := Submodule.span ℂ (Set.range (hamBasisVec n))
  lie_mem' {x y} hx hy := by
    refine Submodule.span_induction (p := fun x _ ↦ ⁅x, y⁆ ∈ Submodule.span ℂ
      (Set.range (hamBasisVec n))) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨a, rfl⟩
      refine Submodule.span_induction (p := fun y _ ↦ ⁅hamBasisVec n a, y⁆ ∈
        Submodule.span ℂ (Set.range (hamBasisVec n))) ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨b, rfl⟩
        rcases a with ⟨r, hr⟩ | i <;> rcases b with ⟨s, hs⟩ | j
        · rw [hamBasisVec_inl, hamBasisVec_inl, lie_hamElem]
          exact Submodule.smul_mem _ _ (hamElem_mem_span_hamBasisVec n (r + s))
        · rw [hamBasisVec_inl, hamBasisVec_inr, ← lie_skew, lie_degDeriv_hamElem, ← neg_smul]
          exact Submodule.smul_mem _ _ (hamElem_mem_span_hamBasisVec n r)
        · rw [hamBasisVec_inr, hamBasisVec_inl, lie_degDeriv_hamElem]
          exact Submodule.smul_mem _ _ (hamElem_mem_span_hamBasisVec n s)
        · rw [hamBasisVec_inr, hamBasisVec_inr, lie_degDeriv_degDeriv]
          exact Submodule.zero_mem _
      · simp
      · intro _ _ _ _ h₁ h₂; rw [lie_add]; exact Submodule.add_mem _ h₁ h₂
      · intro c _ _ h₁; rw [lie_smul]; exact Submodule.smul_mem _ c h₁
    · simp
    · intro _ _ _ _ h₁ h₂; rw [add_lie]; exact Submodule.add_mem _ h₁ h₂
    · intro c _ _ h₁; rw [smul_lie]; exact Submodule.smul_mem _ c h₁

/-- The Hamiltonian Lie algebra `𝔿_{2n}` as a bundled subtype of `WittLie n`. -/
noncomputable abbrev HamiltonianLie := hamiltonianSubalgebra n

/-- The Hamiltonian generator `hᵣ` viewed in `HamiltonianLie n`. -/
noncomputable def hamGen (r : Fin n ⊕ Fin n → ℤ) : HamiltonianLie n :=
  ⟨hamElem n r, hamElem_mem_span_hamBasisVec n r⟩

/-- The degree derivation generator `dᵢ` viewed in `HamiltonianLie n`. -/
noncomputable def degGen (i : Fin n ⊕ Fin n) : HamiltonianLie n :=
  ⟨degDeriv n i, degDeriv_mem_span_hamBasisVec n i⟩

@[simp] lemma coe_hamGen (r : Fin n ⊕ Fin n → ℤ) : (hamGen n r : WittLie n) = hamElem n r := by
  rfl

@[simp] lemma coe_degGen (i : Fin n ⊕ Fin n) : (degGen n i : WittLie n) = degDeriv n i := by rfl

@[simp] lemma hamGen_zero : hamGen n 0 = 0 := Subtype.ext (hamElem_zero n)

/-- Bracket of two Hamiltonian generators in `HamiltonianLie n`. -/
@[simp] theorem lie_hamGen (r s : Fin n ⊕ Fin n → ℤ) :
    ⁅hamGen n r, hamGen n s⁆ = ((sympBar r ⬝ᵥ s : ℤ) : ℂ) • hamGen n (r + s) :=
  Subtype.ext (lie_hamElem n r s)

/-- Bracket of a degree generator and a Hamiltonian generator in `HamiltonianLie n`. -/
@[simp] theorem lie_degGen_hamGen (i : Fin n ⊕ Fin n) (r : Fin n ⊕ Fin n → ℤ) :
    ⁅degGen n i, hamGen n r⁆ = (r i : ℂ) • hamGen n r :=
  Subtype.ext (lie_degDeriv_hamElem n i r)

/-- Bracket of two degree generators in `HamiltonianLie n`. -/
@[simp] theorem lie_degGen_degGen (i j : Fin n ⊕ Fin n) : ⁅degGen n i, degGen n j⁆ = 0 :=
  Subtype.ext (lie_degDeriv_degDeriv n i j)

private lemma linearIndependent_hamBasisVec : LinearIndependent ℂ (hamBasisVec n) := by
  rw [linearIndependent_iff']
  intro s c hsum a ha
  classical
  have hcoeff_sum : ∀ (t u : Fin n ⊕ Fin n → ℤ),
      ∑ b ∈ s, c b * (hamBasisVec n b (laurentMonomial n t)).coeff u = 0 := fun t u ↦ by
    have h0 := congrArg (fun D : WittLie n ↦
      ((D : LaurentRing n →ₗ[ℂ] LaurentRing n) (laurentMonomial n t)).coeff u) hsum
    have h1 : (∑ b ∈ s, c b • hamBasisVec n b (laurentMonomial n t)).coeff u = 0 := by
      simpa [Derivation.coe_sum_linearMap, Derivation.coe_smul_linearMap] using h0
    rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply'] at h1
    simpa [AddMonoidAlgebra.coeff_smul, smul_eq_mul] using h1
  rcases a with ⟨r, hr⟩ | i
  · have hbar : sympBar r ≠ 0 := fun h0 ↦ hr ((sympBar_eq_zero_iff).mp h0)
    obtain ⟨j, hj⟩ : ∃ j, sympBar r j ≠ 0 := Function.ne_iff.mp hbar
    let t : Fin n ⊕ Fin n → ℤ := Pi.single j 1
    have hcoeff := hcoeff_sum t (r + t)
    have hterm : ∀ b ∈ s,
        c b * (hamBasisVec n b (laurentMonomial n t)).coeff (r + t) =
          if b = .inl ⟨r, hr⟩ then c (.inl ⟨r, hr⟩) * ((sympBar r ⬝ᵥ t : ℤ) : ℂ) else 0 := by
      intro b _
      rcases b with ⟨r', hr'⟩ | k
      · rw [hamBasisVec_inl, hamElem_laurentMonomial, AddMonoidAlgebra.coeff_smul,
          Finsupp.smul_apply, laurentMonomial_def, AddMonoidAlgebra.coeff_single,
          Finsupp.single_apply, smul_eq_mul]
        by_cases hrr : r' = r
        · subst hrr; simp
        · have hne : r' + t ≠ r + t := fun h ↦ hrr (add_right_cancel h)
          have hne' : (Sum.inl ⟨r', hr'⟩ : HamBasisIndex n) ≠ .inl ⟨r, hr⟩ := fun h ↦
            hrr (congrArg Subtype.val (Sum.inl.inj h))
          simp [hne, hne']
      · rw [hamBasisVec_inr, degDeriv_laurentMonomial, AddMonoidAlgebra.coeff_smul,
          Finsupp.smul_apply, laurentMonomial_def, AddMonoidAlgebra.coeff_single,
          Finsupp.single_apply, smul_eq_mul]
        have hne : t ≠ r + t := fun h ↦ hr (by simpa using congrArg (fun x ↦ x - t) h.symm)
        simp [hne]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' s (.inl ⟨r, hr⟩),
      ite_eq_left_iff.mpr fun h ↦ absurd ha h] at hcoeff
    have hdotC : ((sympBar r ⬝ᵥ t : ℤ) : ℂ) ≠ 0 :=
      Int.cast_ne_zero.mpr (by simpa [t, dotProduct_single] using hj)
    exact (mul_eq_zero.mp hcoeff).resolve_right hdotC
  · let t : Fin n ⊕ Fin n → ℤ := Pi.single i 1
    have hcoeff := hcoeff_sum t t
    have hterm : ∀ b ∈ s,
        c b * (hamBasisVec n b (laurentMonomial n t)).coeff t =
          if b = .inr i then c (.inr i) else 0 := by
      intro b _
      rcases b with ⟨r', hr'⟩ | k
      · rw [hamBasisVec_inl, hamElem_laurentMonomial, AddMonoidAlgebra.coeff_smul,
          Finsupp.smul_apply, laurentMonomial_def, AddMonoidAlgebra.coeff_single,
          Finsupp.single_apply, smul_eq_mul]
        have hne : r' + t ≠ t := fun h ↦ hr' (by simpa using congrArg (fun x ↦ x - t) h)
        simp [hne]
      · rw [hamBasisVec_inr, degDeriv_laurentMonomial, AddMonoidAlgebra.coeff_smul,
          Finsupp.smul_apply, laurentMonomial_def, AddMonoidAlgebra.coeff_single,
          Finsupp.single_apply, smul_eq_mul]
        by_cases hki : k = i
        · subst hki; simp [t]
        · simp [t, hki]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' s (.inr i),
      ite_eq_left_iff.mpr fun h ↦ absurd ha h] at hcoeff
    exact hcoeff

private noncomputable def hamBasisGen : HamBasisIndex n → HamiltonianLie n :=
  fun b ↦ ⟨hamBasisVec n b, Submodule.subset_span ⟨b, rfl⟩⟩

private lemma linearIndependent_hamBasisGen : LinearIndependent ℂ (hamBasisGen n) :=
  LinearIndependent.of_comp (hamiltonianSubalgebra n).toSubmodule.subtype
    (linearIndependent_hamBasisVec n)

private lemma top_le_span_hamBasisGen :
    ⊤ ≤ Submodule.span ℂ (Set.range (hamBasisGen n)) := by
  intro x _
  have hx : (x : WittLie n) ∈ Submodule.span ℂ (Set.range (hamBasisVec n)) := x.2
  have hmap :
      Submodule.map (hamiltonianSubalgebra n).toSubmodule.subtype
        (Submodule.span ℂ (Set.range (hamBasisGen n))) =
      Submodule.span ℂ (Set.range (hamBasisVec n)) := by
    rw [Submodule.map_span, ← Set.range_comp]; rfl
  rw [← hmap] at hx
  rcases hx with ⟨y, hy, hyx⟩
  have hy_eq : y = x := Subtype.ext hyx
  simpa [hy_eq] using hy

/-- The canonical `ℂ`-basis of `HamiltonianLie n` consisting of `{hᵣ | r ≠ 0}` and
`{dᵢ | i : Fin n ⊕ Fin n}`. -/
noncomputable def hamiltonianBasis : Module.Basis (HamBasisIndex n) ℂ (HamiltonianLie n) :=
  Module.Basis.mk (linearIndependent_hamBasisGen n) (top_le_span_hamBasisGen n)

@[simp] lemma hamiltonianBasis_inl (r : {r : Fin n ⊕ Fin n → ℤ // r ≠ 0}) :
    hamiltonianBasis n (.inl r) = hamGen n r.1 := by
  rw [hamiltonianBasis, Module.Basis.mk_apply]; rfl

@[simp] lemma hamiltonianBasis_inr (i : Fin n ⊕ Fin n) :
    hamiltonianBasis n (.inr i) = degGen n i := by
  rw [hamiltonianBasis, Module.Basis.mk_apply]; rfl

/-! ### 4. Rank-One Symplectic Matrices -/

/-- The rank-one symplectic matrix `r * (\bar{r})ᵀ ∈ sp_{2n}(ℂ)` associated to
`r : Fin n ⊕ Fin n → ℂ`. -/
def spRankOne (r : Fin n ⊕ Fin n → ℂ) : LieAlgebra.Symplectic.sp (Fin n) ℂ :=
  ⟨Matrix.vecMulVec r (sympBar r), by
    rw [Matrix.mem_symplecticLieAlgebra_iff]
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩ <;>
      simp [Matrix.vecMulVec_apply, mul_comm]⟩

@[simp] lemma val_spRankOne (r : Fin n ⊕ Fin n → ℂ) :
    (spRankOne n r).1 = Matrix.vecMulVec r (sympBar r) := by rfl

@[simp] lemma spRankOne_zero : spRankOne n 0 = 0 := by apply Subtype.ext; simp [spRankOne]

/-- Commutator identity for rank-one symplectic matrices:
`⁅r \bar{r}ᵀ, s \bar{s}ᵀ⁆ = (\bar{r}, s) • ((r + s) \overline{r + s}ᵀ - r \bar{r}ᵀ - s \bar{s}ᵀ)`.
-/
theorem lie_spRankOne (r s : Fin n ⊕ Fin n → ℂ) :
    ⁅spRankOne n r, spRankOne n s⁆ =
      (sympBar r ⬝ᵥ s) • (spRankOne n (r + s) - spRankOne n r - spRankOne n s) := by
  apply Subtype.ext
  change (spRankOne n r).1 * (spRankOne n s).1 - (spRankOne n s).1 * (spRankOne n r).1 =
    (sympBar r ⬝ᵥ s) • ((spRankOne n (r + s)).1 - (spRankOne n r).1 - (spRankOne n s).1)
  have hmul : ∀ u v : Fin n ⊕ Fin n → ℂ,
      Matrix.vecMulVec u (sympBar u) * Matrix.vecMulVec v (sympBar v) =
        (sympBar u ⬝ᵥ v) • Matrix.vecMulVec u (sympBar v) := fun u v ↦ by
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
      dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hskew : sympBar s ⬝ᵥ r = -(sympBar r ⬝ᵥ s) := dotProduct_sympBar_skew s r
  simp only [val_spRankOne, hmul, hskew, neg_smul, sub_neg_eq_add]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    Pi.add_apply, sympBar_add, smul_eq_mul]
  ring

end WittAndHamiltonian

/-! ### 5. The Shen–Larsson Carrier `F^{α, β}(V)` and Jet Module Classes -/

section ShenLarssonCarrier

variable {n : ℕ}

/-- Wrapper type representing the Shen–Larsson `HamiltonianLie n`-module
`F^{α, β}(V) = V ⊗[ℂ] A_{2n}` associated to an `sp_{2n}(ℂ)`-module `V` and shift parameters
`α, β : Fin n ⊕ Fin n → ℂ`. -/
structure ShenLarsson (n : ℕ) (α β : Fin n ⊕ Fin n → ℂ) (V : Type*)
    [AddCommGroup V] [Module ℂ V] where
  /-- Underlying tensor in `V ⊗[ℂ] LaurentRing n`. -/
  toTensor : V ⊗[ℂ] LaurentRing n

@[ext] lemma ShenLarsson.ext {α β : Fin n ⊕ Fin n → ℂ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    {x y : ShenLarsson n α β V} (h : x.toTensor = y.toTensor) : x = y := by
  cases x; cases y; congr

variable {α β : Fin n ⊕ Fin n → ℂ} {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Additive commutative group structure on `ShenLarsson n α β V` transported from
`V ⊗[ℂ] LaurentRing n`. -/
noncomputable instance instAddCommGroupShenLarsson : AddCommGroup (ShenLarsson n α β V) :=
  let e : ShenLarsson n α β V ≃ (V ⊗[ℂ] LaurentRing n) :=
    ⟨ShenLarsson.toTensor, ShenLarsson.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
  e.addCommGroup

/-- `ℂ`-module structure on `ShenLarsson n α β V` transported from `V ⊗[ℂ] LaurentRing n`. -/
noncomputable instance instModuleComplexShenLarsson : Module ℂ (ShenLarsson n α β V) :=
  let e : ShenLarsson n α β V ≃+ (V ⊗[ℂ] LaurentRing n) :=
    ⟨⟨ShenLarsson.toTensor, ShenLarsson.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  e.module ℂ

@[simp] lemma ShenLarsson.toTensor_zero : (0 : ShenLarsson n α β V).toTensor = 0 := by rfl
@[simp] lemma ShenLarsson.toTensor_add (x y : ShenLarsson n α β V) :
    (x + y).toTensor = x.toTensor + y.toTensor := by rfl
@[simp] lemma ShenLarsson.toTensor_neg (x : ShenLarsson n α β V) :
    (-x).toTensor = -x.toTensor := by rfl
@[simp] lemma ShenLarsson.toTensor_sub (x y : ShenLarsson n α β V) :
    (x - y).toTensor = x.toTensor - y.toTensor := by rfl
@[simp] lemma ShenLarsson.toTensor_smul (c : ℂ) (x : ShenLarsson n α β V) :
    (c • x).toTensor = c • x.toTensor := by rfl

/-- The underlying `ℂ`-linear equivalence `ShenLarsson n α β V ≃ₗ[ℂ] V ⊗[ℂ] LaurentRing n`. -/
noncomputable def shenLarssonEquiv : ShenLarsson n α β V ≃ₗ[ℂ] (V ⊗[ℂ] LaurentRing n) where
  toFun := ShenLarsson.toTensor
  invFun := ShenLarsson.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma shenLarssonEquiv_apply (x : ShenLarsson n α β V) :
    shenLarssonEquiv x = x.toTensor := by rfl

@[simp] lemma shenLarssonEquiv_symm_apply (t : V ⊗[ℂ] LaurentRing n) :
    (shenLarssonEquiv (n := n) (α := α) (β := β) (V := V)).symm t = ⟨t⟩ := by rfl

/-- The elementary homogeneous element `v ⊗ tˢ` in `ShenLarsson n α β V`. -/
noncomputable def tmulMonomial (v : V) (s : Fin n ⊕ Fin n → ℤ) : ShenLarsson n α β V :=
  ⟨v ⊗ₜ[ℂ] laurentMonomial n s⟩

lemma tmulMonomial_def (v : V) (s : Fin n ⊕ Fin n → ℤ) :
    tmulMonomial (n := n) (α := α) (β := β) v s = ⟨v ⊗ₜ[ℂ] laurentMonomial n s⟩ := by rfl
@[simp] lemma toTensor_tmulMonomial (v : V) (s : Fin n ⊕ Fin n → ℤ) :
    (tmulMonomial (n := n) (α := α) (β := β) v s).toTensor = v ⊗ₜ[ℂ] laurentMonomial n s := by rfl
@[simp] lemma tmulMonomial_zero (s : Fin n ⊕ Fin n → ℤ) :
    tmulMonomial (n := n) (α := α) (β := β) (0 : V) s = 0 := by
  apply ShenLarsson.ext; simp [tmulMonomial]
@[simp] lemma tmulMonomial_add (v w : V) (s : Fin n ⊕ Fin n → ℤ) :
    tmulMonomial (n := n) (α := α) (β := β) (v + w) s =
      tmulMonomial v s + tmulMonomial w s := by
  apply ShenLarsson.ext; simp [tmulMonomial, add_tmul]
@[simp] lemma tmulMonomial_neg (v : V) (s : Fin n ⊕ Fin n → ℤ) :
    tmulMonomial (n := n) (α := α) (β := β) (-v) s = -tmulMonomial v s := by
  apply ShenLarsson.ext; simp [tmulMonomial, neg_tmul]
@[simp] lemma tmulMonomial_sub (v w : V) (s : Fin n ⊕ Fin n → ℤ) :
    tmulMonomial (n := n) (α := α) (β := β) (v - w) s =
      tmulMonomial v s - tmulMonomial w s := by
  apply ShenLarsson.ext; simp [tmulMonomial, sub_tmul]
@[simp] lemma tmulMonomial_smul (c : ℂ) (v : V) (s : Fin n ⊕ Fin n → ℤ) :
    tmulMonomial (n := n) (α := α) (β := β) (c • v) s = c • tmulMonomial v s := by
  apply ShenLarsson.ext; simp [tmulMonomial, smul_tmul']

/-- Induction principle on `ShenLarsson n α β V` reducing additive properties to
elementary homogeneous elements `tmulMonomial v s`. -/
lemma shenLarsson_induction {p : ShenLarsson n α β V → Prop}
    (h0 : p 0) (ht : ∀ (v : V) (s : Fin n ⊕ Fin n → ℤ), p (tmulMonomial v s))
    (hadd : ∀ x y, p x → p y → p (x + y)) (x : ShenLarsson n α β V) : p x := by
  rcases x with ⟨t⟩
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => exact hadd ⟨x⟩ ⟨y⟩ hx hy
  | tmul v f =>
    induction f using AddMonoidAlgebra.induction_linear with
    | zero =>
      have hz : (⟨v ⊗ₜ[ℂ] (0 : LaurentRing n)⟩ : ShenLarsson n α β V) = 0 := by
        apply ShenLarsson.ext; simp
      rw [hz]; exact h0
    | add f₁ f₂ hf₁ hf₂ =>
      have hsum : (⟨v ⊗ₜ[ℂ] (f₁ + f₂)⟩ : ShenLarsson n α β V) =
          ⟨v ⊗ₜ[ℂ] f₁⟩ + ⟨v ⊗ₜ[ℂ] f₂⟩ := by
        apply ShenLarsson.ext; exact tmul_add v f₁ f₂
      rw [hsum]; exact hadd _ _ hf₁ hf₂
    | single s c =>
      have hsc : (⟨v ⊗ₜ[ℂ] AddMonoidAlgebra.single s c⟩ : ShenLarsson n α β V) =
          tmulMonomial (c • v) s := by
        apply ShenLarsson.ext
        have h1 : AddMonoidAlgebra.single s c = c • laurentMonomial n s := by
          simp [laurentMonomial]
        rw [h1, toTensor_tmulMonomial, tmul_smul, smul_tmul']
      rw [hsc]; exact ht (c • v) s

/-- Extensionality for `ℂ`-linear maps out of `ShenLarsson n α β V` on homogeneous elements
`v ⊗ tˢ`. -/
lemma shenLarsson_linearMap_ext {M : Type*} [AddCommGroup M] [Module ℂ M]
    {f g : ShenLarsson n α β V →ₗ[ℂ] M}
    (h : ∀ (v : V) (s : Fin n ⊕ Fin n → ℤ), f (tmulMonomial v s) = g (tmulMonomial v s)) :
    f = g :=
  LinearMap.ext fun x ↦ shenLarsson_induction (p := fun x ↦ f x = g x) (by simp) h
    (fun _ _ hx hy ↦ by simp [hx, hy]) x

/-- The `ℂ`-linear equivalence identifying `ShenLarsson n α β V` with finitely supported functions
`(Fin n ⊕ Fin n → ℤ) →₀ V`. -/
noncomputable def shenLarssonCoordEquiv :
    ShenLarsson n α β V ≃ₗ[ℂ] ((Fin n ⊕ Fin n → ℤ) →₀ V) :=
  shenLarssonEquiv.trans (TensorProduct.equivFinsuppOfBasisRight (laurentMonomialBasis n))

/-- The `r`-th homogeneous coordinate `vᵣ ∈ V` of `x ∈ ShenLarsson n α β V`. -/
noncomputable def shenLarssonCoord (x : ShenLarsson n α β V) (r : Fin n ⊕ Fin n → ℤ) : V :=
  shenLarssonCoordEquiv x r

lemma shenLarssonCoord_def (x : ShenLarsson n α β V) (r : Fin n ⊕ Fin n → ℤ) :
    shenLarssonCoord x r = shenLarssonCoordEquiv x r := by rfl

@[simp] lemma shenLarssonCoord_zero (r : Fin n ⊕ Fin n → ℤ) :
    shenLarssonCoord (0 : ShenLarsson n α β V) r = 0 := by simp [shenLarssonCoord]

@[simp] lemma shenLarssonCoord_add (x y : ShenLarsson n α β V) (r : Fin n ⊕ Fin n → ℤ) :
    shenLarssonCoord (x + y) r = shenLarssonCoord x r + shenLarssonCoord y r := by
  simp [shenLarssonCoord]

@[simp] lemma shenLarssonCoord_smul (c : ℂ) (x : ShenLarsson n α β V) (r : Fin n ⊕ Fin n → ℤ) :
    shenLarssonCoord (c • x) r = c • shenLarssonCoord x r := by simp [shenLarssonCoord]

@[simp] lemma shenLarssonCoord_tmulMonomial (v : V) (s r : Fin n ⊕ Fin n → ℤ) :
    shenLarssonCoord (tmulMonomial (n := n) (α := α) (β := β) v s) r =
      if s = r then v else 0 := by
  rw [shenLarssonCoord_def, shenLarssonCoordEquiv, LinearEquiv.trans_apply, shenLarssonEquiv_apply,
    toTensor_tmulMonomial, TensorProduct.equivFinsuppOfBasisRight_apply_tmul,
    ← laurentMonomialBasis_apply, Module.Basis.repr_self]
  simp only [Finsupp.mapRange_apply, Finsupp.single_apply]
  by_cases h : s = r
  · subst h; simp
  · simp [h]

lemma sum_tmulMonomial_shenLarssonCoord (x : ShenLarsson n α β V) :
    ∑ r ∈ (shenLarssonCoordEquiv x).support, tmulMonomial (shenLarssonCoord x r) r = x := by
  apply shenLarssonCoordEquiv.injective
  ext r
  rw [map_sum, Finset.sum_apply']
  have hterm : ∀ s ∈ (shenLarssonCoordEquiv x).support,
      shenLarssonCoordEquiv (tmulMonomial (n := n) (α := α) (β := β) (shenLarssonCoord x s) s) r =
        if s = r then shenLarssonCoord x r else 0 := fun s _ ↦ by
    change shenLarssonCoord (tmulMonomial (n := n) (α := α) (β := β) (shenLarssonCoord x s) s) r = _
    rw [shenLarssonCoord_tmulMonomial]
    by_cases h : s = r
    · subst h; simp
    · simp [h]
  classical
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases hr : r ∈ (shenLarssonCoordEquiv x).support
  · simp [hr, shenLarssonCoord_def]
  · simp only [hr, ↓reduceIte]
    exact (Finsupp.notMem_support_iff.mp hr).symm

/-- Canonical `LaurentRing n`-module structure on `ShenLarsson n α β V` given by
`tʳ • (v ⊗ tˢ) = v ⊗ t^{r + s}`. -/
noncomputable instance instModuleLaurentRingShenLarsson :
    Module (LaurentRing n) (ShenLarsson n α β V) := by
  let e : ShenLarsson n α β V ≃+ (LaurentRing n ⊗[ℂ] V) :=
    shenLarssonEquiv.toAddEquiv.trans (TensorProduct.comm ℂ V (LaurentRing n)).toAddEquiv
  exact e.module (LaurentRing n)

lemma smul_laurentRing_toTensor (f : LaurentRing n) (x : ShenLarsson n α β V) :
    (f • x).toTensor = (TensorProduct.comm ℂ (LaurentRing n) V)
      (f • (TensorProduct.comm ℂ V (LaurentRing n) x.toTensor)) := by rfl

@[simp] lemma laurentMonomial_smul_tmulMonomial (r s : Fin n ⊕ Fin n → ℤ) (v : V) :
    laurentMonomial n r • tmulMonomial (n := n) (α := α) (β := β) v s =
      tmulMonomial v (r + s) := by
  apply ShenLarsson.ext
  rw [smul_laurentRing_toTensor, toTensor_tmulMonomial, TensorProduct.comm_tmul,
    TensorProduct.smul_tmul', smul_eq_mul, laurentMonomial_mul, TensorProduct.comm_tmul,
    toTensor_tmulMonomial]

/-- Scalar tower `ℂ → LaurentRing n → ShenLarsson n α β V`. -/
instance instIsScalarTowerComplexLaurentRingShenLarsson :
    IsScalarTower ℂ (LaurentRing n) (ShenLarsson n α β V) where
  smul_assoc c f x := by
    apply ShenLarsson.ext
    rw [smul_laurentRing_toTensor, ShenLarsson.toTensor_smul, smul_laurentRing_toTensor,
      smul_assoc, map_smul]

/-- The `LaurentRing n`-linear equivalence identifying `ShenLarsson n α β V` with
`LaurentRing n ⊗[ℂ] V`. -/
noncomputable def shenLarssonBaseChangeEquiv :
    ShenLarsson n α β V ≃ₗ[LaurentRing n] (LaurentRing n ⊗[ℂ] V) where
  toFun x := TensorProduct.comm ℂ V (LaurentRing n) x.toTensor
  invFun t := ⟨TensorProduct.comm ℂ (LaurentRing n) V t⟩
  left_inv x := by apply ShenLarsson.ext; simp
  right_inv t := by simp
  map_add' x y := by simp
  map_smul' f x := by simp [smul_laurentRing_toTensor]

/-- `ShenLarsson n α β V` is always a free `LaurentRing n`-module (since `V` is a `ℂ`-vector
space). -/
instance instModuleFreeLaurentRingShenLarsson :
    Module.Free (LaurentRing n) (ShenLarsson n α β V) := by
  have : Module.Free (LaurentRing n) (LaurentRing n ⊗[ℂ] V) := Module.Free.tensor
  exact Module.Free.of_equiv (shenLarssonBaseChangeEquiv (n := n) (α := α) (β := β) (V := V)).symm

/-- When `V` is finite-dimensional over `ℂ`, `ShenLarsson n α β V` is a finite `LaurentRing n`-
module. -/
instance instModuleFiniteLaurentRingShenLarsson [FiniteDimensional ℂ V] :
    Module.Finite (LaurentRing n) (ShenLarsson n α β V) := by
  have : Module.Finite (LaurentRing n) (LaurentRing n ⊗[ℂ] V) := inferInstance
  exact Module.Finite.equiv (shenLarssonBaseChangeEquiv (n := n) (α := α) (β := β) (V := V)).symm

end ShenLarssonCarrier

section JetClasses

/-- A generalized jet module over `HamiltonianLie n` is a `ℂ`-vector space `J` carrying both a
`HamiltonianLie n`-module structure and a compatible `LaurentRing n`-module structure such that:
1. every degree derivation `degGen n i` acts diagonalizably on `J` (i.e. `J` is spanned by the
   eigenspaces of `degGen n i` for each `i : Fin n ⊕ Fin n`), and
2. the `HamiltonianLie n`-action and `LaurentRing n`-action satisfy the Leibniz compatibility
   `⁅D, f • j⁆ = (D : WittLie n) f • j + f • ⁅D, j⁆`. -/
class IsGeneralizedJetModule (n : ℕ) (J : Type*) [AddCommGroup J] [Module ℂ J]
    [Module (LaurentRing n) J] [IsScalarTower ℂ (LaurentRing n) J]
    [LieRingModule (HamiltonianLie n) J] [LieModule ℂ (HamiltonianLie n) J] : Prop where
  /-- Each degree derivation `dᵢ` acts diagonalizably on `J`. -/
  degGen_diagonalizable : ∀ i : Fin n ⊕ Fin n,
    ⨆ μ : ℂ, (LieModule.toEnd ℂ (HamiltonianLie n) J (degGen n i)).eigenspace μ = ⊤
  /-- Natural Leibniz compatibility between the `HamiltonianLie n`-action and the
  `LaurentRing n`-module action. -/
  lie_laurent_smul : ∀ (D : HamiltonianLie n) (f : LaurentRing n) (j : J),
    ⁅D, f • j⁆ = ((D : WittLie n) f) • j + f • ⁅D, j⁆

/-- A jet module over `HamiltonianLie n` is a generalized jet module that is additionally a free
`LaurentRing n`-module of finite rank (Section 2.4). -/
class IsJetModule (n : ℕ) (J : Type*) [AddCommGroup J] [Module ℂ J]
    [Module (LaurentRing n) J] [IsScalarTower ℂ (LaurentRing n) J]
    [LieRingModule (HamiltonianLie n) J] [LieModule ℂ (HamiltonianLie n) J] : Prop
    extends IsGeneralizedJetModule n J where
  /-- `J` is a free `LaurentRing n`-module. -/
  free_laurent : Module.Free (LaurentRing n) J
  /-- `J` has finite rank as a `LaurentRing n`-module. -/
  finite_laurent : Module.Finite (LaurentRing n) J

end JetClasses

end Papers.arxiv_2503_00749
