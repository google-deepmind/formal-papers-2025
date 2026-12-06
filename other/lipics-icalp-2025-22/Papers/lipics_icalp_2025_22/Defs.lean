module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amik Raj Behera, Nutan Limaye, Varun
   Ramanathan, and Srikanth Srinivasan, "New Bounds for the Ideal Proof System in Positive
   Characteristic", lipics-icalp-2025-22, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2025.22.
   Original paper copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Arithmetic.FormulaOps
public import CslibFrontier.Computability.Circuit.Arithmetic.ROABP
public import CslibFrontier.Computability.Circuit.Arithmetic.SPCircuit
public import CslibFrontier.Foundations.BooleanAnalysis.MultilinearExtension
public import CslibFrontier.Foundations.Data.BitString.Weight
public import CslibFrontier.Foundations.Data.MvPolynomial.SchwartzZippel
public import CslibFrontier.Logics.Propositional.Algebraic.Boolean
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.RingTheory.Nullstellensatz
import CslibFrontier.Foundations.Data.Polynomial.InterpolationCoeff
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions and Preliminaries for Positive-Characteristic IPS Bounds

Core definitions and preliminary theorems from Behera, Limaye, Ramanathan, and Srinivasan,
"New Bounds for the Ideal Proof System in Positive Characteristic" (LIPIcs ICALP 2025,
doi:10.4230/LIPIcs.ICALP.2025.22), reusing canonical carriers from `Mathlib` and `CslibFrontier`.

## Main definitions

* `HasNoBoolSolution`: unsatisfiability of a polynomial system over `{0, 1}^n`.
* `IsIPSRefutation`, `IsIPSLinRefutation`, `IsIPSLinPrimeRefutation`,
  `IsMultilinearIPSLinPrimeRefutation`: IPS refutation variants (Definition 1).
* `IsMultilinear`, `ml`: multilinearity and the multilinearization operator on `MvPolynomial`.
* `sparsity`, `IsFixedOrderROABP`, `IsOrderROABP`, `IsMultilinearFormula`: algebraic computation
  models on top of `Cslib.Circuits.Arithmetic`.

## Main results

* `IsIPSRefutation.hasNoBoolSolution`: soundness of IPS refutations.
* `IsIPSLinPrimeRefutation.eval_reciprocal_mul`: single-axiom functional-inverse reduction (§1.4).
* `theorem_12_benOr_identity`, `theorem_12_benOr_formula`: Ben-Or's construction for elementary
  symmetric polynomials (Theorem 12).
* `theorem_13_polynomial_identity_lemma`: Schwartz–Zippel polynomial identity lemma (Theorem 13).
* `theorem_15_hilbert_nullstellensatz`: Hilbert's Nullstellensatz over the base field (Theorem 15).
-/

public section

namespace Papers.lipics_icalp_2025_22

open Finset MvPolynomial
open Cslib.BitString Cslib.Circuits Cslib.Circuits.Arithmetic Cslib.Logic.PL.Algebraic
open scoped Polynomial

/-! ### Boolean Unsatisfiability and IPS Proof Systems (Definition 1) -/

/-- A system of polynomials `f₁, …, fₘ ∈ R[x₁, …, xₙ]` has no Boolean solution if for every
assignment `a ∈ {0, 1}^n`, at least one `fᵢ(a)` is nonzero (`paper.md:92`). -/
@[expose, nolint defsWithUnderscore]
def HasNoBoolSolution {σ R : Type*} [CommRing R] {m : ℕ}
    (f : Fin m → MvPolynomial σ R) : Prop :=
  ∀ a : σ → Bool, ∃ i : Fin m, MvPolynomial.eval (bitPoint a) (f i) ≠ 0

/-- Equivalence between `HasNoBoolSolution` and negation of
`Cslib.Logic.PL.Algebraic.IsBoolSolution` on `List.ofFn f`. -/
theorem hasNoBoolSolution_iff_not_isBoolSolution {σ R : Type*} [CommRing R] {m : ℕ}
    (f : Fin m → MvPolynomial σ R) :
    HasNoBoolSolution f ↔ ∀ a : σ → Bool, ¬ IsBoolSolution (List.ofFn f) a := by
  constructor
  · intro h a hsol
    obtain ⟨i, hi⟩ := h a
    exact hi (hsol (f i) (List.mem_ofFn.2 ⟨i, rfl⟩))
  · intro h a
    by_contra hall
    push Not at hall
    refine h a fun p hp => ?_
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hp
    exact hall i

/-- For a single polynomial `f`, `HasNoBoolSolution ![f]` means `f` is nowhere zero on
`{0, 1}^n`. -/
theorem hasNoBoolSolution_single_iff {σ R : Type*} [CommRing R] (f : MvPolynomial σ R) :
    HasNoBoolSolution ![f] ↔ ∀ a : σ → Bool, MvPolynomial.eval (bitPoint a) f ≠ 0 := by
  constructor
  · intro h a
    obtain ⟨i, hi⟩ := h a
    fin_cases i
    exact hi
  · intro h a
    exact ⟨0, h a⟩

/-- If `f ∈ F[x]` and `β ∈ F' \ F` for a field extension `F ⊆ F'`, then `f - β` has no Boolean
solution (`paper.md:179`). -/
theorem hasNoBoolSolution_sub_of_notMem_range {σ F F' : Type*} [Field F] [Field F'] [Algebra F F']
    (f : MvPolynomial σ F) {β : F'} (hβ : β ∉ Set.range (algebraMap F F')) :
    HasNoBoolSolution ![MvPolynomial.map (algebraMap F F') f - MvPolynomial.C β] := by
  rw [hasNoBoolSolution_single_iff]
  intro a hzero
  have hev : MvPolynomial.eval (bitPoint a) (MvPolynomial.map (algebraMap F F') f) =
      algebraMap F F' (MvPolynomial.eval (bitPoint a) f) := by
    rw [eval_map, eval₂_eq, eval_eq, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [map_mul, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_pow]
    cases a i <;> simp [bitPoint, bitVal]
  rw [map_sub, eval_C, hev, sub_eq_zero] at hzero
  exact hβ ⟨MvPolynomial.eval (bitPoint a) f, hzero⟩

/-- Embedding of the `x`-variables into `Fin (n + m + n)`. -/
@[expose, nolint defsWithUnderscore]
def xVar (n m : ℕ) (i : Fin n) : Fin (n + m + n) :=
  ⟨i.1, by omega⟩

/-- Embedding of the `y`-variables (axiom placeholders) into `Fin (n + m + n)`. -/
@[expose, nolint defsWithUnderscore]
def yVar (n m : ℕ) (j : Fin m) : Fin (n + m + n) :=
  ⟨n + j.1, by omega⟩

/-- Embedding of the `z`-variables (Boolean axiom placeholders) into `Fin (n + m + n)`. -/
@[expose, nolint defsWithUnderscore]
def zVar (n m : ℕ) (i : Fin n) : Fin (n + m + n) :=
  ⟨n + m + i.1, by omega⟩

theorem xVar_val (n m : ℕ) (i : Fin n) : (xVar n m i).1 = i.1 := rfl

theorem yVar_val (n m : ℕ) (j : Fin m) : (yVar n m j).1 = n + j.1 := rfl

theorem zVar_val (n m : ℕ) (i : Fin n) : (zVar n m i).1 = n + m + i.1 := rfl

/-- Injectivity of `xVar`. -/
theorem xVar_injective (n m : ℕ) : Function.Injective (xVar n m) := by
  intro i j h
  exact Fin.ext (by simpa [xVar] using congrArg Fin.val h)

/-- Injectivity of `yVar`. -/
theorem yVar_injective (n m : ℕ) : Function.Injective (yVar n m) := by
  intro i j h
  have := congrArg Fin.val h
  simp only [yVar] at this
  exact Fin.ext (by omega)

/-- Injectivity of `zVar`. -/
theorem zVar_injective (n m : ℕ) : Function.Injective (zVar n m) := by
  intro i j h
  have := congrArg Fin.val h
  simp only [zVar] at this
  exact Fin.ext (by omega)

/-- `xVar` and `yVar` have disjoint ranges. -/
theorem xVar_ne_yVar (n m : ℕ) (i : Fin n) (j : Fin m) : xVar n m i ≠ yVar n m j := by
  intro h
  have := congrArg Fin.val h
  simp only [xVar, yVar] at this
  omega

/-- `xVar` and `zVar` have disjoint ranges. -/
theorem xVar_ne_zVar (n m : ℕ) (i j : Fin n) : xVar n m i ≠ zVar n m j := by
  intro h
  have := congrArg Fin.val h
  simp only [xVar, zVar] at this
  omega

/-- `yVar` and `zVar` have disjoint ranges. -/
theorem yVar_ne_zVar (n m : ℕ) (j : Fin m) (i : Fin n) : yVar n m j ≠ zVar n m i := by
  intro h
  have := congrArg Fin.val h
  simp only [yVar, zVar] at this
  omega

/-- Substitution mapping `(x, y, z) ↦ (x, 0, 0)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def ipsZeroSubst (n m : ℕ) (R : Type*) [CommSemiring R] :
    Fin (n + m + n) → MvPolynomial (Fin n) R := fun v =>
  if h : v.1 < n then X ⟨v.1, h⟩ else 0

/-- Substitution mapping `(x, y, z) ↦ (x, f, x² - x)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def ipsSubst {n m : ℕ} {R : Type*} [CommRing R]
    (f : Fin m → MvPolynomial (Fin n) R) : Fin (n + m + n) → MvPolynomial (Fin n) R := fun v =>
  if h₁ : v.1 < n then X ⟨v.1, h₁⟩
  else if h₂ : v.1 < n + m then f ⟨v.1 - n, by omega⟩
  else boolAxiom ⟨v.1 - (n + m), by omega⟩

/-- Substitution setting `z = 0` while preserving `x` and `y` in `Fin (n + m)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def ipsSetZZero (n m : ℕ) (R : Type*) [CommSemiring R] :
    Fin (n + m + n) → MvPolynomial (Fin (n + m)) R := fun v =>
  if h : v.1 < n + m then X ⟨v.1, h⟩ else 0

/-- Substitution for a single-axiom IPS proof mapping `(x, y₀, z) ↦ (x, 1, 0)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def ipsOneZeroSubst (n : ℕ) (R : Type*) [CommSemiring R] :
    Fin (n + 1 + n) → MvPolynomial (Fin n) R := fun v =>
  if h₁ : v.1 < n then X ⟨v.1, h₁⟩
  else if v.1 = n then 1
  else 0

@[simp] theorem ipsZeroSubst_xVar (n m : ℕ) (R : Type*) [CommSemiring R] (i : Fin n) :
    ipsZeroSubst n m R (xVar n m i) = X i := by
  simp [ipsZeroSubst, xVar, i.2]

@[simp] theorem ipsZeroSubst_yVar (n m : ℕ) (R : Type*) [CommSemiring R] (j : Fin m) :
    ipsZeroSubst n m R (yVar n m j) = 0 := by
  simp [ipsZeroSubst, yVar]

@[simp] theorem ipsZeroSubst_zVar (n m : ℕ) (R : Type*) [CommSemiring R] (i : Fin n) :
    ipsZeroSubst n m R (zVar n m i) = 0 := by
  have h : ¬ n + m + i.1 < n := by omega
  simp [ipsZeroSubst, zVar, h]

@[simp] theorem ipsSubst_xVar {n m : ℕ} {R : Type*} [CommRing R]
    (f : Fin m → MvPolynomial (Fin n) R) (i : Fin n) :
    ipsSubst f (xVar n m i) = X i := by
  simp [ipsSubst, xVar, i.2]

@[simp] theorem ipsSubst_yVar {n m : ℕ} {R : Type*} [CommRing R]
    (f : Fin m → MvPolynomial (Fin n) R) (j : Fin m) :
    ipsSubst f (yVar n m j) = f j := by
  have h₁ : ¬ n + j.1 < n := by omega
  have h₂ : n + j.1 < n + m := by omega
  simp [ipsSubst, yVar, h₁, h₂]

@[simp] theorem ipsSubst_zVar {n m : ℕ} {R : Type*} [CommRing R]
    (f : Fin m → MvPolynomial (Fin n) R) (i : Fin n) :
    ipsSubst f (zVar n m i) = boolAxiom i := by
  have h₁ : ¬ n + m + i.1 < n := by omega
  have h₂ : ¬ n + m + i.1 < n + m := by omega
  simp [ipsSubst, zVar, h₁, h₂]

@[simp] theorem ipsSetZZero_xVar (n m : ℕ) (R : Type*) [CommSemiring R] (i : Fin n) :
    ipsSetZZero n m R (xVar n m i) = X ⟨i.1, by omega⟩ := by
  have h : i.1 < n + m := by omega
  simp [ipsSetZZero, xVar, h]

@[simp] theorem ipsSetZZero_yVar (n m : ℕ) (R : Type*) [CommSemiring R] (j : Fin m) :
    ipsSetZZero n m R (yVar n m j) = X ⟨n + j.1, by omega⟩ := by
  have h : n + j.1 < n + m := by omega
  simp [ipsSetZZero, yVar, h]

@[simp] theorem ipsSetZZero_zVar (n m : ℕ) (R : Type*) [CommSemiring R] (i : Fin n) :
    ipsSetZZero n m R (zVar n m i) = 0 := by
  have h : ¬ n + m + i.1 < n + m := by omega
  simp [ipsSetZZero, zVar, h]

@[simp] theorem ipsOneZeroSubst_xVar (n : ℕ) (R : Type*) [CommSemiring R] (i : Fin n) :
    ipsOneZeroSubst n R (xVar n 1 i) = X i := by
  simp [ipsOneZeroSubst, xVar, i.2]

@[simp] theorem ipsOneZeroSubst_yVar (n : ℕ) (R : Type*) [CommSemiring R] :
    ipsOneZeroSubst n R (yVar n 1 0) = 1 := by
  simp [ipsOneZeroSubst, yVar]

@[simp] theorem ipsOneZeroSubst_zVar (n : ℕ) (R : Type*) [CommSemiring R] (i : Fin n) :
    ipsOneZeroSubst n R (zVar n 1 i) = 0 := by
  have h₁ : ¬ n + 1 + i.1 < n := by omega
  have h₂ : n + 1 + i.1 ≠ n := by omega
  simp [ipsOneZeroSubst, zVar, h₁, h₂]

/-- The polynomial `A(x) = C(x, 1, 0)` extracted from a single-axiom IPS refutation `C(x, y, z)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def ipsReciprocalPoly {n : ℕ} {R : Type*} [CommSemiring R]
    (C : MvPolynomial (Fin (n + 1 + n)) R) : MvPolynomial (Fin n) R :=
  aeval (ipsOneZeroSubst n R) C

theorem ipsZeroSubst_of_lt {n m : ℕ} {R : Type*} [CommSemiring R] {v : Fin (n + m + n)}
    (h : v.1 < n) : ipsZeroSubst n m R v = X ⟨v.1, h⟩ := by
  simp [ipsZeroSubst, h]

theorem ipsZeroSubst_of_ge {n m : ℕ} {R : Type*} [CommSemiring R] {v : Fin (n + m + n)}
    (h : ¬ v.1 < n) : ipsZeroSubst n m R v = 0 := by
  simp [ipsZeroSubst, h]

theorem ipsSubst_of_lt {n m : ℕ} {R : Type*} [CommRing R] (f : Fin m → MvPolynomial (Fin n) R)
    {v : Fin (n + m + n)} (h : v.1 < n) : ipsSubst f v = X ⟨v.1, h⟩ := by
  simp [ipsSubst, h]

theorem ipsSubst_of_mid {n m : ℕ} {R : Type*} [CommRing R] (f : Fin m → MvPolynomial (Fin n) R)
    {v : Fin (n + m + n)} (h₁ : ¬ v.1 < n) (h₂ : v.1 < n + m) :
    ipsSubst f v = f ⟨v.1 - n, by omega⟩ := by
  simp [ipsSubst, h₁, h₂]

theorem ipsSubst_of_ge {n m : ℕ} {R : Type*} [CommRing R] (f : Fin m → MvPolynomial (Fin n) R)
    {v : Fin (n + m + n)} (h₁ : ¬ v.1 < n) (h₂ : ¬ v.1 < n + m) :
    ipsSubst f v = boolAxiom ⟨v.1 - (n + m), by omega⟩ := by
  simp [ipsSubst, h₁, h₂]

theorem ipsOneZeroSubst_of_lt {n : ℕ} {R : Type*} [CommSemiring R] {v : Fin (n + 1 + n)}
    (h : v.1 < n) : ipsOneZeroSubst n R v = X ⟨v.1, h⟩ := by
  simp [ipsOneZeroSubst, h]

theorem ipsOneZeroSubst_of_eq {n : ℕ} {R : Type*} [CommSemiring R] {v : Fin (n + 1 + n)}
    (h : v.1 = n) : ipsOneZeroSubst n R v = 1 := by
  simp [ipsOneZeroSubst, h]

theorem ipsOneZeroSubst_of_gt {n : ℕ} {R : Type*} [CommSemiring R] {v : Fin (n + 1 + n)}
    (h₁ : ¬ v.1 < n) (h₂ : v.1 ≠ n) : ipsOneZeroSubst n R v = 0 := by
  simp [ipsOneZeroSubst, h₁, h₂]

theorem ipsReciprocalPoly_eq_aeval {n : ℕ} {R : Type*} [CommSemiring R]
    (C : MvPolynomial (Fin (n + 1 + n)) R) :
    ipsReciprocalPoly C = aeval (ipsOneZeroSubst n R) C := rfl

/-- A polynomial `p` is multilinear if its individual degree in every variable is at most `1`
(`paper.md:111`). -/
@[expose, nolint defsWithUnderscore]
def IsMultilinear {σ R : Type*} [CommSemiring R] (p : MvPolynomial σ R) : Prop :=
  ∀ i : σ, p.degreeOf i ≤ 1

/-- Definition 1 (IPS refutation, `paper.md:92-98`): a polynomial `C(x, y, z)` such that
`C(x, 0, 0) = 0` and `C(x, f₁, …, fₘ, x₁² - x₁, …, xₙ² - xₙ) = 1`. -/
@[expose, nolint defsWithUnderscore]
def IsIPSRefutation {n m : ℕ} {R : Type*} [CommRing R]
    (f : Fin m → MvPolynomial (Fin n) R) (C : MvPolynomial (Fin (n + m + n)) R) : Prop :=
  aeval (ipsZeroSubst n m R) C = 0 ∧ aeval (ipsSubst f) C = 1

/-- Definition 1 (`IPS_{LIN'}`, `paper.md:101`): an IPS refutation with individual degree at most
`1` in the axiom variables `y₁, …, yₘ` (and unrestricted degree in `z`). -/
@[expose, nolint defsWithUnderscore]
def IsIPSLinPrimeRefutation {n m : ℕ} {R : Type*} [CommRing R]
    (f : Fin m → MvPolynomial (Fin n) R) (C : MvPolynomial (Fin (n + m + n)) R) : Prop :=
  IsIPSRefutation f C ∧ ∀ j : Fin m, C.degreeOf (yVar n m j) ≤ 1

/-- Definition 1 (`IPS_{LIN}`, `paper.md:58,101,194`): a linear IPS refutation of the form
`C(x, y, z) = ∑ᵢ Aᵢ(x) yᵢ + ∑ⱼ Bⱼ(x) zⱼ` satisfying `∑ᵢ Aᵢ fᵢ + ∑ⱼ Bⱼ (xⱼ² - xⱼ) = 1`. -/
@[expose, nolint defsWithUnderscore]
def IsIPSLinRefutation {n m : ℕ} {R : Type*} [CommRing R]
    (f : Fin m → MvPolynomial (Fin n) R) (C : MvPolynomial (Fin (n + m + n)) R) : Prop :=
  IsIPSRefutation f C ∧
    ∃ (A : Fin m → MvPolynomial (Fin n) R) (B : Fin n → MvPolynomial (Fin n) R),
      C = (∑ j : Fin m, rename (xVar n m) (A j) * X (yVar n m j)) +
          ∑ i : Fin n, rename (xVar n m) (B i) * X (zVar n m i)

/-- Definition 1 (multilinear `IPS_{LIN'}`, `paper.md:103`): an `IPS_{LIN'}` refutation `C` such
that `C(x, y, 0)` is multilinear in `x ∪ y`. -/
@[expose, nolint defsWithUnderscore]
def IsMultilinearIPSLinPrimeRefutation {n m : ℕ} {R : Type*} [CommRing R]
    (f : Fin m → MvPolynomial (Fin n) R) (C : MvPolynomial (Fin (n + m + n)) R) : Prop :=
  IsIPSLinPrimeRefutation f C ∧ IsMultilinear (aeval (ipsSetZZero n m R) C)

/-- Evaluating `aeval f p` at `x` equals evaluating `p` with each variable mapped to `eval x (f v)`.
-/
theorem eval_aeval_eq {σ τ R : Type*} [CommRing R]
    (x : τ → R) (f : σ → MvPolynomial τ R) (p : MvPolynomial σ R) :
    MvPolynomial.eval x (aeval f p) = eval₂ (RingHom.id R) (fun v => eval x (f v)) p := by
  change (MvPolynomial.eval₂Hom (RingHom.id R) x) (aeval f p) = _
  rw [aeval_def, hom_eval₂]
  have hf : (MvPolynomial.eval₂Hom (RingHom.id R) x).comp (algebraMap R (MvPolynomial τ R)) =
      RingHom.id R := by
    ext r; simp
  rw [hf]; rfl

/-- Pointwise evaluation of a finite sum of `Finsupp`s. -/
theorem finsupp_sum_apply {α β ι : Type*} [AddCommMonoid β]
    (s : Finset ι) (f : ι → α →₀ β) (a : α) : (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx _ => simp [Finset.sum_insert hx]

/-- Renaming variables by an injective function preserves `totalDegree`. -/
theorem totalDegree_rename_of_injective {σ τ R : Type*} [CommSemiring R]
    {g : σ → τ} (hg : Function.Injective g) (p : MvPolynomial σ R) :
    (rename g p).totalDegree = p.totalDegree := by
  classical
  refine le_antisymm (totalDegree_rename_le g p) ?_
  rw [totalDegree, totalDegree]
  refine Finset.sup_le fun d hd => ?_
  have hmem : d.mapDomain g ∈ (rename g p).support := by
    rw [mem_support_iff, coeff_rename_mapDomain g hg]
    exact mem_support_iff.1 hd
  have hsum : (d.mapDomain g).sum (fun _ e => e) = d.sum (fun _ e => e) :=
    Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)
  rw [← hsum]
  exact Finset.le_sup (f := fun s : τ →₀ ℕ => s.sum fun _ e => e) hmem

/-- Soundness of IPS: any polynomial system admitting an IPS refutation over a nontrivial ring has
no Boolean solution. -/
theorem IsIPSRefutation.hasNoBoolSolution {n m : ℕ} {R : Type*} [CommRing R] [Nontrivial R]
    {f : Fin m → MvPolynomial (Fin n) R} {C : MvPolynomial (Fin (n + m + n)) R}
    (hC : IsIPSRefutation f C) : HasNoBoolSolution f := by
  intro a
  by_contra hall
  push Not at hall
  have h1 := congrArg (MvPolynomial.eval (bitPoint a)) hC.2
  have h0 := congrArg (MvPolynomial.eval (bitPoint a)) hC.1
  rw [map_one] at h1
  rw [map_zero] at h0
  have heq : MvPolynomial.eval (bitPoint a) (aeval (ipsSubst f) C) =
      MvPolynomial.eval (bitPoint a) (aeval (ipsZeroSubst n m R) C) := by
    rw [eval_aeval_eq, eval_aeval_eq]
    congr 1
    funext v
    by_cases h₁ : v.1 < n
    · simp [ipsSubst, ipsZeroSubst, h₁]
    · by_cases h₂ : v.1 < n + m
      · simp [ipsSubst, ipsZeroSubst, h₁, h₂, hall]
      · simp only [ipsSubst, ipsZeroSubst, h₁, h₂, ↓reduceDIte, map_zero]
        exact eval_boolAxiom a ⟨v.1 - (n + m), by omega⟩
  rw [heq, h0] at h1
  exact zero_ne_one h1

/-- Constructing an `IPS_{LIN}` refutation directly from a Nullstellensatz certificate
`∑ Aⱼ fⱼ + ∑ Bᵢ (xᵢ² - xᵢ) = 1`. -/
theorem isIPSLinRefutation_of_sum_eq_one {n m : ℕ} {R : Type*} [CommRing R]
    {f : Fin m → MvPolynomial (Fin n) R}
    (A : Fin m → MvPolynomial (Fin n) R) (B : Fin n → MvPolynomial (Fin n) R)
    (h1 : (∑ j : Fin m, A j * f j) + ∑ i : Fin n, B i * boolAxiom i = 1) :
    IsIPSLinRefutation f
      ((∑ j : Fin m, rename (xVar n m) (A j) * X (yVar n m j)) +
       ∑ i : Fin n, rename (xVar n m) (B i) * X (zVar n m i)) := by
  refine ⟨⟨?_, ?_⟩, A, B, rfl⟩
  · simp [map_add, map_sum, map_mul]
  · have hren : ∀ (g : MvPolynomial (Fin n) R),
        aeval (ipsSubst f) (rename (xVar n m) g) = g := fun g => by
      rw [aeval_def, eval₂_rename]
      have hcomp : ipsSubst f ∘ xVar n m = X := by funext i; simp
      rw [hcomp, ← aeval_def]
      exact MvPolynomial.aeval_X_left_apply g
    simp only [map_add, map_sum, map_mul, aeval_X, ipsSubst_yVar, ipsSubst_zVar, hren]
    exact h1

/-- For an `IPS_{LIN}` refutation `C`, the linear coefficients `A, B` satisfy the Nullstellensatz
identity `∑ Aⱼ fⱼ + ∑ Bᵢ (xᵢ² - xᵢ) = 1`. -/
theorem IsIPSLinRefutation.exists_linear_certificate {n m : ℕ} {R : Type*} [CommRing R]
    {f : Fin m → MvPolynomial (Fin n) R} {C : MvPolynomial (Fin (n + m + n)) R}
    (hC : IsIPSLinRefutation f C) :
    ∃ (A : Fin m → MvPolynomial (Fin n) R) (B : Fin n → MvPolynomial (Fin n) R),
      C = (∑ j : Fin m, rename (xVar n m) (A j) * X (yVar n m j)) +
          (∑ i : Fin n, rename (xVar n m) (B i) * X (zVar n m i)) ∧
      (∑ j : Fin m, A j * f j) + ∑ i : Fin n, B i * boolAxiom i = 1 := by
  obtain ⟨⟨_, h1⟩, A, B, rfl⟩ := hC
  refine ⟨A, B, rfl, ?_⟩
  have hren : ∀ (g : MvPolynomial (Fin n) R),
      aeval (ipsSubst f) (rename (xVar n m) g) = g := fun g => by
    rw [aeval_def, eval₂_rename]
    have hcomp : ipsSubst f ∘ xVar n m = X := by funext i; simp
    rw [hcomp, ← aeval_def]
    exact MvPolynomial.aeval_X_left_apply g
  simpa only [map_add, map_sum, map_mul, aeval_X, ipsSubst_yVar, ipsSubst_zVar, hren] using h1

/-- Every `IPS_{LIN}` refutation is also an `IPS_{LIN'}` refutation. -/
theorem IsIPSLinRefutation.isIPSLinPrimeRefutation {n m : ℕ} {R : Type*} [CommRing R]
    {f : Fin m → MvPolynomial (Fin n) R} {C : MvPolynomial (Fin (n + m + n)) R}
    (hC : IsIPSLinRefutation f C) : IsIPSLinPrimeRefutation f C := by
  classical
  obtain ⟨hIPS, A, B, rfl⟩ := hC
  refine ⟨hIPS, fun j => ?_⟩
  rcases subsingleton_or_nontrivial R with hsub | _
  · rw [Subsingleton.elim ((∑ j' : Fin m, rename (xVar n m) (A j') * X (yVar n m j')) +
      ∑ i : Fin n, rename (xVar n m) (B i) * X (zVar n m i)) 0, degreeOf_zero]; omega
  refine (degreeOf_add_le _ _ _).trans (max_le ?_ ?_)
  · refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun j' _ => ?_)
    refine (degreeOf_mul_le _ _ _).trans ?_
    have h1 : (rename (xVar n m) (A j')).degreeOf (yVar n m j) = 0 := by
      rw [MvPolynomial.degreeOf_eq_sup]
      exact Nat.eq_zero_of_le_zero (Finset.sup_le fun d hd => by
        by_contra hne
        have hpos : d (yVar n m j) ≠ 0 := by omega
        have hv : yVar n m j ∈ (rename (xVar n m) (A j')).vars :=
          (mem_vars_iff_mem_support _).2 ⟨d, hd, Finsupp.mem_support_iff.2 hpos⟩
        rcases Finset.mem_image.1 (vars_rename (xVar n m) (A j') hv) with ⟨i, _, hi⟩
        exact xVar_ne_yVar n m i j hi)
    rw [h1, zero_add, degreeOf_X]
    split_ifs <;> omega
  · refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun i _ => ?_)
    refine (degreeOf_mul_le _ _ _).trans ?_
    have h1 : (rename (xVar n m) (B i)).degreeOf (yVar n m j) = 0 := by
      rw [MvPolynomial.degreeOf_eq_sup]
      exact Nat.eq_zero_of_le_zero (Finset.sup_le fun d hd => by
        by_contra hne
        have hpos : d (yVar n m j) ≠ 0 := by omega
        have hv : yVar n m j ∈ (rename (xVar n m) (B i)).vars :=
          (mem_vars_iff_mem_support _).2 ⟨d, hd, Finsupp.mem_support_iff.2 hpos⟩
        rcases Finset.mem_image.1 (vars_rename (xVar n m) (B i) hv) with ⟨k, _, hk⟩
        exact xVar_ne_yVar n m k j hk)
    rw [h1, zero_add, degreeOf_X, ite_eq_right_iff.2 (fun h => absurd h (yVar_ne_zVar n m j i))]
    omega

/-- Single-axiom functional-inverse reduction (§1.4, `paper.md:194-200`): if `C(x, y, z)` is an
`IPS_{LIN'}` refutation of a single polynomial `f(x)`, then `A(x) = C(x, 1, 0)` satisfies
`A(a) * f(a) = 1` for every Boolean assignment `a ∈ {0, 1}^n`. -/
theorem IsIPSLinPrimeRefutation.eval_reciprocal_mul {n : ℕ} {R : Type*} [CommRing R]
    {f : MvPolynomial (Fin n) R} {C : MvPolynomial (Fin (n + 1 + n)) R}
    (hC : IsIPSLinPrimeRefutation ![f] C) (a : Fin n → Bool) :
    MvPolynomial.eval (bitPoint a) (ipsReciprocalPoly C) * MvPolynomial.eval (bitPoint a) f =
      1 := by
  classical
  -- View `C` at `x = bitPoint a`, `z = 0`, and `y` as a univariate polynomial `P ∈ R[Y]`.
  let φ : Fin (n + 1 + n) → R[X] := fun v =>
    if h : v.1 < n then Polynomial.C (bitPoint a ⟨v.1, h⟩)
    else if v.1 = n then Polynomial.X
    else 0
  let P : R[X] := aeval φ C
  -- `P.natDegree ≤ 1` because `C.degreeOf (yVar n 1 0) ≤ 1`.
  have hdeg : P.natDegree ≤ 1 := by
    have hCdeg : C.degreeOf (yVar n 1 0) ≤ 1 := hC.2 0
    have hP_eq : P = ∑ d ∈ C.support,
        Polynomial.C (C.coeff d * ∏ i : Fin n, (bitPoint a i) ^ d (xVar n 1 i)) *
          (if ∀ i : Fin n, d (zVar n 1 i) = 0 then Polynomial.X ^ d (yVar n 1 0) else 0) := by
      simp only [P, aeval_def, eval₂_eq']
      refine Finset.sum_congr rfl fun d _ => ?_
      have hprod : (∏ v : Fin (n + 1 + n), φ v ^ d v) =
          Polynomial.C (∏ i : Fin n, bitPoint a i ^ d (xVar n 1 i)) *
            (if ∀ i : Fin n, d (zVar n 1 i) = 0 then Polynomial.X ^ d (yVar n 1 0) else 0) := by
        let e : Fin (n + 1 + n) ≃ (Fin n ⊕ Unit) ⊕ Fin n :=
          (finSumFinEquiv.symm.trans (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _))).trans
            (Equiv.sumCongr (Equiv.sumCongr (Equiv.refl _) (finOneEquiv)) (Equiv.refl _))
        rw [← Equiv.prod_comp e.symm]
        simp only [Fintype.prod_sum_type, Fintype.prod_unique]
        have hx : ∀ i : Fin n, e.symm (Sum.inl (Sum.inl i)) = xVar n 1 i := fun i => by
          ext; simp [e, xVar]
        have hy : e.symm (Sum.inl (Sum.inr ())) = yVar n 1 0 := by
          ext; simp [e, yVar]
        have hz : ∀ i : Fin n, e.symm (Sum.inr i) = zVar n 1 i := fun i => by
          ext; simp [e, zVar]
        simp only [hx, hy, hz]
        have hφx : ∀ i : Fin n, φ (xVar n 1 i) = Polynomial.C (bitPoint a i) := fun i => by
          simp [φ, xVar, i.2]
        have hφy : φ (yVar n 1 0) = Polynomial.X := by
          simp [φ, yVar]
        have hφz : ∀ i : Fin n, φ (zVar n 1 i) = 0 := fun i => by
          have h1 : ¬ n + 1 + i.1 < n := by omega
          have h2 : n + 1 + i.1 ≠ n := by omega
          simp [φ, zVar, h1, h2]
        simp only [hφx, hφy, hφz, ← map_pow, ← map_prod]
        split_ifs with hzd
        · have h1 : (∏ i : Fin n, (0 : R[X]) ^ d (zVar n 1 i)) = 1 :=
            Finset.prod_eq_one fun i _ => by rw [hzd i, pow_zero]
          rw [h1, mul_one]
        · push Not at hzd
          obtain ⟨i, hi⟩ := hzd
          have h0 : (∏ j : Fin n, (0 : R[X]) ^ d (zVar n 1 j)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi)
          rw [h0, mul_zero, mul_zero]
      rw [hprod, map_mul, mul_assoc]; rfl
    rw [hP_eq]
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun d hd => ?_)
    dsimp only [Function.comp_apply]
    by_cases hzd : ∀ i : Fin n, d (zVar n 1 i) = 0
    · rw [ite_eq_left_iff.2 fun hn => absurd hzd hn]
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      refine le_trans (Polynomial.natDegree_X_pow_le _) ?_
      have hd_le : d (yVar n 1 0) ≤ C.degreeOf (yVar n 1 0) :=
        (MvPolynomial.degreeOf_eq_sup (yVar n 1 0) C) ▸
          Finset.le_sup (f := fun m : Fin (n + 1 + n) →₀ ℕ => m _) hd
      omega
    · simp [hzd]
  -- `P.eval 0 = 0` from `C(x, 0, 0) = 0`.
  have hP0 : P.eval 0 = 0 := by
    have h0 := congrArg (MvPolynomial.eval (bitPoint a)) hC.1.1
    rw [map_zero, eval_aeval_eq] at h0
    have hev : P.eval 0 =
        eval₂ (RingHom.id R) (fun v => eval (bitPoint a) (ipsZeroSubst n 1 R v)) C := by
      change Polynomial.evalRingHom 0 (aeval φ C) = _
      rw [aeval_def, hom_eval₂]
      have hf : (Polynomial.evalRingHom (0 : R)).comp (algebraMap R R[X]) = RingHom.id R := by
        ext r; simp
      rw [hf]
      congr 1
      funext v
      by_cases h1 : v.1 < n
      · simp [φ, ipsZeroSubst, h1]
      · by_cases h2 : v.1 = n
        · simp [φ, ipsZeroSubst, h2]
        · simp [φ, ipsZeroSubst, h1, h2]
    rw [hev]
    exact h0
  -- `P.eval (f a) = 1` from `C(x, f, x² - x) = 1`.
  have hPf : P.eval (MvPolynomial.eval (bitPoint a) f) = 1 := by
    have h1 := congrArg (MvPolynomial.eval (bitPoint a)) hC.1.2
    rw [map_one, eval_aeval_eq] at h1
    have hev : P.eval (MvPolynomial.eval (bitPoint a) f) =
        eval₂ (RingHom.id R) (fun v => eval (bitPoint a) (ipsSubst ![f] v)) C := by
      change Polynomial.evalRingHom _ (aeval φ C) = _
      rw [aeval_def, hom_eval₂]
      have hf : (Polynomial.evalRingHom (MvPolynomial.eval (bitPoint a) f)).comp
          (algebraMap R R[X]) = RingHom.id R := by
        ext r; simp
      rw [hf]
      congr 1
      funext v
      by_cases h1 : v.1 < n
      · simp [φ, ipsSubst, h1]
      · by_cases h2 : v.1 = n
        · simp [φ, ipsSubst, h2]
        · have hnlt : ¬ v.1 < n + 1 := by omega
          simp only [φ, ipsSubst, h1, h2, hnlt, ↓reduceDIte, ↓reduceIte, map_zero]
          exact (eval_boolAxiom a ⟨v.1 - (n + 1), by omega⟩).symm
    rw [hev]
    exact h1
  -- `P.eval 1 = eval (bitPoint a) (ipsReciprocalPoly C)`.
  have hP1 : P.eval 1 = MvPolynomial.eval (bitPoint a) (ipsReciprocalPoly C) := by
    rw [ipsReciprocalPoly, eval_aeval_eq]
    change Polynomial.evalRingHom 1 (aeval φ C) = _
    rw [aeval_def, hom_eval₂]
    have hf : (Polynomial.evalRingHom (1 : R)).comp (algebraMap R R[X]) = RingHom.id R := by
      ext r; simp
    rw [hf]
    congr 1
    funext v
    by_cases h1 : v.1 < n
    · simp [φ, ipsOneZeroSubst, h1]
    · by_cases h2 : v.1 = n
      · simp [φ, ipsOneZeroSubst, h2]
      · simp [φ, ipsOneZeroSubst, h1, h2]
  -- Since `P.natDegree ≤ 1` and `P.eval 0 = 0`, `P = C (P.eval 1) * X`.
  have hP_lin : ∀ t : R, P.eval t = P.eval 1 * t := fun t => by
    have hPform : P = Polynomial.C (P.coeff 0) + Polynomial.C (P.coeff 1) * Polynomial.X := by
      ext k
      rw [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul, Polynomial.coeff_X]
      rcases k with _ | _ | k
      · simp
      · simp
      · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < k + 2)]
    have hc0 : P.coeff 0 = 0 := by
      rw [Polynomial.coeff_zero_eq_eval_zero]; exact hP0
    have hP1' : P.eval 1 = P.coeff 1 := by
      conv_lhs => rw [hPform]
      simp [hc0]
    conv_lhs => rw [hPform]
    simp [hc0, hP1']
  rw [← hP1, ← hP_lin, hPf]

/-- If `C` is a multilinear `IPS_{LIN'}` refutation of a single polynomial `f`, then
`ipsReciprocalPoly C` is multilinear in `x`. -/
theorem IsMultilinearIPSLinPrimeRefutation.isMultilinear_reciprocal {n : ℕ} {R : Type*}
    [CommRing R] {f : MvPolynomial (Fin n) R} {C : MvPolynomial (Fin (n + 1 + n)) R}
    (hC : IsMultilinearIPSLinPrimeRefutation ![f] C) :
    IsMultilinear (ipsReciprocalPoly C) := by
  classical
  let ψ : Fin (n + 1) → MvPolynomial (Fin n) R := fun v =>
    if h : v.1 < n then X ⟨v.1, h⟩ else 1
  have hcomp : ipsReciprocalPoly C = aeval ψ (aeval (ipsSetZZero n 1 R) C) := by
    rw [ipsReciprocalPoly]
    have hhom : aeval (ipsOneZeroSubst n R) =
        (aeval ψ).comp (aeval (ipsSetZZero n 1 R)) := by
      apply MvPolynomial.algHom_ext
      intro v
      simp only [AlgHom.comp_apply, aeval_X]
      by_cases h1 : v.1 < n
      · have hlt : v.1 < n + 1 := by omega
        simp [ipsOneZeroSubst, ipsSetZZero, ψ, h1, hlt]
      · by_cases h2 : v.1 = n
        · simp [ipsOneZeroSubst, ipsSetZZero, ψ, h2]
        · have hnlt : ¬ v.1 < n + 1 := by omega
          simp [ipsOneZeroSubst, ipsSetZZero, h1, h2, hnlt]
    exact congrFun (congrArg DFunLike.coe hhom) C
  rw [hcomp]
  set Q := aeval (ipsSetZZero n 1 R) C
  have hQ : IsMultilinear Q := hC.2
  intro i
  rw [MvPolynomial.degreeOf_eq_sup]
  refine Finset.sup_le fun m hm => ?_
  have hne_m := mem_support_iff.1 hm
  rw [aeval_def, eval₂_eq', coeff_sum] at hne_m
  obtain ⟨d, hd, hnz⟩ : ∃ d ∈ Q.support,
      (MvPolynomial.C (Q.coeff d) * ∏ j : Fin (n + 1), ψ j ^ d j).coeff m ≠ 0 := by
    by_contra h
    push Not at h
    exact hne_m (Finset.sum_eq_zero fun d hd => by
      simpa only [algebraMap_eq] using h d hd)
  have hprod : (∏ j : Fin (n + 1), ψ j ^ d j) =
      monomial (Finsupp.equivFunOnFinite.symm fun k : Fin n => d ⟨k.1, by omega⟩) (1 : R) := by
    rw [Fin.prod_univ_castSucc]
    have hlast : ψ (Fin.last n) = 1 := by simp [ψ]
    rw [hlast, one_pow, mul_one]
    have hcast : ∀ k : Fin n, ψ k.castSucc = X k := fun k => by
      simp [ψ, k.2]
    simp only [hcast, monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    rfl
  rw [hprod, C_mul_monomial, mul_one, coeff_monomial] at hnz
  split_ifs at hnz with hmeq
  · subst hmeq
    have hdi : d ⟨i.1, by omega⟩ ≤ Q.degreeOf ⟨i.1, by omega⟩ :=
      (MvPolynomial.degreeOf_eq_sup _ Q) ▸ Finset.le_sup (f := fun m : Fin (n + 1) →₀ ℕ => m _) hd
    exact le_trans hdi (hQ ⟨i.1, by omega⟩)
  · exact absurd rfl hnz

/-! ### Multilinearization Operator `ml` -/

/-- Multilinearization operator `ml[p]` (`paper.md:111`): the unique multilinear polynomial agreeing
with `p` on the Boolean hypercube `{0, 1}^σ`. -/
@[nolint defsWithUnderscore]
noncomputable def ml {σ R : Type*} [CommRing R] [Fintype σ] [DecidableEq σ]
    (p : MvPolynomial σ R) : MvPolynomial σ R :=
  multilinearExtension fun a : σ → Bool => MvPolynomial.eval (bitPoint a) p

/-- `IsMultilinear p` is equivalent to membership in `MvPolynomial.restrictDegree σ R 1`. -/
theorem isMultilinear_iff_mem_restrictDegree {σ R : Type*} [CommSemiring R]
    (p : MvPolynomial σ R) : IsMultilinear p ↔ p ∈ restrictDegree σ R 1 := by
  classical
  rw [MvPolynomial.mem_restrictDegree]
  constructor
  · intro h s hs i
    exact ((MvPolynomial.degreeOf_eq_sup i p) ▸
      Finset.le_sup (f := fun m : σ →₀ ℕ => m i) hs).trans (h i)
  · intro h i
    rw [MvPolynomial.degreeOf_eq_sup]
    exact Finset.sup_le fun s hs => h s hs i

/-- `ml p` is always multilinear. -/
theorem isMultilinear_ml {σ R : Type*} [CommRing R] [Fintype σ] [DecidableEq σ]
    (p : MvPolynomial σ R) : IsMultilinear (ml p) :=
  (isMultilinear_iff_mem_restrictDegree _).2 (multilinearExtension_mem_restrictDegree _)

/-- `ml p` agrees with `p` on every Boolean assignment. -/
@[simp] theorem eval_bitPoint_ml {σ R : Type*} [CommRing R] [Fintype σ] [DecidableEq σ]
    (p : MvPolynomial σ R) (a : σ → Bool) :
    MvPolynomial.eval (bitPoint a) (ml p) = MvPolynomial.eval (bitPoint a) p :=
  eval_multilinearExtension _ a

/-- Uniqueness of multilinear polynomials determined by Boolean evaluations: two multilinear
polynomials agreeing on `{0, 1}^σ` are equal. -/
theorem eq_of_isMultilinear_of_eval_bitPoint_eq {σ R : Type*} [CommRing R]
    {p q : MvPolynomial σ R} (hp : IsMultilinear p) (hq : IsMultilinear q)
    (heq : ∀ a : σ → Bool, MvPolynomial.eval (bitPoint a) p = MvPolynomial.eval (bitPoint a) q) :
    p = q := by
  classical
  suffices h0 : ∀ r : MvPolynomial σ R, IsMultilinear r →
      (∀ a : σ → Bool, MvPolynomial.eval (bitPoint a) r = 0) → r = 0 by
    have hsub : IsMultilinear (p - q) := fun i => by
      have := degreeOf_sub_le i p q
      exact le_trans this (max_le (hp i) (hq i))
    exact sub_eq_zero.1 (h0 (p - q) hsub fun a => by rw [map_sub, heq a, sub_self])
  intro r hr hzero
  -- Induct on the size of the support of a monomial `d`.
  have hcoeff : ∀ k : ℕ, ∀ d : σ →₀ ℕ, d.support.card = k → (∀ i, d i ≤ 1) → r.coeff d = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro d hcard hd1
      let a : σ → Bool := fun i => decide (i ∈ d.support)
      have ha : MvPolynomial.eval (bitPoint a) r = 0 := hzero a
      rw [MvPolynomial.eval_eq] at ha
      have hterm : ∀ m ∈ r.support,
          r.coeff m * ∏ i ∈ m.support, bitPoint a i ^ m i =
            if m.support ⊆ d.support then r.coeff m else 0 := fun m _ => by
        by_cases hsub : m.support ⊆ d.support
        · simp only [hsub, ↓reduceIte]
          have h1 : ∏ i ∈ m.support, (bitPoint a i : R) ^ m i = 1 :=
            Finset.prod_eq_one fun i hi => by
              have hia : a i = true := decide_eq_true (hsub hi)
              simp [bitPoint, bitVal, hia]
          rw [h1, mul_one]
        · simp only [hsub, ↓reduceIte]
          obtain ⟨i, him, hid⟩ := Finset.not_subset.1 hsub
          have hia : a i = false := decide_eq_false hid
          have hmi : m i ≠ 0 := Finsupp.mem_support_iff.1 him
          have h0 : ∏ j ∈ m.support, (bitPoint a j : R) ^ m j = 0 :=
            Finset.prod_eq_zero him (by simp [bitPoint, bitVal, hia, zero_pow hmi])
          rw [h0, mul_zero]
      have hsum : ∑ m ∈ r.support, r.coeff m * ∏ i ∈ m.support, bitPoint a i ^ m i =
          ∑ m ∈ r.support.filter (fun m => m.support ⊆ d.support), r.coeff m := by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl hterm
      rw [hsum] at ha
      have hfilt : ∀ m ∈ r.support.filter (fun m => m.support ⊆ d.support),
          m ≠ d → r.coeff m = 0 := fun m hm hne => by
        obtain ⟨hmr, hsub⟩ := Finset.mem_filter.1 hm
        have hm1 : ∀ i, m i ≤ 1 := fun i =>
          le_trans ((MvPolynomial.degreeOf_eq_sup i r) ▸
            Finset.le_sup (f := fun m : σ →₀ ℕ => m i) hmr) (hr i)
        have hssub : m.support ⊂ d.support := by
          refine Finset.ssubset_iff_subset_ne.2 ⟨hsub, fun heq => hne (Finsupp.ext fun i => ?_)⟩
          have h1 := hm1 i
          have h2 := hd1 i
          by_cases hi : i ∈ m.support
          · have hi' : i ∈ d.support := heq ▸ hi
            have hm0 := Finsupp.mem_support_iff.1 hi
            have hd0 := Finsupp.mem_support_iff.1 hi'
            omega
          · have hi' : i ∉ d.support := heq ▸ hi
            rw [Finsupp.notMem_support_iff.1 hi, Finsupp.notMem_support_iff.1 hi']
        exact ih m.support.card (hcard ▸ Finset.card_lt_card hssub) m rfl hm1
      by_cases hdr : d ∈ r.support
      · have hdm : d ∈ r.support.filter (fun m => m.support ⊆ d.support) :=
          Finset.mem_filter.2 ⟨hdr, Finset.Subset.rfl⟩
        rw [Finset.sum_eq_single d hfilt (fun h => absurd hdm h)] at ha
        exact ha
      · exact Finsupp.notMem_support_iff.1 hdr
  ext d
  by_cases hd1 : ∀ i, d i ≤ 1
  · exact hcoeff d.support.card d rfl hd1
  · push Not at hd1
    obtain ⟨i, hi⟩ := hd1
    by_contra hne
    have hle : d i ≤ r.degreeOf i :=
      (MvPolynomial.degreeOf_eq_sup i r) ▸
        Finset.le_sup (f := fun m : σ →₀ ℕ => m i) (mem_support_iff.2 hne)
    exact absurd (le_trans hle (hr i)) (not_le.2 hi)

/-- A multilinear polynomial agreeing with `p` on `{0, 1}^σ` equals `ml p`. -/
theorem eq_ml_of_isMultilinear {σ R : Type*} [CommRing R] [Fintype σ] [DecidableEq σ]
    {p q : MvPolynomial σ R} (hq : IsMultilinear q)
    (heq : ∀ a : σ → Bool, MvPolynomial.eval (bitPoint a) q = MvPolynomial.eval (bitPoint a) p) :
    q = ml p :=
  eq_of_isMultilinear_of_eval_bitPoint_eq hq (isMultilinear_ml p) fun a => by
    rw [eval_bitPoint_ml, heq a]

/-- `ml p = p` for any multilinear polynomial `p`. -/
theorem ml_eq_self_of_isMultilinear {σ R : Type*} [CommRing R] [Fintype σ] [DecidableEq σ]
    {p : MvPolynomial σ R} (hp : IsMultilinear p) : ml p = p :=
  (eq_ml_of_isMultilinear hp fun _ => rfl).symm

/-- `ml` replaces every positive variable exponent in a monomial by `1` (`paper.md:111`). -/
theorem ml_monomial {σ R : Type*} [CommRing R] [Fintype σ] [DecidableEq σ]
    (d : σ →₀ ℕ) (c : R) :
    ml (monomial d c) =
      monomial (d.mapRange (fun k => if k = 0 then 0 else 1) (by simp)) c := by
  set d' : σ →₀ ℕ := d.mapRange (fun k => if k = 0 then 0 else 1) (by simp)
  symm
  refine eq_ml_of_isMultilinear ?_ fun a => ?_
  · intro i
    rw [MvPolynomial.degreeOf_eq_sup]
    refine Finset.sup_le fun m hm => ?_
    have hmeq : m = d' := Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hm)
    subst hmeq
    simp only [d', Finsupp.mapRange_apply]
    split_ifs <;> omega
  · simp only [eval_monomial]
    congr 1
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [d', Finsupp.mapRange_apply]
    split_ifs with h0
    · simp [h0]
    · cases hai : a i
      · simp [bitPoint, bitVal, hai, zero_pow h0]
      · simp [bitPoint, bitVal, hai]

/-- `ml` is additive. -/
theorem ml_add {σ R : Type*} [CommRing R] [Fintype σ] [DecidableEq σ]
    (p q : MvPolynomial σ R) : ml (p + q) = ml p + ml q := by
  symm
  refine eq_ml_of_isMultilinear ?_ fun a => by simp
  intro i
  exact (degreeOf_add_le i _ _).trans (max_le (isMultilinear_ml p i) (isMultilinear_ml q i))

/-- `ml` preserves scalar multiplication. -/
theorem ml_smul {σ R : Type*} [CommRing R] [Fintype σ] [DecidableEq σ]
    (c : R) (p : MvPolynomial σ R) : ml (c • p) = c • ml p := by
  symm
  refine eq_ml_of_isMultilinear ?_ fun a => by simp
  intro i
  rw [smul_eq_C_mul]
  exact (degreeOf_mul_le i _ _).trans (by simp [degreeOf_C, isMultilinear_ml p i])

/-- `ml 0 = 0`. -/
@[simp] theorem ml_zero {σ R : Type*} [CommRing R] [Fintype σ] [DecidableEq σ] :
    ml (0 : MvPolynomial σ R) = 0 := by
  symm
  exact eq_ml_of_isMultilinear (fun i => by simp) (fun _ => by simp)

/-- `ml 1 = 1`. -/
@[simp] theorem ml_one {σ R : Type*} [CommRing R] [Fintype σ] [DecidableEq σ] :
    ml (1 : MvPolynomial σ R) = 1 := by
  symm
  exact eq_ml_of_isMultilinear (fun i => by rw [← C_1, degreeOf_C]; omega) (fun _ => by simp)

/-- `ml` commutes with finite sums. -/
theorem ml_sum {ι σ R : Type*} [CommRing R] [Fintype σ] [DecidableEq σ]
    (s : Finset ι) (f : ι → MvPolynomial σ R) :
    ml (∑ i ∈ s, f i) = ∑ i ∈ s, ml (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, ml_add, ih]

/-- For a multilinear `IPS_{LIN'}` refutation `C` of a single polynomial `f` over a field `F`,
`ipsReciprocalPoly C` equals `ml` of the pointwise reciprocal function `1 / f` on `{0, 1}^n`. -/
theorem IsMultilinearIPSLinPrimeRefutation.reciprocal_eq_multilinearExtension {n : ℕ} {F : Type*}
    [Field F] {f : MvPolynomial (Fin n) F} {C : MvPolynomial (Fin (n + 1 + n)) F}
    (hC : IsMultilinearIPSLinPrimeRefutation ![f] C) :
    ipsReciprocalPoly C =
      multilinearExtension (fun a : Fin n → Bool => (MvPolynomial.eval (bitPoint a) f)⁻¹) := by
  refine eq_of_isMultilinear_of_eval_bitPoint_eq hC.isMultilinear_reciprocal
    ((isMultilinear_iff_mem_restrictDegree _).2 (multilinearExtension_mem_restrictDegree _)) ?_
  intro a
  rw [eval_multilinearExtension]
  have hmul := hC.1.eval_reciprocal_mul a
  exact eq_inv_of_mul_eq_one_left hmul

/-! ### Symmetric Multilinear Polynomials and Elementary Symmetric Polynomials -/

/-- The indicator monomial `∏ i ∈ S, X i` as a `Finsupp`. -/
@[nolint defsWithUnderscore]
noncomputable def subsetDeg {σ : Type*} (S : Finset σ) : σ →₀ ℕ :=
  ∑ i ∈ S, Finsupp.single i 1

@[simp] theorem subsetDeg_apply {σ : Type*} [DecidableEq σ] (S : Finset σ) (i : σ) :
    subsetDeg S i = if i ∈ S then 1 else 0 := by
  simp [subsetDeg, finsupp_sum_apply, Finsupp.single_apply]

/-- Evaluating `esymm (Fin n) R d` at a Boolean vector `a` yields `Nat.choose (weight a) d`. -/
theorem eval_bitPoint_esymm {n : ℕ} {R : Type*} [CommRing R] (a : Fin n → Bool) (d : ℕ) :
    MvPolynomial.eval (bitPoint a) (esymm (Fin n) R d) = (Nat.choose (weight a) d : R) := by
  rw [esymm_eq_sum_monomial, map_sum]
  have hterm : ∀ t ∈ powersetCard d (univ : Finset (Fin n)),
      MvPolynomial.eval (bitPoint a) (monomial (∑ i ∈ t, Finsupp.single i 1) (1 : R)) =
        if t ⊆ univ.filter (fun i => a i = true) then 1 else 0 := fun t _ => by
    rw [eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    have hprod : (∏ i : Fin n, (bitPoint a i : R) ^ (∑ j ∈ t, Finsupp.single j 1) i) =
        ∏ i ∈ t, (bitPoint a i : R) := by
      rw [← Finset.prod_subset (Finset.subset_univ t)]
      · refine Finset.prod_congr rfl fun i hi => ?_
        have : (∑ j ∈ t, Finsupp.single j 1) i = 1 := by
          simp [finsupp_sum_apply, Finsupp.single_apply, hi]
        rw [this, pow_one]
      · intro i _ hi
        have : (∑ j ∈ t, Finsupp.single j 1) i = 0 := by
          simp [finsupp_sum_apply, Finsupp.single_apply, hi]
        rw [this, pow_zero]
    rw [hprod]
    split_ifs with hsub
    · exact Finset.prod_eq_one fun i hi => by
        have hia : a i = true := (Finset.mem_filter.1 (hsub hi)).2
        simp [bitPoint, hia]
    · obtain ⟨i, hit, hif⟩ := Finset.not_subset.1 hsub
      have hia : a i = false := by
        have : a i ≠ true := fun ht => hif (Finset.mem_filter.2 ⟨Finset.mem_univ i, ht⟩)
        cases h : a i <;> simp_all
      exact Finset.prod_eq_zero hit (by simp [bitPoint, hia])
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  have hfilt : (powersetCard d (univ : Finset (Fin n))).filter
      (fun t => t ⊆ univ.filter (fun i => a i = true)) =
      powersetCard d (univ.filter (fun i => a i = true)) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h2, h1⟩ => ⟨h1, h2⟩⟩
  rw [hfilt, Finset.card_powersetCard, weight]

/-- Every multilinear symmetric polynomial in `n` variables is a linear combination of the
elementary symmetric polynomials `e₀, e₁, …, eₙ` (`paper.md:186`). -/
theorem multilinear_symmetric_eq_sum_esymm {n : ℕ} {R : Type*} [CommRing R]
    {f : MvPolynomial (Fin n) R} (hml : IsMultilinear f) (hsym : f.IsSymmetric) :
    ∃ c : Fin (n + 1) → R, f = ∑ d : Fin (n + 1), MvPolynomial.C (c d) * esymm (Fin n) R d.1 := by
  classical
  -- For each `d ≤ n`, pick the canonical subset `{0, …, d - 1}` and read its coefficient.
  let canon (d : Fin (n + 1)) : Finset (Fin n) := univ.filter (fun i : Fin n => i.1 < d.1)
  have hcard_canon (d : Fin (n + 1)) : (canon d).card = d.1 := by
    refine (Finset.card_bij (s := canon d) (t := (univ : Finset (Fin d.1)))
      (fun i hi => ⟨i.1, (Finset.mem_filter.1 hi).2⟩) (fun _ _ => mem_univ _)
      (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun j _ => ⟨⟨j.1, by omega⟩, Finset.mem_filter.2 ⟨mem_univ _, j.2⟩, rfl⟩)).trans
      (by simp)
  refine ⟨fun d => f.coeff (subsetDeg (canon d)), ?_⟩
  ext m
  by_cases hm1 : ∀ i, m i ≤ 1
  · set S := m.support
    have hm_eq : m = subsetDeg S := Finsupp.ext fun i => by
      simp only [subsetDeg_apply]
      by_cases hi : i ∈ S
      · have hpos := Finsupp.mem_support_iff.1 hi
        have hle := hm1 i
        simp only [hi, ↓reduceIte]; omega
      · simp only [hi, ↓reduceIte]
        exact Finsupp.notMem_support_iff.1 hi
    have hScard : S.card < n + 1 := Nat.lt_succ_of_le ((Finset.card_le_univ S).trans (by simp))
    -- Construct a permutation mapping `canon ⟨S.card, hScard⟩` onto `S`.
    have heq_card : (canon ⟨S.card, hScard⟩).card = S.card := hcard_canon ⟨S.card, hScard⟩
    let e₁ : {i : Fin n // i ∈ canon ⟨S.card, hScard⟩} ≃ {i : Fin n // i ∈ S} :=
      Fintype.equivOfCardEq (by simp [heq_card])
    let e₂ : {i : Fin n // i ∉ canon ⟨S.card, hScard⟩} ≃ {i : Fin n // i ∉ S} :=
      Fintype.equivOfCardEq (by
        simpa only [Fintype.card_subtype_compl, Fintype.card_coe] using
          congrArg (fun k => Fintype.card (Fin n) - k) heq_card)
    let π : Equiv.Perm (Fin n) :=
      (Equiv.sumCompl (· ∈ canon ⟨S.card, hScard⟩)).symm.trans
        ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ S)))
    have hπ_img : (canon ⟨S.card, hScard⟩).map π.toEmbedding = S := by
      ext j
      simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨i, hi, rfl⟩
        simp [π, hi]
      · intro hj
        refine ⟨(e₁.symm ⟨j, hj⟩).1, (e₁.symm ⟨j, hj⟩).2, ?_⟩
        simp [π, (e₁.symm ⟨j, hj⟩).2]
    have hmap_deg : (subsetDeg (canon ⟨S.card, hScard⟩)).mapDomain π = subsetDeg S := by
      have hmap : (subsetDeg (canon ⟨S.card, hScard⟩)).mapDomain π =
          subsetDeg ((canon ⟨S.card, hScard⟩).map π.toEmbedding) := by
        ext j
        rw [Finsupp.mapDomain_equiv_apply, subsetDeg_apply, subsetDeg_apply]
        simp
      rw [hmap, hπ_img]
    have hcoeff_sym : f.coeff (subsetDeg S) = f.coeff (subsetDeg (canon ⟨S.card, hScard⟩)) := by
      have h := congrArg (fun p : MvPolynomial (Fin n) R => p.coeff (subsetDeg S)) (hsym π)
      rw [← hmap_deg] at h
      rw [coeff_rename_mapDomain _ π.injective] at h
      rw [hmap_deg] at h
      exact h.symm
    rw [hm_eq, hcoeff_sym, coeff_sum]
    rw [Finset.sum_eq_single ⟨S.card, hScard⟩]
    · rw [coeff_C_mul, esymm_eq_sum_monomial, coeff_sum]
      rw [Finset.sum_eq_single S]
      · rw [coeff_monomial]; change _ = _ * if subsetDeg S = subsetDeg S then 1 else 0; simp
      · intro t _ htS
        rw [coeff_monomial, ite_eq_right_iff.2]
        intro hEq
        exfalso; apply htS; ext i
        have := congrArg (fun g : Fin n →₀ ℕ => g i) hEq
        simp only [subsetDeg_apply, finsupp_sum_apply, Finsupp.single_apply,
          Finset.sum_ite_eq'] at this
        by_cases h1 : i ∈ t <;> by_cases h2 : i ∈ S <;> simp_all
      · intro hnot
        exact absurd (Finset.mem_powersetCard.2 ⟨Finset.subset_univ S, rfl⟩) hnot
    · intro d _ hd
      rw [coeff_C_mul, esymm_eq_sum_monomial, coeff_sum, Finset.sum_eq_zero]
      · rw [mul_zero]
      · intro t ht
        rw [coeff_monomial, ite_eq_right_iff.2]
        intro hEq
        exfalso
        have htS : t = S := by
          ext i
          have := congrArg (fun g : Fin n →₀ ℕ => g i) hEq
          simp only [subsetDeg_apply, finsupp_sum_apply, Finsupp.single_apply,
            Finset.sum_ite_eq'] at this
          by_cases h1 : i ∈ t <;> by_cases h2 : i ∈ S <;> simp_all
        subst htS
        exact hd (Fin.ext (Finset.mem_powersetCard.1 ht).2.symm)
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  · push Not at hm1
    obtain ⟨i, hi⟩ := hm1
    have hf0 : f.coeff m = 0 := by
      by_contra hne
      have hle : m i ≤ f.degreeOf i :=
        (MvPolynomial.degreeOf_eq_sup i f) ▸
          Finset.le_sup (f := fun d : Fin n →₀ ℕ => d i) (mem_support_iff.2 hne)
      exact absurd (le_trans hle (hml i)) (not_le.2 hi)
    rw [hf0, coeff_sum, Finset.sum_eq_zero]
    intro d _
    rw [coeff_C_mul, esymm_eq_sum_monomial, coeff_sum, Finset.sum_eq_zero]
    · rw [mul_zero]
    · intro t _
      rw [coeff_monomial, ite_eq_right_iff.2]
      intro hEq
      exfalso
      have := congrArg (fun g : Fin n →₀ ℕ => g i) hEq
      simp only [finsupp_sum_apply, Finsupp.single_apply, Finset.sum_ite_eq'] at this
      by_cases h1 : i ∈ t <;> simp_all; omega

/-! ### Algebraic Computation Models (§1.3) -/

/-- The sparsity of a polynomial is the number of monomials in its support (`paper.md:120`). -/
@[expose, nolint defsWithUnderscore]
def sparsity {σ R : Type*} [CommSemiring R] (p : MvPolynomial σ R) : ℕ :=
  p.support.card

theorem sparsity_eq_card_support {σ R : Type*} [CommSemiring R] (p : MvPolynomial σ R) :
    sparsity p = p.support.card := rfl

/-- Substituting constants/variables into a polynomial cannot increase its sparsity when each
original variable maps to `0`, `1`, or a distinct variable (e.g. `ipsReciprocalPoly`). -/
theorem sparsity_ipsReciprocalPoly_le {n : ℕ} {R : Type*} [CommSemiring R]
    (C : MvPolynomial (Fin (n + 1 + n)) R) :
    sparsity (ipsReciprocalPoly C) ≤ sparsity C := by
  classical
  -- Map each monomial `d` of `C` to its restriction on `x`-variables if all `z`-exponents are `0`.
  let proj (d : Fin (n + 1 + n) →₀ ℕ) : Fin n →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm fun i : Fin n => d (xVar n 1 i)
  have hsub : (ipsReciprocalPoly C).support ⊆ C.support.image proj := by
    intro m hm
    rw [ipsReciprocalPoly, aeval_def, eval₂_eq'] at hm
    by_contra hnot
    apply mem_support_iff.1 hm
    rw [coeff_sum]
    refine Finset.sum_eq_zero fun d hd => ?_
    have hprod : (∏ v : Fin (n + 1 + n), ipsOneZeroSubst n R v ^ d v) =
        if ∀ i : Fin n, d (zVar n 1 i) = 0 then monomial (proj d) (1 : R) else 0 := by
      let e : Fin (n + 1 + n) ≃ (Fin n ⊕ Unit) ⊕ Fin n :=
        (finSumFinEquiv.symm.trans (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _))).trans
          (Equiv.sumCongr (Equiv.sumCongr (Equiv.refl _) finOneEquiv) (Equiv.refl _))
      rw [← Equiv.prod_comp e.symm]
      simp only [Fintype.prod_sum_type, Fintype.prod_unique]
      have hx : ∀ i : Fin n, e.symm (Sum.inl (Sum.inl i)) = xVar n 1 i := fun i => by
        ext; simp [e, xVar]
      have hy : e.symm (Sum.inl (Sum.inr ())) = yVar n 1 0 := by
        ext; simp [e, yVar]
      have hz : ∀ i : Fin n, e.symm (Sum.inr i) = zVar n 1 i := fun i => by
        ext; simp [e, zVar]
      simp only [hx, hy, hz, ipsOneZeroSubst_xVar, ipsOneZeroSubst_yVar, ipsOneZeroSubst_zVar,
        one_pow, mul_one]
      split_ifs with hzd
      · have h1 : (∏ i : Fin n, (0 : MvPolynomial (Fin n) R) ^ d (zVar n 1 i)) = 1 :=
          Finset.prod_eq_one fun i _ => by rw [hzd i, pow_zero]
        rw [h1, mul_one, monomial_eq, map_one, one_mul,
            Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
        rfl
      · push Not at hzd
        obtain ⟨i, hi⟩ := hzd
        have h0 : (∏ j : Fin n, (0 : MvPolynomial (Fin n) R) ^ d (zVar n 1 j)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi)
        rw [h0, mul_zero]
    rw [hprod]
    split_ifs
    · rw [algebraMap_eq, C_mul_monomial, mul_one, coeff_monomial, ite_eq_right_iff.2]
      intro hEq
      exact absurd (Finset.mem_image.2 ⟨d, hd, hEq⟩) hnot
    · simp
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- A polynomial `f` is computed by a fixed-order read-once oblivious algebraic branching program
(roABP) of width `w` in variable order `l` (`paper.md:122-125`). -/
@[expose, nolint defsWithUnderscore]
def IsFixedOrderROABP {F : Type*} [Field F] {n : ℕ}
    (l : List (Fin n)) (w : ℕ) (f : MvPolynomial (Fin n) F) : Prop :=
  l.Nodup ∧ ∃ (M : Fin n → Matrix (Fin w) (Fin w) F[X]) (s t : Fin w),
    f = roabpProd M l s t

/-- A polynomial `f` is computed by an roABP of width `w` in *some* variable order
(`paper.md:122-125`, Theorem 5). -/
@[expose, nolint defsWithUnderscore]
def IsOrderROABP {F : Type*} [Field F] {n : ℕ}
    (w : ℕ) (f : MvPolynomial (Fin n) F) : Prop :=
  ∃ l : List (Fin n), IsFixedOrderROABP l w f

/-- An unbounded-fan-in arithmetic formula (`SPFormula`) is a **multilinear formula** if every gate
(subformula) computes a multilinear polynomial (`paper.md:118`). -/
inductive IsMultilinearFormula {K : Type*} [CommSemiring K] {n : ℕ} : SPFormula K n → Prop
  | input (i : Fin n) : IsMultilinearFormula (.input i)
  | gate (op : SigmaPiOp K) (args : Fin op.arity → SPFormula K n)
      (hargs : ∀ j, IsMultilinearFormula (args j))
      (hml : IsMultilinear (SPFormula.polynomial (.gate op args))) :
      IsMultilinearFormula (.gate op args)

/-- Every multilinear formula computes a multilinear polynomial. -/
theorem IsMultilinearFormula.isMultilinear_polynomial {K : Type*} [CommSemiring K] {n : ℕ}
    {F : SPFormula K n} (hF : IsMultilinearFormula F) : IsMultilinear F.polynomial := by
  cases hF with
  | input i =>
    intro j
    rw [SPFormula.polynomial_input]
    rcases subsingleton_or_nontrivial K with _ | _
    · rw [Subsingleton.elim (X i) (0 : MvPolynomial (Fin n) K), degreeOf_zero]; omega
    · rw [degreeOf_X]; split_ifs <;> omega
  | gate _ _ _ hml => exact hml

/-- Substituting variables or constants `{0, 1}` (or arbitrary field constants) into a multilinear
formula preserves multilinearity when distinct surviving variables map injectively. -/
theorem IsMultilinearFormula.substConst_inj {K : Type*} [CommSemiring K] {n m : ℕ}
    {ρ : Fin n → Fin m ⊕ K}
    (hinj : ∀ i₁ i₂ j, ρ i₁ = Sum.inl j → ρ i₂ = Sum.inl j → i₁ = i₂)
    {F : SPFormula K n} (hF : IsMultilinearFormula F) :
    IsMultilinearFormula (SPFormula.substFormula (SPFormula.constInput ρ) F) := by
  classical
  -- Auxiliary lemma: `aeval (Sum.elim X C ∘ ρ)` preserves multilinearity under injectivity.
  have haeval : ∀ p : MvPolynomial (Fin n) K, IsMultilinear p →
      IsMultilinear (aeval (fun i => (ρ i).elim X C) p) := fun p hp j => by
    rw [MvPolynomial.degreeOf_eq_sup]
    refine Finset.sup_le fun d hd => ?_
    have hd_ne := mem_support_iff.1 hd
    rw [aeval_def, eval₂_eq', coeff_sum] at hd_ne
    obtain ⟨u, hu, hnz⟩ : ∃ u ∈ p.support,
        (MvPolynomial.C (p.coeff u) * ∏ i : Fin n, ((ρ i).elim X C) ^ u i).coeff d ≠ 0 := by
      by_contra h
      push Not at h
      exact hd_ne (Finset.sum_eq_zero fun u hu => by
        simpa only [algebraMap_eq] using h u hu)
    let u_img : Fin m →₀ ℕ :=
      ∑ i : Fin n, match ρ i with | Sum.inl k => Finsupp.single k (u i) | Sum.inr _ => 0
    let c_val : K :=
      ∏ i : Fin n, match ρ i with | Sum.inl _ => 1 | Sum.inr c => c ^ u i
    have hprod : (∏ i : Fin n, ((ρ i).elim (X (R := K)) C) ^ u i) = monomial u_img c_val := by
      have hterm : ∀ i : Fin n, ((ρ i).elim (X (R := K)) C) ^ u i =
          monomial (match ρ i with | Sum.inl k => Finsupp.single k (u i) | Sum.inr _ => 0)
            (match ρ i with | Sum.inl _ => (1 : K) | Sum.inr c => c ^ u i) := fun i => by
        cases hρi : ρ i with
        | inl k => simp [X_pow_eq_monomial]
        | inr c => rw [Sum.elim_inr, ← map_pow, ← MvPolynomial.monomial_zero']
      simp_rw [hterm]
      have hpm : ∀ (s : Finset (Fin n)) (e : Fin n → Fin m →₀ ℕ) (a : Fin n → K),
          ∏ i ∈ s, monomial (e i) (a i) = monomial (∑ i ∈ s, e i) (∏ i ∈ s, a i) := by
        intro s e a
        induction s using Finset.induction_on with
        | empty => simp [MvPolynomial.monomial_zero']
        | insert x s hx ih =>
          rw [Finset.prod_insert hx, Finset.sum_insert hx, Finset.prod_insert hx, ih,
            MvPolynomial.monomial_mul_monomial]
      exact hpm Finset.univ _ _
    rw [hprod, C_mul_monomial, coeff_monomial] at hnz
    split_ifs at hnz with hdeq
    · subst hdeq
      simp only [u_img, finsupp_sum_apply]
      by_cases hex : ∃ i₀ : Fin n, ρ i₀ = Sum.inl j
      · obtain ⟨i₀, hi₀⟩ := hex
        rw [Finset.sum_eq_single i₀]
        · simp only [hi₀, Finsupp.single_eq_same]
          exact le_trans ((MvPolynomial.degreeOf_eq_sup i₀ p) ▸
            Finset.le_sup (f := fun d : Fin n →₀ ℕ => d i₀) hu) (hp i₀)
        · intro i _ hne
          cases hρi : ρ i with
          | inl k =>
            have hkj : k ≠ j := fun h => hne (hinj i i₀ j (h ▸ hρi) hi₀)
            simp [hkj]
          | inr c => simp
        · intro h; exact absurd (Finset.mem_univ i₀) h
      · push Not at hex
        have h0 : ∑ i : Fin n,
            (match ρ i with | Sum.inl k => Finsupp.single k (u i) | Sum.inr _ => 0) j = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          cases hρi : ρ i with
          | inl k =>
            have hkj : k ≠ j := fun h => hex i (h ▸ hρi)
            simp [hkj]
          | inr c => simp
        omega
    · exact absurd rfl hnz
  induction hF with
  | input i =>
    simp only [SPFormula.substFormula, Formula.input_bind, SPFormula.constInput]
    cases hρi : ρ i with
    | inl j => exact .input j
    | inr c =>
      refine .gate (.const c) Fin.elim0 (fun j => Fin.elim0 j) ?_
      intro j
      change (MvPolynomial.C c : MvPolynomial (Fin m) K).degreeOf j ≤ 1
      rw [degreeOf_C]; omega
  | gate op args _ hml ih =>
    simp only [SPFormula.substFormula, Formula.gate_bind]
    refine .gate op _ ih ?_
    change IsMultilinear
      (SPFormula.substFormula (SPFormula.constInput ρ) (.gate op args)).polynomial
    rw [SPFormula.polynomial_substFormula]
    have hfun : (fun i => (SPFormula.constInput ρ i).polynomial) = fun i => (ρ i).elim X C := by
      funext i; exact SPFormula.polynomial_constInput ρ i
    rw [hfun]
    exact haeval _ hml

/-! ### Finite Field Extensions -/

/-- For every prime `p` and `k ≥ 1`, there exist finite fields `F ⊆ F'` with `|F| = p^k` and
`|F'| = p^(2k)`, equipped with an `Algebra F F'` structure. -/
theorem exists_finiteField_extension (p : ℕ) [Fact p.Prime] {k : ℕ} (hk : 1 ≤ k) :
    ∃ (F F' : Type) (_ : Field F) (_ : Field F') (_ : Fintype F) (_ : Fintype F')
      (_ : Algebra F F'), Fintype.card F = p ^ k ∧ Fintype.card F' = p ^ (2 * k) := by
  have hk0 : k ≠ 0 := by omega
  have h2k0 : 2 * k ≠ 0 := by omega
  have hdvd : Module.finrank (ZMod p) (GaloisField p k) ∣
      Module.finrank (ZMod p) (GaloisField p (2 * k)) := by
    rw [GaloisField.finrank p hk0, GaloisField.finrank p h2k0]
    exact dvd_mul_left k 2
  obtain ⟨φ⟩ := FiniteField.nonempty_algHom_of_finrank_dvd hdvd
  let instAlg : Algebra (GaloisField p k) (GaloisField p (2 * k)) := φ.toRingHom.toAlgebra
  let instFin1 : Fintype (GaloisField p k) := Fintype.ofFinite (GaloisField p k)
  let instFin2 : Fintype (GaloisField p (2 * k)) := Fintype.ofFinite (GaloisField p (2 * k))
  refine ⟨GaloisField p k, GaloisField p (2 * k), inferInstance, inferInstance,
    instFin1, instFin2, instAlg, ?_, ?_⟩
  · rw [← Nat.card_eq_fintype_card, GaloisField.card p k hk0]
  · rw [← Nat.card_eq_fintype_card, GaloisField.card p (2 * k) h2k0]

/-- In any strict extension of finite fields `|F| < |F'|`, there exists an element `β ∈ F' \ F`. -/
theorem exists_notMem_range_of_card_lt {F F' : Type*} [Field F] [Field F'] [Fintype F] [Fintype F']
    [Algebra F F'] (hlt : Fintype.card F < Fintype.card F') :
    ∃ β : F', β ∉ Set.range (algebraMap F F') := by
  classical
  by_contra hall
  push Not at hall
  have hsurj : Function.Surjective (algebraMap F F') := hall
  have hle : Fintype.card F' ≤ Fintype.card F := Fintype.card_le_of_surjective _ hsurj
  omega

/-! ### Preliminaries: Ben-Or, Schwartz–Zippel, and Hilbert's Nullstellensatz (§1.6) -/

/-- **Theorem 12 (Ben-Or's identity, `paper.md:251-255`)**: for any `n + 1` distinct elements
`γ₀, …, γₙ ∈ F` and every `k : ℕ`, there exist coefficients `c : Fin (n + 1) → F` such that
`eₖ(x₁, …, xₙ) = ∑ᵢ cᵢ ∏ⱼ (1 + γᵢ xⱼ)`. -/
theorem theorem_12_benOr_identity {F : Type*} [Field F] {n : ℕ}
    (γ : Fin (n + 1) → F) (hγ : Function.Injective γ) (k : ℕ) :
    ∃ c : Fin (n + 1) → F,
      esymm (Fin n) F k =
        ∑ i : Fin (n + 1), MvPolynomial.C (c i) *
          ∏ j : Fin n, (1 + MvPolynomial.C (γ i) * X j) := by
  classical
  -- Consider `Q(T) = ∏ j : Fin n, (1 + X j * T)` in `(MvPolynomial (Fin n) F)[T]`.
  let Q : (MvPolynomial (Fin n) F)[X] :=
    ∏ j : Fin n, (Polynomial.C (X j : MvPolynomial (Fin n) F) * Polynomial.X + 1)
  -- `Q.natDegree ≤ n < n + 1`.
  have hdeg : Q.natDegree < (univ : Finset (Fin (n + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    have hle : Q.natDegree ≤ n := by
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      have hsum_le : ∑ j : Fin n,
          (Polynomial.C (X j : MvPolynomial (Fin n) F) * Polynomial.X + 1).natDegree ≤
          ∑ _j : Fin n, 1 :=
        Finset.sum_le_sum fun j _ => by
          refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
          exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
      exact hsum_le.trans_eq (by simp)
    omega
  -- The `k`-th coefficient of `Q` is `esymm (Fin n) F k`.
  have hcoeff : Q.coeff k = esymm (Fin n) F k := by
    have hQ : Q = ∑ t ∈ (univ : Finset (Fin n)).powerset,
        Polynomial.C (∏ j ∈ t, (X j : MvPolynomial (Fin n) F)) * Polynomial.X ^ t.card := by
      simp only [Q, Finset.prod_add]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, map_prod, Finset.prod_const]
    have hsum_coeff :
        (∑ t ∈ (univ : Finset (Fin n)).powerset,
          Polynomial.C (∏ j ∈ t, (X j : MvPolynomial (Fin n) F)) * Polynomial.X ^ t.card).coeff k =
        ∑ t ∈ (univ : Finset (Fin n)).powerset,
          (Polynomial.C (∏ j ∈ t,
            (X j : MvPolynomial (Fin n) F)) * Polynomial.X ^ t.card).coeff k :=
      map_sum (Polynomial.lcoeff (MvPolynomial (Fin n) F) k) _ _
    rw [hQ, hsum_coeff]
    have hterm : ∀ t ∈ (univ : Finset (Fin n)).powerset,
        (Polynomial.C (∏ j ∈ t, (X j : MvPolynomial (Fin n) F)) * Polynomial.X ^ t.card).coeff k =
          if t.card = k then ∏ j ∈ t, X j else 0 := fun t _ => by
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases h : t.card = k
      · simp [h]
      · simp [h, Ne.symm h]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    have hfilt : ((univ : Finset (Fin n)).powerset).filter (fun t => t.card = k) =
        powersetCard k univ := by
      ext t; simp [Finset.mem_powersetCard]
    rw [hfilt, esymm_eq_sum_monomial]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    rw [← Finset.prod_subset (Finset.subset_univ t)]
    · refine Finset.prod_congr rfl fun j hj => ?_
      have : (∑ i ∈ t, Finsupp.single i 1) j = 1 := by
        simp [finsupp_sum_apply, Finsupp.single_apply, hj]
      rw [this, pow_one]
    · intro j _ hj
      have : (∑ i ∈ t, Finsupp.single i 1) j = 0 := by
        simp [finsupp_sum_apply, Finsupp.single_apply, hj]
      rw [this, pow_zero]
  -- Evaluate `Q` at `C (γ i)`.
  have heval : ∀ i : Fin (n + 1),
      Q.eval (algebraMap F (MvPolynomial (Fin n) F) (γ i)) =
        ∏ j : Fin n, (1 + MvPolynomial.C (γ i) * X j) := fun i => by
    simp only [Q, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_one,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, algebraMap_eq]
    refine Finset.prod_congr rfl fun j _ => by ring
  -- Apply `Lagrange.coeff_eq_sum_coeff_basis_smul_eval`.
  have hlag := Lagrange.coeff_eq_sum_coeff_basis_smul_eval
    (K := F) (R := MvPolynomial (Fin n) F) (s := univ) (v := γ) hγ.injOn hdeg k
  rw [hcoeff] at hlag
  refine ⟨fun i => (Lagrange.basis univ γ i).coeff k, ?_⟩
  rw [hlag]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [heval i, Algebra.smul_def, algebraMap_eq]

/-- **Theorem 12 (Ben-Or's ΣΠΣ formula, `paper.md:251-255`)**: when `|F| > n`, every elementary
symmetric polynomial `eₖ(x₁, …, xₙ)` has a depth-4 (product-depth `≤ 1`, ΣΠΣ with constant leaf
gates) `SPFormula` of size `O(n²)`. -/
theorem theorem_12_benOr_formula {F : Type*} [Field F] {n : ℕ}
    (γ : Fin (n + 1) → F) (hγ : Function.Injective γ) (k : ℕ) :
    ∃ Φ : SPFormula F n,
      Φ.polynomial = esymm (Fin n) F k ∧
      Φ.productDepth ≤ 1 ∧
      Φ.depth ≤ 4 ∧
      Φ.nodeCount ≤ (n + 1) * (3 * n + 1) + 1 := by
  obtain ⟨c, hc⟩ := theorem_12_benOr_identity γ hγ k
  let aff (i : Fin (n + 1)) (j : Fin n) : SPFormula F n :=
    SPFormula.affineInput id (fun _ => γ i) (fun _ => 1) j
  let prodF (i : Fin (n + 1)) : SPFormula F n := SPFormula.mul (aff i)
  let Φ : SPFormula F n := SPFormula.add c prodF
  refine ⟨Φ, ?_, ?_, ?_, ?_⟩
  · rw [hc]
    simp only [Φ, prodF, aff, SPFormula.polynomial_add, SPFormula.polynomial_mul,
      SPFormula.polynomial_affineInput, id_eq, map_one]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun j _ => add_comm _ _
  · simp only [Φ, prodF, aff, SPFormula.productDepth_add, SPFormula.productDepth_mul,
      SPFormula.productDepth_affineInput]
    refine Finset.sup_le fun i _ => ?_
    have : (Finset.univ.sup fun _ : Fin n => (0 : ℕ)) = 0 := by simp
    omega
  · have haff : ∀ i j, (aff i j).depth ≤ 2 := fun i j => by
      simp only [aff, SPFormula.affineInput, SPFormula.add, Formula.depth_gate, id_eq]
      exact Nat.succ_le_succ (Finset.sup_le fun t _ => by
        fin_cases t
        · simp [Formula.depth_input]
        · simp [SPFormula.const, Formula.depth_gate])
    have hprod : ∀ i, (prodF i).depth ≤ 3 := fun i => by
      simp only [prodF, SPFormula.mul, Formula.depth_gate]
      exact Nat.succ_le_succ (Finset.sup_le fun j _ => haff i j)
    simp only [Φ, SPFormula.add, Formula.depth_gate]
    exact Nat.succ_le_succ (Finset.sup_le fun i _ => hprod i)
  · simp only [Φ, prodF, aff, Formula.nodeCount_gate, SPFormula.nodeCount_affineInput,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact le_of_eq (by ring)

/-- **Theorem 13 (Polynomial Identity Lemma / Schwartz–Zippel, `paper.md:257-261`)**:
for any nonzero polynomial `f` of degree at most `d` over a field `F` and finite set `S ⊆ F`,
`Pr_{a ~ S^n}[f(a) = 0] ≤ d / |S|`. -/
theorem theorem_13_polynomial_identity_lemma {F σ : Type*} [Field F] [DecidableEq F]
    [Fintype σ] [DecidableEq σ] {f : MvPolynomial σ F} (hf : f ≠ 0) {d : ℕ}
    (hd : f.totalDegree ≤ d) (S : Finset F) :
    (#{a ∈ Fintype.piFinset fun _ : σ => S | MvPolynomial.eval a f = 0} : ℚ≥0) /
        (#S ^ Fintype.card σ : ℚ≥0) ≤
      (d : ℚ≥0) / (#S : ℚ≥0) := by
  refine (MvPolynomial.schwartz_zippel_totalDegree_fintype hf S).trans ?_
  gcongr

/-- **Theorem 15 (Hilbert's Nullstellensatz over the base field, `paper.md:280-286`)**:
if `f₁, …, fₘ ∈ F[x₁, …, xₙ]` have no common zero over the algebraic closure `AlgebraicClosure F`,
then there exist polynomials `A₁, …, Aₘ ∈ F[x₁, …, xₙ]` with `∑ᵢ Aᵢ fᵢ = 1`. -/
theorem theorem_15_hilbert_nullstellensatz {F : Type*} [Field F] {n m : ℕ}
    (f : Fin m → MvPolynomial (Fin n) F)
    (hno : ∀ a : Fin n → AlgebraicClosure F, ∃ i : Fin m, aeval a (f i) ≠ 0) :
    ∃ A : Fin m → MvPolynomial (Fin n) F, ∑ i : Fin m, A i * f i = 1 := by
  let I : Ideal (MvPolynomial (Fin n) F) := Ideal.span (Set.range f)
  have hzero : MvPolynomial.zeroLocus (AlgebraicClosure F) I = ∅ := by
    ext a
    simp only [Set.mem_empty_iff_false, iff_false]
    intro ha
    obtain ⟨i, hi⟩ := hno a
    exact hi ((MvPolynomial.mem_zeroLocus_iff.1 ha) (f i) (Ideal.subset_span ⟨i, rfl⟩))
  have hrad : I.radical = ⊤ := by
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := AlgebraicClosure F) I,
      hzero, MvPolynomial.vanishingIdeal_empty]
  have h1mem : (1 : MvPolynomial (Fin n) F) ∈ I := by
    have h1rad : (1 : MvPolynomial (Fin n) F) ∈ I.radical := hrad ▸ Submodule.mem_top
    obtain ⟨r, hr⟩ := h1rad
    simpa only [one_pow] using hr
  rw [Ideal.mem_span_range_iff_exists_fun] at h1mem
  obtain ⟨A, hA⟩ := h1mem
  exact ⟨A, by simpa only [smul_eq_mul] using hA⟩

end Papers.lipics_icalp_2025_22
