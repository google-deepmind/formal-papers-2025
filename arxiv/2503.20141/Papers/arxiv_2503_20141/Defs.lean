module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miriam Manoel, Leandro Nery, "On affine
   homogeneous polynomial centrosymmetric matrices", arXiv:2503.20141v1,
   https://arxiv.org/abs/2503.20141. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.QuadraticAlgebra.SplitComplex
public import PaperLib.LinearAlgebra.Matrix.Centrosymmetric
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

/-!
# DNA Matrices and Linear Plane Actions on Homogeneous Polynomials

This module defines the affine homogeneous polynomial matrices (`dnaMatrix`) of order `n + 1`
introduced by Manoel and Nery (`arXiv:2503.20141v1`), together with the standard linear action
`linAction2x2` of a `2 × 2` matrix `hyperbolicRot α β` on bivariate polynomials
`MvPolynomial (Fin 2) R`, the homogeneous polynomial parameterization `homogPolyOfVec`, and the
Lorentz rotation specialization `lorentzRotReal θ`.

## Main declarations

* `Papers.arxiv_2503_20141.zBinom`: integer-lower-index binomial coefficient vanishing when the
  lower index is negative or exceeds the upper index.
* `Papers.arxiv_2503_20141.dnaFirstSum`, `Papers.arxiv_2503_20141.dnaSecondSum`,
  `Papers.arxiv_2503_20141.dnaMatrix`: the homogeneous degree-`n` sum, the alternating binomial
  diagonal correction sum, and the `(n + 1) × (n + 1)` DNA matrix `A_n(α, β)`.
* `Papers.arxiv_2503_20141.hyperbolicRot`, `Papers.arxiv_2503_20141.lorentzRotReal`: the
  `2 × 2` hyperbolic-type matrix `[[α, β], [β, α]]` and real Lorentz boost `R_θ`.
* `Papers.arxiv_2503_20141.linAction2x2`: the `R`-algebra endomorphism of `MvPolynomial (Fin 2) R`
  induced by `(x, y) ↦ (α x + β y, β x + α y)`.
* `Papers.arxiv_2503_20141.homogPolyOfVec`: the `R`-linear bijection from `Fin (n + 1) → R` to
  homogeneous polynomials of degree `n` in `MvPolynomial (Fin 2) R`.

## Source correspondence

Corresponds to `centrosymetric_matrices.tex` (`arXiv:2503.20141v1`):
* Section 1, Definition 1.1, Eq. (3):
  `zBinom`, `dnaFirstSum`, `dnaSecondSum`, `dnaMatrix`.
* Section 1, Eq. (2), Section 2, Eq. (4):
  `hyperbolicRot`, `linAction2x2`, `homogPolyOfVec`.
* Section 4: `lorentzRotReal`.
-/

public section

namespace Papers.arxiv_2503_20141

open MvPolynomial

/-! ### 1. Integer-index binomial convention -/

section ZBinom

/-- Binomial coefficient `\binom{p}{q}` for `p : ℕ` and `q : ℤ`, equal to `0` whenever `q < 0`
or `(p : ℤ) < q`. -/
@[nolint defsWithUnderscore]
def zBinom (p : ℕ) (q : ℤ) : ℕ :=
  if 0 ≤ q then p.choose q.toNat else 0

/-- Definitional expansion of `zBinom`. -/
theorem zBinom_def (p : ℕ) (q : ℤ) :
    zBinom p q = if 0 ≤ q then p.choose q.toNat else 0 := by
  unfold zBinom; rfl

/-- On natural numbers `k : ℕ`, `zBinom p k` coincides with `Nat.choose p k`. -/
@[simp]
theorem zBinom_natCast (p k : ℕ) : zBinom p (k : ℤ) = p.choose k := by
  simp [zBinom]

/-- When `q < 0`, `zBinom p q = 0`. -/
@[simp]
theorem zBinom_of_neg (p : ℕ) {q : ℤ} (hq : q < 0) : zBinom p q = 0 := by
  simp [zBinom, not_le.mpr hq]

/-- When `(p : ℤ) < q`, `zBinom p q = 0`. -/
@[simp]
theorem zBinom_of_gt {p : ℕ} {q : ℤ} (hq : (p : ℤ) < q) : zBinom p q = 0 := by
  by_cases h0 : 0 ≤ q
  · simp only [zBinom, h0, ↓reduceIte]
    exact Nat.choose_eq_zero_of_lt (by omega)
  · simp [zBinom, h0]

/-- `zBinom p 0 = 1`. -/
@[simp]
theorem zBinom_zero (p : ℕ) : zBinom p 0 = 1 := by
  simp [zBinom]

/-- `zBinom p p = 1`. -/
theorem zBinom_self (p : ℕ) : zBinom p (p : ℤ) = 1 := by
  simp [zBinom]

/-- Pascal / Stifel identity for `zBinom` at positive upper index `p + 1`. -/
theorem zBinom_succ_succ (p : ℕ) (q : ℤ) :
    zBinom (p + 1) q = zBinom p (q - 1) + zBinom p q := by
  rcases lt_trichotomy q 0 with hq | rfl | hq
  · have hq1 : q - 1 < 0 := by omega
    simp [hq, hq1]
  · simp
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, q = (k + 1 : ℕ) := ⟨(q - 1).toNat, by omega⟩
    have hsub : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by omega
    rw [zBinom_natCast, hsub, zBinom_natCast, zBinom_natCast, Nat.choose_succ_succ, Nat.add_comm]

end ZBinom

/-! ### 2. DNA matrix entries and matrix constructor -/

section DNAMatrix

variable {R : Type*} [CommRing R]

/-- The homogeneous degree-`n` polynomial sum in entry `(i, j)` (0-indexed) of the `(n + 1)`-order
DNA matrix with parameters `α, β : R`:
`\sum_{s=0}^{j} \binom{j}{s} \binom{n-j}{i-j+s} \alpha^{n-(i-j+2s)} \beta^{i-j+2s}`. -/
@[nolint defsWithUnderscore]
def dnaFirstSum (n : ℕ) (α β : R) (i j : Fin (n + 1)) : R :=
  ∑ s ∈ Finset.range (j.1 + 1),
    (j.1.choose s : R) * (zBinom (n - j.1) ((i.1 : ℤ) - j.1 + s) : R) *
      α ^ ((n : ℤ) - ((i.1 : ℤ) - j.1 + 2 * s)).toNat *
      β ^ (((i.1 : ℤ) - j.1 + 2 * s)).toNat

/-- Definitional expansion of `dnaFirstSum`. -/
theorem dnaFirstSum_def (n : ℕ) (α β : R) (i j : Fin (n + 1)) :
    dnaFirstSum n α β i j =
      ∑ s ∈ Finset.range (j.1 + 1),
        (j.1.choose s : R) * (zBinom (n - j.1) ((i.1 : ℤ) - j.1 + s) : R) *
          α ^ ((n : ℤ) - ((i.1 : ℤ) - j.1 + 2 * s)).toNat *
          β ^ (((i.1 : ℤ) - j.1 + 2 * s)).toNat := by
  unfold dnaFirstSum; rfl

/-- The alternating binomial correction sum in entry `(i, j)` (0-indexed) of the `(n + 1)`-order
DNA matrix:
`\sum_{r=0}^{j} (-1)^{r+1} \binom{j+1-r}{i+1} \binom{j+1}{r}`. -/
@[nolint defsWithUnderscore]
def dnaSecondSum (n : ℕ) (i j : Fin (n + 1)) : R :=
  ∑ r ∈ Finset.range (j.1 + 1),
    (-1 : R) ^ (r + 1) * ((j.1 + 1 - r).choose (i.1 + 1) : R) * ((j.1 + 1).choose r : R)

/-- Definitional expansion of `dnaSecondSum`. -/
theorem dnaSecondSum_def (n : ℕ) (i j : Fin (n + 1)) :
    dnaSecondSum (R := R) n i j =
      ∑ r ∈ Finset.range (j.1 + 1),
        (-1 : R) ^ (r + 1) * ((j.1 + 1 - r).choose (i.1 + 1) : R) *
          ((j.1 + 1).choose r : R) := by
  unfold dnaSecondSum; rfl

/-- The `(n + 1) × (n + 1)` DNA matrix `A_n(α, β)` over a commutative ring `R`
(Definition 1.1, Eq. (3) of Manoel–Nery). -/
@[nolint defsWithUnderscore]
def dnaMatrix (n : ℕ) (α β : R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i j ↦ dnaFirstSum n α β i j + dnaSecondSum n i j

/-- Definitional expansion of `dnaMatrix`. -/
theorem dnaMatrix_def (n : ℕ) (α β : R) :
    dnaMatrix n α β = Matrix.of fun i j ↦ dnaFirstSum n α β i j + dnaSecondSum n i j := by
  unfold dnaMatrix; rfl

/-- Entrywise evaluation of `dnaMatrix`. -/
@[simp]
theorem dnaMatrix_apply (n : ℕ) (α β : R) (i j : Fin (n + 1)) :
    dnaMatrix n α β i j = dnaFirstSum n α β i j + dnaSecondSum n i j := by
  unfold dnaMatrix; rfl

/-- Simplified range-filtered formula for `dnaFirstSum` where all exponents are exact `ℕ`
differences without truncation. -/
theorem dnaFirstSum_eq_sum_filter (n : ℕ) (α β : R) (i j : Fin (n + 1)) :
    dnaFirstSum n α β i j =
      ∑ s ∈ (Finset.range (j.1 + 1)).filter (fun s ↦ j.1 ≤ i.1 + s ∧ i.1 + s ≤ n),
        (j.1.choose s : R) * ((n - j.1).choose (i.1 + s - j.1) : R) *
          α ^ (n - (i.1 + s - j.1 + s)) * β ^ (i.1 + s - j.1 + s) := by
  unfold dnaFirstSum
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun s ↦ j.1 ≤ i.1 + s ∧ i.1 + s ≤ n)]
  have hzero :
      ∑ s ∈ (Finset.range (j.1 + 1)).filter (fun s ↦ ¬(j.1 ≤ i.1 + s ∧ i.1 + s ≤ n)),
        (j.1.choose s : R) * (zBinom (n - j.1) ((i.1 : ℤ) - j.1 + s) : R) *
          α ^ ((n : ℤ) - ((i.1 : ℤ) - j.1 + 2 * s)).toNat *
          β ^ (((i.1 : ℤ) - j.1 + 2 * s)).toNat = 0 := by
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_range, not_and_or, not_le] at hs
    rcases hs.2 with hlt | hgt
    · have hneg : (i.1 : ℤ) - j.1 + s < 0 := by omega
      simp [zBinom_of_neg _ hneg]
    · have hbig : ((n - j.1 : ℕ) : ℤ) < (i.1 : ℤ) - j.1 + s := by omega
      simp [zBinom_of_gt hbig]
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_range] at hs
  obtain ⟨_, hlo, hhi⟩ := hs
  have h1 : (i.1 : ℤ) - j.1 + s = ((i.1 + s - j.1 : ℕ) : ℤ) := by omega
  have h2 : ((i.1 : ℤ) - j.1 + 2 * s).toNat = i.1 + s - j.1 + s := by omega
  have h3 : ((n : ℤ) - ((i.1 : ℤ) - j.1 + 2 * s)).toNat = n - (i.1 + s - j.1 + s) := by omega
  rw [h1, zBinom_natCast, h2, h3]

/-- Mapping a ring homomorphism across `dnaMatrix` commutes with parameter specialization. -/
theorem dnaMatrix_map {S : Type*} [CommRing S] (f : R →+* S) (n : ℕ) (α β : R) :
    (dnaMatrix n α β).map f = dnaMatrix n (f α) (f β) := by
  ext i j
  simp only [Matrix.map_apply, dnaMatrix_apply, map_add, dnaFirstSum, dnaSecondSum,
    map_sum, map_mul, map_pow, map_natCast, map_neg, map_one]

end DNAMatrix

/-! ### 3. Two-variable linear plane action and homogeneous polynomials -/

section HyperbolicRot

/-- The `2 × 2` symmetric hyperbolic-type matrix `\begin{pmatrix} α & β \\ β & α \end{pmatrix}`. -/
@[nolint defsWithUnderscore]
def hyperbolicRot {R : Type*} (α β : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ if i = j then α else β

/-- Entrywise evaluation of `hyperbolicRot`. -/
@[simp]
theorem hyperbolicRot_apply {R : Type*} (α β : R) (i j : Fin 2) :
    hyperbolicRot α β i j = if i = j then α else β := by
  unfold hyperbolicRot; rfl

/-- The real hyperbolic (Lorentz) rotation `R_θ` on `\mathbb{R}^{1+1}` for rapidity `θ : ℝ`. -/
@[nolint defsWithUnderscore]
noncomputable def lorentzRotReal (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  hyperbolicRot (Real.cosh θ) (Real.sinh θ)

/-- Definitional expansion of `lorentzRotReal`. -/
theorem lorentzRotReal_def (θ : ℝ) :
    lorentzRotReal θ = hyperbolicRot (Real.cosh θ) (Real.sinh θ) := by
  unfold lorentzRotReal; rfl

end HyperbolicRot

section PlaneAction

variable {R : Type*} [CommRing R]

/-- Multiplication law for `hyperbolicRot`. -/
theorem hyperbolicRot_mul (α₁ β₁ α₂ β₂ : R) :
    hyperbolicRot α₁ β₁ * hyperbolicRot α₂ β₂ =
      hyperbolicRot (α₁ * α₂ + β₁ * β₂) (α₁ * β₂ + β₁ * α₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Determinant of `hyperbolicRot α β` is `α ^ 2 - β ^ 2`. -/
@[simp]
theorem hyperbolicRot_det (α β : R) :
    (hyperbolicRot α β).det = α ^ 2 - β ^ 2 := by
  simp [Matrix.det_fin_two, sq]

/-- `lorentzRotReal θ` has determinant `1` for every `θ : ℝ`. -/
@[simp]
theorem lorentzRotReal_det (θ : ℝ) : (lorentzRotReal θ).det = 1 := by
  simp [lorentzRotReal_def, Real.cosh_sq_sub_sinh_sq]

/-- The `R`-algebra endomorphism of `MvPolynomial (Fin 2) R` induced by the linear change of
coordinates `(x, y) ↦ (α x + β y, β x + α y)`. -/
@[nolint defsWithUnderscore]
noncomputable def linAction2x2 (α β : R) : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R :=
  aeval ![C α * X 0 + C β * X 1, C β * X 0 + C α * X 1]

/-- Action of `linAction2x2 α β` on the first variable `X 0`. -/
@[simp]
theorem linAction2x2_X_zero (α β : R) :
    linAction2x2 α β (X 0) = C α * X 0 + C β * X 1 := by
  simp [linAction2x2]

/-- Action of `linAction2x2 α β` on the second variable `X 1`. -/
@[simp]
theorem linAction2x2_X_one (α β : R) :
    linAction2x2 α β (X 1) = C β * X 0 + C α * X 1 := by
  simp [linAction2x2]

/-- Composition of two `linAction2x2` endomorphisms corresponds to `hyperbolicRot`
multiplication. -/
theorem linAction2x2_comp (α₁ β₁ α₂ β₂ : R) :
    (linAction2x2 α₁ β₁).comp (linAction2x2 α₂ β₂) =
      linAction2x2 (α₁ * α₂ + β₁ * β₂) (α₁ * β₂ + β₁ * α₂) := by
  refine MvPolynomial.algHom_ext fun i ↦ ?_
  fin_cases i
  · simp [linAction2x2_X_zero, linAction2x2_X_one]
    ring
  · simp [linAction2x2_X_zero, linAction2x2_X_one]
    ring

/-- The homogeneous polynomial of degree `n` in `MvPolynomial (Fin 2) R` with coefficient vector
`c : Fin (n + 1) → R` in the ordered monomial basis `X 0 ^ (n - j) * X 1 ^ j`:
`f_n(x, y) = \sum_{j=0}^n c_j x^{n-j} y^j`. -/
@[nolint defsWithUnderscore]
noncomputable def homogPolyOfVec (n : ℕ) (c : Fin (n + 1) → R) : MvPolynomial (Fin 2) R :=
  ∑ j : Fin (n + 1), C (c j) * X 0 ^ (n - j.1) * X 1 ^ j.1

/-- Definitional expansion of `homogPolyOfVec`. -/
theorem homogPolyOfVec_def (n : ℕ) (c : Fin (n + 1) → R) :
    homogPolyOfVec n c = ∑ j : Fin (n + 1), C (c j) * X 0 ^ (n - j.1) * X 1 ^ j.1 := by
  unfold homogPolyOfVec; rfl

/-- Every polynomial `homogPolyOfVec n c` is homogeneous of total degree `n`. -/
theorem homogPolyOfVec_isHomogeneous (n : ℕ) (c : Fin (n + 1) → R) :
    (homogPolyOfVec n c).IsHomogeneous n := by
  unfold homogPolyOfVec
  refine IsHomogeneous.sum _ _ n fun j _ ↦ ?_
  have h1 := (isHomogeneous_C (Fin 2) (c j)).mul ((isHomogeneous_X R (0 : Fin 2)).pow (n - j.1))
  have h2 := h1.mul ((isHomogeneous_X R (1 : Fin 2)).pow j.1)
  have hdeg : 0 + 1 * (n - j.1) + 1 * j.1 = n := by omega
  rwa [hdeg] at h2

/-- The bivariate exponent `x^a y^b` as a finitely supported function `Fin 2 →₀ ℕ`. -/
@[nolint defsWithUnderscore]
noncomputable def bivarDeg (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b

/-- Definitional expansion of `bivarDeg`. -/
theorem bivarDeg_def (a b : ℕ) :
    bivarDeg a b = Finsupp.single 0 a + Finsupp.single 1 b := by
  unfold bivarDeg; rfl

/-- Injectivity of `bivarDeg`. -/
theorem bivarDeg_injective {a₁ b₁ a₂ b₂ : ℕ} (h : bivarDeg a₁ b₁ = bivarDeg a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have h0 := DFunLike.congr_fun h 0
  have h1 := DFunLike.congr_fun h 1
  simp only [bivarDeg, Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_apply,
    show (1 : Fin 2) ≠ 0 by decide, show (0 : Fin 2) ≠ 1 by decide,
    ↓reduceIte, add_zero, zero_add] at h0 h1
  exact ⟨h0, h1⟩

/-- Extracting the coefficient of `X 0 ^ (n - i) * X 1 ^ i` from `homogPolyOfVec n c` recovers
`c i`. -/
@[simp]
theorem homogPolyOfVec_coeff (n : ℕ) (c : Fin (n + 1) → R) (i : Fin (n + 1)) :
    (homogPolyOfVec n c).coeff (bivarDeg (n - i.1) i.1) = c i := by
  unfold homogPolyOfVec bivarDeg
  rw [coeff_sum, Finset.sum_eq_single i]
  · have hmon :
        (X (0 : Fin 2) ^ (n - i.1) * X 1 ^ i.1 : MvPolynomial (Fin 2) R) =
          monomial (Finsupp.single 0 (n - i.1) + Finsupp.single 1 i.1) 1 := by
      rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
    rw [mul_assoc, hmon, coeff_C_mul, coeff_monomial]
    simp only [↓reduceIte, mul_one]
  · intro j _ hji
    have hmon :
        (X (0 : Fin 2) ^ (n - j.1) * X 1 ^ j.1 : MvPolynomial (Fin 2) R) =
          monomial (Finsupp.single 0 (n - j.1) + Finsupp.single 1 j.1) 1 := by
      rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
    rw [mul_assoc, hmon, coeff_C_mul, coeff_monomial]
    have hne : Finsupp.single (0 : Fin 2) (n - j.1) + Finsupp.single 1 j.1 ≠
        Finsupp.single 0 (n - i.1) + Finsupp.single 1 i.1 := by
      intro heq
      exact hji (Fin.ext (bivarDeg_injective heq).2)
    simp only [hne, ↓reduceIte, mul_zero]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- `homogPolyOfVec n` is injective. -/
theorem homogPolyOfVec_injective (n : ℕ) :
    Function.Injective (homogPolyOfVec (R := R) n) := by
  intro c₁ c₂ h
  ext i
  have hcoeff := congrArg
    (fun p : MvPolynomial (Fin 2) R ↦ p.coeff (bivarDeg (n - i.1) i.1)) h
  simpa only [homogPolyOfVec_coeff] using hcoeff

/-- `homogPolyOfVec n` is linear in the coefficient vector `c`. -/
theorem homogPolyOfVec_add (n : ℕ) (c₁ c₂ : Fin (n + 1) → R) :
    homogPolyOfVec n (c₁ + c₂) = homogPolyOfVec n c₁ + homogPolyOfVec n c₂ := by
  simp [homogPolyOfVec, map_add, add_mul, Finset.sum_add_distrib]

/-- `homogPolyOfVec n` commutes with scalar multiplication. -/
theorem homogPolyOfVec_smul (n : ℕ) (a : R) (c : Fin (n + 1) → R) :
    homogPolyOfVec n (a • c) = C a * homogPolyOfVec n c := by
  simp [homogPolyOfVec, map_mul, mul_assoc, Finset.mul_sum]

/-- `homogPolyOfVec n 0 = 0`. -/
@[simp]
theorem homogPolyOfVec_zero (n : ℕ) :
    homogPolyOfVec (R := R) n 0 = 0 := by
  simp [homogPolyOfVec]

end PlaneAction

end Papers.arxiv_2503_20141
