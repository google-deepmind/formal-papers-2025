
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ritwik Prabin Kalita, Anshul Prajapati,
   Punit Sharma, "On structured condition number of rational matrix functions",
   arXiv:2509.21101, https://arxiv.org/abs/2509.21101. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.MatrixPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Rational Matrix Functions, Symmetry Structures, and Eigenvalue Condition Numbers

This module establishes the foundational objects, symmetry classes, and normwise condition-number
definitions from Sections 1 and 2 of Kalita, Prajapati, and Sharma (*On structured condition number
of rational matrix functions*, `arXiv:2509.21101`):

1. **Rational matrix functions and eigentriplets**: `RationalMatrixFunction` representing
   $G(z) = \sum_{k=0}^d z^k A_k + \sum_{j=1}^m w_j(z) E_j$ with $w_j(z) = s_j(z)/q_j(z)$, evaluation
   `RationalMatrixFunction.eval`, derivative `RationalMatrixFunction.derivEval`, poles, regularity,
   eigentriplets, simple eigenvalues, and the standing assumption (`SatisfiesAssumption`).
2. **Complex sign and matrix symmetry classes**: `csign`, `IsSkewHermitian`, `IsSkewSymm`, the
   ten symmetry structures on `RationalMatrixFunction` from Table 1, and their corresponding
   perturbation sets (`PerturbationTuple`, `symSet`, `ssymSet`, `hermSet`, `shermSet`,
   `starEvenSet`, `starOddSet`, `tEvenSet`, `tOddSet`, `starPalSet`, `tPalSet`).
3. **Structured and unstructured condition numbers**: `scond`, `ucond`, sensitivity denominator
   non-vanishing (`inner_derivEval_ne_zero_of_isSimpleEigenvalue`), and the closed-form
   unstructured condition number formula (`ucond_eq`).

## Main declarations

- `RationalMatrixFunction`, `RationalMatrixFunction.weight`, `RationalMatrixFunction.weightDeriv`,
  `RationalMatrixFunction.eval`, `RationalMatrixFunction.derivEval`.
- `RationalMatrixFunction.IsPole`, `RationalMatrixFunction.IsRegular`,
  `RationalMatrixFunction.IsEigenTriplet`, `RationalMatrixFunction.IsSimpleEigenvalue`,
  `RationalMatrixFunction.SatisfiesAssumption`.
- `csign`, `norm_csign`, `csign_mul_self`, `self_mul_csign`, `csign_pow`, `csign_conj`.
- `IsSkewHermitian`, `IsSkewSymm`, `RationalMatrixFunction.IsSymmetricRMF`,
  `RationalMatrixFunction.IsSkewSymmetricRMF`, `RationalMatrixFunction.IsHermitianRMF`,
  `RationalMatrixFunction.IsSkewHermitianRMF`, `RationalMatrixFunction.IsStarEvenRMF`,
  `RationalMatrixFunction.IsStarOddRMF`, `RationalMatrixFunction.IsTEvenRMF`,
  `RationalMatrixFunction.IsTOddRMF`, `RationalMatrixFunction.IsStarPalindromicRMF`,
  `RationalMatrixFunction.IsTPalindromicRMF`.
- `PerturbationTuple`, `scond`, `ucond`, `scond_le_ucond`, `ucond_eq`, `ucond_pos`.

## Source correspondence

- Equation `(1.2)`: `RationalMatrixFunction`, `RationalMatrixFunction.eval`.
- Section 2: `csign`, `IsSkewHermitian`, `IsSkewSymm`,
  `RationalMatrixFunction.IsRegular`, `RationalMatrixFunction.IsEigenTriplet`,
  `RationalMatrixFunction.SatisfiesAssumption`.
- Table 1: `RationalMatrixFunction.IsSymmetricRMF`,
  `RationalMatrixFunction.IsSkewSymmetricRMF`, `RationalMatrixFunction.IsHermitianRMF`,
  `RationalMatrixFunction.IsSkewHermitianRMF`, `RationalMatrixFunction.IsStarEvenRMF`,
  `RationalMatrixFunction.IsStarOddRMF`, `RationalMatrixFunction.IsTEvenRMF`,
  `RationalMatrixFunction.IsTOddRMF`, `RationalMatrixFunction.IsStarPalindromicRMF`,
  `RationalMatrixFunction.IsTPalindromicRMF`.
- Definition 2.2 and Equation `(2.7)`: `scond`, `ucond`.
- Theorem 2.3: `ucond_eq`.
-/

public section

namespace Papers.arxiv_2509_21101

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace Polynomial
open Complex

/-! ### Complex Sign Function -/

section ComplexSign

/-- Complex sign function: $\mathrm{sign}(z) = \overline{z}/|z|$ for $z \neq 0$ and
$\mathrm{sign}(0) = 1$. -/
@[expose] noncomputable def csign (z : ℂ) : ℂ :=
  if z = 0 then 1 else star z / (‖z‖ : ℂ)

/-- Definitional expansion of `csign`. -/
theorem csign_def (z : ℂ) :
    csign z = if z = 0 then 1 else star z / (‖z‖ : ℂ) := rfl

@[simp]
theorem csign_zero : csign 0 = 1 := by
  simp [csign]

theorem csign_of_ne_zero {z : ℂ} (hz : z ≠ 0) :
    csign z = star z / (‖z‖ : ℂ) := by
  simp [csign, hz]

@[simp]
theorem csign_one : csign 1 = 1 := by
  simp [csign]

@[simp]
theorem norm_csign (z : ℂ) : ‖csign z‖ = 1 := by
  by_cases hz : z = 0
  · simp [hz]
  · have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    rw [csign_of_ne_zero hz, norm_div, norm_star, Complex.norm_real,
      Real.norm_of_nonneg hpos.le, div_self hpos.ne']

@[simp]
theorem csign_ne_zero (z : ℂ) : csign z ≠ 0 := by
  intro h
  have hn := norm_csign z
  rw [h, norm_zero] at hn
  exact zero_ne_one hn

@[simp]
theorem csign_mul_self (z : ℂ) : csign z * z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · simp [hz]
  · have hpos : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    have hmul : star z * z = (‖z‖ : ℂ) * (‖z‖ : ℂ) := by
      rw [← Complex.ofReal_mul, ← sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      apply Complex.ext <;> simp; ring
    rw [csign_of_ne_zero hz, div_mul_eq_mul_div, hmul]
    exact mul_div_cancel_right₀ _ hpos

@[simp]
theorem self_mul_csign (z : ℂ) : z * csign z = (‖z‖ : ℂ) := by
  rw [mul_comm, csign_mul_self]

theorem csign_conj (z : ℂ) : csign (star z) = star (csign z) := by
  by_cases hz : z = 0
  · simp [hz]
  · have hsz : star z ≠ 0 := star_ne_zero.mpr hz
    rw [csign_of_ne_zero hsz, csign_of_ne_zero hz, star_star, star_div₀, norm_star]
    simp

theorem csign_neg {z : ℂ} (hz : z ≠ 0) : csign (-z) = -csign z := by
  have hnz : -z ≠ 0 := neg_ne_zero.mpr hz
  rw [csign_of_ne_zero hnz, csign_of_ne_zero hz, star_neg, norm_neg, neg_div]

theorem csign_mul {w z : ℂ} (hw : w ≠ 0) (hz : z ≠ 0) :
    csign (w * z) = csign w * csign z := by
  have hwz : w * z ≠ 0 := mul_ne_zero hw hz
  rw [csign_of_ne_zero hwz, csign_of_ne_zero hw, csign_of_ne_zero hz,
    star_mul', norm_mul, Complex.ofReal_mul, div_mul_div_comm]

theorem csign_pow {z : ℂ} (hz : z ≠ 0) (k : ℕ) :
    csign (z ^ k) = (csign z) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, csign_mul (pow_ne_zero k hz) hz, ih]

theorem csign_eq_one_iff (z : ℂ) : csign z = 1 ↔ 0 ≤ z.re ∧ z.im = 0 := by
  by_cases hz : z = 0
  · subst hz; simp
  · rw [csign_of_ne_zero hz]
    have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hnorm : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    rw [div_eq_one_iff_eq hnorm, Complex.ext_iff]
    simp only [Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
      Complex.ofReal_im, neg_eq_zero]
    refine ⟨fun ⟨hre, him⟩ ↦ ⟨hre ▸ hpos.le, him⟩, fun ⟨hre, him⟩ ↦ ⟨?_, him⟩⟩
    have hsq : ‖z‖ ^ 2 = z.re ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, him]; ring
    nlinarith

theorem csign_eq_neg_one_iff (z : ℂ) : csign z = -1 ↔ z.re < 0 ∧ z.im = 0 := by
  by_cases hz : z = 0
  · subst hz; simp; norm_num
  · rw [csign_of_ne_zero hz]
    have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hnorm : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    rw [div_eq_iff hnorm, Complex.ext_iff]
    simp only [Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.neg_re,
      Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im,
      Complex.ofReal_re, Complex.ofReal_im]
    refine ⟨fun ⟨hre, him⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨hre, him⟩ ↦ ⟨?_, by linarith⟩⟩
    have hsq : ‖z‖ ^ 2 = (-z.re) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, him]; ring
    nlinarith

theorem csign_im_eq_zero_iff (z : ℂ) : (csign z).im = 0 ↔ z.im = 0 := by
  by_cases hz : z = 0
  · subst hz; simp
  · rw [csign_of_ne_zero hz, Complex.div_ofReal_im, Complex.star_def, Complex.conj_im,
      neg_div, neg_eq_zero, div_eq_zero_iff]
    simp [norm_ne_zero_iff.mpr hz]

theorem csign_re_eq_zero_iff (z : ℂ) : (csign z).re = 0 ↔ z ≠ 0 ∧ z.re = 0 := by
  by_cases hz : z = 0
  · subst hz; simp
  · rw [csign_of_ne_zero hz, Complex.div_ofReal_re, Complex.star_def, Complex.conj_re,
      div_eq_zero_iff]
    simp [hz, norm_ne_zero_iff.mpr hz]

end ComplexSign

/-! ### Matrix Symmetry Classes -/

section MatrixClasses

variable {α n : Type*}

/-- A square matrix `A` is skew-Hermitian if `Aᴴ = -A`. -/
@[expose] def IsSkewHermitian [Star α] [Neg α] (A : Matrix n n α) : Prop :=
  Aᴴ = -A

/-- Definitional expansion of `IsSkewHermitian`. -/
theorem isSkewHermitian_def [Star α] [Neg α] (A : Matrix n n α) :
    IsSkewHermitian A ↔ Aᴴ = -A := Iff.rfl

/-- A square matrix `A` is skew-symmetric if `Aᵀ = -A`. -/
@[expose] def IsSkewSymm [Neg α] (A : Matrix n n α) : Prop :=
  Aᵀ = -A

/-- Definitional expansion of `IsSkewSymm`. -/
theorem isSkewSymm_def [Neg α] (A : Matrix n n α) :
    IsSkewSymm A ↔ Aᵀ = -A := Iff.rfl

theorem isSkewHermitian_iff_isHermitian_I_smul {A : Matrix n n ℂ} :
    IsSkewHermitian A ↔ ((Complex.I : ℂ) • A).IsHermitian := by
  rw [isSkewHermitian_def, Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def,
    Complex.conj_I, neg_smul]
  constructor
  · intro h; rw [h, smul_neg, neg_neg]
  · intro h
    have h2 : (-Complex.I) • (-(Complex.I • Aᴴ)) = (-Complex.I) • (Complex.I • A) :=
      congrArg (fun M ↦ (-Complex.I) • M) h
    have h3 : -Aᴴ = A := by
      calc -Aᴴ = ((-Complex.I) * (-Complex.I)) • Aᴴ := by
              rw [neg_mul_neg, Complex.I_mul_I, neg_one_smul]
        _ = (-Complex.I) • (-(Complex.I • Aᴴ)) := by
              rw [smul_neg, smul_smul]
              simp [mul_comm]
        _ = (-Complex.I) • (Complex.I • A) := h2
        _ = ((-Complex.I) * Complex.I) • A := by rw [smul_smul]
        _ = A := by rw [neg_mul, Complex.I_mul_I, neg_neg, one_smul]
    exact neg_eq_iff_eq_neg.mp h3

theorem isHermitian_iff_isSkewHermitian_I_smul {A : Matrix n n ℂ} :
    A.IsHermitian ↔ IsSkewHermitian ((Complex.I : ℂ) • A) := by
  rw [isSkewHermitian_def, Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def,
    Complex.conj_I, neg_smul]
  constructor
  · intro h; rw [h]
  · intro h
    have h2 : Complex.I • (-(Complex.I • Aᴴ)) = Complex.I • (-(Complex.I • A)) :=
      congrArg (fun M ↦ Complex.I • M) h
    calc Aᴴ = (-(Complex.I * Complex.I)) • Aᴴ := by rw [Complex.I_mul_I, neg_neg, one_smul]
      _ = Complex.I • (-(Complex.I • Aᴴ)) := by simp [smul_neg, smul_smul, Complex.I_mul_I]
      _ = Complex.I • (-(Complex.I • A)) := h2
      _ = (-(Complex.I * Complex.I)) • A := by simp [smul_neg, smul_smul, Complex.I_mul_I]
      _ = A := by rw [Complex.I_mul_I, neg_neg, one_smul]

@[simp]
theorem isSkewHermitian_zero [AddGroup α] [StarAddMonoid α] :
    IsSkewHermitian (0 : Matrix n n α) := by
  simp [IsSkewHermitian]

@[simp]
theorem isSkewSymm_zero [AddGroup α] :
    IsSkewSymm (0 : Matrix n n α) := by
  simp [IsSkewSymm]

theorem IsSkewHermitian.add [AddCommGroup α] [StarAddMonoid α] {A B : Matrix n n α}
    (hA : IsSkewHermitian A) (hB : IsSkewHermitian B) : IsSkewHermitian (A + B) := by
  rw [isSkewHermitian_def, Matrix.conjTranspose_add, hA, hB, neg_add]

theorem IsSkewSymm.add [AddCommGroup α] {A B : Matrix n n α}
    (hA : IsSkewSymm A) (hB : IsSkewSymm B) : IsSkewSymm (A + B) := by
  rw [isSkewSymm_def, Matrix.transpose_add, hA, hB, neg_add]

theorem IsSkewHermitian.smul_real {r : ℝ} {A : Matrix n n ℂ}
    (hA : IsSkewHermitian A) : IsSkewHermitian ((r : ℂ) • A) := by
  rw [isSkewHermitian_def, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    hA, smul_neg]

theorem IsSkewSymm.smul {c : ℂ} {A : Matrix n n ℂ}
    (hA : IsSkewSymm A) : IsSkewSymm (c • A) := by
  rw [isSkewSymm_def, Matrix.transpose_smul, hA, smul_neg]

end MatrixClasses

/-! ### Rational Matrix Functions and Eigenvalue Assumptions -/

section RationalMatrixFunctions

/-- A rational matrix function $G(z) = \sum_{k=0}^d z^k A_k + \sum_{j=1}^m w_j(z) E_j$ of size
$n \times n$, where $A_k, E_j \in \mathbb{C}^{n \times n}$ and $w_j(z) = s_j(z)/q_j(z)$ for
nonzero scalar polynomials $q_j \in \mathbb{C}[z]$. -/
@[ext]
structure RationalMatrixFunction (d m n : ℕ) where
  /-- Matrix polynomial coefficients $A_0, \dots, A_d$. -/
  polyCoeff : Fin (d + 1) → Matrix (Fin n) (Fin n) ℂ
  /-- Rational coefficient matrices $E_1, \dots, E_m$. -/
  ratCoeff : Fin m → Matrix (Fin n) (Fin n) ℂ
  /-- Numerator polynomials $s_1, \dots, s_m$. -/
  numPoly : Fin m → Polynomial ℂ
  /-- Nonzero denominator polynomials $q_1, \dots, q_m$. -/
  denPoly : Fin m → Polynomial ℂ
  /-- Each denominator polynomial $q_j$ is nonzero. -/
  denPoly_ne_zero : ∀ j : Fin m, denPoly j ≠ 0

namespace RationalMatrixFunction

variable {d m n : ℕ}

/-- Scalar weight $w_j(z) = s_j(z)/q_j(z)$ evaluated at $z \in \mathbb{C}$. -/
@[expose] noncomputable def weight (G : RationalMatrixFunction d m n) (j : Fin m) (z : ℂ) : ℂ :=
  Polynomial.eval z (G.numPoly j) / Polynomial.eval z (G.denPoly j)

/-- Definitional expansion of `RationalMatrixFunction.weight`. -/
theorem weight_def (G : RationalMatrixFunction d m n) (j : Fin m) (z : ℂ) :
    G.weight j z = Polynomial.eval z (G.numPoly j) / Polynomial.eval z (G.denPoly j) := rfl

/-- Formal rational derivative $w_j'(z) = (s_j'(z) q_j(z) - s_j(z) q_j'(z)) / q_j(z)^2$. -/
@[expose]
noncomputable def weightDeriv (G : RationalMatrixFunction d m n) (j : Fin m) (z : ℂ) : ℂ :=
  (Polynomial.eval z (Polynomial.derivative (G.numPoly j)) * Polynomial.eval z (G.denPoly j) -
    Polynomial.eval z (G.numPoly j) * Polynomial.eval z (Polynomial.derivative (G.denPoly j))) /
    (Polynomial.eval z (G.denPoly j)) ^ 2

/-- Definitional expansion of `RationalMatrixFunction.weightDeriv`. -/
theorem weightDeriv_def (G : RationalMatrixFunction d m n) (j : Fin m) (z : ℂ) :
    G.weightDeriv j z =
      (Polynomial.eval z (Polynomial.derivative (G.numPoly j)) * Polynomial.eval z (G.denPoly j) -
        Polynomial.eval z (G.numPoly j) * Polynomial.eval z (Polynomial.derivative (G.denPoly j))) /
        (Polynomial.eval z (G.denPoly j)) ^ 2 := rfl

/-- Evaluation $G(z) = \sum_{k=0}^d z^k A_k + \sum_{j=1}^m w_j(z) E_j$ at $z \in \mathbb{C}$. -/
@[expose] noncomputable def eval (G : RationalMatrixFunction d m n) (z : ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  MatrixPolynomial.eval G.polyCoeff z + ∑ j : Fin m, G.weight j z • G.ratCoeff j

/-- Definitional expansion of `RationalMatrixFunction.eval`. -/
theorem eval_def (G : RationalMatrixFunction d m n) (z : ℂ) :
    G.eval z = MatrixPolynomial.eval G.polyCoeff z + ∑ j : Fin m, G.weight j z • G.ratCoeff j :=
  rfl

/-- Derivative $G'(z) = \sum_{k=1}^d k z^{k-1} A_k + \sum_{j=1}^m w_j'(z) E_j$ at
$z \in \mathbb{C}$. -/
@[expose] noncomputable def derivEval (G : RationalMatrixFunction d m n) (z : ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  (∑ k : Fin d, ((k.1 + 1 : ℂ) * z ^ k.1) • G.polyCoeff k.succ) +
    ∑ j : Fin m, G.weightDeriv j z • G.ratCoeff j

/-- Definitional expansion of `RationalMatrixFunction.derivEval`. -/
theorem derivEval_def (G : RationalMatrixFunction d m n) (z : ℂ) :
    G.derivEval z = (∑ k : Fin d, ((k.1 + 1 : ℂ) * z ^ k.1) • G.polyCoeff k.succ) +
      ∑ j : Fin m, G.weightDeriv j z • G.ratCoeff j := rfl

/-- $z \in \mathbb{C}$ is a pole of $G$ if $q_j(z) = 0$ for some $j$. -/
@[expose] def IsPole (G : RationalMatrixFunction d m n) (z : ℂ) : Prop :=
  ∃ j : Fin m, Polynomial.eval z (G.denPoly j) = 0

/-- Definitional expansion of `RationalMatrixFunction.IsPole`. -/
theorem isPole_iff (G : RationalMatrixFunction d m n) (z : ℂ) :
    G.IsPole z ↔ ∃ j : Fin m, Polynomial.eval z (G.denPoly j) = 0 := by
  exact (Iff.rfl : G.IsPole z ↔ _)

/-- $G$ is regular if $\det G(z) \neq 0$ at some non-pole $z \in \mathbb{C}$. -/
@[expose] def IsRegular (G : RationalMatrixFunction d m n) : Prop :=
  ∃ z : ℂ, ¬ G.IsPole z ∧ (G.eval z).det ≠ 0

/-- $(\lambda, x, y)$ is a normalized eigentriplet of $G$ if $\lambda$ is not a pole,
$\|x\|_2 = \|y\|_2 = 1$, $G(\lambda) x = 0$, and $G(\lambda)^* y = 0$. -/
@[expose] def IsEigenTriplet (G : RationalMatrixFunction d m n) (lam : ℂ)
    (x y : EuclideanSpace ℂ (Fin n)) : Prop :=
  ¬ G.IsPole lam ∧ ‖x‖ = 1 ∧ ‖y‖ = 1 ∧
    (G.eval lam).toEuclideanLin x = 0 ∧ (G.eval lam)ᴴ.toEuclideanLin y = 0

/-- $\lambda \in \mathbb{C}$ is a simple eigenvalue of $G$ if $G$ is regular, $\lambda$ is not a
pole, and $\det G(z)$ vanishes to analytic order $1$ at $\lambda$. -/
@[expose] def IsSimpleEigenvalue (G : RationalMatrixFunction d m n) (lam : ℂ) : Prop :=
  G.IsRegular ∧ ¬ G.IsPole lam ∧ analyticOrderAt (fun z ↦ (G.eval z).det) lam = 1

/-- Standing assumption (2.1): $\lambda$ is a simple eigenvalue of $G$,
$w_j(\lambda) \neq 0$ for all $j = 1, \dots, m$, and $\lambda$ is not a pole of $G$. -/
@[expose] def SatisfiesAssumption (G : RationalMatrixFunction d m n) (lam : ℂ) : Prop :=
  G.IsSimpleEigenvalue lam ∧ (∀ j : Fin m, G.weight j lam ≠ 0) ∧ ¬ G.IsPole lam

theorem hasDerivAt_weight (G : RationalMatrixFunction d m n) (j : Fin m) {z : ℂ}
    (hz : Polynomial.eval z (G.denPoly j) ≠ 0) :
    HasDerivAt (G.weight j) (G.weightDeriv j z) z := by
  have hs : HasDerivAt (fun w ↦ Polynomial.eval w (G.numPoly j))
      (Polynomial.eval z (Polynomial.derivative (G.numPoly j))) z :=
    (G.numPoly j).hasDerivAt z
  have hq : HasDerivAt (fun w ↦ Polynomial.eval w (G.denPoly j))
      (Polynomial.eval z (Polynomial.derivative (G.denPoly j))) z :=
    (G.denPoly j).hasDerivAt z
  have hdiv : HasDerivAt
      (fun w ↦ Polynomial.eval w (G.numPoly j) / Polynomial.eval w (G.denPoly j))
      (G.weightDeriv j z) z :=
    HasDerivAt.div hs hq hz
  exact hdiv

theorem hasDerivAt_eval_apply (G : RationalMatrixFunction d m n) {z : ℂ}
    (hz : ¬ G.IsPole z) (r c : Fin n) :
    HasDerivAt (fun w ↦ G.eval w r c) (G.derivEval z r c) z := by
  have hden : ∀ j : Fin m, Polynomial.eval z (G.denPoly j) ≠ 0 := fun j h ↦ hz ⟨j, h⟩
  have hpoly : HasDerivAt (fun w ↦ MatrixPolynomial.eval G.polyCoeff w r c)
      ((∑ k : Fin d, ((k.1 + 1 : ℂ) * z ^ k.1) • G.polyCoeff k.succ) r c) z := by
    have hfun : (fun w ↦ MatrixPolynomial.eval G.polyCoeff w r c) =
        fun w ↦ G.polyCoeff 0 r c + ∑ k : Fin d, w ^ k.succ.1 * G.polyCoeff k.succ r c := by
      ext w
      simp only [MatrixPolynomial.eval_def, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Fin.sum_univ_succ]
      simp
    rw [hfun]
    have h0 : HasDerivAt (fun _ : ℂ ↦ G.polyCoeff 0 r c) 0 z := hasDerivAt_const z _
    have hrest : HasDerivAt
        (fun w : ℂ ↦ ∑ k : Fin d, w ^ k.succ.1 * G.polyCoeff k.succ r c)
        (∑ k : Fin d, ((k.1 + 1 : ℂ) * z ^ k.1) * G.polyCoeff k.succ r c) z := by
      refine HasDerivAt.fun_sum fun k _ ↦ ?_
      have hp : HasDerivAt (fun w : ℂ ↦ w ^ (k.1 + 1))
          (((k.1 + 1 : ℕ) : ℂ) * z ^ k.1) z := by
        simpa using hasDerivAt_pow (k.1 + 1) z
      simpa [Nat.cast_add, Nat.cast_one] using hp.mul_const (G.polyCoeff k.succ r c)
    have hadd := h0.add hrest
    convert hadd using 1
    simp [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hrat : HasDerivAt (fun w ↦ (∑ j : Fin m, G.weight j w • G.ratCoeff j) r c)
      ((∑ j : Fin m, G.weightDeriv j z • G.ratCoeff j) r c) z := by
    have hfun : (fun w ↦ (∑ j : Fin m, G.weight j w • G.ratCoeff j) r c) =
        fun w ↦ ∑ j : Fin m, G.weight j w * G.ratCoeff j r c := by
      ext w; simp [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hfun]
    have hd := HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
      (G.hasDerivAt_weight j (hden j)).mul_const (G.ratCoeff j r c)
    convert hd using 1
    simp [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hev : (fun w ↦ G.eval w r c) =
      fun w ↦ MatrixPolynomial.eval G.polyCoeff w r c +
        (∑ j : Fin m, G.weight j w • G.ratCoeff j) r c := by
    ext w; simp [eval]
  rw [hev]
  have htot := hpoly.add hrat
  convert htot using 1
  simp [derivEval]

private theorem hasDerivAt_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f : ι → ℂ → ℂ} {f' : ι → ℂ} {z : ℂ}
    (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) z) :
    HasDerivAt (fun w ↦ ∏ i ∈ s, f i w)
      (∑ i ∈ s, f' i * ∏ j ∈ s.erase i, f j z) z := by
  induction s using Finset.induction_on with
  | empty => simp [hasDerivAt_const]
  | insert a s ha ih =>
    have hfun : (fun w ↦ ∏ i ∈ insert a s, f i w) = fun w ↦ f a w * ∏ i ∈ s, f i w := by
      ext w; rw [Finset.prod_insert ha]
    rw [hfun]
    have hd := (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    convert hd using 1
    rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hne : a ≠ i := fun h ↦ ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (by simp [ha])]
    ring

/-- Jacobi derivative formula for matrix-valued functions on `Fin n`. -/
private theorem hasDerivAt_matrix_det {M M' : ℂ → Matrix (Fin n) (Fin n) ℂ} {z : ℂ}
    (hM : ∀ r c : Fin n, HasDerivAt (fun w ↦ M w r c) (M' z r c) z) :
    HasDerivAt (fun w ↦ (M w).det) (Matrix.trace ((M z).adjugate * M' z)) z := by
  have hdet_fun : (fun w ↦ (M w).det) =
      fun w ↦ ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin n, M w (σ i) i := by
    ext w
    simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [hdet_fun]
  have hsum : HasDerivAt
      (fun w ↦ ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin n, M w (σ i) i)
      (∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℂ) *
        ∑ i : Fin n, M' z (σ i) i * ∏ j ∈ Finset.univ.erase i, M z (σ j) j) z := by
    refine HasDerivAt.fun_sum fun σ _ ↦ ?_
    exact (hasDerivAt_finset_prod Finset.univ fun i _ ↦ hM (σ i) i).const_mul _
  convert hsum using 1
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.adjugate_apply,
    Matrix.det_apply']
  have hadj_expand (c r : Fin n) :
      (∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℂ) *
        ∏ j : Fin n, (M z).updateRow r (Pi.single c 1) (σ j) j) =
      ∑ σ : Equiv.Perm (Fin n), if σ c = r then
        (Equiv.Perm.sign σ : ℂ) * ∏ j ∈ Finset.univ.erase c, M z (σ j) j else 0 := by
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    by_cases hσ : σ c = r
    · simp only [hσ, ↓reduceIte]
      congr 1
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c)]
      have hself : (M z).updateRow r (Pi.single c 1) (σ c) c = 1 := by
        rw [hσ, Matrix.updateRow_self, Pi.single_eq_same]
      rw [hself, one_mul]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hne : σ j ≠ r := fun h ↦ Finset.ne_of_mem_erase hj (σ.injective (h.trans hσ.symm))
      rw [Matrix.updateRow_ne hne]
    · simp only [hσ, ↓reduceIte]
      have h0 : (∏ j : Fin n, (M z).updateRow r (Pi.single c 1) (σ j) j) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ (σ⁻¹ r)) ?_
        have hrow : (M z).updateRow r (Pi.single c 1) (σ (σ⁻¹ r)) = Pi.single c 1 := by
          change (M z).updateRow r (Pi.single c 1) (σ (σ.symm r)) = Pi.single c 1
          rw [Equiv.apply_symm_apply, Matrix.updateRow_self]
        rw [hrow, Pi.single_eq_of_ne]
        intro hc
        exact hσ ((Equiv.symm_apply_eq σ).mp hc).symm
      rw [h0, mul_zero]
  simp_rw [hadj_expand, Finset.sum_mul, ite_mul, zero_mul]
  calc ∑ c : Fin n, ∑ r : Fin n, ∑ σ : Equiv.Perm (Fin n),
          (if σ c = r then (((Equiv.Perm.sign σ : ℂ) *
            ∏ j ∈ Finset.univ.erase c, M z (σ j) j) * M' z r c) else (0 : ℂ))
      = ∑ c : Fin n, ∑ σ : Equiv.Perm (Fin n), ∑ r : Fin n,
          (if σ c = r then (((Equiv.Perm.sign σ : ℂ) *
            ∏ j ∈ Finset.univ.erase c, M z (σ j) j) * M' z r c) else (0 : ℂ)) := by
          refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_comm
    _ = ∑ c : Fin n, ∑ σ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign σ : ℂ) *
            ∏ j ∈ Finset.univ.erase c, M z (σ j) j) * M' z (σ c) c := by
          refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [Finset.sum_ite_eq Finset.univ (σ c)]
          simp
    _ = ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℂ) *
          ∑ i : Fin n, M' z (σ i) i * ∏ j ∈ Finset.univ.erase i, M z (σ j) j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ ↦ by ring

/-- For a simple eigenvalue $\lambda$ with eigentriplet $(\lambda, x, y)$, the right kernel of
$G(\lambda)$ is spanned by $x$. -/
theorem ker_eq_span_of_isSimpleEigenvalue (G : RationalMatrixFunction d m n)
    {lam : ℂ} {x y : EuclideanSpace ℂ (Fin n)}
    (hsimple : G.IsSimpleEigenvalue lam) (htrip : G.IsEigenTriplet lam x y)
    (u : EuclideanSpace ℂ (Fin n)) (hu : (G.eval lam).toEuclideanLin u = 0) :
    ∃ α : ℂ, u = α • x := by
  obtain ⟨_, hpole, hord⟩ := hsimple
  obtain ⟨_, hx1, _, hGx, _⟩ := htrip
  have hdet_deriv : HasDerivAt (fun z ↦ (G.eval z).det)
      (Matrix.trace ((G.eval lam).adjugate * G.derivEval lam)) lam :=
    hasDerivAt_matrix_det (fun r c ↦ G.hasDerivAt_eval_apply hpole r c)
  have hopen : IsOpen {z : ℂ | ∀ j : Fin m, Polynomial.eval z (G.denPoly j) ≠ 0} := by
    have heq : {z : ℂ | ∀ j : Fin m, Polynomial.eval z (G.denPoly j) ≠ 0} =
        ⋂ j : Fin m, {z : ℂ | Polynomial.eval z (G.denPoly j) ≠ 0} := by
      ext z; simp
    rw [heq]
    refine isOpen_iInter_of_finite fun j ↦ ?_
    have hcont : Continuous fun z : ℂ ↦ Polynomial.eval z (G.denPoly j) :=
      continuous_iff_continuousAt.mpr fun z ↦ ((G.denPoly j).hasDerivAt z).continuousAt
    exact hcont.isOpen_preimage _ isOpen_ne
  have hdiff : DifferentiableOn ℂ (fun z ↦ (G.eval z).det)
      {z : ℂ | ∀ j : Fin m, Polynomial.eval z (G.denPoly j) ≠ 0} := by
    intro z hz
    have hnotpole : ¬ G.IsPole z := fun ⟨j, hj⟩ ↦ hz j hj
    exact (hasDerivAt_matrix_det
      (fun r c ↦ G.hasDerivAt_eval_apply hnotpole r c)).differentiableAt.differentiableWithinAt
  have hana : AnalyticAt ℂ (fun z ↦ (G.eval z).det) lam :=
    hdiff.analyticAt (hopen.mem_nhds fun j hj ↦ hpole ⟨j, hj⟩)
  have hdet0 : (G.eval lam).det = 0 := by
    by_contra hne
    rw [hana.analyticOrderAt_eq_zero.mpr hne] at hord
    exact absurd hord (by decide)
  have hderiv_ne : Matrix.trace ((G.eval lam).adjugate * G.derivEval lam) ≠ 0 := by
    intro htr0
    have h1le : (1 : ℕ∞) ≤ analyticOrderAt (deriv fun z ↦ (G.eval z).det) lam :=
      Order.one_le_iff_ne_zero.mpr
        (hana.deriv.analyticOrderAt_ne_zero.mpr (hdet_deriv.deriv.trans htr0))
    have hge2 : (2 : ℕ∞) ≤ analyticOrderAt (fun z ↦ (G.eval z).det) lam :=
      (analyticOrderAt_deriv_ge_iff hana hdet0 (n := 1)).mp h1le
    rw [hord] at hge2
    exact absurd hge2 (by decide)
  by_contra hnot
  push Not at hnot
  let w : EuclideanSpace ℂ (Fin n) := u - ⟪x, u⟫_ℂ • x
  have hw_ker : (G.eval lam).toEuclideanLin w = 0 := by
    simp [w, hu, hGx]
  have hw_ne : w ≠ 0 := fun hw0 ↦ hnot ⟪x, u⟫_ℂ (sub_eq_zero.mp hw0)
  have hxw : ⟪x, w⟫_ℂ = 0 := by
    have hxnorm : ⟪x, x⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hx1]; norm_num
    rw [inner_sub_right, inner_smul_right, hxnorm, mul_one, sub_self]
  have hlin_ind : LinearIndependent ℂ ![x.ofLp, w.ofLp] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg_vec : g 0 • x + g 1 • w = 0 := by
      apply WithLp.ofLp_injective 2
      simpa [Fin.sum_univ_two] using hg
    have hxnorm : ⟪x, x⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hx1]; norm_num
    have hwnorm : ⟪w, w⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hw_ne
    have hg0 : g 0 = 0 := by
      have h1 := congrArg (fun z ↦ ⟪x, z⟫_ℂ) hg_vec
      rw [inner_add_right, inner_smul_right, inner_smul_right, hxnorm, hxw,
        inner_zero_right] at h1
      simpa using h1
    have hg1 : g 1 = 0 := by
      have hwx : ⟪w, x⟫_ℂ = 0 := by rw [← inner_conj_symm, hxw]; simp
      have h2 := congrArg (fun z ↦ ⟪w, z⟫_ℂ) hg_vec
      simp only [inner_add_right, inner_smul_right, hwx, mul_zero, zero_add,
        inner_zero_right] at h2
      exact (mul_eq_zero.mp h2).resolve_right hwnorm
    intro i; fin_cases i <;> assumption
  have hadj0 : (G.eval lam).adjugate = 0 := by
    ext c r
    rw [Matrix.adjugate_apply, Matrix.zero_apply]
    obtain ⟨a, b, hab_ne, hcoord0⟩ :
        ∃ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) ∧ a * x.ofLp c + b * w.ofLp c = 0 := by
      by_cases hxc : x.ofLp c = 0
      · exact ⟨1, 0, Or.inl one_ne_zero, by simp [hxc]⟩
      · exact ⟨w.ofLp c, -x.ofLp c, Or.inr (neg_ne_zero.mpr hxc), by ring⟩
    let v : Fin n → ℂ := a • x.ofLp + b • w.ofLp
    obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin n, v k₀ ≠ 0 := by
      by_contra h0
      push Not at h0
      have hv0 : v = 0 := funext h0
      have hzero := Fintype.linearIndependent_iff.mp hlin_ind ![a, b]
        (by simpa [Fin.sum_univ_two] using hv0)
      rcases hab_ne with ha | hb
      · exact ha (by simpa using hzero 0)
      · exact hb (by simpa using hzero 1)
    have hmul_v : ((G.eval lam).updateRow r (Pi.single c 1)) *ᵥ v = 0 := by
      ext i
      by_cases hir : i = r
      · subst hir
        simp only [Matrix.mulVec, dotProduct, Matrix.updateRow_self, Pi.zero_apply]
        rw [Finset.sum_eq_single c]
        · simp [v, hcoord0]
        · intro k _ hkc; simp [Pi.single_eq_of_ne hkc]
        · intro hc; exact absurd (Finset.mem_univ c) hc
      · simp only [Matrix.mulVec, dotProduct, Matrix.updateRow_ne hir, Pi.zero_apply]
        have h1 : (G.eval lam *ᵥ x.ofLp) i = 0 :=
          congrFun (congrArg WithLp.ofLp hGx) i
        have h2 : (G.eval lam *ᵥ w.ofLp) i = 0 :=
          congrFun (congrArg WithLp.ofLp hw_ker) i
        simp only [Matrix.mulVec, dotProduct] at h1 h2
        calc ∑ k : Fin n, G.eval lam i k * v k
            = a * ∑ k : Fin n, G.eval lam i k * x.ofLp k +
                b * ∑ k : Fin n, G.eval lam i k * w.ofLp k := by
                simp only [v, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
                  Finset.sum_add_distrib, Finset.mul_sum]
                refine congrArg₂ (· + ·) ?_ ?_ <;>
                  refine Finset.sum_congr rfl fun k _ ↦ by ring
          _ = 0 := by rw [h1, h2]; ring
    exact Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors
      hmul_v (mem_nonZeroDivisors_of_ne_zero hk₀)
  rw [hadj0, Matrix.zero_mul, Matrix.trace_zero] at hderiv_ne
  exact hderiv_ne rfl

/-- For a simple eigenvalue $\lambda$ with eigentriplet $(\lambda, x, y)$, the sensitivity
denominator $y^* G'(\lambda) x$ is nonzero (Andrew–Chu–Lancaster 1993, Theorem 3.2). -/
theorem inner_derivEval_ne_zero_of_isSimpleEigenvalue (G : RationalMatrixFunction d m n)
    {lam : ℂ} {x y : EuclideanSpace ℂ (Fin n)}
    (hsimple : G.IsSimpleEigenvalue lam) (htrip : G.IsEigenTriplet lam x y) :
    ⟪y, (G.derivEval lam).toEuclideanLin x⟫_ℂ ≠ 0 := by
  have ⟨_, hpole, hord⟩ := hsimple
  have ⟨_, hx1, hy1, hGx, hGy⟩ := htrip
  have hdet_deriv : HasDerivAt (fun z ↦ (G.eval z).det)
      (Matrix.trace ((G.eval lam).adjugate * G.derivEval lam)) lam :=
    hasDerivAt_matrix_det (fun r c ↦ G.hasDerivAt_eval_apply hpole r c)
  have hopen : IsOpen {z : ℂ | ∀ j : Fin m, Polynomial.eval z (G.denPoly j) ≠ 0} := by
    have heq : {z : ℂ | ∀ j : Fin m, Polynomial.eval z (G.denPoly j) ≠ 0} =
        ⋂ j : Fin m, {z : ℂ | Polynomial.eval z (G.denPoly j) ≠ 0} := by
      ext z; simp
    rw [heq]
    refine isOpen_iInter_of_finite fun j ↦ ?_
    have hcont : Continuous fun z : ℂ ↦ Polynomial.eval z (G.denPoly j) :=
      continuous_iff_continuousAt.mpr fun z ↦ ((G.denPoly j).hasDerivAt z).continuousAt
    exact hcont.isOpen_preimage _ isOpen_ne
  have hdiff : DifferentiableOn ℂ (fun z ↦ (G.eval z).det)
      {z : ℂ | ∀ j : Fin m, Polynomial.eval z (G.denPoly j) ≠ 0} := by
    intro z hz
    have hnotpole : ¬ G.IsPole z := fun ⟨j, hj⟩ ↦ hz j hj
    exact (hasDerivAt_matrix_det
      (fun r c ↦ G.hasDerivAt_eval_apply hnotpole r c)).differentiableAt.differentiableWithinAt
  have hana : AnalyticAt ℂ (fun z ↦ (G.eval z).det) lam :=
    hdiff.analyticAt (hopen.mem_nhds fun j hj ↦ hpole ⟨j, hj⟩)
  have hdet0 : (G.eval lam).det = 0 := by
    by_contra hne
    rw [hana.analyticOrderAt_eq_zero.mpr hne] at hord
    exact absurd hord (by decide)
  have hderiv_ne : Matrix.trace ((G.eval lam).adjugate * G.derivEval lam) ≠ 0 := by
    intro htr0
    have h1le : (1 : ℕ∞) ≤ analyticOrderAt (deriv fun z ↦ (G.eval z).det) lam :=
      Order.one_le_iff_ne_zero.mpr
        (hana.deriv.analyticOrderAt_ne_zero.mpr (hdet_deriv.deriv.trans htr0))
    have hge2 : (2 : ℕ∞) ≤ analyticOrderAt (fun z ↦ (G.eval z).det) lam :=
      (analyticOrderAt_deriv_ge_iff hana hdet0 (n := 1)).mp h1le
    rw [hord] at hge2
    exact absurd hge2 (by decide)
  intro hinner0
  have hadj_mul : G.eval lam * (G.eval lam).adjugate = 0 := by
    rw [Matrix.mul_adjugate, hdet0, zero_smul]
  have hmul_adj : (G.eval lam).adjugate * G.eval lam = 0 := by
    rw [Matrix.adjugate_mul, hdet0, zero_smul]
  have hcol_ker : ∀ c : Fin n,
      (G.eval lam).toEuclideanLin (WithLp.toLp 2 fun r ↦ (G.eval lam).adjugate r c) = 0 := by
    intro c
    apply WithLp.ofLp_injective 2
    ext r
    have hrc := congrFun (congrFun hadj_mul r) c
    rw [Matrix.mul_apply, Matrix.zero_apply] at hrc
    simpa [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] using hrc
  have hrow_ker : ∀ r : Fin n,
      (G.eval lam)ᴴ.toEuclideanLin
        (WithLp.toLp 2 fun c ↦ star ((G.eval lam).adjugate r c)) = 0 := by
    intro r
    apply WithLp.ofLp_injective 2
    ext c
    have hrc := congrFun (congrFun hmul_adj r) c
    have hstar : star (((G.eval lam).adjugate * G.eval lam) r c) = 0 := by
      rw [hrc, Matrix.zero_apply, star_zero]
    simpa [Matrix.toLpLin_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
      Matrix.conjTranspose_apply, mul_comm] using hstar
  have hx_ne : x ≠ 0 := fun h ↦ by simp [h] at hx1
  have hy_ne : y ≠ 0 := fun h ↦ by simp [h] at hy1
  have hker_dim : ∀ u : EuclideanSpace ℂ (Fin n),
      (G.eval lam).toEuclideanLin u = 0 → ∃ α : ℂ, u = α • x :=
    G.ker_eq_span_of_isSimpleEigenvalue hsimple htrip
  have hcol_scalar : ∀ c : Fin n, ∃ α : ℂ,
      ∀ r : Fin n, (G.eval lam).adjugate r c = α * x.ofLp r := by
    intro c
    obtain ⟨α, hα⟩ := hker_dim _ (hcol_ker c)
    exact ⟨α, fun r ↦ by simpa using congrFun (congrArg WithLp.ofLp hα) r⟩
  choose α hα using hcol_scalar
  have hy_ker_dim : ∀ u : EuclideanSpace ℂ (Fin n),
      (G.eval lam)ᴴ.toEuclideanLin u = 0 → ∃ β : ℂ, u = β • y := by
    intro u hu
    by_contra hnot
    push Not at hnot
    let w : EuclideanSpace ℂ (Fin n) := u - ⟪y, u⟫_ℂ • y
    have hw_ker : (G.eval lam)ᴴ.toEuclideanLin w = 0 := by
      simp [w, hu, hGy]
    have hw_ne : w ≠ 0 := fun hw0 ↦ hnot ⟪y, u⟫_ℂ (sub_eq_zero.mp hw0)
    have hyw : ⟪y, w⟫_ℂ = 0 := by
      have hynorm : ⟪y, y⟫_ℂ = 1 := by
        rw [inner_self_eq_norm_sq_to_K, hy1]; norm_num
      rw [inner_sub_right, inner_smul_right, hynorm, mul_one, sub_self]
    have hlin_ind : LinearIndependent ℂ ![y.ofLp, w.ofLp] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hg_vec : g 0 • y + g 1 • w = 0 := by
        apply WithLp.ofLp_injective 2
        simpa [Fin.sum_univ_two] using hg
      have hynorm : ⟪y, y⟫_ℂ = 1 := by
        rw [inner_self_eq_norm_sq_to_K, hy1]; norm_num
      have hwnorm : ⟪w, w⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hw_ne
      have hg0 : g 0 = 0 := by
        have h1 := congrArg (fun z ↦ ⟪y, z⟫_ℂ) hg_vec
        rw [inner_add_right, inner_smul_right, inner_smul_right, hynorm, hyw,
          inner_zero_right] at h1
        simpa using h1
      have hg1 : g 1 = 0 := by
        have hwy : ⟪w, y⟫_ℂ = 0 := by rw [← inner_conj_symm, hyw]; simp
        have h2 := congrArg (fun z ↦ ⟪w, z⟫_ℂ) hg_vec
        simp only [inner_add_right, inner_smul_right, hwy, mul_zero, zero_add,
          inner_zero_right] at h2
        exact (mul_eq_zero.mp h2).resolve_right hwnorm
      intro i; fin_cases i <;> assumption
    have hadj0 : (G.eval lam).adjugate = 0 := by
      ext c r
      rw [Matrix.adjugate_apply, Matrix.zero_apply]
      obtain ⟨a, b, hab_ne, hcoord0⟩ :
          ∃ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) ∧ a * y.ofLp r + b * w.ofLp r = 0 := by
        by_cases hyr : y.ofLp r = 0
        · exact ⟨1, 0, Or.inl one_ne_zero, by simp [hyr]⟩
        · exact ⟨w.ofLp r, -y.ofLp r, Or.inr (neg_ne_zero.mpr hyr), by ring⟩
      let v : Fin n → ℂ := fun k ↦ star (a * y.ofLp k + b * w.ofLp k)
      obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin n, v k₀ ≠ 0 := by
        by_contra h0
        push Not at h0
        have hv0 : v = 0 := funext h0
        have hfull : a • y.ofLp + b • w.ofLp = 0 := by
          ext k; simpa [v] using congrArg star (congrFun hv0 k)
        have hzero := Fintype.linearIndependent_iff.mp hlin_ind ![a, b]
          (by simpa [Fin.sum_univ_two] using hfull)
        rcases hab_ne with ha | hb
        · exact ha (by simpa using hzero 0)
        · exact hb (by simpa using hzero 1)
      have hmul_T : ((G.eval lam).updateRow r (Pi.single c 1))ᵀ *ᵥ v = 0 := by
        ext j
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply]
        have hsum_full :
            ∑ k : Fin n, G.eval lam k j * v k = 0 := by
          have h1 : ∑ k : Fin n, G.eval lam k j * star (y.ofLp k) = 0 := by
            have h1' := congrArg star (congrFun (congrArg WithLp.ofLp hGy) j)
            simpa [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
              Matrix.conjTranspose_apply] using h1'
          have h2 : ∑ k : Fin n, G.eval lam k j * star (w.ofLp k) = 0 := by
            have h2' := congrArg star (congrFun (congrArg WithLp.ofLp hw_ker) j)
            simpa [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
              Matrix.conjTranspose_apply] using h2'
          calc ∑ k : Fin n, G.eval lam k j * v k
              = star a * ∑ k : Fin n, G.eval lam k j * star (y.ofLp k) +
                  star b * ∑ k : Fin n, G.eval lam k j * star (w.ofLp k) := by
                  simp only [v, star_add, star_mul', mul_add, Finset.sum_add_distrib,
                    Finset.mul_sum]
                  refine congrArg₂ (· + ·) ?_ ?_ <;>
                    refine Finset.sum_congr rfl fun k _ ↦ by ring
            _ = 0 := by rw [h1, h2]; ring
        have hvr : v r = 0 := by
          have hc' := congrArg star hcoord0
          simpa [v] using hc'
        rw [← hsum_full]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hkr : k = r
        · subst hkr; simp [hvr]
        · rw [Matrix.updateRow_ne hkr]
      rw [← Matrix.det_transpose]
      exact Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors
        hmul_T (mem_nonZeroDivisors_of_ne_zero hk₀)
    rw [hadj0, Matrix.zero_mul, Matrix.trace_zero] at hderiv_ne
    exact hderiv_ne rfl
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : Fin n, x.ofLp r₀ ≠ 0 := by
    by_contra h0
    push Not at h0
    exact hx_ne (WithLp.ofLp_injective 2 (funext h0))
  obtain ⟨β, hβ⟩ := hy_ker_dim _ (hrow_ker r₀)
  have hα_eq : ∀ c : Fin n, α c = (star β / x.ofLp r₀) * star (y.ofLp c) := by
    intro c
    have hc := congrFun (congrArg WithLp.ofLp hβ) c
    simp only [PiLp.smul_apply, smul_eq_mul] at hc
    have hval := hα c r₀
    rw [hval, star_mul'] at hc
    have hc' := congrArg star hc
    simp only [star_star, star_mul'] at hc'
    rw [div_mul_eq_mul_div, eq_div_iff hr₀]
    exact hc'
  let γ : ℂ := star β / x.ofLp r₀
  have htrace : Matrix.trace ((G.eval lam).adjugate * G.derivEval lam) =
      γ * ⟪y, (G.derivEval lam).toEuclideanLin x⟫_ℂ := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, hα, hα_eq, PiLp.inner_apply,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, RCLike.inner_apply, ← RCLike.star_def, γ]
    calc ∑ r : Fin n, ∑ c : Fin n,
            star β / x.ofLp r₀ * star (y.ofLp c) * x.ofLp r * G.derivEval lam c r
        = ∑ c : Fin n, ∑ r : Fin n,
            star β / x.ofLp r₀ * (star (y.ofLp c) * (G.derivEval lam c r * x.ofLp r)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
      _ = star β / x.ofLp r₀ *
            ∑ c : Fin n, (∑ r : Fin n, G.derivEval lam c r * x.ofLp r) * star (y.ofLp c) := by
            simp_rw [← Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun c _ ↦ mul_comm _ _
  rw [htrace, hinner0, mul_zero] at hderiv_ne
  exact hderiv_ne rfl

/-! ### Symmetry Structures on Rational Matrix Functions (Table 1) -/

/-- Symmetric RMF (Table 1): $A_k^T = A_k$ for all $k$ and $E_j^T = E_j$ for all $j$. -/
@[expose] def IsSymmetricRMF (G : RationalMatrixFunction d m n) : Prop :=
  (∀ k : Fin (d + 1), (G.polyCoeff k).IsSymm) ∧ (∀ j : Fin m, (G.ratCoeff j).IsSymm)

/-- Skew-symmetric RMF (Table 1): $A_k^T = -A_k$ for all $k$ and $E_j^T = -E_j$ for all $j$. -/
@[expose] def IsSkewSymmetricRMF (G : RationalMatrixFunction d m n) : Prop :=
  (∀ k : Fin (d + 1), IsSkewSymm (G.polyCoeff k)) ∧ (∀ j : Fin m, IsSkewSymm (G.ratCoeff j))

/-- Hermitian RMF (Table 1): $A_k^* = A_k$, and for each $j$,
$\overline{w_j(z)} = w_j(\overline{z})$ and $E_j^* = E_j$. -/
@[expose] def IsHermitianRMF (G : RationalMatrixFunction d m n) : Prop :=
  (∀ k : Fin (d + 1), (G.polyCoeff k).IsHermitian) ∧
  (∀ j : Fin m, (∀ z : ℂ, star (G.weight j z) = G.weight j (star z)) ∧
    (G.ratCoeff j).IsHermitian)

/-- Definitional expansion of `IsHermitianRMF`. -/
theorem isHermitianRMF_def (G : RationalMatrixFunction d m n) :
    G.IsHermitianRMF ↔
      (∀ k : Fin (d + 1), (G.polyCoeff k).IsHermitian) ∧
      (∀ j : Fin m, (∀ z : ℂ, star (G.weight j z) = G.weight j (star z)) ∧
        (G.ratCoeff j).IsHermitian) := by
  exact (Iff.rfl : G.IsHermitianRMF ↔ _)

/-- Skew-Hermitian RMF (Table 1): $A_k^* = -A_k$, and for each $j$,
$\overline{w_j(z)} = w_j(\overline{z})$ and $E_j^* = -E_j$. -/
@[expose] def IsSkewHermitianRMF (G : RationalMatrixFunction d m n) : Prop :=
  (∀ k : Fin (d + 1), IsSkewHermitian (G.polyCoeff k)) ∧
  (∀ j : Fin m, (∀ z : ℂ, star (G.weight j z) = G.weight j (star z)) ∧
    IsSkewHermitian (G.ratCoeff j))

/-- Definitional expansion of `IsSkewHermitianRMF`. -/
theorem isSkewHermitianRMF_def (G : RationalMatrixFunction d m n) :
    G.IsSkewHermitianRMF ↔
      (∀ k : Fin (d + 1), IsSkewHermitian (G.polyCoeff k)) ∧
      (∀ j : Fin m, (∀ z : ℂ, star (G.weight j z) = G.weight j (star z)) ∧
        IsSkewHermitian (G.ratCoeff j)) := by
  exact (Iff.rfl : G.IsSkewHermitianRMF ↔ _)

/-- $*$-even RMF (Table 1): $A_k^* = (-1)^k A_k$, and each $j$ satisfies either
$\overline{w_j(-z)} = w_j(\overline{z})$ with $E_j^* = E_j$ or
$\overline{w_j(-z)} = -w_j(\overline{z})$ with $E_j^* = -E_j$. -/
@[expose] def IsStarEvenRMF (G : RationalMatrixFunction d m n) : Prop :=
  (∀ k : Fin (d + 1), (G.polyCoeff k)ᴴ = ((-1 : ℂ) ^ k.1) • G.polyCoeff k) ∧
  (∀ j : Fin m,
    ((∀ z : ℂ, star (G.weight j (-z)) = G.weight j (star z)) ∧ (G.ratCoeff j).IsHermitian) ∨
    ((∀ z : ℂ, star (G.weight j (-z)) = -G.weight j (star z)) ∧
      IsSkewHermitian (G.ratCoeff j)))

/-- $*$-odd RMF (Table 1): $A_k^* = (-1)^{k+1} A_k$, and each $j$ satisfies either
$\overline{w_j(-z)} = -w_j(\overline{z})$ with $E_j^* = E_j$ or
$\overline{w_j(-z)} = w_j(\overline{z})$ with $E_j^* = -E_j$. -/
@[expose] def IsStarOddRMF (G : RationalMatrixFunction d m n) : Prop :=
  (∀ k : Fin (d + 1), (G.polyCoeff k)ᴴ = ((-1 : ℂ) ^ (k.1 + 1)) • G.polyCoeff k) ∧
  (∀ j : Fin m,
    ((∀ z : ℂ, star (G.weight j (-z)) = -G.weight j (star z)) ∧ (G.ratCoeff j).IsHermitian) ∨
    ((∀ z : ℂ, star (G.weight j (-z)) = G.weight j (star z)) ∧
      IsSkewHermitian (G.ratCoeff j)))

/-- $T$-even RMF (Table 1): $A_k^T = (-1)^k A_k$, and each $j$ satisfies either
$w_j(-z) = w_j(z)$ with $E_j^T = E_j$ or $w_j(-z) = -w_j(z)$ with $E_j^T = -E_j$. -/
@[expose] def IsTEvenRMF (G : RationalMatrixFunction d m n) : Prop :=
  (∀ k : Fin (d + 1), (G.polyCoeff k)ᵀ = ((-1 : ℂ) ^ k.1) • G.polyCoeff k) ∧
  (∀ j : Fin m,
    ((∀ z : ℂ, G.weight j (-z) = G.weight j z) ∧ (G.ratCoeff j).IsSymm) ∨
    ((∀ z : ℂ, G.weight j (-z) = -G.weight j z) ∧ IsSkewSymm (G.ratCoeff j)))

/-- $T$-odd RMF (Table 1): $A_k^T = (-1)^{k+1} A_k$, and each $j$ satisfies either
$w_j(-z) = -w_j(z)$ with $E_j^T = E_j$ or $w_j(-z) = w_j(z)$ with $E_j^T = -E_j$. -/
@[expose] def IsTOddRMF (G : RationalMatrixFunction d m n) : Prop :=
  (∀ k : Fin (d + 1), (G.polyCoeff k)ᵀ = ((-1 : ℂ) ^ (k.1 + 1)) • G.polyCoeff k) ∧
  (∀ j : Fin m,
    ((∀ z : ℂ, G.weight j (-z) = -G.weight j z) ∧ (G.ratCoeff j).IsSymm) ∨
    ((∀ z : ℂ, G.weight j (-z) = G.weight j z) ∧ IsSkewSymm (G.ratCoeff j)))

/-- $*$-palindromic RMF (Table 1): $A_k^* = A_{d-k}$, $E_j^* = E_j$, and
$\overline{w_j(z)} = \overline{z}^d w_j(1/\overline{z})$ for $z \neq 0$. -/
@[expose] def IsStarPalindromicRMF (G : RationalMatrixFunction d m n) : Prop :=
  (∀ k : Fin (d + 1), (G.polyCoeff k)ᴴ = G.polyCoeff k.rev) ∧
  (∀ j : Fin m,
    (∀ z : ℂ, z ≠ 0 → star (G.weight j z) = (star z) ^ d * G.weight j ((star z)⁻¹)) ∧
    (G.ratCoeff j).IsHermitian)

/-- $T$-palindromic RMF (Table 1): $A_k^T = A_{d-k}$, $E_j^T = E_j$, and
$w_j(z) = z^d w_j(1/z)$ for $z \neq 0$. -/
@[expose] def IsTPalindromicRMF (G : RationalMatrixFunction d m n) : Prop :=
  (∀ k : Fin (d + 1), (G.polyCoeff k)ᵀ = G.polyCoeff k.rev) ∧
  (∀ j : Fin m,
    (∀ z : ℂ, z ≠ 0 → G.weight j z = z ^ d * G.weight j (z⁻¹)) ∧
    (G.ratCoeff j).IsSymm)

end RationalMatrixFunction

end RationalMatrixFunctions

/-! ### Perturbation Tuples, Structure Sets, and Structured Condition Numbers -/

section ConditionNumber

/-- Perturbation tuple $(\Delta_{A_0}, \dots, \Delta_{A_d}, \Delta_{E_1}, \dots, \Delta_{E_m})
\in (\mathbb{C}^{n \times n})^{d+m+1}$. -/
@[ext]
structure PerturbationTuple (d m n : ℕ) where
  /-- Polynomial coefficient perturbations $\Delta_{A_0}, \dots, \Delta_{A_d}$. -/
  dPoly : Fin (d + 1) → Matrix (Fin n) (Fin n) ℂ
  /-- Rational coefficient perturbations $\Delta_{E_1}, \dots, \Delta_{E_m}$. -/
  dRat : Fin m → Matrix (Fin n) (Fin n) ℂ

namespace PerturbationTuple

variable {d m n : ℕ}

instance : Zero (PerturbationTuple d m n) where
  zero := ⟨0, 0⟩

instance : Add (PerturbationTuple d m n) where
  add P Q := ⟨P.dPoly + Q.dPoly, P.dRat + Q.dRat⟩

instance : SMul ℂ (PerturbationTuple d m n) where
  smul c P := ⟨c • P.dPoly, c • P.dRat⟩

instance : SMul ℝ (PerturbationTuple d m n) where
  smul r P := ⟨(r : ℂ) • P.dPoly, (r : ℂ) • P.dRat⟩

/-- Evaluated perturbation $\Delta G(z) = \sum_{k=0}^d z^k \Delta_{A_k} +
\sum_{j=1}^m w_j(z) \Delta_{E_j}$ at $z \in \mathbb{C}$. -/
@[expose] noncomputable def evalAt (dG : PerturbationTuple d m n) (G : RationalMatrixFunction d m n)
    (z : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  MatrixPolynomial.eval dG.dPoly z + ∑ j : Fin m, G.weight j z • dG.dRat j

/-- Definitional expansion of `PerturbationTuple.evalAt`. -/
theorem evalAt_def (dG : PerturbationTuple d m n) (G : RationalMatrixFunction d m n)
    (z : ℂ) :
    dG.evalAt G z = MatrixPolynomial.eval dG.dPoly z + ∑ j : Fin m, G.weight j z • dG.dRat j :=
  rfl

/-- Unit-ball constraint $\|\Delta G\|_{2,\infty} \le 1$, i.e., $\|\Delta_{A_k}\|_2 \le 1$ and
$\|\Delta_{E_j}\|_2 \le 1$ for all $k, j$. -/
@[expose] def InUnitBall (dG : PerturbationTuple d m n) : Prop :=
  (∀ k : Fin (d + 1), ‖dG.dPoly k‖ ≤ 1) ∧ (∀ j : Fin m, ‖dG.dRat j‖ ≤ 1)

/-- Ball constraint $\|\Delta G\|_{2,\infty} \le \varepsilon$, i.e.,
$\|\Delta_{A_k}\|_2 \le \varepsilon$ and $\|\Delta_{E_j}\|_2 \le \varepsilon$ for all $k, j$. -/
@[expose] def InBall (dG : PerturbationTuple d m n) (ε : ℝ) : Prop :=
  (∀ k : Fin (d + 1), ‖dG.dPoly k‖ ≤ ε) ∧ (∀ j : Fin m, ‖dG.dRat j‖ ≤ ε)

theorem inBall_one_iff (dG : PerturbationTuple d m n) : dG.InBall 1 ↔ dG.InUnitBall := by
  exact (Iff.rfl : dG.InBall 1 ↔ dG.InUnitBall)

theorem zero_inUnitBall : (0 : PerturbationTuple d m n).InUnitBall :=
  ⟨fun _ ↦ by change ‖(0 : Matrix (Fin n) (Fin n) ℂ)‖ ≤ 1; simp,
   fun _ ↦ by change ‖(0 : Matrix (Fin n) (Fin n) ℂ)‖ ≤ 1; simp⟩

theorem zero_inBall {ε : ℝ} (hε : 0 ≤ ε) : (0 : PerturbationTuple d m n).InBall ε :=
  ⟨fun _ ↦ by change ‖(0 : Matrix (Fin n) (Fin n) ℂ)‖ ≤ ε; simpa,
   fun _ ↦ by change ‖(0 : Matrix (Fin n) (Fin n) ℂ)‖ ≤ ε; simpa⟩

theorem inBall_smul {r : ℝ} (hr : 0 ≤ r) {dG : PerturbationTuple d m n}
    (hdG : dG.InUnitBall) : (r • dG).InBall r := by
  refine ⟨fun k ↦ ?_, fun j ↦ ?_⟩
  · change ‖(r : ℂ) • dG.dPoly k‖ ≤ r
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr]
    exact mul_le_of_le_one_right hr (hdG.1 k)
  · change ‖(r : ℂ) • dG.dRat j‖ ≤ r
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr]
    exact mul_le_of_le_one_right hr (hdG.2 j)

theorem inUnitBall_smul_inv {ε : ℝ} (hε : 0 < ε) {dG : PerturbationTuple d m n}
    (hdG : dG.InBall ε) : (ε⁻¹ • dG).InUnitBall := by
  refine ⟨fun k ↦ ?_, fun j ↦ ?_⟩
  · change ‖((ε⁻¹ : ℝ) : ℂ) • dG.dPoly k‖ ≤ 1
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hε.le)]
    exact inv_mul_le_one_of_le₀ (hdG.1 k) hε.le
  · change ‖((ε⁻¹ : ℝ) : ℂ) • dG.dRat j‖ ≤ 1
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hε.le)]
    exact inv_mul_le_one_of_le₀ (hdG.2 j) hε.le

theorem evalAt_zero (G : RationalMatrixFunction d m n) (z : ℂ) :
    (0 : PerturbationTuple d m n).evalAt G z = 0 := by
  change MatrixPolynomial.eval (0 : Fin (d + 1) → Matrix (Fin n) (Fin n) ℂ) z +
    ∑ j : Fin m, G.weight j z • (0 : Matrix (Fin n) (Fin n) ℂ) = 0
  simp

theorem evalAt_smul (c : ℂ) (dG : PerturbationTuple d m n) (G : RationalMatrixFunction d m n)
    (z : ℂ) : (c • dG).evalAt G z = c • dG.evalAt G z := by
  change MatrixPolynomial.eval (c • dG.dPoly) z +
      ∑ j : Fin m, G.weight j z • (c • dG.dRat j) =
    c • (MatrixPolynomial.eval dG.dPoly z + ∑ j : Fin m, G.weight j z • dG.dRat j)
  ext r c'
  simp only [MatrixPolynomial.eval_def, Matrix.add_apply, Matrix.sum_apply,
    Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  refine congrArg₂ (· + ·) ?_ ?_ <;>
    refine Finset.sum_congr rfl fun _ _ ↦ by ring

end PerturbationTuple

variable {d m n : ℕ}

/-- Real cone predicate on a perturbation set $\mathbb{S}$: contains $0$ and is closed under
positive real scaling. Every real subspace (including `Set.univ` and all ten Table 1 classes)
satisfies `IsRealCone`. -/
structure IsRealCone (S : Set (PerturbationTuple d m n)) : Prop where
  /-- The zero perturbation tuple belongs to `S`. -/
  zero_mem : (0 : PerturbationTuple d m n) ∈ S
  /-- `S` is closed under positive real scalar multiplication. -/
  smul_pos_mem : ∀ {r : ℝ}, 0 < r → ∀ {P : PerturbationTuple d m n}, P ∈ S → r • P ∈ S

theorem univ_isRealCone : IsRealCone (Set.univ : Set (PerturbationTuple d m n)) where
  zero_mem := Set.mem_univ _
  smul_pos_mem _ _ _ := Set.mem_univ _

/-- Symmetric perturbation set $\mathrm{Sym}(n)^{d+m+1}$. -/
@[expose] def symSet (d m n : ℕ) : Set (PerturbationTuple d m n) :=
  {dG | (∀ k : Fin (d + 1), (dG.dPoly k).IsSymm) ∧ (∀ j : Fin m, (dG.dRat j).IsSymm)}

/-- Skew-symmetric perturbation set $\mathrm{Ssym}(n)^{d+m+1}$. -/
@[expose] def ssymSet (d m n : ℕ) : Set (PerturbationTuple d m n) :=
  {dG | (∀ k : Fin (d + 1), IsSkewSymm (dG.dPoly k)) ∧ (∀ j : Fin m, IsSkewSymm (dG.dRat j))}

/-- Hermitian perturbation set $\mathrm{Herm}(n)^{d+m+1}$. -/
@[expose] def hermSet (d m n : ℕ) : Set (PerturbationTuple d m n) :=
  {dG | (∀ k : Fin (d + 1), (dG.dPoly k).IsHermitian) ∧ (∀ j : Fin m, (dG.dRat j).IsHermitian)}

/-- Skew-Hermitian perturbation set $\mathrm{SHerm}(n)^{d+m+1}$. -/
@[expose] def shermSet (d m n : ℕ) : Set (PerturbationTuple d m n) :=
  {dG | (∀ k : Fin (d + 1), IsSkewHermitian (dG.dPoly k)) ∧
    (∀ j : Fin m, IsSkewHermitian (dG.dRat j))}

/-- $*$-even perturbation set $\mathbb{S}_e$ (Section 3.2) parameterized by parity flags
`isEvenWeight : Fin m → Bool` (true when $\overline{w_j(-z)} = w_j(\overline{z})$). -/
@[expose]
def starEvenSet (d m n : ℕ) (isEvenWeight : Fin m → Bool) :
    Set (PerturbationTuple d m n) :=
  {dG | (∀ k : Fin (d + 1), (dG.dPoly k)ᴴ = ((-1 : ℂ) ^ k.1) • dG.dPoly k) ∧
    (∀ j : Fin m, if isEvenWeight j then (dG.dRat j).IsHermitian
      else IsSkewHermitian (dG.dRat j))}

/-- $*$-odd perturbation set $\mathbb{S}_o$ (Section 3.2) parameterized by parity flags
`isOddWeight : Fin m → Bool` (true when $\overline{w_j(-z)} = -w_j(\overline{z})$). -/
@[expose]
def starOddSet (d m n : ℕ) (isOddWeight : Fin m → Bool) :
    Set (PerturbationTuple d m n) :=
  {dG | (∀ k : Fin (d + 1), (dG.dPoly k)ᴴ = ((-1 : ℂ) ^ (k.1 + 1)) • dG.dPoly k) ∧
    (∀ j : Fin m, if isOddWeight j then (dG.dRat j).IsHermitian
      else IsSkewHermitian (dG.dRat j))}

/-- $T$-even perturbation set $\mathbb{S}_e$ (Section 3.3, `(3.16)`), where `isEven : Fin m → Bool`
indicates $j \in X_e$ ($w_j$ even) vs $j \in X_o$ ($w_j$ odd). -/
@[expose]
def tEvenSet (d m n : ℕ) (isEven : Fin m → Bool) : Set (PerturbationTuple d m n) :=
  {dG | (∀ k : Fin (d + 1), (dG.dPoly k)ᵀ = ((-1 : ℂ) ^ k.1) • dG.dPoly k) ∧
    (∀ j : Fin m, if isEven j then (dG.dRat j).IsSymm else IsSkewSymm (dG.dRat j))}

/-- $T$-odd perturbation set $\mathbb{S}_o$ (Section 3.3, `(3.17)`), where `isEven : Fin m → Bool`
indicates $j \in X_e$ ($w_j$ even) vs $j \in X_o$ ($w_j$ odd). -/
@[expose]
def tOddSet (d m n : ℕ) (isEven : Fin m → Bool) : Set (PerturbationTuple d m n) :=
  {dG | (∀ k : Fin (d + 1), (dG.dPoly k)ᵀ = ((-1 : ℂ) ^ (k.1 + 1)) • dG.dPoly k) ∧
    (∀ j : Fin m, if isEven j then IsSkewSymm (dG.dRat j) else (dG.dRat j).IsSymm)}

/-- $*$-palindromic perturbation set $\mathrm{Pal}_*$ (Section 3.4, `(3.26)`). -/
@[expose]
def starPalSet (d m n : ℕ) : Set (PerturbationTuple d m n) :=
  {dG | (∀ k : Fin (d + 1), (dG.dPoly k)ᴴ = dG.dPoly k.rev) ∧
    (∀ j : Fin m, (dG.dRat j).IsHermitian)}

/-- $T$-palindromic perturbation set $\mathrm{Pal}_T$ (Section 3.4, `(3.27)`). -/
@[expose]
def tPalSet (d m n : ℕ) : Set (PerturbationTuple d m n) :=
  {dG | (∀ k : Fin (d + 1), (dG.dPoly k)ᵀ = dG.dPoly k.rev) ∧
    (∀ j : Fin m, (dG.dRat j).IsSymm)}

/-- Set of normalized eigenvalue displacements $|\Delta \lambda| / \varepsilon$ at locality
radius $\delta > 0$ and perturbation bound $\varepsilon > 0$ from Definition 2.2:
$(G(\lambda + \Delta \lambda) + \Delta G(\lambda + \Delta \lambda))(x + \Delta x) = 0$
with $\|\Delta \lambda\| \le \delta$, $\|\Delta x\| \le \delta$, $\Delta G \in \mathbb{S}$, and
$\|\Delta G\|_{2,\infty} \le \varepsilon$. -/
@[expose]
def perturbedEigenSet (S : Set (PerturbationTuple d m n)) (G : RationalMatrixFunction d m n)
    (lam : ℂ) (x : EuclideanSpace ℂ (Fin n)) (δ ε : ℝ) : Set ℝ :=
  {r : ℝ | ∃ (dlam : ℂ) (dx : EuclideanSpace ℂ (Fin n)) (dG : PerturbationTuple d m n),
    ‖dlam‖ ≤ δ ∧ ‖dx‖ ≤ δ ∧ dG ∈ S ∧ dG.InBall ε ∧
    (G.eval (lam + dlam) + dG.evalAt G (lam + dlam)).toEuclideanLin (x + dx) = 0 ∧
    r = ‖dlam‖ / ε}

/-- Structured eigenvalue condition number $\kappa^{\mathbb{S}}(\lambda, G)$ (Definition 2.2):
$$\kappa^{\mathbb{S}}(\lambda, G) = \lim_{\delta \to 0^+} \limsup_{\varepsilon \to 0^+}
\sup \left\{ \frac{|\Delta \lambda|}{\varepsilon} :
(G(\lambda + \Delta \lambda) + \Delta G(\lambda + \Delta \lambda))(x + \Delta x) = 0,\;
\Delta G \in \mathbb{S},\; \|\Delta G\|_{2,\infty} \le \varepsilon,\;
|\Delta \lambda|, \|\Delta x\| \le \delta \right\}.$$ -/
@[expose]
noncomputable def scond (S : Set (PerturbationTuple d m n)) (G : RationalMatrixFunction d m n)
    (lam : ℂ) (x _y : EuclideanSpace ℂ (Fin n)) : ℝ :=
  Filter.liminf (fun δ ↦
    Filter.limsup (fun ε ↦ sSup (perturbedEigenSet S G lam x δ ε))
      (nhdsWithin 0 (Set.Ioi 0)))
    (nhdsWithin 0 (Set.Ioi 0))

/-- Definitional expansion of `scond`. -/
theorem scond_def (S : Set (PerturbationTuple d m n)) (G : RationalMatrixFunction d m n)
    (lam : ℂ) (x y : EuclideanSpace ℂ (Fin n)) :
    scond S G lam x y =
      Filter.liminf (fun δ ↦
        Filter.limsup (fun ε ↦ sSup (perturbedEigenSet S G lam x δ ε))
          (nhdsWithin 0 (Set.Ioi 0)))
        (nhdsWithin 0 (Set.Ioi 0)) := rfl

/-- First-order variational eigenvalue condition number (Equation `(2.7)`):
$$\frac{\sup \{ |y^* \Delta G(\lambda) x| :
  \Delta G \in \mathbb{S},\, \|\Delta G\|_{2,\infty} \le 1 \}}
{|y^* G'(\lambda) x|}.$$ -/
@[expose]
noncomputable def scondVar (S : Set (PerturbationTuple d m n)) (G : RationalMatrixFunction d m n)
    (lam : ℂ) (x y : EuclideanSpace ℂ (Fin n)) : ℝ :=
  (sSup {r : ℝ | ∃ dG ∈ S, dG.InUnitBall ∧
    r = ‖⟪y, (dG.evalAt G lam).toEuclideanLin x⟫_ℂ‖}) /
    ‖⟪y, (G.derivEval lam).toEuclideanLin x⟫_ℂ‖

/-- Definitional expansion of `scondVar`. -/
theorem scondVar_def (S : Set (PerturbationTuple d m n)) (G : RationalMatrixFunction d m n)
    (lam : ℂ) (x y : EuclideanSpace ℂ (Fin n)) :
    scondVar S G lam x y =
      (sSup {r : ℝ | ∃ dG ∈ S, dG.InUnitBall ∧
        r = ‖⟪y, (dG.evalAt G lam).toEuclideanLin x⟫_ℂ‖}) /
        ‖⟪y, (G.derivEval lam).toEuclideanLin x⟫_ℂ‖ := rfl

/-- Unstructured eigenvalue condition number
$\kappa(\lambda, G) = \kappa^{(\mathbb{C}^{n \times n})^{d+m+1}}(\lambda, G)$. -/
@[expose] noncomputable def ucond (G : RationalMatrixFunction d m n)
    (lam : ℂ) (x y : EuclideanSpace ℂ (Fin n)) : ℝ :=
  scond Set.univ G lam x y

/-- Definitional expansion of `ucond`. -/
theorem ucond_def (G : RationalMatrixFunction d m n)
    (lam : ℂ) (x y : EuclideanSpace ℂ (Fin n)) :
    ucond G lam x y = scond Set.univ G lam x y := rfl

/-- Unstructured weight sum
$\alpha(\lambda, G) = \sum_{k=0}^d |\lambda|^k + \sum_{j=1}^m |w_j(\lambda)|$. -/
@[expose] noncomputable def unstrWeightSum (G : RationalMatrixFunction d m n) (lam : ℂ) : ℝ :=
  (∑ k : Fin (d + 1), ‖lam‖ ^ k.1) + ∑ j : Fin m, ‖G.weight j lam‖

/-- Definitional expansion of `unstrWeightSum`. -/
theorem unstrWeightSum_def (G : RationalMatrixFunction d m n) (lam : ℂ) :
    unstrWeightSum G lam =
      (∑ k : Fin (d + 1), ‖lam‖ ^ k.1) + ∑ j : Fin m, ‖G.weight j lam‖ := rfl

theorem unstrWeightSum_pos (G : RationalMatrixFunction d m n) (lam : ℂ) :
    0 < unstrWeightSum G lam := by
  unfold unstrWeightSum
  have h0 : (0 : ℝ) < ∑ k : Fin (d + 1), ‖lam‖ ^ k.1 := by
    rw [Fin.sum_univ_succ]
    have hnonneg : 0 ≤ ∑ k : Fin d, ‖lam‖ ^ k.succ.1 :=
      Finset.sum_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg lam) _
    simp only [Fin.val_zero, pow_zero]
    linarith
  have h1 : 0 ≤ ∑ j : Fin m, ‖G.weight j lam‖ :=
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  linarith

theorem norm_inner_evalAt_le (dG : PerturbationTuple d m n)
    (hdG : dG.InUnitBall) (G : RationalMatrixFunction d m n) (lam : ℂ)
    {x y : EuclideanSpace ℂ (Fin n)} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖⟪y, (dG.evalAt G lam).toEuclideanLin x⟫_ℂ‖ ≤ unstrWeightSum G lam := by
  have hmat_bound (M : Matrix (Fin n) (Fin n) ℂ) :
      ‖⟪y, M.toEuclideanLin x⟫_ℂ‖ ≤ ‖M‖ := by
    have hcs := norm_inner_le_norm (𝕜 := ℂ) y (M.toEuclideanLin x)
    have hop : ‖M.toEuclideanLin x‖ ≤ ‖M‖ * ‖x‖ := Matrix.l2_opNorm_mulVec M x
    rw [hy] at hcs
    rw [hx] at hop
    linarith
  have hpoly : ‖⟪y, (MatrixPolynomial.eval dG.dPoly lam).toEuclideanLin x⟫_ℂ‖ ≤
      ∑ k : Fin (d + 1), ‖lam‖ ^ k.1 := by
    have heq : (MatrixPolynomial.eval dG.dPoly lam).toEuclideanLin x =
        ∑ k : Fin (d + 1), (lam ^ k.1) • (dG.dPoly k).toEuclideanLin x := by
      apply WithLp.ofLp_injective 2
      ext i
      simp [MatrixPolynomial.eval_def, Matrix.toLpLin_apply]
    rw [heq, inner_sum (𝕜 := ℂ)]
    calc ‖∑ k : Fin (d + 1), ⟪y, (lam ^ k.1) • (dG.dPoly k).toEuclideanLin x⟫_ℂ‖
        ≤ ∑ k : Fin (d + 1), ‖⟪y, (lam ^ k.1) • (dG.dPoly k).toEuclideanLin x⟫_ℂ‖ :=
          norm_sum_le _ _
      _ = ∑ k : Fin (d + 1), ‖lam‖ ^ k.1 * ‖⟪y, (dG.dPoly k).toEuclideanLin x⟫_ℂ‖ := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [inner_smul_right, norm_mul, norm_pow]
      _ ≤ ∑ k : Fin (d + 1), ‖lam‖ ^ k.1 * 1 := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          exact mul_le_mul_of_nonneg_left
            ((hmat_bound (dG.dPoly k)).trans (hdG.1 k)) (pow_nonneg (norm_nonneg lam) _)
      _ = ∑ k : Fin (d + 1), ‖lam‖ ^ k.1 := by simp
  have hrat : ‖⟪y, (∑ j : Fin m, G.weight j lam • dG.dRat j).toEuclideanLin x⟫_ℂ‖ ≤
      ∑ j : Fin m, ‖G.weight j lam‖ := by
    have heq : (∑ j : Fin m, G.weight j lam • dG.dRat j).toEuclideanLin x =
        ∑ j : Fin m, G.weight j lam • (dG.dRat j).toEuclideanLin x := by
      apply WithLp.ofLp_injective 2
      ext i
      simp [Matrix.toLpLin_apply]
    rw [heq, inner_sum (𝕜 := ℂ)]
    calc ‖∑ j : Fin m, ⟪y, G.weight j lam • (dG.dRat j).toEuclideanLin x⟫_ℂ‖
        ≤ ∑ j : Fin m, ‖⟪y, G.weight j lam • (dG.dRat j).toEuclideanLin x⟫_ℂ‖ :=
          norm_sum_le _ _
      _ = ∑ j : Fin m, ‖G.weight j lam‖ * ‖⟪y, (dG.dRat j).toEuclideanLin x⟫_ℂ‖ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [inner_smul_right, norm_mul]
      _ ≤ ∑ j : Fin m, ‖G.weight j lam‖ * 1 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          exact mul_le_mul_of_nonneg_left
            ((hmat_bound (dG.dRat j)).trans (hdG.2 j)) (norm_nonneg _)
      _ = ∑ j : Fin m, ‖G.weight j lam‖ := by simp
  have hsplit : (dG.evalAt G lam).toEuclideanLin x =
      (MatrixPolynomial.eval dG.dPoly lam).toEuclideanLin x +
        (∑ j : Fin m, G.weight j lam • dG.dRat j).toEuclideanLin x := by
    apply WithLp.ofLp_injective 2
    ext i
    simp [PerturbationTuple.evalAt, Matrix.toLpLin_apply]
  rw [hsplit, inner_add_right]
  exact (norm_add_le _ _).trans (add_le_add hpoly hrat)

theorem scond_set_nonempty_bddAbove {S : Set (PerturbationTuple d m n)}
    (h0 : (0 : PerturbationTuple d m n) ∈ S) (G : RationalMatrixFunction d m n) (lam : ℂ)
    {x y : EuclideanSpace ℂ (Fin n)} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    {r : ℝ | ∃ dG ∈ S, dG.InUnitBall ∧
      r = ‖⟪y, (dG.evalAt G lam).toEuclideanLin x⟫_ℂ‖}.Nonempty ∧
    BddAbove {r : ℝ | ∃ dG ∈ S, dG.InUnitBall ∧
      r = ‖⟪y, (dG.evalAt G lam).toEuclideanLin x⟫_ℂ‖} := by
  refine ⟨⟨0, 0, h0, PerturbationTuple.zero_inUnitBall, by simp [PerturbationTuple.evalAt_zero]⟩,
    ⟨unstrWeightSum G lam, ?_⟩⟩
  rintro r ⟨dG, _, hdG, rfl⟩
  exact norm_inner_evalAt_le dG hdG G lam hx hy

theorem scondVar_le_ucondVar {S : Set (PerturbationTuple d m n)}
    (h0 : (0 : PerturbationTuple d m n) ∈ S) (G : RationalMatrixFunction d m n) (lam : ℂ)
    {x y : EuclideanSpace ℂ (Fin n)} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    scondVar S G lam x y ≤ scondVar Set.univ G lam x y := by
  unfold scondVar
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  have ⟨hneS, _⟩ := scond_set_nonempty_bddAbove h0 G lam hx hy
  have ⟨_, hbddU⟩ :=
    scond_set_nonempty_bddAbove (Set.mem_univ (0 : PerturbationTuple d m n)) G lam hx hy
  refine csSup_le_csSup hbddU hneS ?_
  rintro r ⟨dG, _, hdG, rfl⟩
  exact ⟨dG, Set.mem_univ _, hdG, rfl⟩

/-- Rank-1 matrix $y x^*$ as a `Matrix (Fin n) (Fin n) ℂ`. -/
@[expose] def outerMatrix (y x : EuclideanSpace ℂ (Fin n)) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.vecMulVec y.ofLp (star x.ofLp)

/-- Definitional expansion of `outerMatrix`. -/
theorem outerMatrix_def (y x : EuclideanSpace ℂ (Fin n)) :
    outerMatrix y x = Matrix.vecMulVec y.ofLp (star x.ofLp) := rfl

theorem l2OpNorm_outerMatrix {y x : EuclideanSpace ℂ (Fin n)}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : ‖outerMatrix y x‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  have hv : (outerMatrix y x).toEuclideanLin v = ⟪x, v⟫_ℂ • y := by
    apply WithLp.ofLp_injective 2
    ext i
    simp only [Matrix.toLpLin_apply, outerMatrix, Matrix.mulVec, Matrix.vecMulVec_apply,
      dotProduct, Pi.star_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply,
      RCLike.inner_apply, ← RCLike.star_def]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  change ‖(outerMatrix y x).toEuclideanLin v‖ ≤ 1 * ‖v‖
  rw [hv, norm_smul, hy, mul_one, one_mul]
  have hcs := norm_inner_le_norm (𝕜 := ℂ) x v
  rw [hx, one_mul] at hcs
  exact hcs

theorem inner_outerMatrix_self {y x : EuclideanSpace ℂ (Fin n)}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : ⟪y, (outerMatrix y x).toEuclideanLin x⟫_ℂ = 1 := by
  have hxv : (outerMatrix y x).toEuclideanLin x = ⟪x, x⟫_ℂ • y := by
    apply WithLp.ofLp_injective 2
    ext i
    simp only [Matrix.toLpLin_apply, outerMatrix, Matrix.mulVec, Matrix.vecMulVec_apply,
      dotProduct, Pi.star_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply,
      RCLike.inner_apply, ← RCLike.star_def]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hxnorm : ⟪x, x⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hx]; norm_num
  have hynorm : ⟪y, y⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hy]; norm_num
  rw [hxv, hxnorm, one_smul, hynorm]

/-- Closed-form expression for the variational unstructured condition number `scondVar Set.univ`. -/
theorem ucondVar_eq (G : RationalMatrixFunction d m n) {lam : ℂ}
    {x y : EuclideanSpace ℂ (Fin n)} (htrip : G.IsEigenTriplet lam x y) :
    scondVar Set.univ G lam x y =
      unstrWeightSum G lam / ‖⟪y, (G.derivEval lam).toEuclideanLin x⟫_ℂ‖ := by
  obtain ⟨_, hx1, hy1, _, _⟩ := htrip
  unfold scondVar
  congr 1
  have ⟨hne, hbdd⟩ :=
    scond_set_nonempty_bddAbove (Set.mem_univ (0 : PerturbationTuple d m n)) G lam hx1 hy1
  refine le_antisymm (csSup_le hne ?_) (le_csSup hbdd ?_)
  · rintro r ⟨dG, _, hdG, rfl⟩
    exact norm_inner_evalAt_le dG hdG G lam hx1 hy1
  · let M := outerMatrix y x
    have hM_norm : ‖M‖ ≤ 1 := l2OpNorm_outerMatrix hx1 hy1
    have hM_inner : ⟪y, M.toEuclideanLin x⟫_ℂ = 1 := inner_outerMatrix_self hx1 hy1
    let dG : PerturbationTuple d m n :=
      ⟨fun k ↦ csign (lam ^ k.1) • M, fun j ↦ csign (G.weight j lam) • M⟩
    refine ⟨dG, Set.mem_univ _, ⟨fun k ↦ ?_, fun j ↦ ?_⟩, ?_⟩
    · rw [norm_smul, norm_csign, one_mul]; exact hM_norm
    · rw [norm_smul, norm_csign, one_mul]; exact hM_norm
    · have heval : (dG.evalAt G lam).toEuclideanLin x =
          (∑ k : Fin (d + 1), (lam ^ k.1 * csign (lam ^ k.1)) • M.toEuclideanLin x) +
          (∑ j : Fin m, (G.weight j lam * csign (G.weight j lam)) • M.toEuclideanLin x) := by
        apply WithLp.ofLp_injective 2
        ext i
        simp only [PerturbationTuple.evalAt, MatrixPolynomial.eval_def, dG, Matrix.toLpLin_apply,
          Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.mulVec, dotProduct,
          PiLp.add_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum,
          WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply]
        refine congrArg₂ (· + ·) ?_ ?_
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ ↦ by ring
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ ↦ by ring
      rw [heval, inner_add_right, inner_sum (𝕜 := ℂ), inner_sum (𝕜 := ℂ)]
      simp only [inner_smul_right, hM_inner, mul_one, self_mul_csign, ← Complex.ofReal_sum,
        ← Complex.ofReal_add, Complex.norm_real, norm_pow]
      symm
      exact Real.norm_of_nonneg (unstrWeightSum_pos G lam).le

end ConditionNumber

end Papers.arxiv_2509_21101
