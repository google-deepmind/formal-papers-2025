module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Li, Xinyi Chen, Hao Liu, "Hexagonal and
   k-hexagonal graph's normalized Laplacian spectrum and applications", arXiv:2504.12781,
   https://arxiv.org/abs/2504.12781. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Characteristic Polynomial Factors, Root Separation, and Vieta Identities

Algebraic and analytic properties (under standard Lean axioms) of the polynomials governing the
normalized Laplacian characteristic polynomial of $H^k(G)$ and $H_n^k(G)$:

1. **Polynomial definitions and exact factorizations**: `detPoly`, `q5Poly`, `q3Poly`, `phiPoly`,
   `fiberPoly`, `fiberCubic`, `r0Poly`, and `r2Poly`, with exact polynomial identities
   `detPoly_eq`, `schur_diag_poly_eq`, `fiberPoly_one_eq`, `fiberPoly_zero`, `fiberPoly_two`,
   and explicit quadratic root splittings.
2. **Real-rootedness and separation**: positivity of `detPoly.eval x + k` for `2 ≤ k`, sign
   alternation and intermediate-value root construction on `(0, 2)` for `fiberCubic σ` and
   `fiberPoly k σ` (`0 < σ < 2`), uniqueness of the fiber parameter `σ`, and pairwise
   disjointness of all fixed and fiber eigenvalues.
3. **Vieta identities**: exact reciprocal-sum and product identities for the roots of
   `fiberCubic σ` and `fiberPoly k σ` (`0 < σ ≤ 2`).

## Main declarations

- `Papers.«arxiv-2504.12781».detPoly`, `q5Poly`, `q3Poly`, `phiPoly`, `fiberPoly`, `fiberCubic`,
  `r0Poly`, `r2Poly`.
- `Papers.«arxiv-2504.12781».detPoly_eq`, `schur_diag_poly_eq`, `fiberPoly_one_eq`,
  `fiberPoly_zero`, `fiberPoly_two`.
- `Papers.«arxiv-2504.12781».exists_roots_fiberCubic`, `exists_roots_fiberPoly`,
  `q5Poly_root_disjoint`, `q3Poly_root_disjoint`, `r0Poly_root_disjoint`,
  `r2Poly_root_disjoint`.
- `Papers.«arxiv-2504.12781».vieta_fiberCubic`, `vieta_fiberPoly`.

## Source correspondence

Corresponds to the polynomial factorizations, root separation, and Vieta identities (`eq18`,
`eq19`, `eq27`, `eq34`, `eq60`) in Sections 2 and 3 of Hao Li, Xinyi Chen, and Hao Liu,
*"Hexagonal and $k$-hexagonal graph's normalized Laplacian spectrum and applications"*
(`arXiv:2504.12781`).
-/

@[expose] public section

namespace Papers.arxiv_2504_12781

open Polynomial
open scoped BigOperators

/-! ### 1. Polynomial Definitions and Factorizations -/

section PolynomialDefs

private lemma poly_eq_of_eval_eq (p q : ℝ[X]) (h : ∀ x : ℝ, p.eval x = q.eval x) : p = q :=
  Polynomial.eq_of_infinite_eval_eq p q (Set.infinite_univ.mono fun x _ ↦ h x)

/-- Auxiliary quartic polynomial `Det(X) = 16 X^4 - 64 X^3 + 84 X^2 - 40 X + 5`. -/
noncomputable def detPoly : ℝ[X] :=
  C 16 * X ^ 4 - C 64 * X ^ 3 + C 84 * X ^ 2 - C 40 * X + C 5

/-- Definitional expansion of `detPoly`. -/
theorem detPoly_def :
    detPoly = C 16 * X ^ 4 - C 64 * X ^ 3 + C 84 * X ^ 2 - C 40 * X + C 5 := rfl

/-- Evaluation of `detPoly` at a real number `x`. -/
@[simp, grind =]
theorem detPoly_eval (x : ℝ) :
    detPoly.eval x = 16 * x ^ 4 - 64 * x ^ 3 + 84 * x ^ 2 - 40 * x + 5 := by
  simp [detPoly_def]

/-- Quadratic factor `q_5(X) = X^2 - (5 / 2) X + 5 / 4` with roots `(5 ± √5) / 4`. -/
noncomputable def q5Poly : ℝ[X] :=
  X ^ 2 - C (5 / 2 : ℝ) * X + C (5 / 4 : ℝ)

/-- Definitional expansion of `q5Poly`. -/
theorem q5Poly_def : q5Poly = X ^ 2 - C (5 / 2 : ℝ) * X + C (5 / 4 : ℝ) := rfl

/-- Evaluation of `q5Poly` at a real number `x`. -/
@[simp, grind =]
theorem q5Poly_eval (x : ℝ) : q5Poly.eval x = x ^ 2 - (5 / 2 : ℝ) * x + (5 / 4 : ℝ) := by
  simp [q5Poly_def]

/-- Quadratic factor `q_3(X) = X^2 - (3 / 2) X + 1 / 4` with roots `(3 ± √5) / 4`. -/
noncomputable def q3Poly : ℝ[X] :=
  X ^ 2 - C (3 / 2 : ℝ) * X + C (1 / 4 : ℝ)

/-- Definitional expansion of `q3Poly`. -/
theorem q3Poly_def : q3Poly = X ^ 2 - C (3 / 2 : ℝ) * X + C (1 / 4 : ℝ) := rfl

/-- Evaluation of `q3Poly` at a real number `x`. -/
@[simp, grind =]
theorem q3Poly_eval (x : ℝ) : q3Poly.eval x = x ^ 2 - (3 / 2 : ℝ) * x + (1 / 4 : ℝ) := by
  simp [q3Poly_def]

/-- Quintic polynomial `φ_k(X)` arising in the Schur complement of `H^k(G)`:
`(16k + 16) X^5 - (80k + 64) X^4 + (140k + 84) X^3 - (100k + 40) X^2 + (25k + 5) X`. -/
noncomputable def phiPoly (k : ℕ) : ℝ[X] :=
  C ((16 * (k : ℝ) + 16)) * X ^ 5 - C ((80 * (k : ℝ) + 64)) * X ^ 4 +
    C ((140 * (k : ℝ) + 84)) * X ^ 3 - C ((100 * (k : ℝ) + 40)) * X ^ 2 +
    C ((25 * (k : ℝ) + 5)) * X

/-- Definitional expansion of `phiPoly`. -/
theorem phiPoly_def (k : ℕ) :
    phiPoly k =
      C ((16 * (k : ℝ) + 16)) * X ^ 5 - C ((80 * (k : ℝ) + 64)) * X ^ 4 +
        C ((140 * (k : ℝ) + 84)) * X ^ 3 - C ((100 * (k : ℝ) + 40)) * X ^ 2 +
        C ((25 * (k : ℝ) + 5)) * X := rfl

/-- Evaluation of `phiPoly k` at a real number `x`. -/
@[simp, grind =]
theorem phiPoly_eval (k : ℕ) (x : ℝ) :
    (phiPoly k).eval x =
      (16 * (k : ℝ) + 16) * x ^ 5 - (80 * (k : ℝ) + 64) * x ^ 4 +
        (140 * (k : ℝ) + 84) * x ^ 3 - (100 * (k : ℝ) + 40) * x ^ 2 +
        (25 * (k : ℝ) + 5) * x := by
  simp [phiPoly_def]

/-- Monic quintic fiber polynomial `(φ_k(X) - σ (Det(X) + k)) / (16k + 16)` associated to
eigenvalue `σ` of `ℒ(G)`. -/
noncomputable def fiberPoly (k : ℕ) (σ : ℝ) : ℝ[X] :=
  C (1 / (16 * (k : ℝ) + 16)) * (phiPoly k - C σ * (detPoly + C (k : ℝ)))

/-- Definitional expansion of `fiberPoly`. -/
theorem fiberPoly_def (k : ℕ) (σ : ℝ) :
    fiberPoly k σ = C (1 / (16 * (k : ℝ) + 16)) * (phiPoly k - C σ * (detPoly + C (k : ℝ))) :=
  rfl

/-- Evaluation of `fiberPoly k σ` at a real number `x`. -/
@[simp, grind =]
theorem fiberPoly_eval (k : ℕ) (σ x : ℝ) :
    (fiberPoly k σ).eval x =
      ((phiPoly k).eval x - σ * (detPoly.eval x + (k : ℝ))) / (16 * (k : ℝ) + 16) := by
  simp [fiberPoly_def, div_eq_inv_mul]

/-- Monic cubic fiber polynomial `X^3 - ((5 + σ) / 2) X^2 + ((5 + 4σ) / 4) X - σ / 4` for `k = 1`.
-/
noncomputable def fiberCubic (σ : ℝ) : ℝ[X] :=
  X ^ 3 - C ((5 + σ) / 2 : ℝ) * X ^ 2 + C ((5 + 4 * σ) / 4 : ℝ) * X - C (σ / 4 : ℝ)

/-- Definitional expansion of `fiberCubic`. -/
theorem fiberCubic_def (σ : ℝ) :
    fiberCubic σ =
      X ^ 3 - C ((5 + σ) / 2 : ℝ) * X ^ 2 + C ((5 + 4 * σ) / 4 : ℝ) * X - C (σ / 4 : ℝ) := rfl

/-- Evaluation of `fiberCubic σ` at a real number `x`. -/
@[simp, grind =]
theorem fiberCubic_eval (σ x : ℝ) :
    (fiberCubic σ).eval x =
      x ^ 3 - ((5 + σ) / 2) * x ^ 2 + ((5 + 4 * σ) / 4) * x - σ / 4 := by
  simp [fiberCubic_def]

/-- Quadratic factor `r₀(k, X) = X^2 - ((5k + 3) / (2k + 2)) X + (5k + 1) / (4k + 4)` arising in
`fiberPoly k 0`. -/
noncomputable def r0Poly (k : ℕ) : ℝ[X] :=
  X ^ 2 - C ((5 * (k : ℝ) + 3) / (2 * (k : ℝ) + 2)) * X +
    C ((5 * (k : ℝ) + 1) / (4 * (k : ℝ) + 4))

/-- Definitional expansion of `r0Poly`. -/
theorem r0Poly_def (k : ℕ) :
    r0Poly k =
      X ^ 2 - C ((5 * (k : ℝ) + 3) / (2 * (k : ℝ) + 2)) * X +
        C ((5 * (k : ℝ) + 1) / (4 * (k : ℝ) + 4)) := rfl

/-- Evaluation of `r0Poly k` at a real number `x`. -/
@[simp, grind =]
theorem r0Poly_eval (k : ℕ) (x : ℝ) :
    (r0Poly k).eval x =
      x ^ 2 - ((5 * (k : ℝ) + 3) / (2 * (k : ℝ) + 2)) * x +
        (5 * (k : ℝ) + 1) / (4 * (k : ℝ) + 4) := by
  simp [r0Poly_def]

/-- Quadratic factor `r₂(k, X) = X^2 - ((3k + 5) / (2k + 2)) X + (k + 5) / (4k + 4)` arising in
`fiberPoly k 2`. -/
noncomputable def r2Poly (k : ℕ) : ℝ[X] :=
  X ^ 2 - C ((3 * (k : ℝ) + 5) / (2 * (k : ℝ) + 2)) * X +
    C (((k : ℝ) + 5) / (4 * (k : ℝ) + 4))

/-- Definitional expansion of `r2Poly`. -/
theorem r2Poly_def (k : ℕ) :
    r2Poly k =
      X ^ 2 - C ((3 * (k : ℝ) + 5) / (2 * (k : ℝ) + 2)) * X +
        C (((k : ℝ) + 5) / (4 * (k : ℝ) + 4)) := rfl

/-- Evaluation of `r2Poly k` at a real number `x`. -/
@[simp, grind =]
theorem r2Poly_eval (k : ℕ) (x : ℝ) :
    (r2Poly k).eval x =
      x ^ 2 - ((3 * (k : ℝ) + 5) / (2 * (k : ℝ) + 2)) * x +
        ((k : ℝ) + 5) / (4 * (k : ℝ) + 4) := by
  simp [r2Poly_def]

/-- Exact factorization `detPoly = C 16 * q5Poly * q3Poly`. -/
theorem detPoly_eq : detPoly = C 16 * q5Poly * q3Poly := by
  refine poly_eq_of_eval_eq _ _ fun x ↦ ?_
  simp only [eval_mul, eval_C, detPoly_eval, q5Poly_eval, q3Poly_eval]
  ring

/-- Polynomial identity linking the Schur complement diagonal coefficient to `phiPoly` and
`detPoly`: `((k + 1)(X - 1)) Det(X) - k(8X^3 - 24X^2 + 20X - 4) = φ_k(X) - (Det(X) + k)`. -/
theorem schur_diag_poly_eq (k : ℕ) :
    C ((k : ℝ) + 1) * (X - 1) * detPoly -
        C (k : ℝ) * (C 8 * X ^ 3 - C 24 * X ^ 2 + C 20 * X - C 4) =
      phiPoly k - (detPoly + C (k : ℝ)) := by
  refine poly_eq_of_eval_eq _ _ fun x ↦ ?_
  simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_one,
    detPoly_eval, phiPoly_eval]
  ring

/-- Monic splitting of `q5Poly`: `q_5(X) = (X - (5 - √5) / 4)(X - (5 + √5) / 4)`. -/
theorem q5Poly_eq_prod :
    q5Poly = (X - C ((5 - Real.sqrt 5) / 4)) * (X - C ((5 + Real.sqrt 5) / 4)) := by
  refine poly_eq_of_eval_eq _ _ fun x ↦ ?_
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have heq :
      (x - (5 - Real.sqrt 5) / 4) * (x - (5 + Real.sqrt 5) / 4) =
        x ^ 2 - (5 / 2 : ℝ) * x + (25 - Real.sqrt 5 ^ 2) / 16 := by ring
  simp only [eval_mul, eval_sub, eval_X, eval_C, q5Poly_eval]
  rw [heq, hsq]
  ring

/-- Monic splitting of `q3Poly`: `q_3(X) = (X - (3 - √5) / 4)(X - (3 + √5) / 4)`. -/
theorem q3Poly_eq_prod :
    q3Poly = (X - C ((3 - Real.sqrt 5) / 4)) * (X - C ((3 + Real.sqrt 5) / 4)) := by
  refine poly_eq_of_eval_eq _ _ fun x ↦ ?_
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have heq :
      (x - (3 - Real.sqrt 5) / 4) * (x - (3 + Real.sqrt 5) / 4) =
        x ^ 2 - (3 / 2 : ℝ) * x + (9 - Real.sqrt 5 ^ 2) / 16 := by ring
  simp only [eval_mul, eval_sub, eval_X, eval_C, q3Poly_eval]
  rw [heq, hsq]
  ring

/-- `q5Poly ≠ 0` in `ℝ[X]`. -/
theorem q5Poly_ne_zero : q5Poly ≠ 0 := by
  intro h
  have h0 := congrArg (eval 0) h
  norm_num [q5Poly_eval] at h0

/-- `q3Poly ≠ 0` in `ℝ[X]`. -/
theorem q3Poly_ne_zero : q3Poly ≠ 0 := by
  intro h
  have h0 := congrArg (eval 0) h
  norm_num [q3Poly_eval] at h0

/-- `detPoly ≠ 0` in `ℝ[X]`. -/
theorem detPoly_ne_zero : detPoly ≠ 0 := by
  intro h
  have h0 := congrArg (eval 0) h
  norm_num [detPoly_eval] at h0

/-- Exact `k = 1` factorization (`eq60`):
`fiberPoly 1 σ = (X - C (1 / 2)) * (X - C (3 / 2)) * fiberCubic σ`. -/
theorem fiberPoly_one_eq (σ : ℝ) :
    fiberPoly 1 σ = (X - C (1 / 2 : ℝ)) * (X - C (3 / 2 : ℝ)) * fiberCubic σ := by
  refine poly_eq_of_eval_eq _ _ fun x ↦ ?_
  simp only [eval_mul, eval_sub, eval_X, eval_C, fiberPoly_eval, phiPoly_eval, detPoly_eval,
    fiberCubic_eval, Nat.cast_one]
  ring

/-- Exact factorization at `σ = 0`: `fiberPoly k 0 = X * r0Poly k * q5Poly`. -/
theorem fiberPoly_zero (k : ℕ) :
    fiberPoly k 0 = X * r0Poly k * q5Poly := by
  refine poly_eq_of_eval_eq _ _ fun x ↦ ?_
  have hk : (16 * (k : ℝ) + 16) ≠ 0 := by positivity
  simp only [eval_mul, eval_X, fiberPoly_eval, phiPoly_eval, detPoly_eval, r0Poly_eval, q5Poly_eval]
  field_simp [hk]
  ring

/-- Exact factorization at `σ = 2`: `fiberPoly k 2 = (X - C 2) * r2Poly k * q3Poly`. -/
theorem fiberPoly_two (k : ℕ) :
    fiberPoly k 2 = (X - C 2) * r2Poly k * q3Poly := by
  refine poly_eq_of_eval_eq _ _ fun x ↦ ?_
  have hk : (16 * (k : ℝ) + 16) ≠ 0 := by positivity
  simp only [eval_mul, eval_sub, eval_X, eval_C, fiberPoly_eval, phiPoly_eval, detPoly_eval,
    r2Poly_eval, q3Poly_eval]
  field_simp [hk]
  ring

/-- Specialization `r0Poly 1 = (X - C (1 / 2)) * (X - C (3 / 2))`. -/
theorem r0Poly_one_eq : r0Poly 1 = (X - C (1 / 2 : ℝ)) * (X - C (3 / 2 : ℝ)) := by
  refine poly_eq_of_eval_eq _ _ fun x ↦ ?_
  simp only [eval_mul, eval_sub, eval_X, eval_C, r0Poly_eval, Nat.cast_one]
  ring

/-- Specialization `r2Poly 1 = (X - C (1 / 2)) * (X - C (3 / 2))`. -/
theorem r2Poly_one_eq : r2Poly 1 = (X - C (1 / 2 : ℝ)) * (X - C (3 / 2 : ℝ)) := by
  refine poly_eq_of_eval_eq _ _ fun x ↦ ?_
  simp only [eval_mul, eval_sub, eval_X, eval_C, r2Poly_eval, Nat.cast_one]
  ring

/-- Monic quadratic splitting of `r0Poly k`:
`r₀(k, X) = (X - (5k + 3 - √(5k² + 6k + 5)) / (4k + 4)) *
            (X - (5k + 3 + √(5k² + 6k + 5)) / (4k + 4))`. -/
theorem r0Poly_eq_prod (k : ℕ) :
    r0Poly k =
      (X - C ((5 * (k : ℝ) + 3 - Real.sqrt (5 * (k : ℝ) ^ 2 + 6 * k + 5)) /
          (4 * (k : ℝ) + 4))) *
        (X - C ((5 * (k : ℝ) + 3 + Real.sqrt (5 * (k : ℝ) ^ 2 + 6 * k + 5)) /
          (4 * (k : ℝ) + 4))) := by
  refine poly_eq_of_eval_eq _ _ fun x ↦ ?_
  have hdisc : 0 ≤ 5 * (k : ℝ) ^ 2 + 6 * k + 5 := by positivity
  have hsq : Real.sqrt (5 * (k : ℝ) ^ 2 + 6 * k + 5) ^ 2 = 5 * (k : ℝ) ^ 2 + 6 * k + 5 :=
    Real.sq_sqrt hdisc
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  have heq :
      (x - (5 * (k : ℝ) + 3 - Real.sqrt (5 * (k : ℝ) ^ 2 + 6 * k + 5)) / (4 * (k : ℝ) + 4)) *
          (x - (5 * (k : ℝ) + 3 + Real.sqrt (5 * (k : ℝ) ^ 2 + 6 * k + 5)) /
            (4 * (k : ℝ) + 4)) =
        x ^ 2 - ((5 * (k : ℝ) + 3) / (2 * (k : ℝ) + 2)) * x +
          ((5 * (k : ℝ) + 3) ^ 2 - Real.sqrt (5 * (k : ℝ) ^ 2 + 6 * k + 5) ^ 2) /
            (4 * (k : ℝ) + 4) ^ 2 := by
    field_simp [hk]
    ring
  simp only [eval_mul, eval_sub, eval_X, eval_C, r0Poly_eval]
  rw [heq, hsq]
  field_simp [hk]
  ring

/-- Monic quadratic splitting of `r2Poly k`:
`r₂(k, X) = (X - (3k + 5 - √(5k² + 6k + 5)) / (4k + 4)) *
            (X - (3k + 5 + √(5k² + 6k + 5)) / (4k + 4))`. -/
theorem r2Poly_eq_prod (k : ℕ) :
    r2Poly k =
      (X - C ((3 * (k : ℝ) + 5 - Real.sqrt (5 * (k : ℝ) ^ 2 + 6 * k + 5)) /
          (4 * (k : ℝ) + 4))) *
        (X - C ((3 * (k : ℝ) + 5 + Real.sqrt (5 * (k : ℝ) ^ 2 + 6 * k + 5)) /
          (4 * (k : ℝ) + 4))) := by
  refine poly_eq_of_eval_eq _ _ fun x ↦ ?_
  have hdisc : 0 ≤ 5 * (k : ℝ) ^ 2 + 6 * k + 5 := by positivity
  have hsq : Real.sqrt (5 * (k : ℝ) ^ 2 + 6 * k + 5) ^ 2 = 5 * (k : ℝ) ^ 2 + 6 * k + 5 :=
    Real.sq_sqrt hdisc
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  have heq :
      (x - (3 * (k : ℝ) + 5 - Real.sqrt (5 * (k : ℝ) ^ 2 + 6 * k + 5)) / (4 * (k : ℝ) + 4)) *
          (x - (3 * (k : ℝ) + 5 + Real.sqrt (5 * (k : ℝ) ^ 2 + 6 * k + 5)) /
            (4 * (k : ℝ) + 4)) =
        x ^ 2 - ((3 * (k : ℝ) + 5) / (2 * (k : ℝ) + 2)) * x +
          ((3 * (k : ℝ) + 5) ^ 2 - Real.sqrt (5 * (k : ℝ) ^ 2 + 6 * k + 5) ^ 2) /
            (4 * (k : ℝ) + 4) ^ 2 := by
    field_simp [hk]
    ring
  simp only [eval_mul, eval_sub, eval_X, eval_C, r2Poly_eval]
  rw [heq, hsq]
  field_simp [hk]
  ring

/-- Factorization of `detPoly + 1` for `k = 1`:
`detPoly + 1 = C 8 * (X - C (1 / 2)) * (X - C (3 / 2)) * (C 2 * X ^ 2 - C 4 * X + 1)`. -/
theorem detPoly_add_one_eq :
    detPoly + 1 =
      C 8 * (X - C (1 / 2 : ℝ)) * (X - C (3 / 2 : ℝ)) * (C 2 * X ^ 2 - C 4 * X + 1) := by
  refine poly_eq_of_eval_eq _ _ fun x ↦ ?_
  simp only [eval_add, eval_mul, eval_sub, eval_pow, eval_X, eval_C, eval_one, detPoly_eval]
  ring

/-- `fiberPoly 1 σ` expressed as `((4X^3 - 10X^2 + 5X) - σ (2X^2 - 4X + 1))` scaled, showing
`(2X^2 - 4X + 1)` and `fiberCubic σ` cannot vanish simultaneously. -/
theorem fiberCubic_eq_sub (σ : ℝ) :
    C 4 * fiberCubic σ =
      (C 4 * X ^ 3 - C 10 * X ^ 2 + C 5 * X) - C σ * (C 2 * X ^ 2 - C 4 * X + 1) := by
  refine poly_eq_of_eval_eq _ _ fun x ↦ ?_
  simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_one, fiberCubic_eval]
  ring

/-- Polynomial Bézout identity `(4X^3 - 10X^2 + 5X) - (2X - 1)(2X^2 - 4X + 1) = -X + 1`. -/
private lemma bezout_fiberCubic_denom (x : ℝ) :
    (4 * x ^ 3 - 10 * x ^ 2 + 5 * x) - (2 * x - 1) * (2 * x ^ 2 - 4 * x + 1) = -x + 1 := by
  ring

/-- Monic quadratic polynomial identity for `detPoly + k`:
`Det(x) + k = ((2(x - 1))^2 - 3/2)^2 + (k - 5/4)`. -/
theorem detPoly_eval_add_eq (k : ℕ) (x : ℝ) :
    detPoly.eval x + (k : ℝ) = ((2 * (x - 1)) ^ 2 - 3 / 2) ^ 2 + ((k : ℝ) - 5 / 4) := by
  rw [detPoly_eval]
  ring

/-- For `2 ≤ k`, `Det(x) + k > 0` for all real `x`. -/
theorem detPoly_add_pos {k : ℕ} (hk : 2 ≤ k) (x : ℝ) : 0 < detPoly.eval x + (k : ℝ) := by
  rw [detPoly_eval_add_eq]
  have hk' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hsq : 0 ≤ ((2 * (x - 1)) ^ 2 - 3 / 2) ^ 2 := sq_nonneg _
  linarith

/-- Degree of `fiberCubic σ` is `3`. -/
theorem natDegree_fiberCubic (σ : ℝ) : (fiberCubic σ).natDegree = 3 := by
  rw [fiberCubic_def]
  compute_degree!

/-- `fiberCubic σ` is monic. -/
theorem monic_fiberCubic (σ : ℝ) : (fiberCubic σ).Monic := by
  rw [fiberCubic_def]
  monicity!

/-- Degree of `fiberPoly k σ` is `5`. -/
theorem natDegree_fiberPoly (k : ℕ) (σ : ℝ) : (fiberPoly k σ).natDegree = 5 := by
  rw [fiberPoly_def, phiPoly_def, detPoly_def]
  compute_degree!

/-- `fiberPoly k σ` is monic. -/
theorem monic_fiberPoly (k : ℕ) (σ : ℝ) : (fiberPoly k σ).Monic := by
  rw [fiberPoly_def, phiPoly_def, detPoly_def]
  monicity!
  exact inv_mul_cancel₀ (by positivity)

end PolynomialDefs

/-! ### 2. Real-Rootedness, Parameter Uniqueness, and Root Disjointness -/

section RealRootsAndSeparation

/-- `1 < Real.sqrt 5` and `Real.sqrt 5 < 3`. -/
theorem sqrt_five_bounds : 1 < Real.sqrt 5 ∧ Real.sqrt 5 < 3 := by
  constructor
  · rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · have h9 : (3 : ℝ) = Real.sqrt 9 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h9]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- Strict ordering of the four fixed irrational roots and `0, 2`:
`0 < (3 - √5)/4 < (5 - √5)/4 < (3 + √5)/4 < (5 + √5)/4 < 2`. -/
theorem fixed_irrational_order :
    (0 : ℝ) < (3 - Real.sqrt 5) / 4 ∧
      (3 - Real.sqrt 5) / 4 < (5 - Real.sqrt 5) / 4 ∧
      (5 - Real.sqrt 5) / 4 < (3 + Real.sqrt 5) / 4 ∧
      (3 + Real.sqrt 5) / 4 < (5 + Real.sqrt 5) / 4 ∧
      (5 + Real.sqrt 5) / 4 < 2 := by
  obtain ⟨h1, h3⟩ := sqrt_five_bounds
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- A root of `fiberCubic σ` cannot satisfy `2 * x ^ 2 - 4 * x + 1 = 0`. -/
theorem two_sq_sub_four_add_one_ne_zero_of_root_fiberCubic {σ x : ℝ}
    (hx : (fiberCubic σ).eval x = 0) : 2 * x ^ 2 - 4 * x + 1 ≠ 0 := by
  intro hq
  have h1 := congrArg (eval x) (fiberCubic_eq_sub σ)
  simp only [eval_mul, eval_sub, eval_add, eval_pow, eval_X, eval_C, eval_one, hq,
    mul_zero, sub_zero] at h1
  have hbez := bezout_fiberCubic_denom x
  rw [hq, mul_zero, sub_zero] at hbez
  have hx1 : x = 1 := by linarith [h1, hbez]
  rw [hx1] at hq
  norm_num at hq

/-- For `σ₁ ≠ σ₂`, `fiberCubic σ₁` and `fiberCubic σ₂` share no real root. -/
theorem fiberCubic_root_inj {σ₁ σ₂ x : ℝ}
    (h1 : (fiberCubic σ₁).eval x = 0) (h2 : (fiberCubic σ₂).eval x = 0) : σ₁ = σ₂ := by
  have hq : 2 * x ^ 2 - 4 * x + 1 ≠ 0 := two_sq_sub_four_add_one_ne_zero_of_root_fiberCubic h1
  have he1 := congrArg (eval x) (fiberCubic_eq_sub σ₁)
  have he2 := congrArg (eval x) (fiberCubic_eq_sub σ₂)
  simp only [eval_mul, eval_sub, eval_add, eval_pow, eval_X, eval_C, eval_one, h1, h2,
    mul_zero] at he1 he2
  have hdiff : (σ₁ - σ₂) * (2 * x ^ 2 - 4 * x + 1) = 0 := by linarith [he1, he2]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hq)

/-- For `2 ≤ k` and `σ₁ ≠ σ₂`, `fiberPoly k σ₁` and `fiberPoly k σ₂` share no real root. -/
theorem fiberPoly_root_inj {k : ℕ} (hk : 2 ≤ k) {σ₁ σ₂ x : ℝ}
    (h1 : (fiberPoly k σ₁).eval x = 0) (h2 : (fiberPoly k σ₂).eval x = 0) : σ₁ = σ₂ := by
  have hkpos : (16 * (k : ℝ) + 16) ≠ 0 := by positivity
  have hdpos : detPoly.eval x + (k : ℝ) ≠ 0 := (detPoly_add_pos hk x).ne'
  rw [fiberPoly_eval, div_eq_zero_iff] at h1 h2
  have he1 : (phiPoly k).eval x - σ₁ * (detPoly.eval x + (k : ℝ)) = 0 :=
    h1.resolve_right hkpos
  have he2 : (phiPoly k).eval x - σ₂ * (detPoly.eval x + (k : ℝ)) = 0 :=
    h2.resolve_right hkpos
  have hdiff : (σ₁ - σ₂) * (detPoly.eval x + (k : ℝ)) = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hdpos)

private lemma exists_root_Ioo_neg_pos {p : ℝ[X]} {a b : ℝ} (hab : a < b)
    (ha : p.eval a < 0) (hb : 0 < p.eval b) :
    ∃ x ∈ Set.Ioo a b, p.eval x = 0 := by
  have hmem : (0 : ℝ) ∈ Set.Icc (p.eval a) (p.eval b) := ⟨ha.le, hb.le⟩
  obtain ⟨x, hxmem, hxeq⟩ := intermediate_value_Icc hab.le p.continuous.continuousOn hmem
  have hne_a : x ≠ a := fun h ↦ by rw [h] at hxeq; linarith
  have hne_b : x ≠ b := fun h ↦ by rw [h] at hxeq; linarith
  exact ⟨x, ⟨lt_of_le_of_ne hxmem.1 hne_a.symm, lt_of_le_of_ne hxmem.2 hne_b⟩, hxeq⟩

private lemma exists_root_Ioo_pos_neg {p : ℝ[X]} {a b : ℝ} (hab : a < b)
    (ha : 0 < p.eval a) (hb : p.eval b < 0) :
    ∃ x ∈ Set.Ioo a b, p.eval x = 0 := by
  have hmem : (0 : ℝ) ∈ Set.Icc (p.eval b) (p.eval a) := ⟨hb.le, ha.le⟩
  obtain ⟨x, hxmem, hxeq⟩ := intermediate_value_Icc' hab.le p.continuous.continuousOn hmem
  have hne_a : x ≠ a := fun h ↦ by rw [h] at hxeq; linarith
  have hne_b : x ≠ b := fun h ↦ by rw [h] at hxeq; linarith
  exact ⟨x, ⟨lt_of_le_of_ne hxmem.1 hne_a.symm, lt_of_le_of_ne hxmem.2 hne_b⟩, hxeq⟩

private lemma monic_cubic_eq_prod {p : ℝ[X]} (hmon : p.Monic) (hdeg : p.natDegree = 3)
    {r₀ r₁ r₂ : ℝ} (h01 : r₀ < r₁) (h12 : r₁ < r₂)
    (hr0 : p.eval r₀ = 0) (hr1 : p.eval r₁ = 0) (hr2 : p.eval r₂ = 0) :
    p = (X - C r₀) * (X - C r₁) * (X - C r₂) := by
  have h0 : p.IsRoot r₀ := hr0
  have h1 : p.IsRoot r₁ := hr1
  have h2 : p.IsRoot r₂ := hr2
  have hne0 : p ≠ 0 := hmon.ne_zero
  obtain ⟨q₀, hq₀⟩ := dvd_iff_isRoot.mpr h0
  have h1' : q₀.IsRoot r₁ := by
    have := congrArg (eval r₁) hq₀
    simp only [eval_mul, eval_sub, eval_X, eval_C] at this
    rw [hr1] at this
    exact (mul_eq_zero.mp this.symm).resolve_left (sub_ne_zero.mpr h01.ne')
  obtain ⟨q₁, hq₁⟩ := dvd_iff_isRoot.mpr h1'
  have h2' : q₁.IsRoot r₂ := by
    have := congrArg (eval r₂) (hq₀.trans (congrArg _ hq₁))
    simp only [eval_mul, eval_sub, eval_X, eval_C] at this
    rw [hr2] at this
    have hn02 : r₂ - r₀ ≠ 0 := sub_ne_zero.mpr (h01.trans h12).ne'
    have hn12 : r₂ - r₁ ≠ 0 := sub_ne_zero.mpr h12.ne'
    exact (mul_eq_zero.mp ((mul_eq_zero.mp this.symm).resolve_left hn02)).resolve_left hn12
  obtain ⟨c, hc⟩ := dvd_iff_isRoot.mpr h2'
  have hfac : p = (X - C r₀) * (X - C r₁) * (X - C r₂) * c := by
    rw [hq₀, hq₁, hc]; ring
  have hc_ne : c ≠ 0 := fun hcz ↦ hne0 (by rw [hfac, hcz, mul_zero])
  have hprod_mon : ((X - C r₀) * (X - C r₁) * (X - C r₂)).Monic :=
    ((monic_X_sub_C r₀).mul (monic_X_sub_C r₁)).mul (monic_X_sub_C r₂)
  have hprod_deg : ((X - C r₀) * (X - C r₁) * (X - C r₂)).natDegree = 3 := by
    rw [natDegree_mul (((monic_X_sub_C r₀).mul (monic_X_sub_C r₁)).ne_zero)
      (monic_X_sub_C r₂).ne_zero, natDegree_mul (monic_X_sub_C r₀).ne_zero
      (monic_X_sub_C r₁).ne_zero, natDegree_X_sub_C, natDegree_X_sub_C, natDegree_X_sub_C]
  have hc_deg : c.natDegree = 0 := by
    have := congrArg natDegree hfac
    rw [hdeg, natDegree_mul hprod_mon.ne_zero hc_ne, hprod_deg] at this
    omega
  have hc_one : c = 1 := by
    rw [eq_C_of_natDegree_eq_zero hc_deg]
    have hlead := congrArg leadingCoeff hfac
    rw [hmon.leadingCoeff, leadingCoeff_mul, hprod_mon.leadingCoeff, one_mul,
      eq_C_of_natDegree_eq_zero hc_deg, leadingCoeff_C] at hlead
    rw [← hlead, map_one]
  rw [hfac, hc_one, mul_one]

/-- For every `σ ∈ (0, 2)`, `fiberCubic σ` has three strictly increasing real roots
`0 < r₀ < 1 / 2 < r₁ < 3 / 2 < r₂ < 2`, and splits as
`fiberCubic σ = (X - C r₀) * (X - C r₁) * (X - C r₂)`. -/
theorem exists_roots_fiberCubic {σ : ℝ} (hσ0 : 0 < σ) (hσ2 : σ < 2) :
    ∃ r : Fin 3 → ℝ, StrictMono r ∧
      0 < r 0 ∧ r 0 < 1 / 2 ∧ 1 / 2 < r 1 ∧ r 1 < 3 / 2 ∧ 3 / 2 < r 2 ∧ r 2 < 2 ∧
      fiberCubic σ = ∏ i : Fin 3, (X - C (r i)) := by
  have h0 : (fiberCubic σ).eval 0 < 0 := by simp [fiberCubic_eval]; linarith
  have hhalf : 0 < (fiberCubic σ).eval (1 / 2) := by
    rw [fiberCubic_eval]; norm_num; linarith
  have h3half : (fiberCubic σ).eval (3 / 2) < 0 := by
    rw [fiberCubic_eval]; norm_num; linarith
  have h2 : 0 < (fiberCubic σ).eval 2 := by
    rw [fiberCubic_eval]; norm_num; linarith
  obtain ⟨r₀, ⟨hr0a, hr0b⟩, hr0⟩ :=
    exists_root_Ioo_neg_pos (by norm_num : (0 : ℝ) < 1 / 2) h0 hhalf
  obtain ⟨r₁, ⟨hr1a, hr1b⟩, hr1⟩ :=
    exists_root_Ioo_pos_neg (by norm_num : (1 / 2 : ℝ) < 3 / 2) hhalf h3half
  obtain ⟨r₂, ⟨hr2a, hr2b⟩, hr2⟩ :=
    exists_root_Ioo_neg_pos (by norm_num : (3 / 2 : ℝ) < 2) h3half h2
  refine ⟨![r₀, r₁, r₂], ?_, hr0a, hr0b, hr1a, hr1b, hr2a, hr2b, ?_⟩
  · refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
    fin_cases i
    · exact hr0b.trans hr1a
    · exact hr1b.trans hr2a
  · rw [Fin.prod_univ_three]
    exact monic_cubic_eq_prod (monic_fiberCubic σ) (natDegree_fiberCubic σ)
      (hr0b.trans hr1a) (hr1b.trans hr2a) hr0 hr1 hr2

private lemma monic_quintic_eq_prod {p : ℝ[X]} (hmon : p.Monic) (hdeg : p.natDegree = 5)
    {r : Fin 5 → ℝ} (hr : StrictMono r) (hroot : ∀ i : Fin 5, p.eval (r i) = 0) :
    p = ∏ i : Fin 5, (X - C (r i)) := by
  have hprod_mon : (∏ i : Fin 5, (X - C (r i))).Monic :=
    monic_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (r i)
  have hprod_deg : (∏ i : Fin 5, (X - C (r i))).natDegree = 5 := by
    rw [natDegree_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (r i)]
    simp
  have hdvd : (∏ i : Fin 5, (X - C (r i))) ∣ p := by
    refine Finset.prod_dvd_of_coprime ?_ fun i _ ↦ dvd_iff_isRoot.mpr (hroot i)
    intro i _ j _ hij
    exact isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr
      (hr.injective.ne hij)))
  obtain ⟨c, hc⟩ := hdvd
  have hc_ne : c ≠ 0 := fun hcz ↦ hmon.ne_zero (by rw [hc, hcz, mul_zero])
  have hc_deg : c.natDegree = 0 := by
    have := congrArg natDegree hc
    rw [hdeg, natDegree_mul hprod_mon.ne_zero hc_ne, hprod_deg] at this
    omega
  have hc_one : c = 1 := by
    rw [eq_C_of_natDegree_eq_zero hc_deg]
    have hlead := congrArg leadingCoeff hc
    rw [hmon.leadingCoeff, leadingCoeff_mul, hprod_mon.leadingCoeff, one_mul,
      eq_C_of_natDegree_eq_zero hc_deg, leadingCoeff_C] at hlead
    rw [← hlead, map_one]
  rw [hc, hc_one, mul_one]

/-- For `2 ≤ k` and `σ ∈ (0, 2)`, `fiberPoly k σ` has five strictly increasing real roots
`0 < r 0 < (3-√5)/4 < r 1 < (5-√5)/4 < r 2 < (3+√5)/4 < r 3 < (5+√5)/4 < r 4 < 2`,
and splits as `∏ i : Fin 5, (X - C (r i))`. -/
theorem exists_roots_fiberPoly {k : ℕ} (hk : 2 ≤ k) {σ : ℝ} (hσ0 : 0 < σ) (hσ2 : σ < 2) :
    ∃ r : Fin 5 → ℝ, StrictMono r ∧
      (∀ i : Fin 5, r i ∈ Set.Ioo 0 2) ∧
      fiberPoly k σ = ∏ i : Fin 5, (X - C (r i)) := by
  let x₀ : ℝ := 0
  let x₁ : ℝ := (3 - Real.sqrt 5) / 4
  let x₂ : ℝ := (5 - Real.sqrt 5) / 4
  let x₃ : ℝ := (3 + Real.sqrt 5) / 4
  let x₄ : ℝ := (5 + Real.sqrt 5) / 4
  let x₅ : ℝ := 2
  obtain ⟨hx01, hx12, hx23, hx34, hx45⟩ := fixed_irrational_order
  have hkpos : 0 < (16 * (k : ℝ) + 16) := by positivity
  have hk2 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hdet0 : detPoly.eval 0 = 5 := by norm_num [detPoly_eval]
  have hdet2 : detPoly.eval 2 = 5 := by norm_num [detPoly_eval]
  have hq3_m : q3Poly.eval x₁ = 0 := by
    rw [q3Poly_eq_prod]; simp [x₁]
  have hq3_p : q3Poly.eval x₃ = 0 := by
    rw [q3Poly_eq_prod]; simp [x₃]
  have hq5_m : q5Poly.eval x₂ = 0 := by
    rw [q5Poly_eq_prod]; simp [x₂]
  have hq5_p : q5Poly.eval x₄ = 0 := by
    rw [q5Poly_eq_prod]; simp [x₄]
  have hdet_of_q3 : ∀ x, q3Poly.eval x = 0 → detPoly.eval x = 0 := fun x hx ↦ by
    rw [detPoly_eq]; simp [hx]
  have hdet_of_q5 : ∀ x, q5Poly.eval x = 0 → detPoly.eval x = 0 := fun x hx ↦ by
    rw [detPoly_eq]; simp [hx]
  have hphi_of_q5 : ∀ x, q5Poly.eval x = 0 → (phiPoly k).eval x = 0 := fun x hx ↦ by
    have h0 := congrArg (eval x) (fiberPoly_zero k)
    rw [eval_mul, eval_mul, hx, mul_zero, fiberPoly_eval, div_eq_zero_iff] at h0
    have hnum := h0.resolve_right hkpos.ne'
    linarith [hnum]
  have hphi_of_q3 : ∀ x, q3Poly.eval x = 0 → (phiPoly k).eval x = 2 * (k : ℝ) := fun x hx ↦ by
    have h2' := congrArg (eval x) (fiberPoly_two k)
    rw [eval_mul, eval_mul, hx, mul_zero, fiberPoly_eval, div_eq_zero_iff] at h2'
    have hnum := h2'.resolve_right hkpos.ne'
    rw [hdet_of_q3 x hx, zero_add] at hnum
    linarith
  have hv0 : (fiberPoly k σ).eval x₀ < 0 := by
    rw [fiberPoly_eval]
    refine div_neg_of_neg_of_pos ?_ hkpos
    have hphi0 : (phiPoly k).eval 0 = 0 := by simp [phiPoly_eval]
    simp only [x₀, hphi0, hdet0, zero_sub, neg_lt_zero]
    positivity
  have hv1 : 0 < (fiberPoly k σ).eval x₁ := by
    rw [fiberPoly_eval]
    refine div_pos ?_ hkpos
    rw [hphi_of_q3 x₁ hq3_m, hdet_of_q3 x₁ hq3_m, zero_add]
    nlinarith
  have hv2 : (fiberPoly k σ).eval x₂ < 0 := by
    rw [fiberPoly_eval]
    refine div_neg_of_neg_of_pos ?_ hkpos
    rw [hphi_of_q5 x₂ hq5_m, hdet_of_q5 x₂ hq5_m, zero_add]
    nlinarith
  have hv3 : 0 < (fiberPoly k σ).eval x₃ := by
    rw [fiberPoly_eval]
    refine div_pos ?_ hkpos
    rw [hphi_of_q3 x₃ hq3_p, hdet_of_q3 x₃ hq3_p, zero_add]
    nlinarith
  have hv4 : (fiberPoly k σ).eval x₄ < 0 := by
    rw [fiberPoly_eval]
    refine div_neg_of_neg_of_pos ?_ hkpos
    rw [hphi_of_q5 x₄ hq5_p, hdet_of_q5 x₄ hq5_p, zero_add]
    nlinarith
  have hv5 : 0 < (fiberPoly k σ).eval x₅ := by
    rw [fiberPoly_eval]
    refine div_pos ?_ hkpos
    have h2' := congrArg (eval 2) (fiberPoly_two k)
    simp only [fiberPoly_eval, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul,
      div_eq_zero_iff] at h2'
    have hphi2 : (phiPoly k).eval 2 = 2 * (5 + (k : ℝ)) := by
      linarith [h2'.resolve_right hkpos.ne', hdet2]
    simp only [x₅, hphi2, hdet2]
    nlinarith
  obtain ⟨r₀, hr0m, hr0⟩ := exists_root_Ioo_neg_pos hx01 hv0 hv1
  obtain ⟨r₁, hr1m, hr1⟩ := exists_root_Ioo_pos_neg hx12 hv1 hv2
  obtain ⟨r₂, hr2m, hr2⟩ := exists_root_Ioo_neg_pos hx23 hv2 hv3
  obtain ⟨r₃, hr3m, hr3⟩ := exists_root_Ioo_pos_neg hx34 hv3 hv4
  obtain ⟨r₄, hr4m, hr4⟩ := exists_root_Ioo_neg_pos hx45 hv4 hv5
  let r : Fin 5 → ℝ := ![r₀, r₁, r₂, r₃, r₄]
  have hr_mono : StrictMono r := by
    refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
    fin_cases i
    · exact hr0m.2.trans hr1m.1
    · exact hr1m.2.trans hr2m.1
    · exact hr2m.2.trans hr3m.1
    · exact hr3m.2.trans hr4m.1
  have hr_root : ∀ i : Fin 5, (fiberPoly k σ).eval (r i) = 0 := fun i ↦ by
    fin_cases i
    · exact hr0
    · exact hr1
    · exact hr2
    · exact hr3
    · exact hr4
  refine ⟨r, hr_mono, fun i ↦ ?_, monic_quintic_eq_prod (monic_fiberPoly k σ)
    (natDegree_fiberPoly k σ) hr_mono hr_root⟩
  fin_cases i <;> dsimp [r]
  · exact ⟨hr0m.1, hr0m.2.trans (hx12.trans (hx23.trans (hx34.trans hx45)))⟩
  · exact ⟨hx01.trans hr1m.1, hr1m.2.trans (hx23.trans (hx34.trans hx45))⟩
  · exact ⟨hx01.trans (hx12.trans hr2m.1), hr2m.2.trans (hx34.trans hx45)⟩
  · exact ⟨hx01.trans (hx12.trans (hx23.trans hr3m.1)), hr3m.2.trans hx45⟩
  · exact ⟨hx01.trans (hx12.trans (hx23.trans (hx34.trans hr4m.1))), hr4m.2⟩

/-- Any root `x` of `q5Poly` cannot satisfy `q3Poly.eval x = 0`, `x = 0`, `x = 2`, `x = 1/2`,
`x = 3/2`, or `r0Poly k` / `r2Poly k` vanishing (for `1 ≤ k`), nor can it be a root of
`fiberPoly k σ` for `σ ∈ (0, 2)`. -/
theorem q5Poly_root_disjoint {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hq5 : q5Poly.eval x = 0) :
    q3Poly.eval x ≠ 0 ∧ x ≠ 0 ∧ x ≠ 2 ∧ x ≠ 1 / 2 ∧ x ≠ 3 / 2 ∧
      (r0Poly k).eval x ≠ 0 ∧ (r2Poly k).eval x ≠ 0 ∧
      ∀ {σ : ℝ}, 0 < σ → σ < 2 → (fiberPoly k σ).eval x ≠ 0 := by
  have hx_ne_one : x ≠ 1 := by
    intro h
    rw [h, q5Poly_eval] at hq5
    norm_num at hq5
  have hq3 : q3Poly.eval x ≠ 0 := by
    intro h
    have hdiff : q5Poly.eval x - q3Poly.eval x = -x + 1 := by
      simp [q5Poly_eval, q3Poly_eval]; ring
    rw [hq5, h, sub_zero] at hdiff
    exact hx_ne_one (by linarith)
  have hx0 : x ≠ 0 := by intro h; rw [h, q5Poly_eval] at hq5; norm_num at hq5
  have hx2 : x ≠ 2 := by intro h; rw [h, q5Poly_eval] at hq5; norm_num at hq5
  have hx12 : x ≠ 1 / 2 := by intro h; rw [h, q5Poly_eval] at hq5; norm_num at hq5
  have hx32 : x ≠ 3 / 2 := by intro h; rw [h, q5Poly_eval] at hq5; norm_num at hq5
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk1 : (4 * (k : ℝ) + 4) ≠ 0 := by positivity
  have hr0 : (r0Poly k).eval x ≠ 0 := by
    intro h
    have hdiff : 4 * ((k : ℝ) + 1) * (q5Poly.eval x - (r0Poly k).eval x) = -4 * (x - 1) := by
      rw [q5Poly_eval, r0Poly_eval]; field_simp [show (k : ℝ) + 1 ≠ 0 by positivity]; ring
    rw [hq5, h, sub_zero, mul_zero] at hdiff
    exact hx_ne_one (by linarith)
  have hr2 : (r2Poly k).eval x ≠ 0 := by
    intro h
    have hdiff :
        4 * ((k : ℝ) + 1) * (q5Poly.eval x - (r2Poly k).eval x) = -4 * (k : ℝ) * (x - 1) := by
      rw [q5Poly_eval, r2Poly_eval]; field_simp [show (k : ℝ) + 1 ≠ 0 by positivity]; ring
    rw [hq5, h, sub_zero, mul_zero] at hdiff
    have hx' : (k : ℝ) * (x - 1) = 0 := by linarith
    exact hx_ne_one (by linarith [(mul_eq_zero.mp hx').resolve_left hkpos.ne'])
  refine ⟨hq3, hx0, hx2, hx12, hx32, hr0, hr2, fun {σ} hσ0 _ hfib ↦ ?_⟩
  have hdet0 : detPoly.eval x = 0 := by rw [detPoly_eq, eval_mul, eval_mul, hq5, mul_zero, zero_mul]
  have hphi0 : (phiPoly k).eval x = 0 := by
    have h0 := congrArg (eval x) (fiberPoly_zero k)
    rw [eval_mul, eval_mul, hq5, mul_zero, fiberPoly_eval, div_eq_zero_iff] at h0
    have hnum := h0.resolve_right (by positivity)
    linarith [hnum]
  rw [fiberPoly_eval, hphi0, hdet0, zero_add, zero_sub, div_eq_zero_iff] at hfib
  have hnum := hfib.resolve_right (by positivity)
  nlinarith

/-- Any root `x` of `q3Poly` cannot satisfy `x = 0`, `x = 2`, `x = 1/2`, `x = 3/2`, or `r0Poly k`
/ `r2Poly k` vanishing (for `1 ≤ k`), nor can it be a root of `fiberPoly k σ` for `σ ∈ (0, 2)`. -/
theorem q3Poly_root_disjoint {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hq3 : q3Poly.eval x = 0) :
    x ≠ 0 ∧ x ≠ 2 ∧ x ≠ 1 / 2 ∧ x ≠ 3 / 2 ∧
      (r0Poly k).eval x ≠ 0 ∧ (r2Poly k).eval x ≠ 0 ∧
      ∀ {σ : ℝ}, 0 < σ → σ < 2 → (fiberPoly k σ).eval x ≠ 0 := by
  have hx_ne_one : x ≠ 1 := by
    intro h; rw [h, q3Poly_eval] at hq3; norm_num at hq3
  have hx0 : x ≠ 0 := by intro h; rw [h, q3Poly_eval] at hq3; norm_num at hq3
  have hx2 : x ≠ 2 := by intro h; rw [h, q3Poly_eval] at hq3; norm_num at hq3
  have hx12 : x ≠ 1 / 2 := by intro h; rw [h, q3Poly_eval] at hq3; norm_num at hq3
  have hx32 : x ≠ 3 / 2 := by intro h; rw [h, q3Poly_eval] at hq3; norm_num at hq3
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hr0 : (r0Poly k).eval x ≠ 0 := by
    intro h
    have hdiff :
        4 * ((k : ℝ) + 1) * (q3Poly.eval x - (r0Poly k).eval x) = 4 * (k : ℝ) * (x - 1) := by
      rw [q3Poly_eval, r0Poly_eval]; field_simp [show (k : ℝ) + 1 ≠ 0 by positivity]; ring
    rw [hq3, h, sub_zero, mul_zero] at hdiff
    have hx' : (k : ℝ) * (x - 1) = 0 := by linarith
    exact hx_ne_one (by linarith [(mul_eq_zero.mp hx').resolve_left hkpos.ne'])
  have hr2 : (r2Poly k).eval x ≠ 0 := by
    intro h
    have hdiff : 4 * ((k : ℝ) + 1) * (q3Poly.eval x - (r2Poly k).eval x) = 4 * (x - 1) := by
      rw [q3Poly_eval, r2Poly_eval]; field_simp [show (k : ℝ) + 1 ≠ 0 by positivity]; ring
    rw [hq3, h, sub_zero, mul_zero] at hdiff
    exact hx_ne_one (by linarith)
  refine ⟨hx0, hx2, hx12, hx32, hr0, hr2, fun {σ} _ hσ2 hfib ↦ ?_⟩
  have hdet0 : detPoly.eval x = 0 := by rw [detPoly_eq, eval_mul, eval_mul, hq3, mul_zero]
  have hphi2 : (phiPoly k).eval x = 2 * (k : ℝ) := by
    have h2' := congrArg (eval x) (fiberPoly_two k)
    rw [eval_mul, eval_mul, hq3, mul_zero, fiberPoly_eval, div_eq_zero_iff] at h2'
    have hnum := h2'.resolve_right (by positivity)
    rw [hdet0, zero_add] at hnum
    linarith
  rw [fiberPoly_eval, hphi2, hdet0, zero_add, div_eq_zero_iff] at hfib
  have hnum := hfib.resolve_right (by positivity)
  nlinarith

/-- For `2 ≤ k`, any root of `r0Poly k` is distinct from `0`, `2`, any root of `r2Poly k`, and any
root of `fiberPoly k σ` (`σ ∈ (0, 2)`). -/
theorem r0Poly_root_disjoint {k : ℕ} (hk : 2 ≤ k) {x : ℝ} (hr0 : (r0Poly k).eval x = 0) :
    x ≠ 0 ∧ x ≠ 2 ∧ (r2Poly k).eval x ≠ 0 ∧
      ∀ {σ : ℝ}, 0 < σ → σ < 2 → (fiberPoly k σ).eval x ≠ 0 := by
  have hx_ne_one : x ≠ 1 := by
    intro h
    rw [h, r0Poly_eval] at hr0
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hk1] at hr0
    have : (k : ℝ) + 1 = 0 := by linarith
    linarith [(by positivity : (0 : ℝ) < (k : ℝ) + 1)]
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, r0Poly_eval] at hr0
    have hk1 : (4 * (k : ℝ) + 4) ≠ 0 := by positivity
    have hpos : (0 : ℝ) < 5 * (k : ℝ) + 1 := by positivity
    rw [zero_pow (by decide), mul_zero, sub_zero, zero_add, div_eq_zero_iff] at hr0
    linarith [hr0.resolve_right hk1]
  have hx2 : x ≠ 2 := by
    intro h
    rw [h, r0Poly_eval] at hr0
    have hk1 : (4 * (k : ℝ) + 4) ≠ 0 := by positivity
    have hsimp : (2 : ℝ) ^ 2 - (5 * (k : ℝ) + 3) / (2 * (k : ℝ) + 2) * 2 +
        (5 * (k : ℝ) + 1) / (4 * (k : ℝ) + 4) = ((k : ℝ) + 5) / (4 * (k : ℝ) + 4) := by
      field_simp [show (k : ℝ) + 1 ≠ 0 by positivity]; ring
    rw [hsimp, div_eq_zero_iff] at hr0
    have := hr0.resolve_right hk1
    linarith [(by positivity : (0 : ℝ) < (k : ℝ) + 5)]
  have hr2 : (r2Poly k).eval x ≠ 0 := by
    intro h
    have hksub : (k : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hdiff :
        4 * ((k : ℝ) + 1) * ((r0Poly k).eval x - (r2Poly k).eval x) =
          -4 * ((k : ℝ) - 1) * (x - 1) := by
      rw [r0Poly_eval, r2Poly_eval]; field_simp [show (k : ℝ) + 1 ≠ 0 by positivity]; ring
    rw [hr0, h, sub_zero, mul_zero] at hdiff
    have hx' : ((k : ℝ) - 1) * (x - 1) = 0 := by linarith
    exact hx_ne_one (by linarith [(mul_eq_zero.mp hx').resolve_left hksub])
  refine ⟨hx0, hx2, hr2, fun {σ} hσ0 _ hfib ↦ ?_⟩
  have hfib0 : (fiberPoly k 0).eval x = 0 := by
    rw [fiberPoly_zero, eval_mul, eval_mul, hr0, mul_zero, zero_mul]
  have heq := fiberPoly_root_inj hk hfib0 hfib
  linarith

/-- For `2 ≤ k`, any root of `r2Poly k` is distinct from `0`, `2`, and any root of `fiberPoly k σ`
(`σ ∈ (0, 2)`). -/
theorem r2Poly_root_disjoint {k : ℕ} (hk : 2 ≤ k) {x : ℝ} (hr2 : (r2Poly k).eval x = 0) :
    x ≠ 0 ∧ x ≠ 2 ∧ ∀ {σ : ℝ}, 0 < σ → σ < 2 → (fiberPoly k σ).eval x ≠ 0 := by
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, r2Poly_eval] at hr2
    have hk1 : (4 * (k : ℝ) + 4) ≠ 0 := by positivity
    rw [zero_pow (by decide), mul_zero, sub_zero, zero_add, div_eq_zero_iff] at hr2
    have := hr2.resolve_right hk1
    linarith [(by positivity : (0 : ℝ) < (k : ℝ) + 5)]
  have hx2 : x ≠ 2 := by
    intro h
    rw [h, r2Poly_eval] at hr2
    have hk1 : (4 * (k : ℝ) + 4) ≠ 0 := by positivity
    have hsimp : (2 : ℝ) ^ 2 - (3 * (k : ℝ) + 5) / (2 * (k : ℝ) + 2) * 2 +
        ((k : ℝ) + 5) / (4 * (k : ℝ) + 4) = (5 * (k : ℝ) + 1) / (4 * (k : ℝ) + 4) := by
      field_simp [show (k : ℝ) + 1 ≠ 0 by positivity]; ring
    rw [hsimp, div_eq_zero_iff] at hr2
    have := hr2.resolve_right hk1
    linarith [(by positivity : (0 : ℝ) < 5 * (k : ℝ) + 1)]
  refine ⟨hx0, hx2, fun {σ} _ hσ2 hfib ↦ ?_⟩
  have hfib2 : (fiberPoly k 2).eval x = 0 := by
    simp [fiberPoly_two, hr2]
  have heq := fiberPoly_root_inj hk hfib2 hfib
  linarith

end RealRootsAndSeparation

/-! ### 3. Vieta Identities for `fiberCubic` and `fiberPoly` -/

section VietaIdentities

/-- Vieta identities (`eq27`, repaired) for the three roots `f : Fin 3 → ℝ` of `fiberCubic σ`
when `σ ≠ 0`: `∑ i, (f i)⁻¹ = (5 + 4σ) / σ` and `∏ i, f i = σ / 4`. -/
theorem vieta_fiberCubic {σ : ℝ} (hσ : σ ≠ 0) {f : Fin 3 → ℝ}
    (hsplit : fiberCubic σ = ∏ i : Fin 3, (X - C (f i))) :
    (∑ i : Fin 3, (f i)⁻¹) = (5 + 4 * σ) / σ ∧ (∏ i : Fin 3, f i) = σ / 4 := by
  have h0 : (fiberCubic σ).eval 0 = ∏ i : Fin 3, (-f i) := by
    have := congrArg (eval 0) hsplit
    simpa [eval_prod] using this
  have hprod : ∏ i : Fin 3, f i = σ / 4 := by
    have hneg : ∏ i : Fin 3, (-f i) = -∏ i : Fin 3, f i := by
      rw [Fin.prod_univ_three, Fin.prod_univ_three]; ring
    rw [fiberCubic_eval, hneg] at h0
    linarith
  have hne : ∀ i : Fin 3, f i ≠ 0 := fun i hi ↦ by
    have hp0 : ∏ j : Fin 3, f j = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
    rw [hprod] at hp0
    exact hσ (by linarith)
  have hc1 : (fiberCubic σ).coeff 1 = (5 + 4 * σ) / 4 := by
    rw [fiberCubic_def]
    simp only [coeff_sub, coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
    norm_num
  have hp1 : (∏ i : Fin 3, (X - C (f i))).coeff 1 =
      f 0 * f 1 + f 0 * f 2 + f 1 * f 2 := by
    rw [Fin.prod_univ_three]
    have hexp : (X - C (f 0)) * (X - C (f 1)) * (X - C (f 2)) =
        X ^ 3 - C (f 0 + f 1 + f 2) * X ^ 2 +
          C (f 0 * f 1 + f 0 * f 2 + f 1 * f 2) * X - C (f 0 * f 1 * f 2) := by
      refine poly_eq_of_eval_eq _ _ fun x ↦ ?_
      simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C]
      ring
    rw [hexp]
    simp only [coeff_sub, coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
    norm_num
  have hsum2 : f 0 * f 1 + f 0 * f 2 + f 1 * f 2 = (5 + 4 * σ) / 4 := by
    have hcoeff := congrArg (fun p : ℝ[X] ↦ p.coeff 1) hsplit
    rw [hc1, hp1] at hcoeff
    exact hcoeff.symm
  have hinv : (∑ i : Fin 3, (f i)⁻¹) = (5 + 4 * σ) / σ := by
    rw [Fin.sum_univ_three]
    have hf0 := hne 0
    have hf1 := hne 1
    have hf2 := hne 2
    rw [Fin.prod_univ_three] at hprod
    have hnum : (f 1 * f 2 + f 0 * f 2 + f 0 * f 1) / (f 0 * f 1 * f 2) = (5 + 4 * σ) / σ := by
      rw [show f 1 * f 2 + f 0 * f 2 + f 0 * f 1 = (5 + 4 * σ) / 4 by linarith, hprod]
      field_simp [hσ]
    rw [← hnum]
    field_simp [hf0, hf1, hf2]
  exact ⟨hinv, hprod⟩

/-- Vieta identities (`eq34`) for the five roots `f : Fin 5 → ℝ` of `fiberPoly k σ`
when `σ ≠ 0`: `∑ i, (f i)⁻¹ = ((25k + 5) / (k + 5)) * σ⁻¹ + 40 / (k + 5)` and
`∏ i, f i = ((k + 5) / (16k + 16)) * σ`. -/
theorem vieta_fiberPoly {k : ℕ} {σ : ℝ} (hσ : σ ≠ 0) {f : Fin 5 → ℝ}
    (hsplit : fiberPoly k σ = ∏ i : Fin 5, (X - C (f i))) :
    (∑ i : Fin 5, (f i)⁻¹) =
        ((25 * (k : ℝ) + 5) / ((k : ℝ) + 5)) * σ⁻¹ + 40 / ((k : ℝ) + 5) ∧
      (∏ i : Fin 5, f i) = (((k : ℝ) + 5) / (16 * (k : ℝ) + 16)) * σ := by
  have hk16 : (16 * (k : ℝ) + 16) ≠ 0 := by positivity
  have hk5 : ((k : ℝ) + 5) ≠ 0 := by positivity
  have h0 : (fiberPoly k σ).eval 0 = ∏ i : Fin 5, (-f i) := by
    have := congrArg (eval 0) hsplit
    simpa [eval_prod] using this
  have hneg : ∏ i : Fin 5, (-f i) = -∏ i : Fin 5, f i := by
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero]; ring
  have hprod : ∏ i : Fin 5, f i = (((k : ℝ) + 5) / (16 * (k : ℝ) + 16)) * σ := by
    rw [fiberPoly_eval, phiPoly_eval, detPoly_eval, hneg] at h0
    field_simp [hk16] at h0 ⊢
    linarith
  have hne : ∀ i : Fin 5, f i ≠ 0 := fun i hi ↦ by
    have hp0 : ∏ j : Fin 5, f j = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
    rw [hprod] at hp0
    have hfac : (((k : ℝ) + 5) / (16 * (k : ℝ) + 16)) ≠ 0 := by positivity
    exact hσ ((mul_eq_zero.mp hp0).resolve_left hfac)
  have hderiv :
      Polynomial.derivative (fiberPoly k σ) =
        ∑ i : Fin 5, ∏ j ∈ Finset.univ.erase i, (X - C (f j)) := by
    rw [hsplit, Polynomial.derivative_prod_finset]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp
  have hderiv0 : (Polynomial.derivative (fiberPoly k σ)).eval 0 =
      ∑ i : Fin 5, ∏ j ∈ Finset.univ.erase i, (-f j) := by
    have := congrArg (eval 0) hderiv
    rw [eval_finsetSum] at this
    simpa [eval_prod] using this
  have hd_lhs : (Polynomial.derivative (fiberPoly k σ)).eval 0 =
      (25 * (k : ℝ) + 5 + 40 * σ) / (16 * (k : ℝ) + 16) := by
    rw [fiberPoly_def, phiPoly_def, detPoly_def]
    simp only [derivative_mul, derivative_C, zero_mul, zero_add, derivative_sub, derivative_add,
      derivative_X_pow, derivative_X, mul_one, eval_mul, eval_C, eval_sub, eval_add, eval_pow,
      eval_X, eval_zero, zero_pow (by decide : 4 ≠ 0), zero_pow (by decide : 3 ≠ 0),
      zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 1 ≠ 0)]
    ring
  have hterm : ∀ i : Fin 5,
      ∏ j ∈ Finset.univ.erase i, (-f j) = (∏ j : Fin 5, f j) * (f i)⁻¹ := fun i ↦ by
    have hi := hne i
    have hmul : (-f i) * ∏ j ∈ Finset.univ.erase i, (-f j) = ∏ j : Fin 5, (-f j) :=
      Finset.mul_prod_erase Finset.univ (fun j ↦ -f j) (Finset.mem_univ i)
    rw [hneg] at hmul
    have hmul' : f i * ∏ j ∈ Finset.univ.erase i, (-f j) = ∏ j : Fin 5, f j := by linarith
    field_simp [hi]
    linarith
  have hd_rhs : ∑ i : Fin 5, ∏ j ∈ Finset.univ.erase i, (-f j) =
      (∏ j : Fin 5, f j) * ∑ i : Fin 5, (f i)⁻¹ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ hterm i
  have hinv : (∑ i : Fin 5, (f i)⁻¹) =
      ((25 * (k : ℝ) + 5) / ((k : ℝ) + 5)) * σ⁻¹ + 40 / ((k : ℝ) + 5) := by
    rw [hd_lhs, hd_rhs, hprod] at hderiv0
    field_simp [hk16, hk5, hσ] at hderiv0 ⊢
    linarith
  exact ⟨hinv, hprod⟩

end VietaIdentities

end Papers.arxiv_2504_12781
