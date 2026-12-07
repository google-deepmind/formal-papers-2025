module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoav Segev, "Two axes in non-associative
   algebras with a Frobenius form", arXiv:2506.11303v6, https://arxiv.org/abs/2506.11303v6.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_11303.Derivations
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Intended-Domain Witnesses and Source-Errata Counterexamples

Concrete intended-domain Jordan algebras with Frobenius bilinear forms, joint non-vacuity witnesses
across all parameter regimes studied in Yoav Segev, *Two axes in non-associative algebras with a
Frobenius form* (`arXiv:2506.11303v6`, `Yoav261final.tex`, https://arxiv.org/abs/2506.11303v6),
compiling counterexamples disproving the six literal unprojected statements where the compiled
source omits a $0$-eigenspace projection `(_)_0`, a $6$-dimensional characteristic-$3$
counterexample disproving the characteristic-unrestricted statement of Lemma 8.5(3), and a
zero-idempotent counterexample illustrating the nonzero-idempotent convention in Lemma 2.3(1)–(2).

## Main declarations

- Symmetric $3 \times 3$ matrix Jordan algebra carrier and trace Frobenius form:
  `SymMatrix3`, `SymMatrix3.toMatrix`, `SymMatrix3.toMatrix_isSymm`,
  `SymMatrix3.toMatrix_injective`, `SymMatrix3.toMatrix_mul`, `traceFrobeniusForm`,
  `traceFrobeniusForm_eq_trace`, `isFrobeniusForm_trace`, `frobeniusRadical_traceFrobeniusForm`
- Rank-one projection axes and standard coordinate decomposition along $E_{11}$:
  `rankOneSym`, `rankOneSym_toMatrix`, `rankOneSym_isIdempotentElem`,
  `traceFrobeniusForm_rankOneSym_self`, `rankOneSym_polyP_eq_zero`, `rankOneSym_isJordanHalfAxis`,
  `symE11`, `symE22`, `symE12`, `symE11_isJordanHalfAxis`, `symE22_mem_eigenspace_zero`,
  `symE12_mem_eigenspace_half`, `symE11_jordanZeroPart`, `symE11_jordanEtaPart`
- Two-dimensional nonassociative algebra for the $(a, b) = 1$, $b_0 = 0$, $b \ne a$ regime:
  `DualAxisAlg`, `dualFrobeniusForm`, `isFrobeniusForm_dual`, `dualAxis_isJordanHalfAxis`,
  `dualAxis_e1_jordanZeroPart`, `dualAxis_e1_jordanEtaPart`
- Joint intended-domain non-vacuity witnesses:
  `ratAxisB`, `zmod7AxisB`, `zmod5AxisB`, `witness_generic_rat`, `witness_half_pairing_zmod7`,
  `witness_pairing_one_zmod5`, `witness_pairing_one_zeroPart_eq_zero`
- Compiling counterexamples to literal unprojected or zero-idempotent compiled-source statements:
  `counterexample_lemma2_3_zero`, `counterexample_prop120a_part1`,
  `counterexample_important_part3`, `counterexample_cor120_part1`, `counterexample_prop120b_part1`,
  `counterexample_ab12_part2ii`, `counterexample_fact7_part4ii`
- Characteristic-$3$ counterexample and sharpness witnesses:
  `CharThreeAlg`, `charThreeFrobeniusForm`, `isFrobeniusForm_charThree`, `charThreeAxisA`,
  `charThreeAxisB`, `charThreeAxisA_isJordanHalfAxis`, `charThreeAxisB_isJordanHalfAxis`,
  `counterexample_fact7_part3_char3`, `sharpness_char3_pairing_one`

## Source correspondence

- `Yoav261final.tex`:
  - Lemma 2.3(1)–(2) (lines 488–525) — `counterexample_lemma2_3_zero`
  - Proposition 7.4(1) (line 5529) — `counterexample_prop120a_part1`
  - Lemma 7.5(3) (line 5577) — `counterexample_important_part3`
  - Corollary 7.6(1) (line 5696) — `counterexample_cor120_part1`
  - Proposition 7.8(1) (line 5771) — `counterexample_prop120b_part1`
  - Theorem 8.1(2)(ii) (lines 6084–6085) — `counterexample_ab12_part2ii`
  - Lemma 8.5(3) (line 6458) — `counterexample_fact7_part3_char3`
  - Lemma 8.5(4)(ii) (line 6468) — `counterexample_fact7_part4ii`
-/

public section

namespace Papers.arxiv_2506_11303

open AxialAlgebra

/-! ### 1. The Jordan algebra of symmetric $3 \times 3$ matrices -/

/-- The $6$-dimensional vector space of symmetric $3 \times 3$ matrices over `K`, equipped with the
Jordan product $X \circ Y = 2^{-1}(X Y + Y X)$ and trace Frobenius form $B(X, Y) = \mathrm{tr}(X Y)$
over any field `K` of characteristic $\ne 2$. -/
@[ext]
structure SymMatrix3 (K : Type*) where
  /-- The $(1, 1)$ diagonal entry. -/
  a11 : K
  /-- The $(2, 2)$ diagonal entry. -/
  a22 : K
  /-- The $(3, 3)$ diagonal entry. -/
  a33 : K
  /-- The $(1, 2)$ and $(2, 1)$ off-diagonal entry. -/
  a12 : K
  /-- The $(1, 3)$ and $(3, 1)$ off-diagonal entry. -/
  a13 : K
  /-- The $(2, 3)$ and $(3, 2)$ off-diagonal entry. -/
  a23 : K

namespace SymMatrix3

section AddModule

variable {K : Type*} [CommRing K]

/-- Zero element in `SymMatrix3 K`. -/
instance instZero : Zero (SymMatrix3 K) :=
  ⟨⟨0, 0, 0, 0, 0, 0⟩⟩

/-- Pointwise addition on `SymMatrix3 K`. -/
instance instAdd : Add (SymMatrix3 K) :=
  ⟨fun X Y ↦ ⟨X.a11 + Y.a11, X.a22 + Y.a22, X.a33 + Y.a33,
    X.a12 + Y.a12, X.a13 + Y.a13, X.a23 + Y.a23⟩⟩

/-- Pointwise negation on `SymMatrix3 K`. -/
instance instNeg : Neg (SymMatrix3 K) :=
  ⟨fun X ↦ ⟨-X.a11, -X.a22, -X.a33, -X.a12, -X.a13, -X.a23⟩⟩

/-- Pointwise subtraction on `SymMatrix3 K`. -/
instance instSub : Sub (SymMatrix3 K) :=
  ⟨fun X Y ↦ ⟨X.a11 - Y.a11, X.a22 - Y.a22, X.a33 - Y.a33,
    X.a12 - Y.a12, X.a13 - Y.a13, X.a23 - Y.a23⟩⟩

/-- Scalar multiplication on `SymMatrix3 K`. -/
instance instSMul : SMul K (SymMatrix3 K) :=
  ⟨fun r X ↦ ⟨r * X.a11, r * X.a22, r * X.a33, r * X.a12, r * X.a13, r * X.a23⟩⟩

@[simp, grind =] theorem zero_a11 : (0 : SymMatrix3 K).a11 = 0 := by rfl
@[simp, grind =] theorem zero_a22 : (0 : SymMatrix3 K).a22 = 0 := by rfl
@[simp, grind =] theorem zero_a33 : (0 : SymMatrix3 K).a33 = 0 := by rfl
@[simp, grind =] theorem zero_a12 : (0 : SymMatrix3 K).a12 = 0 := by rfl
@[simp, grind =] theorem zero_a13 : (0 : SymMatrix3 K).a13 = 0 := by rfl
@[simp, grind =] theorem zero_a23 : (0 : SymMatrix3 K).a23 = 0 := by rfl

@[simp, grind =] theorem add_a11 (X Y : SymMatrix3 K) : (X + Y).a11 = X.a11 + Y.a11 := by rfl
@[simp, grind =] theorem add_a22 (X Y : SymMatrix3 K) : (X + Y).a22 = X.a22 + Y.a22 := by rfl
@[simp, grind =] theorem add_a33 (X Y : SymMatrix3 K) : (X + Y).a33 = X.a33 + Y.a33 := by rfl
@[simp, grind =] theorem add_a12 (X Y : SymMatrix3 K) : (X + Y).a12 = X.a12 + Y.a12 := by rfl
@[simp, grind =] theorem add_a13 (X Y : SymMatrix3 K) : (X + Y).a13 = X.a13 + Y.a13 := by rfl
@[simp, grind =] theorem add_a23 (X Y : SymMatrix3 K) : (X + Y).a23 = X.a23 + Y.a23 := by rfl

@[simp, grind =] theorem neg_a11 (X : SymMatrix3 K) : (-X).a11 = -X.a11 := by rfl
@[simp, grind =] theorem neg_a22 (X : SymMatrix3 K) : (-X).a22 = -X.a22 := by rfl
@[simp, grind =] theorem neg_a33 (X : SymMatrix3 K) : (-X).a33 = -X.a33 := by rfl
@[simp, grind =] theorem neg_a12 (X : SymMatrix3 K) : (-X).a12 = -X.a12 := by rfl
@[simp, grind =] theorem neg_a13 (X : SymMatrix3 K) : (-X).a13 = -X.a13 := by rfl
@[simp, grind =] theorem neg_a23 (X : SymMatrix3 K) : (-X).a23 = -X.a23 := by rfl

@[simp, grind =] theorem sub_a11 (X Y : SymMatrix3 K) : (X - Y).a11 = X.a11 - Y.a11 := by rfl
@[simp, grind =] theorem sub_a22 (X Y : SymMatrix3 K) : (X - Y).a22 = X.a22 - Y.a22 := by rfl
@[simp, grind =] theorem sub_a33 (X Y : SymMatrix3 K) : (X - Y).a33 = X.a33 - Y.a33 := by rfl
@[simp, grind =] theorem sub_a12 (X Y : SymMatrix3 K) : (X - Y).a12 = X.a12 - Y.a12 := by rfl
@[simp, grind =] theorem sub_a13 (X Y : SymMatrix3 K) : (X - Y).a13 = X.a13 - Y.a13 := by rfl
@[simp, grind =] theorem sub_a23 (X Y : SymMatrix3 K) : (X - Y).a23 = X.a23 - Y.a23 := by rfl

@[simp, grind =] theorem smul_a11 (r : K) (X : SymMatrix3 K) : (r • X).a11 = r * X.a11 := by rfl
@[simp, grind =] theorem smul_a22 (r : K) (X : SymMatrix3 K) : (r • X).a22 = r * X.a22 := by rfl
@[simp, grind =] theorem smul_a33 (r : K) (X : SymMatrix3 K) : (r • X).a33 = r * X.a33 := by rfl
@[simp, grind =] theorem smul_a12 (r : K) (X : SymMatrix3 K) : (r • X).a12 = r * X.a12 := by rfl
@[simp, grind =] theorem smul_a13 (r : K) (X : SymMatrix3 K) : (r • X).a13 = r * X.a13 := by rfl
@[simp, grind =] theorem smul_a23 (r : K) (X : SymMatrix3 K) : (r • X).a23 = r * X.a23 := by rfl

/-- Additive commutative group structure on `SymMatrix3 K`. -/
instance instAddCommGroup : AddCommGroup (SymMatrix3 K) where
  add_assoc X Y Z := by ext <;> simp [add_assoc]
  zero_add X := by ext <;> simp
  add_zero X := by ext <;> simp
  add_comm X Y := by ext <;> simp [add_comm]
  neg_add_cancel X := by ext <;> simp
  sub_eq_add_neg X Y := by ext <;> simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- `K`-module structure on `SymMatrix3 K`. -/
instance instModule : Module K (SymMatrix3 K) where
  one_smul X := by ext <;> simp
  mul_smul r s X := by ext <;> simp [mul_assoc]
  smul_zero r := by ext <;> simp
  smul_add r X Y := by ext <;> simp [mul_add]
  add_smul r s X := by ext <;> simp [add_mul]
  zero_smul X := by ext <;> simp

end AddModule

section JordanMul

variable {K : Type*} [Field K]

/-- The Jordan product $X \circ Y = 2^{-1}(X Y + Y X)$ on symmetric $3 \times 3$ matrices. -/
instance instMul : Mul (SymMatrix3 K) where
  mul X Y :=
    { a11 := X.a11 * Y.a11 + X.a12 * Y.a12 + X.a13 * Y.a13
      a22 := X.a12 * Y.a12 + X.a22 * Y.a22 + X.a23 * Y.a23
      a33 := X.a13 * Y.a13 + X.a23 * Y.a23 + X.a33 * Y.a33
      a12 := 2⁻¹ * ((X.a11 + X.a22) * Y.a12 + (Y.a11 + Y.a22) * X.a12 +
        X.a13 * Y.a23 + X.a23 * Y.a13)
      a13 := 2⁻¹ * ((X.a11 + X.a33) * Y.a13 + (Y.a11 + Y.a33) * X.a13 +
        X.a12 * Y.a23 + X.a23 * Y.a12)
      a23 := 2⁻¹ * ((X.a22 + X.a33) * Y.a23 + (Y.a22 + Y.a33) * X.a23 +
        X.a12 * Y.a13 + X.a13 * Y.a12) }

@[simp, grind =] theorem mul_a11 (X Y : SymMatrix3 K) :
    (X * Y).a11 = X.a11 * Y.a11 + X.a12 * Y.a12 + X.a13 * Y.a13 := by rfl

@[simp, grind =] theorem mul_a22 (X Y : SymMatrix3 K) :
    (X * Y).a22 = X.a12 * Y.a12 + X.a22 * Y.a22 + X.a23 * Y.a23 := by rfl

@[simp, grind =] theorem mul_a33 (X Y : SymMatrix3 K) :
    (X * Y).a33 = X.a13 * Y.a13 + X.a23 * Y.a23 + X.a33 * Y.a33 := by rfl

@[simp, grind =] theorem mul_a12 (X Y : SymMatrix3 K) :
    (X * Y).a12 = 2⁻¹ * ((X.a11 + X.a22) * Y.a12 + (Y.a11 + Y.a22) * X.a12 +
      X.a13 * Y.a23 + X.a23 * Y.a13) := by rfl

@[simp, grind =] theorem mul_a13 (X Y : SymMatrix3 K) :
    (X * Y).a13 = 2⁻¹ * ((X.a11 + X.a33) * Y.a13 + (Y.a11 + Y.a33) * X.a13 +
      X.a12 * Y.a23 + X.a23 * Y.a12) := by rfl

@[simp, grind =] theorem mul_a23 (X Y : SymMatrix3 K) :
    (X * Y).a23 = 2⁻¹ * ((X.a22 + X.a33) * Y.a23 + (Y.a22 + Y.a33) * X.a23 +
      X.a12 * Y.a13 + X.a13 * Y.a12) := by rfl

/-- Commutative nonassociative Jordan ring structure on `SymMatrix3 K`. -/
instance instNonUnitalNonAssocCommRing : NonUnitalNonAssocCommRing (SymMatrix3 K) where
  left_distrib X Y Z := by
    ext <;> simp only [mul_a11, mul_a22, mul_a33, mul_a12, mul_a13, mul_a23,
      add_a11, add_a22, add_a33, add_a12, add_a13, add_a23] <;> ring
  right_distrib X Y Z := by
    ext <;> simp only [mul_a11, mul_a22, mul_a33, mul_a12, mul_a13, mul_a23,
      add_a11, add_a22, add_a33, add_a12, add_a13, add_a23] <;> ring
  zero_mul X := by ext <;> simp
  mul_zero X := by ext <;> simp
  mul_comm X Y := by
    ext <;> simp only [mul_a11, mul_a22, mul_a33, mul_a12, mul_a13, mul_a23] <;> ring

/-- Scalar commutativity for `SymMatrix3 K` over `K`. -/
instance instSMulCommClass : SMulCommClass K (SymMatrix3 K) (SymMatrix3 K) where
  smul_comm r X Y := by
    ext <;> simp only [smul_eq_mul, mul_a11, mul_a22, mul_a33, mul_a12, mul_a13, mul_a23,
      smul_a11, smul_a22, smul_a33, smul_a12, smul_a13, smul_a23] <;> ring

/-- Scalar associativity for `SymMatrix3 K` over `K`. -/
instance instIsScalarTower : IsScalarTower K (SymMatrix3 K) (SymMatrix3 K) where
  smul_assoc r X Y := by
    ext <;> simp only [smul_eq_mul, mul_a11, mul_a22, mul_a33, mul_a12, mul_a13, mul_a23,
      smul_a11, smul_a22, smul_a33, smul_a12, smul_a13, smul_a23] <;> ring

end JordanMul

section ToMatrix

/-- Canonical embedding of `SymMatrix3 K` into `Matrix (Fin 3) (Fin 3) K`. -/
def toMatrix {K : Type*} (X : SymMatrix3 K) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then X.a11 else if j = 1 then X.a12 else X.a13)
    else if i = 1 then (if j = 0 then X.a12 else if j = 1 then X.a22 else X.a23)
    else (if j = 0 then X.a13 else if j = 1 then X.a23 else X.a33)

/-- Every matrix in the image of `SymMatrix3.toMatrix` is symmetric. -/
theorem toMatrix_isSymm {K : Type*} (X : SymMatrix3 K) : Matrix.IsSymm X.toMatrix := by
  cases X
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The matrix representation `SymMatrix3.toMatrix` is injective. -/
theorem toMatrix_injective {K : Type*} : Function.Injective (toMatrix (K := K)) := by
  intro X Y h
  ext
  · exact congrFun (congrFun h 0) 0
  · exact congrFun (congrFun h 1) 1
  · exact congrFun (congrFun h 2) 2
  · exact congrFun (congrFun h 0) 1
  · exact congrFun (congrFun h 0) 2
  · exact congrFun (congrFun h 1) 2

/-- Compatibility of `SymMatrix3.toMatrix` with zero. -/
theorem toMatrix_zero {K : Type*} [CommRing K] : (0 : SymMatrix3 K).toMatrix = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [toMatrix, zero_a11, zero_a22, zero_a33, zero_a12, zero_a13, zero_a23]

/-- Additivity of `SymMatrix3.toMatrix`. -/
theorem toMatrix_add {K : Type*} [CommRing K] (X Y : SymMatrix3 K) :
    (X + Y).toMatrix = X.toMatrix + Y.toMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Negation compatibility of `SymMatrix3.toMatrix`. -/
theorem toMatrix_neg {K : Type*} [CommRing K] (X : SymMatrix3 K) :
    (-X).toMatrix = -X.toMatrix := by
  cases X
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Subtraction compatibility of `SymMatrix3.toMatrix`. -/
theorem toMatrix_sub {K : Type*} [CommRing K] (X Y : SymMatrix3 K) :
    (X - Y).toMatrix = X.toMatrix - Y.toMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Scalar-multiplication compatibility of `SymMatrix3.toMatrix`. -/
theorem toMatrix_smul {K : Type*} [CommRing K] (r : K) (X : SymMatrix3 K) :
    (r • X).toMatrix = r • X.toMatrix := by
  cases X
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The multiplication on `SymMatrix3 K` coincides with the Jordan matrix product
$X \circ Y = 2^{-1}(X Y + Y X)$ under `SymMatrix3.toMatrix`. -/
theorem toMatrix_mul {K : Type*} [Field K] [NeZero (2 : K)] (X Y : SymMatrix3 K) :
    (X * Y).toMatrix = (2⁻¹ : K) • (X.toMatrix * Y.toMatrix + Y.toMatrix * X.toMatrix) := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [-mul_eq_mul_left_iff, toMatrix, Matrix.mul_apply, Fin.sum_univ_three] <;>
    field_simp <;> ring

end ToMatrix

end SymMatrix3

/-- The trace bilinear form $B(X, Y) = \mathrm{tr}(X Y)$ on `SymMatrix3 K`. -/
def traceFrobeniusForm (K : Type*) [CommRing K] : LinearMap.BilinForm K (SymMatrix3 K) :=
  LinearMap.mk₂ K
    (fun X Y ↦ X.a11 * Y.a11 + X.a22 * Y.a22 + X.a33 * Y.a33 +
      2 * (X.a12 * Y.a12 + X.a13 * Y.a13 + X.a23 * Y.a23))
    (fun _ _ _ ↦ by simp only [SymMatrix3.add_a11, SymMatrix3.add_a22, SymMatrix3.add_a33,
      SymMatrix3.add_a12, SymMatrix3.add_a13, SymMatrix3.add_a23]; ring)
    (fun _ _ _ ↦ by simp only [SymMatrix3.smul_a11, SymMatrix3.smul_a22, SymMatrix3.smul_a33,
      SymMatrix3.smul_a12, SymMatrix3.smul_a13, SymMatrix3.smul_a23, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [SymMatrix3.add_a11, SymMatrix3.add_a22, SymMatrix3.add_a33,
      SymMatrix3.add_a12, SymMatrix3.add_a13, SymMatrix3.add_a23]; ring)
    (fun _ _ _ ↦ by simp only [SymMatrix3.smul_a11, SymMatrix3.smul_a22, SymMatrix3.smul_a33,
      SymMatrix3.smul_a12, SymMatrix3.smul_a13, SymMatrix3.smul_a23, smul_eq_mul]; ring)

/-- Explicit coordinate formula for `traceFrobeniusForm`. -/
@[simp, grind =] theorem traceFrobeniusForm_apply {K : Type*} [CommRing K]
    (X Y : SymMatrix3 K) :
    traceFrobeniusForm K X Y =
      X.a11 * Y.a11 + X.a22 * Y.a22 + X.a33 * Y.a33 +
        2 * (X.a12 * Y.a12 + X.a13 * Y.a13 + X.a23 * Y.a23) := by rfl

/-- Identification of `traceFrobeniusForm` with the matrix trace $\mathrm{tr}(X Y)$. -/
theorem traceFrobeniusForm_eq_trace {K : Type*} [CommRing K] (X Y : SymMatrix3 K) :
    traceFrobeniusForm K X Y = Matrix.trace (X.toMatrix * Y.toMatrix) := by
  simp [traceFrobeniusForm_apply, Matrix.trace, Matrix.diag, SymMatrix3.toMatrix,
    Matrix.mul_apply, Fin.sum_univ_three]
  ring

/-- The trace bilinear form on `SymMatrix3 K` is a Frobenius form over any field `K` of
characteristic $\ne 2$. -/
theorem isFrobeniusForm_trace (K : Type*) [Field K] [NeZero (2 : K)] :
    IsFrobeniusForm (traceFrobeniusForm K) := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  refine isFrobeniusForm_iff.mpr
    ⟨⟨fun X Y ↦ by simp only [traceFrobeniusForm_apply]; ring⟩, fun X Y Z ↦ ?_⟩
  simp only [traceFrobeniusForm_apply, SymMatrix3.mul_a11, SymMatrix3.mul_a22, SymMatrix3.mul_a33,
    SymMatrix3.mul_a12, SymMatrix3.mul_a13, SymMatrix3.mul_a23]
  field_simp
  ring

/-- The trace Frobenius form on `SymMatrix3 K` is nondegenerate ($\mathfrak{R} = \{0\}$) over any
field `K` of characteristic $\ne 2$. -/
theorem frobeniusRadical_traceFrobeniusForm (K : Type*) [Field K] [NeZero (2 : K)] :
    frobeniusRadical (traceFrobeniusForm K) = ⊥ := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  rw [eq_bot_iff]
  intro X hX
  rw [mem_frobeniusRadical_iff] at hX
  have h11 := hX ⟨1, 0, 0, 0, 0, 0⟩
  have h22 := hX ⟨0, 1, 0, 0, 0, 0⟩
  have h33 := hX ⟨0, 0, 1, 0, 0, 0⟩
  have h12 := hX ⟨0, 0, 0, 1, 0, 0⟩
  have h13 := hX ⟨0, 0, 0, 0, 1, 0⟩
  have h23 := hX ⟨0, 0, 0, 0, 0, 1⟩
  simp only [traceFrobeniusForm_apply, mul_one, mul_zero, add_zero,
    zero_add] at h11 h22 h33 h12 h13 h23
  ext
  · exact h11
  · exact h22
  · exact h33
  · exact (mul_eq_zero.mp h12).resolve_left h2
  · exact (mul_eq_zero.mp h13).resolve_left h2
  · exact (mul_eq_zero.mp h23).resolve_left h2

/-! ### 2. Rank-one symmetric projections and coordinate Peirce decomposition along $E_{11}$ -/

/-- The rank-one symmetric matrix $v v^\top \in \mathrm{Sym}_3(K)$ associated to a vector
$v : \mathrm{Fin}\, 3 \to K$. -/
def rankOneSym {K : Type*} [Mul K] (v : Fin 3 → K) : SymMatrix3 K where
  a11 := v 0 * v 0
  a22 := v 1 * v 1
  a33 := v 2 * v 2
  a12 := v 0 * v 1
  a13 := v 0 * v 2
  a23 := v 1 * v 2

@[simp, grind =] theorem rankOneSym_a11 {K : Type*} [Mul K] (v : Fin 3 → K) :
    (rankOneSym v).a11 = v 0 * v 0 := by rfl

@[simp, grind =] theorem rankOneSym_a22 {K : Type*} [Mul K] (v : Fin 3 → K) :
    (rankOneSym v).a22 = v 1 * v 1 := by rfl

@[simp, grind =] theorem rankOneSym_a33 {K : Type*} [Mul K] (v : Fin 3 → K) :
    (rankOneSym v).a33 = v 2 * v 2 := by rfl

@[simp, grind =] theorem rankOneSym_a12 {K : Type*} [Mul K] (v : Fin 3 → K) :
    (rankOneSym v).a12 = v 0 * v 1 := by rfl

@[simp, grind =] theorem rankOneSym_a13 {K : Type*} [Mul K] (v : Fin 3 → K) :
    (rankOneSym v).a13 = v 0 * v 2 := by rfl

@[simp, grind =] theorem rankOneSym_a23 {K : Type*} [Mul K] (v : Fin 3 → K) :
    (rankOneSym v).a23 = v 1 * v 2 := by rfl

/-- Matrix entries $(v v^\top)_{i j} = v_i v_j$ of `rankOneSym v`. -/
theorem rankOneSym_toMatrix {K : Type*} [CommRing K] (v : Fin 3 → K) (i j : Fin 3) :
    (rankOneSym v).toMatrix i j = v i * v j := by
  fin_cases i <;> fin_cases j <;> simp [SymMatrix3.toMatrix, rankOneSym] <;> ring

private lemma rankOneSym_toMatrix_mul_self {K : Type*} [CommRing K] {v : Fin 3 → K}
    (hv : ∑ i : Fin 3, v i * v i = 1) :
    (rankOneSym v).toMatrix * (rankOneSym v).toMatrix = (rankOneSym v).toMatrix := by
  rw [Fin.sum_univ_three] at hv
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_three, rankOneSym_toMatrix]
  calc v i * v 0 * (v 0 * v j) + v i * v 1 * (v 1 * v j) + v i * v 2 * (v 2 * v j)
      = (v 0 * v 0 + v 1 * v 1 + v 2 * v 2) * (v i * v j) := by ring
    _ = v i * v j := by rw [hv, one_mul]

private lemma rankOneSym_toMatrix_sandwich {K : Type*} [CommRing K] (v : Fin 3 → K)
    (M : Matrix (Fin 3) (Fin 3) K) :
    (rankOneSym v).toMatrix * M * (rankOneSym v).toMatrix =
      Matrix.trace ((rankOneSym v).toMatrix * M) • (rankOneSym v).toMatrix := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag,
    Fin.sum_univ_three, rankOneSym_toMatrix]
  ring

/-- Every unit-norm rank-one symmetric matrix $v v^\top$ ($\sum_i v_i^2 = 1$) is an idempotent in
`SymMatrix3 K`. -/
theorem rankOneSym_isIdempotentElem {K : Type*} [Field K] [NeZero (2 : K)] {v : Fin 3 → K}
    (hv : ∑ i : Fin 3, v i * v i = 1) :
    IsIdempotentElem (rankOneSym v) := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  apply SymMatrix3.toMatrix_injective
  rw [SymMatrix3.toMatrix_mul, rankOneSym_toMatrix_mul_self hv, ← two_smul K, smul_smul,
    inv_mul_cancel₀ h2, one_smul]

/-- Every unit-norm rank-one symmetric matrix $v v^\top$ ($\sum_i v_i^2 = 1$) has unit trace norm
$B(v v^\top, v v^\top) = 1$. -/
theorem traceFrobeniusForm_rankOneSym_self {K : Type*} [CommRing K] {v : Fin 3 → K}
    (hv : ∑ i : Fin 3, v i * v i = 1) :
    traceFrobeniusForm K (rankOneSym v) (rankOneSym v) = 1 := by
  rw [traceFrobeniusForm_eq_trace, rankOneSym_toMatrix_mul_self hv, Matrix.trace]
  simp only [Matrix.diag, rankOneSym_toMatrix]
  exact hv

/-- Every unit-norm rank-one symmetric matrix $c = v v^\top$ satisfies $P_c(X, Y) = 0$ identically
on `SymMatrix3 K`. -/
theorem rankOneSym_polyP_eq_zero {K : Type*} [Field K] [NeZero (2 : K)] {v : Fin 3 → K}
    (hv : ∑ i : Fin 3, v i * v i = 1) (X Y : SymMatrix3 K) :
    polyP (traceFrobeniusForm K) (rankOneSym v) X Y = 0 := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h4 : (4 : K) ≠ 0 := by rw [show (4 : K) = 2 * 2 by ring]; exact mul_ne_zero h2 h2
  set c := rankOneSym v
  set C := c.toMatrix
  set A := X.toMatrix
  set D := Y.toMatrix
  have hCC : C * C = C := rankOneSym_toMatrix_mul_self hv
  have hCAC : C * A * C = Matrix.trace (C * A) • C := rankOneSym_toMatrix_sandwich v A
  have hCDC : C * D * C = Matrix.trace (C * D) • C := rankOneSym_toMatrix_sandwich v D
  have hCADC : C * (A * D + D * A) * C = Matrix.trace (C * (A * D + D * A)) • C :=
    rankOneSym_toMatrix_sandwich v (A * D + D * A)
  have hBcx : traceFrobeniusForm K c X = Matrix.trace (C * A) := traceFrobeniusForm_eq_trace c X
  have hBcy : traceFrobeniusForm K c Y = Matrix.trace (C * D) := traceFrobeniusForm_eq_trace c Y
  have hBcxy : traceFrobeniusForm K c (X * Y) = (2⁻¹ : K) * Matrix.trace (C * (A * D + D * A)) := by
    rw [traceFrobeniusForm_eq_trace, SymMatrix3.toMatrix_mul, Matrix.mul_smul, Matrix.trace_smul,
      smul_eq_mul]
  have h22 : (2⁻¹ : K) * 2⁻¹ = 4⁻¹ := by field_simp; ring
  have h4222 : (4 : K) * (2⁻¹ * 4⁻¹) = 2⁻¹ := by field_simp
  apply SymMatrix3.toMatrix_injective
  rw [SymMatrix3.toMatrix_zero, polyP_def]
  simp only [SymMatrix3.toMatrix_add, SymMatrix3.toMatrix_sub, SymMatrix3.toMatrix_smul,
    SymMatrix3.toMatrix_mul, hBcx, hBcy, hBcxy]
  change (4 : K) • ((2⁻¹ : K) •
      (((2⁻¹ : K) • (C * A + A * C)) * ((2⁻¹ : K) • (C * D + D * C)) +
        ((2⁻¹ : K) • (C * D + D * C)) * ((2⁻¹ : K) • (C * A + A * C)))) -
      Matrix.trace (C * D) • ((2⁻¹ : K) • (C * A + A * C)) -
      (2⁻¹ : K) • (((2⁻¹ : K) • (C * D + D * C)) * A + A * ((2⁻¹ : K) • (C * D + D * C))) -
      Matrix.trace (C * A) • ((2⁻¹ : K) • (C * D + D * C)) -
      (2⁻¹ : K) • (((2⁻¹ : K) • (C * A + A * C)) * D + D * ((2⁻¹ : K) • (C * A + A * C))) -
      ((2⁻¹ : K) * Matrix.trace (C * (A * D + D * A))) • C +
      (2⁻¹ : K) • (C * ((2⁻¹ : K) • (A * D + D * A)) + ((2⁻¹ : K) • (A * D + D * A)) * C) = 0
  have hterm1 :
      ((C * A + A * C) * (C * D + D * C) + (C * D + D * C) * (C * A + A * C)) =
        Matrix.trace (C * A) • (C * D + D * C) + Matrix.trace (C * D) • (C * A + A * C) +
          Matrix.trace (C * (A * D + D * A)) • C + (A * C * D + D * C * A) := by
    simp only [add_mul, mul_add, Matrix.mul_assoc]
    have h1 : C * (A * (C * D)) = Matrix.trace (C * A) • (C * D) := by
      rw [← Matrix.mul_assoc C A (C * D), ← Matrix.mul_assoc (C * A) C D, hCAC, Matrix.smul_mul]
    have h2' : D * (C * (A * C)) = Matrix.trace (C * A) • (D * C) := by
      rw [← Matrix.mul_assoc C A C, hCAC, Matrix.mul_smul]
    have h3 : C * (D * (C * A)) = Matrix.trace (C * D) • (C * A) := by
      rw [← Matrix.mul_assoc C D (C * A), ← Matrix.mul_assoc (C * D) C A, hCDC, Matrix.smul_mul]
    have h4' : A * (C * (D * C)) = Matrix.trace (C * D) • (A * C) := by
      rw [← Matrix.mul_assoc C D C, hCDC, Matrix.mul_smul]
    have h5 : C * (A * (D * C)) + C * (D * (A * C)) = Matrix.trace (C * (A * D + D * A)) • C := by
      rw [← hCADC, mul_add, add_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc,
        Matrix.mul_assoc]
    have h6 : A * (C * (C * D)) = A * C * D := by
      rw [← Matrix.mul_assoc C C D, hCC, Matrix.mul_assoc]
    have h7 : D * (C * (C * A)) = D * C * A := by
      rw [← Matrix.mul_assoc C C A, hCC, Matrix.mul_assoc]
    rw [h1, h2', h3, h4', h6, h7, smul_add, smul_add, ← mul_add C (A * D) (D * A),
      ← Matrix.mul_assoc A C D, ← Matrix.mul_assoc D C A, ← h5]
    abel
  have hterm2 :
      ((C * D + D * C) * A + A * (C * D + D * C)) + ((C * A + A * C) * D + D * (C * A + A * C)) =
        (2 : K) • (A * C * D + D * C * A) + (C * (A * D + D * A) + (A * D + D * A) * C) := by
    simp only [add_mul, mul_add, Matrix.mul_assoc, two_smul]
    abel
  simp only [Matrix.smul_mul, Matrix.mul_smul, ← smul_add, smul_smul, hterm1, h22, h4222]
  have hcombine :
      (2⁻¹ : K) • (Matrix.trace (C * A) • (C * D + D * C) + Matrix.trace (C * D) • (C * A + A * C) +
          Matrix.trace (C * (A * D + D * A)) • C + (A * C * D + D * C * A)) -
        (Matrix.trace (C * D) * 2⁻¹) • (C * A + A * C) -
        (4⁻¹ : K) • ((C * D + D * C) * A + A * (C * D + D * C)) -
        (Matrix.trace (C * A) * 2⁻¹) • (C * D + D * C) -
        (4⁻¹ : K) • ((C * A + A * C) * D + D * (C * A + A * C)) -
        (2⁻¹ * Matrix.trace (C * (A * D + D * A))) • C +
        (4⁻¹ : K) • (C * (A * D + D * A) + (A * D + D * A) * C) =
      (2⁻¹ : K) • (A * C * D + D * C * A) -
        (4⁻¹ : K) • (((C * D + D * C) * A + A * (C * D + D * C)) +
          ((C * A + A * C) * D + D * (C * A + A * C))) +
        (4⁻¹ : K) • (C * (A * D + D * A) + (A * D + D * A) * C) := by
    simp only [smul_add, smul_smul, mul_comm (Matrix.trace (C * A)),
      mul_comm (Matrix.trace (C * D))]
    abel
  rw [hcombine, hterm2]
  simp only [smul_add, smul_smul, show (4⁻¹ : K) * 2 = 2⁻¹ by field_simp; ring]
  abel

/-- Every unit-norm rank-one symmetric matrix $v v^\top$ ($\sum_i v_i^2 = 1$) is a primitive axis
of Jordan type $1/2$ in `SymMatrix3 K` with respect to the trace Frobenius form. -/
theorem rankOneSym_isJordanHalfAxis (K : Type*) [Field K] [NeZero (2 : K)] {v : Fin 3 → K}
    (hv : ∑ i : Fin 3, v i * v i = 1) :
    IsJordanHalfAxis (traceFrobeniusForm K) (rankOneSym v) :=
  (isJordanHalfAxis_iff_forall_polyP_eq_zero (isFrobeniusForm_trace K)
    (rankOneSym_isIdempotentElem hv) (traceFrobeniusForm_rankOneSym_self hv)).mpr
    (rankOneSym_polyP_eq_zero hv)

/-- The standard matrix unit $E_{11} \in \mathrm{Sym}_3(K)$. -/
def symE11 (K : Type*) [Zero K] [One K] : SymMatrix3 K := ⟨1, 0, 0, 0, 0, 0⟩

/-- The standard matrix unit $E_{22} \in \mathrm{Sym}_3(K)$. -/
def symE22 (K : Type*) [Zero K] [One K] : SymMatrix3 K := ⟨0, 1, 0, 0, 0, 0⟩

/-- The standard off-diagonal symmetric matrix unit $E_{12} + E_{21} \in \mathrm{Sym}_3(K)$. -/
def symE12 (K : Type*) [Zero K] [One K] : SymMatrix3 K := ⟨0, 0, 0, 1, 0, 0⟩

/-- Identification of $E_{11}$ with the rank-one projection along $(1, 0, 0)$. -/
theorem symE11_eq_rankOneSym (K : Type*) [CommRing K] :
    symE11 K = rankOneSym ![(1 : K), 0, 0] := by
  ext <;> simp [symE11, rankOneSym]

/-- The matrix unit $E_{11}$ is a primitive axis of Jordan type $1/2$ in `SymMatrix3 K`. -/
theorem symE11_isJordanHalfAxis (K : Type*) [Field K] [NeZero (2 : K)] :
    IsJordanHalfAxis (traceFrobeniusForm K) (symE11 K) := by
  rw [symE11_eq_rankOneSym]
  exact rankOneSym_isJordanHalfAxis K (by simp [Fin.sum_univ_three])

/-- The matrix unit $E_{22}$ lies in the $0$-eigenspace $A_0(E_{11})$. -/
theorem symE22_mem_eigenspace_zero (K : Type*) [Field K] :
    symE22 K ∈ eigenspace K (symE11 K) 0 := by
  rw [mem_eigenspace_iff]
  ext <;> simp [symE11, symE22]

/-- The symmetric matrix unit $E_{12} + E_{21}$ lies in the $1/2$-eigenspace $A_{1/2}(E_{11})$. -/
theorem symE12_mem_eigenspace_half (K : Type*) [Field K] :
    symE12 K ∈ eigenspace K (symE11 K) 2⁻¹ := by
  rw [mem_eigenspace_iff]
  ext <;> simp [symE11, symE12]

/-- Explicit coordinate formula for the $0$-Peirce component along $E_{11}$. -/
theorem symE11_jordanZeroPart (K : Type*) [Field K] [NeZero (2 : K)] (X : SymMatrix3 K) :
    jordanZeroPart (symE11_isJordanHalfAxis K).isPrimitiveAxis X =
      ⟨0, X.a22, X.a33, 0, 0, X.a23⟩ := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  rw [jordanZeroPart_eq (isFrobeniusForm_trace K) (symE11_isJordanHalfAxis K) X]
  ext <;> simp [symE11] <;> field_simp <;> ring

/-- Explicit coordinate formula for the $1/2$-Peirce component along $E_{11}$. -/
theorem symE11_jordanEtaPart (K : Type*) [Field K] [NeZero (2 : K)] (X : SymMatrix3 K) :
    jordanEtaPart (symE11_isJordanHalfAxis K).isPrimitiveAxis X =
      ⟨0, 0, 0, X.a12, X.a13, 0⟩ := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  rw [jordanEtaPart_eq (isFrobeniusForm_trace K) (symE11_isJordanHalfAxis K) X]
  ext <;> simp [symE11] <;> field_simp

/-! ### 3. Two-dimensional axial algebra for the $(a, b) = 1$, $b_0 = 0$, $b \ne a$ regime -/

/-- A $2$-dimensional commutative nonassociative algebra over `K` with product
$(r, s) * (r', s') = (r r', 2^{-1}(r s' + r' s))$ and Frobenius form
$B((r, s), (r', s')) = r r'$. -/
@[ext]
structure DualAxisAlg (K : Type*) where
  /-- The scalar coordinate along the idempotent $(1, 0)$. -/
  fst : K
  /-- The nilpotent $1/2$-eigenspace coordinate. -/
  snd : K

namespace DualAxisAlg

section AddModule

variable {K : Type*} [CommRing K]

/-- Zero element in `DualAxisAlg K`. -/
instance instZero : Zero (DualAxisAlg K) := ⟨⟨0, 0⟩⟩
/-- Pointwise addition on `DualAxisAlg K`. -/
instance instAdd : Add (DualAxisAlg K) := ⟨fun x y ↦ ⟨x.fst + y.fst, x.snd + y.snd⟩⟩
/-- Pointwise negation on `DualAxisAlg K`. -/
instance instNeg : Neg (DualAxisAlg K) := ⟨fun x ↦ ⟨-x.fst, -x.snd⟩⟩
/-- Pointwise subtraction on `DualAxisAlg K`. -/
instance instSub : Sub (DualAxisAlg K) := ⟨fun x y ↦ ⟨x.fst - y.fst, x.snd - y.snd⟩⟩
/-- Scalar multiplication on `DualAxisAlg K`. -/
instance instSMul : SMul K (DualAxisAlg K) := ⟨fun r x ↦ ⟨r * x.fst, r * x.snd⟩⟩

@[simp, grind =] theorem zero_fst : (0 : DualAxisAlg K).fst = 0 := by rfl
@[simp, grind =] theorem zero_snd : (0 : DualAxisAlg K).snd = 0 := by rfl
@[simp, grind =] theorem add_fst (x y : DualAxisAlg K) : (x + y).fst = x.fst + y.fst := by rfl
@[simp, grind =] theorem add_snd (x y : DualAxisAlg K) : (x + y).snd = x.snd + y.snd := by rfl
@[simp, grind =] theorem neg_fst (x : DualAxisAlg K) : (-x).fst = -x.fst := by rfl
@[simp, grind =] theorem neg_snd (x : DualAxisAlg K) : (-x).snd = -x.snd := by rfl
@[simp, grind =] theorem sub_fst (x y : DualAxisAlg K) : (x - y).fst = x.fst - y.fst := by rfl
@[simp, grind =] theorem sub_snd (x y : DualAxisAlg K) : (x - y).snd = x.snd - y.snd := by rfl
@[simp, grind =] theorem smul_fst (r : K) (x : DualAxisAlg K) : (r • x).fst = r * x.fst := by rfl
@[simp, grind =] theorem smul_snd (r : K) (x : DualAxisAlg K) : (r • x).snd = r * x.snd := by rfl

/-- Additive commutative group structure on `DualAxisAlg K`. -/
instance instAddCommGroup : AddCommGroup (DualAxisAlg K) where
  add_assoc x y z := by ext <;> simp [add_assoc]
  zero_add x := by ext <;> simp
  add_zero x := by ext <;> simp
  add_comm x y := by ext <;> simp [add_comm]
  neg_add_cancel x := by ext <;> simp
  sub_eq_add_neg x y := by ext <;> simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- `K`-module structure on `DualAxisAlg K`. -/
instance instModule : Module K (DualAxisAlg K) where
  one_smul x := by ext <;> simp
  mul_smul r s x := by ext <;> simp [mul_assoc]
  smul_zero r := by ext <;> simp
  smul_add r x y := by ext <;> simp [mul_add]
  add_smul r s x := by ext <;> simp [add_mul]
  zero_smul x := by ext <;> simp

end AddModule

section AlgMul

variable {K : Type*} [Field K]

/-- Multiplication on `DualAxisAlg K`. -/
instance instMul : Mul (DualAxisAlg K) :=
  ⟨fun x y ↦ ⟨x.fst * y.fst, 2⁻¹ * (x.fst * y.snd + y.fst * x.snd)⟩⟩

@[simp, grind =] theorem mul_fst (x y : DualAxisAlg K) : (x * y).fst = x.fst * y.fst := by rfl

@[simp, grind =] theorem mul_snd (x y : DualAxisAlg K) :
    (x * y).snd = 2⁻¹ * (x.fst * y.snd + y.fst * x.snd) := by rfl

/-- Commutative nonassociative ring structure on `DualAxisAlg K`. -/
instance instNonUnitalNonAssocCommRing : NonUnitalNonAssocCommRing (DualAxisAlg K) where
  left_distrib x y z := by
    ext <;> simp only [mul_fst, mul_snd, add_fst, add_snd] <;> ring
  right_distrib x y z := by
    ext <;> simp only [mul_fst, mul_snd, add_fst, add_snd] <;> ring
  zero_mul x := by ext <;> simp
  mul_zero x := by ext <;> simp
  mul_comm x y := by
    ext <;> simp only [mul_fst, mul_snd] <;> ring

/-- Scalar commutativity for `DualAxisAlg K` over `K`. -/
instance instSMulCommClass : SMulCommClass K (DualAxisAlg K) (DualAxisAlg K) where
  smul_comm r x y := by
    ext <;> simp only [smul_eq_mul, mul_fst, mul_snd, smul_fst, smul_snd] <;> ring

/-- Scalar associativity for `DualAxisAlg K` over `K`. -/
instance instIsScalarTower : IsScalarTower K (DualAxisAlg K) (DualAxisAlg K) where
  smul_assoc r x y := by
    ext <;> simp only [smul_eq_mul, mul_fst, mul_snd, smul_fst, smul_snd] <;> ring

end AlgMul

end DualAxisAlg

/-- The degenerate Frobenius bilinear form $B((r, s), (r', s')) = r r'$ on `DualAxisAlg K`. -/
def dualFrobeniusForm (K : Type*) [CommRing K] : LinearMap.BilinForm K (DualAxisAlg K) :=
  LinearMap.mk₂ K
    (fun x y ↦ x.fst * y.fst)
    (fun _ _ _ ↦ by simp only [DualAxisAlg.add_fst]; ring)
    (fun _ _ _ ↦ by simp only [DualAxisAlg.smul_fst, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [DualAxisAlg.add_fst]; ring)
    (fun _ _ _ ↦ by simp only [DualAxisAlg.smul_fst, smul_eq_mul]; ring)

@[simp, grind =] theorem dualFrobeniusForm_apply {K : Type*} [CommRing K]
    (x y : DualAxisAlg K) :
    dualFrobeniusForm K x y = x.fst * y.fst := by rfl

/-- `dualFrobeniusForm K` is a Frobenius bilinear form on `DualAxisAlg K`. -/
theorem isFrobeniusForm_dual (K : Type*) [Field K] :
    IsFrobeniusForm (dualFrobeniusForm K) :=
  isFrobeniusForm_iff.mpr ⟨⟨fun _ _ ↦ mul_comm _ _⟩, fun _ _ _ ↦ mul_assoc _ _ _⟩

/-- Every element `(1, t)` in `DualAxisAlg K` is a primitive axis of Jordan type $1/2$ with respect
to `dualFrobeniusForm K`. -/
theorem dualAxis_isJordanHalfAxis (K : Type*) [Field K] [NeZero (2 : K)] (t : K) :
    IsJordanHalfAxis (dualFrobeniusForm K) (⟨1, t⟩ : DualAxisAlg K) := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have hidem : IsIdempotentElem (⟨1, t⟩ : DualAxisAlg K) := by
    change (⟨1, t⟩ : DualAxisAlg K) * ⟨1, t⟩ = ⟨1, t⟩
    ext
    · simp
    · simp; field_simp; ring
  have hnorm : dualFrobeniusForm K ⟨1, t⟩ ⟨1, t⟩ = 1 := by simp
  refine (isJordanHalfAxis_iff_forall_polyP_eq_zero (isFrobeniusForm_dual K) hidem hnorm).mpr ?_
  intro x y
  rw [polyP_def]
  ext <;> simp <;> field_simp <;> ring

/-- Along $a = (1, 0)$ in `DualAxisAlg K`, every element has vanishing $0$-Peirce component. -/
theorem dualAxis_e1_jordanZeroPart (K : Type*) [Field K] [NeZero (2 : K)] (x : DualAxisAlg K) :
    jordanZeroPart (dualAxis_isJordanHalfAxis K 0).isPrimitiveAxis x = 0 := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  rw [jordanZeroPart_eq (isFrobeniusForm_dual K) (dualAxis_isJordanHalfAxis K 0) x]
  ext <;> simp <;> field_simp <;> ring

/-- Along $a = (1, 0)$ in `DualAxisAlg K`, the $1/2$-Peirce component of `(r, s)` is `(0, s)`. -/
theorem dualAxis_e1_jordanEtaPart (K : Type*) [Field K] [NeZero (2 : K)] (x : DualAxisAlg K) :
    jordanEtaPart (dualAxis_isJordanHalfAxis K 0).isPrimitiveAxis x = ⟨0, x.snd⟩ := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  rw [jordanEtaPart_eq (isFrobeniusForm_dual K) (dualAxis_isJordanHalfAxis K 0) x]
  ext
  · simp
  · simp; field_simp

/-! ### 4. Joint intended-domain non-vacuity witnesses -/

local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance instNeZeroTwoZModFive : NeZero (2 : ZMod 5) := ⟨by decide⟩
local instance instNeZeroThreeZModFive : NeZero (3 : ZMod 5) := ⟨by decide⟩
local instance instNeZeroTwoZModSeven : NeZero (2 : ZMod 7) := ⟨by decide⟩

private lemma two_inv_zmod7 : (2⁻¹ : ZMod 7) = 4 :=
  inv_eq_of_mul_eq_one_right (by decide)

private lemma four_inv_zmod7 : (4⁻¹ : ZMod 7) = 2 :=
  inv_eq_of_mul_eq_one_right (by decide)

private lemma two_inv_zmod5 : (2⁻¹ : ZMod 5) = 3 :=
  inv_eq_of_mul_eq_one_right (by decide)

/-- The second axis $b = v v^\top$ with $v = (3/5, 4/5, 0)$ in `SymMatrix3 ℚ`. -/
def ratAxisB : SymMatrix3 ℚ := rankOneSym ![(3 / 5 : ℚ), 4 / 5, 0]

/-- `ratAxisB` is a primitive axis of Jordan type $1/2$ in `SymMatrix3 ℚ`. -/
theorem ratAxisB_isJordanHalfAxis :
    IsJordanHalfAxis (traceFrobeniusForm ℚ) ratAxisB :=
  rankOneSym_isJordanHalfAxis ℚ (by norm_num [Fin.sum_univ_three])

/-- The second axis $b = v v^\top$ with $v = (2, 2, 0)$ in `SymMatrix3 (ZMod 7)`. -/
def zmod7AxisB : SymMatrix3 (ZMod 7) := rankOneSym ![(2 : ZMod 7), 2, 0]

/-- `zmod7AxisB` is a primitive axis of Jordan type $1/2$ in `SymMatrix3 (ZMod 7)`. -/
theorem zmod7AxisB_isJordanHalfAxis :
    IsJordanHalfAxis (traceFrobeniusForm (ZMod 7)) zmod7AxisB :=
  rankOneSym_isJordanHalfAxis (ZMod 7) (by decide)

/-- The second axis $b = v v^\top$ with $v = (1, 1, 2)$ in `SymMatrix3 (ZMod 5)`. -/
def zmod5AxisB : SymMatrix3 (ZMod 5) := rankOneSym ![(1 : ZMod 5), 1, 2]

/-- `zmod5AxisB` is a primitive axis of Jordan type $1/2$ in `SymMatrix3 (ZMod 5)`. -/
theorem zmod5AxisB_isJordanHalfAxis :
    IsJordanHalfAxis (traceFrobeniusForm (ZMod 5)) zmod5AxisB :=
  rankOneSym_isJordanHalfAxis (ZMod 5) (by decide)

/-- Generic-regime intended-domain witness in `SymMatrix3 ℚ` with nondegenerate trace Frobenius
form, pairing $(a, b) = 9/25 \notin \{0, 1, 1/4, 1/2\}$, and both $b_0 \ne 0$ and $b_{1/2} \ne 0$.
-/
theorem witness_generic_rat :
    ∃ (a b : SymMatrix3 ℚ) (ha : IsJordanHalfAxis (traceFrobeniusForm ℚ) a),
      IsFrobeniusForm (traceFrobeniusForm ℚ) ∧
      frobeniusRadical (traceFrobeniusForm ℚ) = ⊥ ∧
      IsJordanHalfAxis (traceFrobeniusForm ℚ) b ∧
      traceFrobeniusForm ℚ a b = 9 / 25 ∧
      traceFrobeniusForm ℚ a b ≠ 0 ∧
      traceFrobeniusForm ℚ a b ≠ 1 ∧
      traceFrobeniusForm ℚ a b ≠ 4⁻¹ ∧
      traceFrobeniusForm ℚ a b ≠ 2⁻¹ ∧
      jordanZeroPart ha.isPrimitiveAxis b ≠ 0 ∧
      jordanEtaPart ha.isPrimitiveAxis b ≠ 0 := by
  refine ⟨symE11 ℚ, ratAxisB, symE11_isJordanHalfAxis ℚ, isFrobeniusForm_trace ℚ,
    frobeniusRadical_traceFrobeniusForm ℚ, ratAxisB_isJordanHalfAxis, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [symE11, ratAxisB, rankOneSym]
  · norm_num [symE11, ratAxisB, rankOneSym]
  · norm_num [symE11, ratAxisB, rankOneSym]
  · norm_num [symE11, ratAxisB, rankOneSym]
  · norm_num [symE11, ratAxisB, rankOneSym]
  · rw [symE11_jordanZeroPart]
    intro h
    have h22 := congrArg SymMatrix3.a22 h
    norm_num [ratAxisB, rankOneSym] at h22
  · rw [symE11_jordanEtaPart]
    intro h
    have h12 := congrArg SymMatrix3.a12 h
    norm_num [ratAxisB, rankOneSym] at h12

/-- Critical-pairing intended-domain witness in `SymMatrix3 (ZMod 7)` with nondegenerate trace
Frobenius form, pairing $(a, b) = 2^{-1} \notin \{1, 4^{-1}\}$, and $b_0 \ne 0$, $b_{1/2} \ne 0$.
-/
theorem witness_half_pairing_zmod7 :
    ∃ (a b : SymMatrix3 (ZMod 7)) (ha : IsJordanHalfAxis (traceFrobeniusForm (ZMod 7)) a),
      IsFrobeniusForm (traceFrobeniusForm (ZMod 7)) ∧
      frobeniusRadical (traceFrobeniusForm (ZMod 7)) = ⊥ ∧
      IsJordanHalfAxis (traceFrobeniusForm (ZMod 7)) b ∧
      traceFrobeniusForm (ZMod 7) a b = 2⁻¹ ∧
      traceFrobeniusForm (ZMod 7) a b ≠ 1 ∧
      traceFrobeniusForm (ZMod 7) a b ≠ 4⁻¹ ∧
      jordanZeroPart ha.isPrimitiveAxis b ≠ 0 ∧
      jordanEtaPart ha.isPrimitiveAxis b ≠ 0 := by
  refine ⟨symE11 (ZMod 7), zmod7AxisB, symE11_isJordanHalfAxis (ZMod 7),
    isFrobeniusForm_trace (ZMod 7), frobeniusRadical_traceFrobeniusForm (ZMod 7),
    zmod7AxisB_isJordanHalfAxis, ?_, ?_, ?_, ?_, ?_⟩
  · rw [two_inv_zmod7]
    simp only [traceFrobeniusForm_apply, symE11, zmod7AxisB, rankOneSym]
    decide
  · simp only [traceFrobeniusForm_apply, symE11, zmod7AxisB, rankOneSym]
    decide
  · rw [four_inv_zmod7]
    simp only [traceFrobeniusForm_apply, symE11, zmod7AxisB, rankOneSym]
    decide
  · rw [symE11_jordanZeroPart]
    intro h
    have h22 := congrArg SymMatrix3.a22 h
    exact absurd h22 (by decide)
  · rw [symE11_jordanEtaPart]
    intro h
    have h12 := congrArg SymMatrix3.a12 h
    exact absurd h12 (by decide)

/-- Pairing-one intended-domain witness in `SymMatrix3 (ZMod 5)` with nondegenerate trace Frobenius
form, characteristic $5 \notin \{2, 3\}$, $(a, b) = 1$, and $b_0 \ne 0$, $b_{1/2} \ne 0$. -/
theorem witness_pairing_one_zmod5 :
    ∃ (a b : SymMatrix3 (ZMod 5)) (ha : IsJordanHalfAxis (traceFrobeniusForm (ZMod 5)) a),
      IsFrobeniusForm (traceFrobeniusForm (ZMod 5)) ∧
      frobeniusRadical (traceFrobeniusForm (ZMod 5)) = ⊥ ∧
      IsJordanHalfAxis (traceFrobeniusForm (ZMod 5)) b ∧
      traceFrobeniusForm (ZMod 5) a b = 1 ∧
      jordanZeroPart ha.isPrimitiveAxis b ≠ 0 ∧
      jordanEtaPart ha.isPrimitiveAxis b ≠ 0 ∧
      ringChar (ZMod 5) ≠ 3 ∧
      NeZero (3 : ZMod 5) := by
  refine ⟨symE11 (ZMod 5), zmod5AxisB, symE11_isJordanHalfAxis (ZMod 5),
    isFrobeniusForm_trace (ZMod 5), frobeniusRadical_traceFrobeniusForm (ZMod 5),
    zmod5AxisB_isJordanHalfAxis, ?_, ?_, ?_, ?_, inferInstance⟩
  · simp only [traceFrobeniusForm_apply, symE11, zmod5AxisB, rankOneSym]
    decide
  · rw [symE11_jordanZeroPart]
    intro h
    have h22 := congrArg SymMatrix3.a22 h
    exact absurd h22 (by decide)
  · rw [symE11_jordanEtaPart]
    intro h
    have h12 := congrArg SymMatrix3.a12 h
    exact absurd h12 (by decide)
  · rw [ZMod.ringChar_zmod_n]
    decide

/-- Pairing-one intended-domain witness in `DualAxisAlg K` over any field `K` of characteristic
$\ne 2$, exhibiting distinct axes $a = (1, 0)$ and $b = (1, 1)$ with $(a, b) = 1$, $b_0 = 0$, and
$b_{1/2} = (0, 1) \ne 0$. -/
theorem witness_pairing_one_zeroPart_eq_zero (K : Type*) [Field K] [NeZero (2 : K)] :
    ∃ (a b : DualAxisAlg K) (ha : IsJordanHalfAxis (dualFrobeniusForm K) a),
      IsFrobeniusForm (dualFrobeniusForm K) ∧
      IsJordanHalfAxis (dualFrobeniusForm K) b ∧
      b ≠ a ∧
      dualFrobeniusForm K a b = 1 ∧
      jordanZeroPart ha.isPrimitiveAxis b = 0 ∧
      jordanEtaPart ha.isPrimitiveAxis b = ⟨0, 1⟩ ∧
      jordanEtaPart ha.isPrimitiveAxis b ≠ 0 := by
  refine ⟨⟨1, 0⟩, ⟨1, 1⟩, dualAxis_isJordanHalfAxis K 0, isFrobeniusForm_dual K,
    dualAxis_isJordanHalfAxis K 1, ?_, by simp, dualAxis_e1_jordanZeroPart K ⟨1, 1⟩,
    dualAxis_e1_jordanEtaPart K ⟨1, 1⟩, ?_⟩
  · intro h
    exact one_ne_zero (congrArg DualAxisAlg.snd h)
  · rw [dualAxis_e1_jordanEtaPart]
    intro h
    exact one_ne_zero (congrArg DualAxisAlg.snd h)

/-! ### 5. Compiling counterexamples to literal unprojected compiled-source identities -/

/-- Counterexample in `SymMatrix3 ℚ` demonstrating why Lemma 2.3(1)–(2) require the standard
axial-algebra convention $c \ne 0$: the zero idempotent $c = 0$ satisfies $c^2 = c$,
$\mathrm{char}\,\mathbb{Q} \ne 3$, $P_0(0, 0) = 0$, and $Q_0(x) = 0$ for all $x$, whereas
$B(0, 0) = 0 \ne 1$. -/
theorem counterexample_lemma2_3_zero :
    ∃ c : SymMatrix3 ℚ,
      IsFrobeniusForm (traceFrobeniusForm ℚ) ∧
      frobeniusRadical (traceFrobeniusForm ℚ) = ⊥ ∧
      ringChar ℚ ≠ 3 ∧
      IsIdempotentElem c ∧
      polyP (traceFrobeniusForm ℚ) c c c = 0 ∧
      (∀ x : SymMatrix3 ℚ, polyQ (traceFrobeniusForm ℚ) c x = 0) ∧
      traceFrobeniusForm ℚ c c ≠ 1 := by
  refine ⟨0, isFrobeniusForm_trace ℚ, frobeniusRadical_traceFrobeniusForm ℚ, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ringChar.eq_zero]; decide
  · simp [IsIdempotentElem]
  · simp
  · intro x
    simp [polyQ_def]
  · simp

private lemma exists_rat_counterexample
    {P : (a b x₂ y₀ : SymMatrix3 ℚ) → IsJordanHalfAxis (traceFrobeniusForm ℚ) a → Prop}
    (hP : P (symE11 ℚ) ratAxisB (symE12 ℚ) (symE22 ℚ) (symE11_isJordanHalfAxis ℚ)) :
    ∃ (a b x₂ y₀ : SymMatrix3 ℚ) (ha : IsJordanHalfAxis (traceFrobeniusForm ℚ) a),
      IsJordanHalfAxis (traceFrobeniusForm ℚ) b ∧
      x₂ ∈ eigenspace ℚ a 2⁻¹ ∧
      y₀ ∈ eigenspace ℚ a 0 ∧
      P a b x₂ y₀ ha :=
  ⟨symE11 ℚ, ratAxisB, symE12 ℚ, symE22 ℚ, symE11_isJordanHalfAxis ℚ,
    ratAxisB_isJordanHalfAxis, symE12_mem_eigenspace_half ℚ, symE22_mem_eigenspace_zero ℚ, hP⟩

private lemma exists_zmod5_counterexample
    {P : (a b x₂ y₀ : SymMatrix3 (ZMod 5)) →
      IsJordanHalfAxis (traceFrobeniusForm (ZMod 5)) a → Prop}
    (hP : P (symE11 (ZMod 5)) zmod5AxisB (symE12 (ZMod 5)) (symE22 (ZMod 5))
      (symE11_isJordanHalfAxis (ZMod 5))) :
    ∃ (a b x₂ y₀ : SymMatrix3 (ZMod 5)) (ha : IsJordanHalfAxis (traceFrobeniusForm (ZMod 5)) a),
      IsJordanHalfAxis (traceFrobeniusForm (ZMod 5)) b ∧
      traceFrobeniusForm (ZMod 5) a b = 1 ∧
      ringChar (ZMod 5) ≠ 3 ∧
      x₂ ∈ eigenspace (ZMod 5) a 2⁻¹ ∧
      y₀ ∈ eigenspace (ZMod 5) a 0 ∧
      P a b x₂ y₀ ha :=
  ⟨symE11 (ZMod 5), zmod5AxisB, symE12 (ZMod 5), symE22 (ZMod 5),
    symE11_isJordanHalfAxis (ZMod 5), zmod5AxisB_isJordanHalfAxis,
    by simp only [traceFrobeniusForm_apply, symE11, zmod5AxisB, rankOneSym]; decide,
    by rw [ZMod.ringChar_zmod_n]; decide,
    symE12_mem_eigenspace_half (ZMod 5), symE22_mem_eigenspace_zero (ZMod 5), hP⟩

/-- Counterexample in `SymMatrix3 ℚ` disproving the literal unprojected identity in which the outer
$0$-projection `(_)_0` on $b_{1/2}(x_{1/2}(y_0 b_0))$ is omitted: the left-hand side lies in
$A_0(a)$ while the right-hand side has $a$-coordinate $96/625 \ne 0$. -/
theorem counterexample_prop120a_part1 :
    ∃ (a b x₂ y₀ : SymMatrix3 ℚ) (ha : IsJordanHalfAxis (traceFrobeniusForm ℚ) a),
      IsJordanHalfAxis (traceFrobeniusForm ℚ) b ∧
      x₂ ∈ eigenspace ℚ a 2⁻¹ ∧
      y₀ ∈ eigenspace ℚ a 0 ∧
      let b₀ := jordanZeroPart ha.isPrimitiveAxis b
      let b₂ := jordanEtaPart ha.isPrimitiveAxis b
      (2⁻¹ * (1 - traceFrobeniusForm ℚ a b)) •
          (jordanZeroPart ha.isPrimitiveAxis (b₂ * (x₂ * y₀)) +
            jordanZeroPart ha.isPrimitiveAxis ((b₂ * y₀) * x₂) - (b₂ * x₂) * y₀) ≠
        b₂ * (x₂ * (y₀ * b₀)) +
          jordanZeroPart ha.isPrimitiveAxis ((b₂ * (y₀ * b₀)) * x₂) - (b₂ * x₂) * (y₀ * b₀) :=
  exists_rat_counterexample <| by
    dsimp only
    simp only [symE11_jordanZeroPart, symE11_jordanEtaPart]
    intro h
    have h11 := congrArg SymMatrix3.a11 h
    norm_num [symE11, symE12, symE22, ratAxisB, rankOneSym] at h11

/-- Counterexample in `SymMatrix3 ℚ` (with $(a, b) = 9/25 \notin \{1/4, 1\}$) disproving the
literal unprojected identity in which `(_)_0` on $b_{1/2}((x_{1/2} b_0) y_0)$ is omitted: both the
projected left-hand side and the middle expression lie in $A_0(a)$, while the unprojected right-hand
side has $a$-coordinate $48/625 \ne 0$. -/
theorem counterexample_important_part3 :
    ∃ (a b x₂ y₀ : SymMatrix3 ℚ) (ha : IsJordanHalfAxis (traceFrobeniusForm ℚ) a),
      IsJordanHalfAxis (traceFrobeniusForm ℚ) b ∧
      traceFrobeniusForm ℚ a b ≠ 4⁻¹ ∧
      traceFrobeniusForm ℚ a b ≠ 1 ∧
      x₂ ∈ eigenspace ℚ a 2⁻¹ ∧
      y₀ ∈ eigenspace ℚ a 0 ∧
      let b₀ := jordanZeroPart ha.isPrimitiveAxis b
      let b₂ := jordanEtaPart ha.isPrimitiveAxis b
      jordanZeroPart ha.isPrimitiveAxis (b₂ * (x₂ * (y₀ * b₀))) ≠
          b₂ * ((x₂ * b₀) * y₀) + (4⁻¹ * traceFrobeniusForm ℚ b (x₂ * y₀)) • b₀ ∧
        -jordanZeroPart ha.isPrimitiveAxis ((b₂ * y₀) * (x₂ * b₀)) +
            (4⁻¹ * traceFrobeniusForm ℚ b x₂) • (y₀ * b₀) +
            (4⁻¹ * traceFrobeniusForm ℚ b (x₂ * y₀)) • b₀ ≠
          b₂ * ((x₂ * b₀) * y₀) + (4⁻¹ * traceFrobeniusForm ℚ b (x₂ * y₀)) • b₀ := by
  refine ⟨symE11 ℚ, ratAxisB, symE12 ℚ, symE22 ℚ, symE11_isJordanHalfAxis ℚ,
    ratAxisB_isJordanHalfAxis, by norm_num [symE11, ratAxisB, rankOneSym],
    by norm_num [symE11, ratAxisB, rankOneSym], symE12_mem_eigenspace_half ℚ,
    symE22_mem_eigenspace_zero ℚ, ?_⟩
  dsimp only
  simp only [symE11_jordanZeroPart, symE11_jordanEtaPart]
  constructor <;> intro h
  · have h11 := congrArg SymMatrix3.a11 h
    norm_num [symE11, symE12, symE22, ratAxisB, rankOneSym] at h11
  · have h11 := congrArg SymMatrix3.a11 h
    norm_num [symE11, symE12, symE22, ratAxisB, rankOneSym] at h11

/-- Counterexample in `SymMatrix3 ℚ` disproving the literal unprojected identity in which `(_)_0`
on $-4 b_{1/2}((x_{1/2} b_0) y_0)$ is omitted: the literal left-hand side has $a$-coordinate
$-192/625 \ne 0$. -/
theorem counterexample_cor120_part1 :
    ∃ (a b x₂ y₀ : SymMatrix3 ℚ) (ha : IsJordanHalfAxis (traceFrobeniusForm ℚ) a),
      IsJordanHalfAxis (traceFrobeniusForm ℚ) b ∧
      x₂ ∈ eigenspace ℚ a 2⁻¹ ∧
      y₀ ∈ eigenspace ℚ a 0 ∧
      let b₀ := jordanZeroPart ha.isPrimitiveAxis b
      let b₂ := jordanEtaPart ha.isPrimitiveAxis b
      (2 * traceFrobeniusForm ℚ a b - 1) •
          (jordanZeroPart ha.isPrimitiveAxis (b₂ * (x₂ * y₀)) - (b₂ * x₂) * y₀ +
            jordanZeroPart ha.isPrimitiveAxis ((b₂ * y₀) * x₂)) -
        (4 : ℚ) • (b₂ * ((x₂ * b₀) * y₀)) +
        (4 : ℚ) • jordanZeroPart ha.isPrimitiveAxis (b₂ * (x₂ * (y₀ * b₀))) -
        traceFrobeniusForm ℚ b (x₂ * y₀) • b₀ ≠ 0 :=
  exists_rat_counterexample <| by
    dsimp only
    simp only [symE11_jordanZeroPart, symE11_jordanEtaPart]
    intro h
    have h11 := congrArg SymMatrix3.a11 h
    norm_num [symE11, symE12, symE22, ratAxisB, rankOneSym] at h11

/-- Counterexample in `SymMatrix3 ℚ` disproving the literal unprojected identity in which `(_)_0`
on $2 (x_{1/2} b_0)(b_{1/2} y_0)$ is omitted: the literal left-hand side has $a$-coordinate
$96/625 \ne 0$. -/
theorem counterexample_prop120b_part1 :
    ∃ (a b x₂ y₀ : SymMatrix3 ℚ) (ha : IsJordanHalfAxis (traceFrobeniusForm ℚ) a),
      IsJordanHalfAxis (traceFrobeniusForm ℚ) b ∧
      x₂ ∈ eigenspace ℚ a 2⁻¹ ∧
      y₀ ∈ eigenspace ℚ a 0 ∧
      let b₀ := jordanZeroPart ha.isPrimitiveAxis b
      let b₂ := jordanEtaPart ha.isPrimitiveAxis b
      traceFrobeniusForm ℚ a b •
          (jordanZeroPart ha.isPrimitiveAxis (b₂ * (x₂ * y₀)) - (b₂ * x₂) * y₀ +
            jordanZeroPart ha.isPrimitiveAxis ((b₂ * y₀) * x₂)) +
        (2 : ℚ) • ((x₂ * b₀) * (b₂ * y₀)) -
        (2 : ℚ) • (((b₂ * y₀) * x₂) * b₀) +
        (2⁻¹ * traceFrobeniusForm ℚ b y₀) • jordanZeroPart ha.isPrimitiveAxis (b₂ * x₂) ≠ 0 :=
  exists_rat_counterexample <| by
    dsimp only
    simp only [symE11_jordanZeroPart, symE11_jordanEtaPart]
    intro h
    have h11 := congrArg SymMatrix3.a11 h
    norm_num [symE11, symE12, symE22, ratAxisB, rankOneSym] at h11

/-- Counterexample in `SymMatrix3 (ZMod 5)` (with $(a, b) = 1$ and $\mathrm{char}\, K = 5 \ne 3$)
disproving the literal unprojected identity $b_{1/2}(x_{1/2} y_0) + (b_{1/2} y_0) x_{1/2} -
(b_{1/2} x_{1/2}) y_0 = 0$: the literal left-hand side equals $a \ne 0$. -/
theorem counterexample_ab12_part2ii :
    ∃ (a b x₂ y₀ : SymMatrix3 (ZMod 5)) (ha : IsJordanHalfAxis (traceFrobeniusForm (ZMod 5)) a),
      IsJordanHalfAxis (traceFrobeniusForm (ZMod 5)) b ∧
      traceFrobeniusForm (ZMod 5) a b = 1 ∧
      ringChar (ZMod 5) ≠ 3 ∧
      x₂ ∈ eigenspace (ZMod 5) a 2⁻¹ ∧
      y₀ ∈ eigenspace (ZMod 5) a 0 ∧
      let b₂ := jordanEtaPart ha.isPrimitiveAxis b
      b₂ * (x₂ * y₀) + (b₂ * y₀) * x₂ - (b₂ * x₂) * y₀ ≠ 0 :=
  exists_zmod5_counterexample <| by
    dsimp only
    rw [symE11_jordanEtaPart]
    intro h
    have h11 := congrArg SymMatrix3.a11 h
    simp only [SymMatrix3.sub_a11, SymMatrix3.add_a11, SymMatrix3.mul_a11, SymMatrix3.mul_a12,
      SymMatrix3.mul_a13, SymMatrix3.zero_a11, symE12, symE22, zmod5AxisB, rankOneSym,
      two_inv_zmod5] at h11
    exact absurd h11 (by decide)

/-- Counterexample in `SymMatrix3 (ZMod 5)` (with $(a, b) = 1$ and $\mathrm{char}\, K = 5 \ne 3$)
disproving the literal unprojected identity $2 (b_{1/2} y_0)(x_{1/2} b_0) +
2 b_{1/2}((x_{1/2} b_0) y_0) - 2^{-1} (b, x_{1/2}) y_0 b_0 = 0$: the literal left-hand side equals
$a \ne 0$. -/
theorem counterexample_fact7_part4ii :
    ∃ (a b x₂ y₀ : SymMatrix3 (ZMod 5)) (ha : IsJordanHalfAxis (traceFrobeniusForm (ZMod 5)) a),
      IsJordanHalfAxis (traceFrobeniusForm (ZMod 5)) b ∧
      traceFrobeniusForm (ZMod 5) a b = 1 ∧
      ringChar (ZMod 5) ≠ 3 ∧
      x₂ ∈ eigenspace (ZMod 5) a 2⁻¹ ∧
      y₀ ∈ eigenspace (ZMod 5) a 0 ∧
      let b₀ := jordanZeroPart ha.isPrimitiveAxis b
      let b₂ := jordanEtaPart ha.isPrimitiveAxis b
      (2 : ZMod 5) • ((b₂ * y₀) * (x₂ * b₀)) +
        (2 : ZMod 5) • (b₂ * ((x₂ * b₀) * y₀)) -
        (2⁻¹ * traceFrobeniusForm (ZMod 5) b x₂) • (y₀ * b₀) ≠ 0 :=
  exists_zmod5_counterexample <| by
    dsimp only
    rw [symE11_jordanZeroPart, symE11_jordanEtaPart]
    intro h
    have h11 := congrArg SymMatrix3.a11 h
    simp only [SymMatrix3.sub_a11, SymMatrix3.add_a11, SymMatrix3.smul_a11, SymMatrix3.mul_a11,
      SymMatrix3.mul_a12, SymMatrix3.mul_a13, SymMatrix3.mul_a22, SymMatrix3.mul_a23,
      SymMatrix3.mul_a33, SymMatrix3.zero_a11, traceFrobeniusForm_apply,
      symE12, symE22, zmod5AxisB, rankOneSym, two_inv_zmod5] at h11
    exact absurd h11 (by decide)

/-! ### 6. Characteristic-$3$ counterexample and sharpness of $\mathrm{char}\, K \ne 3$ -/

local instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance instNeZeroTwoZModThree : NeZero (2 : ZMod 3) := ⟨by decide⟩

/-- A $6$-dimensional commutative nonassociative algebra over `ZMod 3` with basis
$(a, b_0, x, u, b_2, w)$, Frobenius form $B(p, q) = p_a q_a$, and primitive axes $a$ and
$b = a + b_0 + b_2$ of Jordan type $1/2$ satisfying $B(a, b) = 1 = 4^{-1}$ in `ZMod 3`. -/
@[ext]
structure CharThreeAlg where
  /-- Coordinate along the axis $a$. -/
  ca : ZMod 3
  /-- Coordinate along $b_0 \in A_0(a)$. -/
  cb0 : ZMod 3
  /-- Coordinate along $x \in A_0(a)$. -/
  cx : ZMod 3
  /-- Coordinate along $u \in A_0(a)$. -/
  cu : ZMod 3
  /-- Coordinate along $b_{1/2} \in A_{1/2}(a)$. -/
  cb2 : ZMod 3
  /-- Coordinate along $w \in A_{1/2}(a)$. -/
  cw : ZMod 3
  deriving DecidableEq

namespace CharThreeAlg

/-- Zero element in `CharThreeAlg`. -/
instance instZero : Zero CharThreeAlg := ⟨⟨0, 0, 0, 0, 0, 0⟩⟩

/-- Pointwise addition on `CharThreeAlg`. -/
instance instAdd : Add CharThreeAlg :=
  ⟨fun p q ↦ ⟨p.ca + q.ca, p.cb0 + q.cb0, p.cx + q.cx,
    p.cu + q.cu, p.cb2 + q.cb2, p.cw + q.cw⟩⟩

/-- Pointwise negation on `CharThreeAlg`. -/
instance instNeg : Neg CharThreeAlg :=
  ⟨fun p ↦ ⟨-p.ca, -p.cb0, -p.cx, -p.cu, -p.cb2, -p.cw⟩⟩

/-- Pointwise subtraction on `CharThreeAlg`. -/
instance instSub : Sub CharThreeAlg :=
  ⟨fun p q ↦ ⟨p.ca - q.ca, p.cb0 - q.cb0, p.cx - q.cx,
    p.cu - q.cu, p.cb2 - q.cb2, p.cw - q.cw⟩⟩

/-- Scalar multiplication on `CharThreeAlg` over `ZMod 3`. -/
instance instSMul : SMul (ZMod 3) CharThreeAlg :=
  ⟨fun r p ↦ ⟨r * p.ca, r * p.cb0, r * p.cx, r * p.cu, r * p.cb2, r * p.cw⟩⟩

@[simp, grind =] theorem zero_ca : (0 : CharThreeAlg).ca = 0 := by rfl
@[simp, grind =] theorem zero_cb0 : (0 : CharThreeAlg).cb0 = 0 := by rfl
@[simp, grind =] theorem zero_cx : (0 : CharThreeAlg).cx = 0 := by rfl
@[simp, grind =] theorem zero_cu : (0 : CharThreeAlg).cu = 0 := by rfl
@[simp, grind =] theorem zero_cb2 : (0 : CharThreeAlg).cb2 = 0 := by rfl
@[simp, grind =] theorem zero_cw : (0 : CharThreeAlg).cw = 0 := by rfl

@[simp, grind =] theorem add_ca (p q : CharThreeAlg) : (p + q).ca = p.ca + q.ca := by rfl
@[simp, grind =] theorem add_cb0 (p q : CharThreeAlg) : (p + q).cb0 = p.cb0 + q.cb0 := by rfl
@[simp, grind =] theorem add_cx (p q : CharThreeAlg) : (p + q).cx = p.cx + q.cx := by rfl
@[simp, grind =] theorem add_cu (p q : CharThreeAlg) : (p + q).cu = p.cu + q.cu := by rfl
@[simp, grind =] theorem add_cb2 (p q : CharThreeAlg) : (p + q).cb2 = p.cb2 + q.cb2 := by rfl
@[simp, grind =] theorem add_cw (p q : CharThreeAlg) : (p + q).cw = p.cw + q.cw := by rfl

@[simp, grind =] theorem neg_ca (p : CharThreeAlg) : (-p).ca = -p.ca := by rfl
@[simp, grind =] theorem neg_cb0 (p : CharThreeAlg) : (-p).cb0 = -p.cb0 := by rfl
@[simp, grind =] theorem neg_cx (p : CharThreeAlg) : (-p).cx = -p.cx := by rfl
@[simp, grind =] theorem neg_cu (p : CharThreeAlg) : (-p).cu = -p.cu := by rfl
@[simp, grind =] theorem neg_cb2 (p : CharThreeAlg) : (-p).cb2 = -p.cb2 := by rfl
@[simp, grind =] theorem neg_cw (p : CharThreeAlg) : (-p).cw = -p.cw := by rfl

@[simp, grind =] theorem sub_ca (p q : CharThreeAlg) : (p - q).ca = p.ca - q.ca := by rfl
@[simp, grind =] theorem sub_cb0 (p q : CharThreeAlg) : (p - q).cb0 = p.cb0 - q.cb0 := by rfl
@[simp, grind =] theorem sub_cx (p q : CharThreeAlg) : (p - q).cx = p.cx - q.cx := by rfl
@[simp, grind =] theorem sub_cu (p q : CharThreeAlg) : (p - q).cu = p.cu - q.cu := by rfl
@[simp, grind =] theorem sub_cb2 (p q : CharThreeAlg) : (p - q).cb2 = p.cb2 - q.cb2 := by rfl
@[simp, grind =] theorem sub_cw (p q : CharThreeAlg) : (p - q).cw = p.cw - q.cw := by rfl

@[simp, grind =] theorem smul_ca (r : ZMod 3) (p : CharThreeAlg) :
    (r • p).ca = r * p.ca := by rfl
@[simp, grind =] theorem smul_cb0 (r : ZMod 3) (p : CharThreeAlg) :
    (r • p).cb0 = r * p.cb0 := by rfl
@[simp, grind =] theorem smul_cx (r : ZMod 3) (p : CharThreeAlg) :
    (r • p).cx = r * p.cx := by rfl
@[simp, grind =] theorem smul_cu (r : ZMod 3) (p : CharThreeAlg) :
    (r • p).cu = r * p.cu := by rfl
@[simp, grind =] theorem smul_cb2 (r : ZMod 3) (p : CharThreeAlg) :
    (r • p).cb2 = r * p.cb2 := by rfl
@[simp, grind =] theorem smul_cw (r : ZMod 3) (p : CharThreeAlg) :
    (r • p).cw = r * p.cw := by rfl

/-- Additive commutative group structure on `CharThreeAlg`. -/
instance instAddCommGroup : AddCommGroup CharThreeAlg where
  add_assoc p q r := by ext <;> simp [add_assoc]
  zero_add p := by ext <;> simp
  add_zero p := by ext <;> simp
  add_comm p q := by ext <;> simp [add_comm]
  neg_add_cancel p := by ext <;> simp
  sub_eq_add_neg p q := by ext <;> simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- `ZMod 3`-module structure on `CharThreeAlg`. -/
instance instModule : Module (ZMod 3) CharThreeAlg where
  one_smul p := by ext <;> simp
  mul_smul r s p := by ext <;> simp [mul_assoc]
  smul_zero r := by ext <;> simp
  smul_add r p q := by ext <;> simp [mul_add]
  add_smul r s p := by ext <;> simp [add_mul]
  zero_smul p := by ext <;> simp

/-- Commutative nonassociative multiplication on `CharThreeAlg`. -/
instance instMul : Mul CharThreeAlg where
  mul p q :=
    { ca := p.ca * q.ca
      cb0 := p.cb2 * q.cb2
      cx := p.cx * q.cu + p.cu * q.cx + 2 * p.cw * q.cw
      cu := p.cb0 * q.cx + p.cx * q.cb0 + 2 * (p.cb2 * q.cw + p.cw * q.cb2) +
        p.cu * q.cu + 2 * p.cw * q.cw
      cb2 := 2 * (p.ca * q.cb2 + p.cb2 * q.ca)
      cw := 2 * (p.ca * q.cw + p.cw * q.ca) + (p.cb2 * q.cx + p.cx * q.cb2) +
        (p.cu * q.cw + p.cw * q.cu) + (p.cx * q.cw + p.cw * q.cx) }

@[simp, grind =] theorem mul_ca (p q : CharThreeAlg) : (p * q).ca = p.ca * q.ca := by rfl
@[simp, grind =] theorem mul_cb0 (p q : CharThreeAlg) : (p * q).cb0 = p.cb2 * q.cb2 := by rfl
@[simp, grind =] theorem mul_cx (p q : CharThreeAlg) :
    (p * q).cx = p.cx * q.cu + p.cu * q.cx + 2 * p.cw * q.cw := by rfl
@[simp, grind =] theorem mul_cu (p q : CharThreeAlg) :
    (p * q).cu = p.cb0 * q.cx + p.cx * q.cb0 + 2 * (p.cb2 * q.cw + p.cw * q.cb2) +
      p.cu * q.cu + 2 * p.cw * q.cw := by rfl
@[simp, grind =] theorem mul_cb2 (p q : CharThreeAlg) :
    (p * q).cb2 = 2 * (p.ca * q.cb2 + p.cb2 * q.ca) := by rfl
@[simp, grind =] theorem mul_cw (p q : CharThreeAlg) :
    (p * q).cw = 2 * (p.ca * q.cw + p.cw * q.ca) + (p.cb2 * q.cx + p.cx * q.cb2) +
      (p.cu * q.cw + p.cw * q.cu) + (p.cx * q.cw + p.cw * q.cx) := by rfl

/-- Commutative nonassociative ring structure on `CharThreeAlg`. -/
instance instNonUnitalNonAssocCommRing : NonUnitalNonAssocCommRing CharThreeAlg where
  left_distrib p q r := by
    ext <;> simp only [mul_ca, mul_cb0, mul_cx, mul_cu, mul_cb2, mul_cw,
      add_ca, add_cb0, add_cx, add_cu, add_cb2, add_cw] <;> ring
  right_distrib p q r := by
    ext <;> simp only [mul_ca, mul_cb0, mul_cx, mul_cu, mul_cb2, mul_cw,
      add_ca, add_cb0, add_cx, add_cu, add_cb2, add_cw] <;> ring
  zero_mul p := by ext <;> simp
  mul_zero p := by ext <;> simp
  mul_comm p q := by
    ext <;> simp only [mul_ca, mul_cb0, mul_cx, mul_cu, mul_cb2, mul_cw] <;> ring

/-- Scalar commutativity for `CharThreeAlg` over `ZMod 3`. -/
instance instSMulCommClass : SMulCommClass (ZMod 3) CharThreeAlg CharThreeAlg where
  smul_comm r p q := by
    ext <;> simp only [smul_eq_mul, mul_ca, mul_cb0, mul_cx, mul_cu, mul_cb2, mul_cw,
      smul_ca, smul_cb0, smul_cx, smul_cu, smul_cb2, smul_cw] <;> ring

/-- Scalar associativity for `CharThreeAlg` over `ZMod 3`. -/
instance instIsScalarTower : IsScalarTower (ZMod 3) CharThreeAlg CharThreeAlg where
  smul_assoc r p q := by
    ext <;> simp only [smul_eq_mul, mul_ca, mul_cb0, mul_cx, mul_cu, mul_cb2, mul_cw,
      smul_ca, smul_cb0, smul_cx, smul_cu, smul_cb2, smul_cw] <;> ring

/-- Standard basis vector indexed by `Fin 6` for `CharThreeAlg`. -/
def basisVec : Fin 6 → CharThreeAlg
  | 0 => ⟨1, 0, 0, 0, 0, 0⟩
  | 1 => ⟨0, 1, 0, 0, 0, 0⟩
  | 2 => ⟨0, 0, 1, 0, 0, 0⟩
  | 3 => ⟨0, 0, 0, 1, 0, 0⟩
  | 4 => ⟨0, 0, 0, 0, 1, 0⟩
  | 5 => ⟨0, 0, 0, 0, 0, 1⟩

/-- Coordinate expansion of any element of `CharThreeAlg` in `basisVec`. -/
theorem eq_sum_basisVec (p : CharThreeAlg) :
    p = p.ca • basisVec 0 + p.cb0 • basisVec 1 + p.cx • basisVec 2 +
      p.cu • basisVec 3 + p.cb2 • basisVec 4 + p.cw • basisVec 5 := by
  rcases p with ⟨ca, cb0, cx, cu, cb2, cw⟩
  ext <;> simp [basisVec]

end CharThreeAlg

/-- The Frobenius bilinear form $B(p, q) = p_a q_a$ on `CharThreeAlg`. -/
def charThreeFrobeniusForm : LinearMap.BilinForm (ZMod 3) CharThreeAlg :=
  LinearMap.mk₂ (ZMod 3)
    (fun p q ↦ p.ca * q.ca)
    (fun _ _ _ ↦ by simp only [CharThreeAlg.add_ca]; ring)
    (fun _ _ _ ↦ by simp only [CharThreeAlg.smul_ca, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [CharThreeAlg.add_ca]; ring)
    (fun _ _ _ ↦ by simp only [CharThreeAlg.smul_ca, smul_eq_mul]; ring)

@[simp, grind =] theorem charThreeFrobeniusForm_apply (p q : CharThreeAlg) :
    charThreeFrobeniusForm p q = p.ca * q.ca := by rfl

/-- `charThreeFrobeniusForm` is a Frobenius bilinear form on `CharThreeAlg`. -/
theorem isFrobeniusForm_charThree : IsFrobeniusForm charThreeFrobeniusForm :=
  isFrobeniusForm_iff.mpr ⟨⟨fun _ _ ↦ mul_comm _ _⟩, fun _ _ _ ↦ mul_assoc _ _ _⟩

/-- The first axis $a = (1, 0, 0, 0, 0, 0)$ in `CharThreeAlg`. -/
def charThreeAxisA : CharThreeAlg := ⟨1, 0, 0, 0, 0, 0⟩

/-- The second axis $b = (1, 1, 0, 0, 1, 0)$ in `CharThreeAlg`, satisfying $B(a, b) = 1$. -/
def charThreeAxisB : CharThreeAlg := ⟨1, 1, 0, 0, 1, 0⟩

private lemma polyP_eq_zero_of_basisVec (c : CharThreeAlg)
    (hbasis : ∀ i j : Fin 6,
      polyP charThreeFrobeniusForm c (CharThreeAlg.basisVec i) (CharThreeAlg.basisVec j) = 0)
    (p q : CharThreeAlg) :
    polyP charThreeFrobeniusForm c p q = 0 := by
  rw [CharThreeAlg.eq_sum_basisVec p, CharThreeAlg.eq_sum_basisVec q]
  simp only [polyP_add_left, polyP_add_right, polyP_smul_left, polyP_smul_right, hbasis,
    smul_zero, add_zero]

/-- `charThreeAxisA` is a primitive axis of Jordan type $1/2$ in `CharThreeAlg`. -/
theorem charThreeAxisA_isJordanHalfAxis :
    IsJordanHalfAxis charThreeFrobeniusForm charThreeAxisA := by
  have hidem : IsIdempotentElem charThreeAxisA := by
    change charThreeAxisA * charThreeAxisA = charThreeAxisA
    decide
  have hnorm : charThreeFrobeniusForm charThreeAxisA charThreeAxisA = 1 := by decide
  refine (isJordanHalfAxis_iff_forall_polyP_eq_zero isFrobeniusForm_charThree hidem hnorm).mpr ?_
  refine polyP_eq_zero_of_basisVec charThreeAxisA fun i j ↦ ?_
  rw [polyP_def]
  fin_cases i <;> fin_cases j <;> decide

/-- `charThreeAxisB` is a primitive axis of Jordan type $1/2$ in `CharThreeAlg`. -/
theorem charThreeAxisB_isJordanHalfAxis :
    IsJordanHalfAxis charThreeFrobeniusForm charThreeAxisB := by
  have hidem : IsIdempotentElem charThreeAxisB := by
    change charThreeAxisB * charThreeAxisB = charThreeAxisB
    decide
  have hnorm : charThreeFrobeniusForm charThreeAxisB charThreeAxisB = 1 := by decide
  refine (isJordanHalfAxis_iff_forall_polyP_eq_zero isFrobeniusForm_charThree hidem hnorm).mpr ?_
  refine polyP_eq_zero_of_basisVec charThreeAxisB fun i j ↦ ?_
  rw [polyP_def]
  fin_cases i <;> fin_cases j <;> decide

private lemma two_inv_zmod3 : (2⁻¹ : ZMod 3) = 2 :=
  inv_eq_of_mul_eq_one_right (by decide)

/-- Explicit coordinate formula for the $0$-Peirce component along `charThreeAxisA`. -/
theorem charThreeAxisA_jordanZeroPart (p : CharThreeAlg) :
    jordanZeroPart charThreeAxisA_isJordanHalfAxis.isPrimitiveAxis p =
      ⟨0, p.cb0, p.cx, p.cu, 0, 0⟩ := by
  rw [jordanZeroPart_eq isFrobeniusForm_charThree charThreeAxisA_isJordanHalfAxis p]
  have h12 : ∀ x : ZMod 3, x - 2 * x + x = 0 := by decide
  have h22 : ∀ x : ZMod 3, x - 2 * (2 * x) = 0 := by decide
  ext <;> simp only [CharThreeAlg.add_ca, CharThreeAlg.add_cb0, CharThreeAlg.add_cx,
    CharThreeAlg.add_cu, CharThreeAlg.add_cb2, CharThreeAlg.add_cw, CharThreeAlg.sub_ca,
    CharThreeAlg.sub_cb0, CharThreeAlg.sub_cx, CharThreeAlg.sub_cu, CharThreeAlg.sub_cb2,
    CharThreeAlg.sub_cw, CharThreeAlg.smul_ca, CharThreeAlg.smul_cb0, CharThreeAlg.smul_cx,
    CharThreeAlg.smul_cu, CharThreeAlg.smul_cb2, CharThreeAlg.smul_cw, CharThreeAlg.mul_ca,
    CharThreeAlg.mul_cb0, CharThreeAlg.mul_cx, CharThreeAlg.mul_cu, CharThreeAlg.mul_cb2,
    CharThreeAlg.mul_cw, charThreeFrobeniusForm_apply, charThreeAxisA, mul_zero, zero_mul,
    mul_one, one_mul, add_zero, sub_zero, h12, h22]

/-- Explicit coordinate formula for the $1/2$-Peirce component along `charThreeAxisA`. -/
theorem charThreeAxisA_jordanEtaPart (p : CharThreeAlg) :
    jordanEtaPart charThreeAxisA_isJordanHalfAxis.isPrimitiveAxis p =
      ⟨0, 0, 0, 0, p.cb2, p.cw⟩ := by
  rw [jordanEtaPart_eq isFrobeniusForm_charThree charThreeAxisA_isJordanHalfAxis p]
  have h22 : ∀ x : ZMod 3, 2 * (2 * x) = x := by decide
  ext <;> simp only [CharThreeAlg.sub_ca, CharThreeAlg.sub_cb0, CharThreeAlg.sub_cx,
    CharThreeAlg.sub_cu, CharThreeAlg.sub_cb2, CharThreeAlg.sub_cw, CharThreeAlg.smul_ca,
    CharThreeAlg.smul_cb0, CharThreeAlg.smul_cx, CharThreeAlg.smul_cu, CharThreeAlg.smul_cb2,
    CharThreeAlg.smul_cw, CharThreeAlg.mul_ca, CharThreeAlg.mul_cb0, CharThreeAlg.mul_cx,
    CharThreeAlg.mul_cu, CharThreeAlg.mul_cb2, CharThreeAlg.mul_cw,
    charThreeFrobeniusForm_apply, charThreeAxisA, mul_zero, zero_mul, mul_one, one_mul,
    add_zero, sub_zero, sub_self, h22]

/-- Counterexample in `CharThreeAlg` (over `ZMod 3`, with $B(a, b) = 1$) disproving the
characteristic-unrestricted statement of $4 ((b_{1/2} x_0)(b_{1/2} y_0))_0 = y_0 (x_0 b_0) +
x_0 (y_0 b_0) - (x_0 y_0) b_0$: at $x_0 = y_0 = (0, 0, 1, 0, 0, 0) \in A_0(a)$, the left-hand
side has $u$-coordinate $2$ whereas the right-hand side has $u$-coordinate $0$. -/
theorem counterexample_fact7_part3_char3 :
    ∃ (a b x₀ y₀ : CharThreeAlg) (ha : IsJordanHalfAxis charThreeFrobeniusForm a),
      IsFrobeniusForm charThreeFrobeniusForm ∧
      IsJordanHalfAxis charThreeFrobeniusForm b ∧
      charThreeFrobeniusForm a b = 1 ∧
      x₀ ∈ eigenspace (ZMod 3) a 0 ∧
      y₀ ∈ eigenspace (ZMod 3) a 0 ∧
      let b₀ := jordanZeroPart ha.isPrimitiveAxis b
      let b₂ := jordanEtaPart ha.isPrimitiveAxis b
      (4 : ZMod 3) • jordanZeroPart ha.isPrimitiveAxis ((b₂ * x₀) * (b₂ * y₀)) ≠
        y₀ * (x₀ * b₀) + x₀ * (y₀ * b₀) - (x₀ * y₀) * b₀ := by
  refine ⟨charThreeAxisA, charThreeAxisB, CharThreeAlg.basisVec 2, CharThreeAlg.basisVec 2,
    charThreeAxisA_isJordanHalfAxis, isFrobeniusForm_charThree, charThreeAxisB_isJordanHalfAxis,
    by decide, ?_, ?_, ?_⟩
  · rw [mem_eigenspace_iff]; decide
  · rw [mem_eigenspace_iff]; decide
  · dsimp only
    rw [charThreeAxisA_jordanZeroPart, charThreeAxisA_jordanEtaPart,
      charThreeAxisA_jordanZeroPart]
    decide

/-- Sharpness witness in `CharThreeAlg` (over `ZMod 3`, with $B(a, b) = 1 = 4^{-1}$) showing that
the hypothesis $\mathrm{char}\, K \ne 3$ cannot be dropped from the projected $A_{1/2} \times A_0$
pairing-one identity (nor $B(a, b) \ne 4^{-1}$ from the $A_0 \times A_0$ derivation-like identity):
at $x_{1/2} = w \in A_{1/2}(a)$ and $y_0 = x \in A_0(a)$, the projected left-hand side equals
$u \ne 0$, and $b_{1/2}(x^2) \ne (b_{1/2} x) x + (b_{1/2} x) x$. -/
theorem sharpness_char3_pairing_one :
    ∃ (a b x₂ y₀ : CharThreeAlg) (ha : IsJordanHalfAxis charThreeFrobeniusForm a),
      IsFrobeniusForm charThreeFrobeniusForm ∧
      IsJordanHalfAxis charThreeFrobeniusForm b ∧
      charThreeFrobeniusForm a b = 1 ∧
      x₂ ∈ eigenspace (ZMod 3) a 2⁻¹ ∧
      y₀ ∈ eigenspace (ZMod 3) a 0 ∧
      let b₂ := jordanEtaPart ha.isPrimitiveAxis b
      (jordanZeroPart ha.isPrimitiveAxis (b₂ * (x₂ * y₀)) +
          jordanZeroPart ha.isPrimitiveAxis ((b₂ * y₀) * x₂) - (b₂ * x₂) * y₀ ≠ 0) ∧
        (b₂ * (y₀ * y₀) ≠ (b₂ * y₀) * y₀ + (b₂ * y₀) * y₀) := by
  refine ⟨charThreeAxisA, charThreeAxisB, CharThreeAlg.basisVec 5, CharThreeAlg.basisVec 2,
    charThreeAxisA_isJordanHalfAxis, isFrobeniusForm_charThree, charThreeAxisB_isJordanHalfAxis,
    by decide, ?_, ?_, ?_⟩
  · rw [mem_eigenspace_iff, two_inv_zmod3]; decide
  · rw [mem_eigenspace_iff]; decide
  · dsimp only
    rw [charThreeAxisA_jordanEtaPart, charThreeAxisA_jordanZeroPart,
      charThreeAxisA_jordanZeroPart]
    decide

end Papers.arxiv_2506_11303
