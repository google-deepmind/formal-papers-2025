module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinlong Tang, Guoce Xin, "Meeting a
   Challenge raised by Ekhad and Zeilberger related to Stern's Triangle", arXiv:2506.13375,
   https://arxiv.org/abs/2506.13375. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.LaurentSeries
public import Papers.arxiv_2506_13375.SternTriangle

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Polynomial.Laurent.Coeff

/-!
# Rational Generating Function Reduction for Modified Stern Sums of Squares

This module formalizes the bivariate rational generating function reduction for the modified Stern
row sum of squares, expressing $\mathrm{CT}_x (B^{9986} \Psi_{14})_2$ as a folded linear
combination of bivariate constant terms of shifted powers of the rational generating series
$H(x, t) \in (\mathbb{Q}[x, x^{-1}])[\![t]\!]$, proved in Lean with standard axioms.

## Main declarations

* `Papers.«arxiv-2506.13375».ctXT`, `Papers.«arxiv-2506.13375».ctXT_eq_coeff_map_constTerm`:
  the $\mathbb{Q}$-linear bivariate constant-term operator
  $\mathrm{CT}_{x, t} : (\mathbb{Q}[x, x^{-1}])(\!(t)\!) \to \mathbb{Q}$ and commutativity of
  $\mathrm{CT}_x$ with $\mathrm{CT}_t$.
* `Papers.«arxiv-2506.13375».transferMatrixBQ`, `Papers.«arxiv-2506.13375».resolventMatrixB`,
  `Papers.«arxiv-2506.13375».unitShiftVec14`, `Papers.«arxiv-2506.13375».modSternGG14Q`:
  the $\mathbb{Q}$-cast $5 \times 5$ Laurent transfer matrix $B$, resolvent $I - B t$, shift
  monomial vector $(x^{-2 \cdot 2^{14}}, x^{-2^{14}}, 1, x^{2^{14}}, x^{2 \cdot 2^{14}})$, and
  symmetric modified Stern factor $G_{14}(x) G_{14}(x^{-1})$, together with geometric-series and
  scalar factorization identities.
* `Papers.«arxiv-2506.13375».denomHPoly`, `Papers.«arxiv-2506.13375».denomHSeries`,
  `Papers.«arxiv-2506.13375».det_resolventMatrixB_eq`, `Papers.«arxiv-2506.13375».seriesH`:
  the factored determinant of $I - B t$ and its formal power series inverse $H(x, t)$.
* `Papers.«arxiv-2506.13375».polyLInt`, `Papers.«arxiv-2506.13375».polyL`,
  `Papers.«arxiv-2506.13375».inv_resolventMatrixB_mulVec_unitShiftVec14_two`,
  `Papers.«arxiv-2506.13375».natDegree_polyLInt_le`,
  `Papers.«arxiv-2506.13375».coeff_zero_polyLInt`,
  `Papers.«arxiv-2506.13375».coeff_polyLInt_one_eq_zero_of_abs_gt`,
  `Papers.«arxiv-2506.13375».coeff_polyLInt_eq_zero_of_abs_gt`:
  the numerator polynomial $L(x, t)$ of degree at most $4$ in $t$, constant term $L_0(x) = 1$, and
  sharp Laurent support bounds $[-32769, 32769]$ at $t^1$ and $[-32771, 32771]$ at $t^1, \dots,
  t^4$.
* `Papers.«arxiv-2506.13375».constTerm_transferMatrixB_9986_eq_ctXT`,
  `Papers.«arxiv-2506.13375».coeffC`, `Papers.«arxiv-2506.13375».coeffC_eq_zero_of_gt`,
  `Papers.«arxiv-2506.13375».constTerm_transferMatrixB_9986_eq_expandedSum`:
  the bivariate constant-term representation and finite expansion with $x$-support in
  $[-65551, 65551]$.
* `Papers.«arxiv-2506.13375».hCoeff`, `Papers.«arxiv-2506.13375».invert_seriesH`,
  `Papers.«arxiv-2506.13375».invert_hCoeff`, `Papers.«arxiv-2506.13375».ctXT_T_neg`,
  `Papers.«arxiv-2506.13375».coeff_hCoeff_eq_zero_of_abs_gt`,
  `Papers.«arxiv-2506.13375».constTerm_hCoeff_mul_T_neg_eq_zero`,
  `Papers.«arxiv-2506.13375».constTerm_hCoeff_mul_T_neg_self`,
  `Papers.«arxiv-2506.13375».foldedCoeffA`,
  `Papers.«arxiv-2506.13375».constTerm_transferMatrixB_9986_eq_foldedSum`:
  Laurent-inversion symmetry $H(x^{-1}, t) = H(x, t)$, support $[-n, n]$ and boundary coefficient
  $n + 1$ of $h_n(x)$, and the folded reduction sum over $0 \le i \le 4$ and $-9986 + i \le j \le
  0$.

## Source correspondence

* Section 4.1 (`stern_s_triangle6.tex`, lines 376-450): `ctXT`, `ctXT_eq_coeff_map_constTerm`,
  `transferMatrixBQ`, `resolventMatrixB`, `unitShiftVec14`, `modSternGG14Q`,
  `coeff_inv_resolventMatrixB`, `inv_resolventMatrixB_mulVec_psiState14`, `denomHPoly`,
  `denomHSeries`, `det_resolventMatrixB_eq`, `seriesH`, `polyLInt`, `polyL`,
  `inv_resolventMatrixB_mulVec_unitShiftVec14_two`, `natDegree_polyLInt_le`,
  `coeff_zero_polyLInt`, `coeff_polyLInt_one_eq_zero_of_abs_gt`,
  `coeff_polyLInt_eq_zero_of_abs_gt`, `constTerm_transferMatrixB_9986_eq_ctXT`, `coeffC`,
  `coeffC_eq_zero_of_gt`, `constTerm_transferMatrixB_9986_eq_expandedSum`, `hCoeff`,
  `invert_seriesH`, `invert_hCoeff`, `ctXT_T_neg`, `coeff_hCoeff_eq_zero_of_abs_gt`,
  `constTerm_hCoeff_mul_T_neg_eq_zero`, `constTerm_hCoeff_mul_T_neg_self`, `foldedCoeffA`,
  `constTerm_transferMatrixB_9986_eq_foldedSum`.

-/

public section

namespace Papers.arxiv_2506_13375

open scoped Matrix

/-! ### Bivariate constant-term operator and matrix resolvent in $(\mathbb{Q}[x, x^{-1}])[\![t]\!]$
-/

/-- The $\mathbb{Q}$-linear bivariate constant-term operator
$\mathrm{CT}_{x, t} : (\mathbb{Q}[x, x^{-1}])(\!(t)\!) \to \mathbb{Q}$ extracting the $x^0$-term of
the $t^0$-coefficient. -/
noncomputable def ctXT : LaurentSeries (LaurentPolynomial ℚ) →ₗ[ℚ] ℚ where
  toFun F := constTerm ℚ (F.coeff 0)
  map_add' F₁ F₂ := by simp
  map_smul' q F := by simp

/-- Definitional unfolding of `ctXT`. -/
theorem ctXT_def :
    ⇑ctXT = fun F : LaurentSeries (LaurentPolynomial ℚ) ↦ constTerm ℚ (F.coeff 0) := by rfl

/-- Applying `ctXT` extracts `constTerm ℚ (F.coeff 0)`. -/
@[simp, grind =] theorem ctXT_apply (F : LaurentSeries (LaurentPolynomial ℚ)) :
    ctXT F = constTerm ℚ (F.coeff 0) := by rfl

/-- Commutativity of $\mathrm{CT}_x$ and $\mathrm{CT}_t$: taking $\mathrm{CT}_{x, t}$ agrees with
applying $\mathrm{CT}_x$ coefficientwise in $t$ first and then extracting the $t^0$-coefficient in
$\mathbb{Q}(\!(t)\!)$. -/
theorem ctXT_eq_coeff_map_constTerm (F : LaurentSeries (LaurentPolynomial ℚ)) :
    ctXT F = (F.map (constTerm ℚ)).coeff 0 := by rfl

/-- Rational-coefficient cast of the $5 \times 5$ Laurent transfer matrix $B$ into
$M_5(\mathbb{Q}[x, x^{-1}])$. -/
noncomputable def transferMatrixBQ : Matrix (Fin 5) (Fin 5) (LaurentPolynomial ℚ) :=
  transferMatrixB.map (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ))

/-- Definitional unfolding of `transferMatrixBQ`. -/
theorem transferMatrixBQ_def : transferMatrixBQ =
    transferMatrixB.map (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ)) := by rfl

/-- The $5 \times 5$ resolvent matrix $I - B t$ over $(\mathbb{Q}[x, x^{-1}])[\![t]\!]$. -/
noncomputable def resolventMatrixB :
    Matrix (Fin 5) (Fin 5) (PowerSeries (LaurentPolynomial ℚ)) :=
  1 - (PowerSeries.X : PowerSeries (LaurentPolynomial ℚ)) • transferMatrixBQ.map PowerSeries.C

/-- Definitional unfolding of `resolventMatrixB`. -/
theorem resolventMatrixB_def : resolventMatrixB =
    1 - (PowerSeries.X : PowerSeries (LaurentPolynomial ℚ)) •
      transferMatrixBQ.map PowerSeries.C := by rfl

/-- Five-component monomial shift vector
$(x^{-2 \cdot 2^{14}}, x^{-2^{14}}, 1, x^{2^{14}}, x^{2 \cdot 2^{14}})^{\mathsf{T}}$ in
$(\mathbb{Q}[x, x^{-1}])^5$. -/
noncomputable def unitShiftVec14 : Fin 5 → LaurentPolynomial ℚ :=
  fun i ↦ LaurentPolynomial.T (psiIdx i * (2 ^ 14 : ℤ))

/-- Definitional unfolding of `unitShiftVec14`. -/
theorem unitShiftVec14_def :
    unitShiftVec14 = fun i ↦ LaurentPolynomial.T (psiIdx i * (2 ^ 14 : ℤ)) := by rfl

/-- Evaluation of `unitShiftVec14` at index $i \in \mathrm{Fin}\, 5$. -/
@[simp, grind =] theorem unitShiftVec14_apply (i : Fin 5) :
    unitShiftVec14 i = LaurentPolynomial.T (psiIdx i * (2 ^ 14 : ℤ)) := by rfl

/-- Rational-coefficient cast of $G_{14}(x) G_{14}(x^{-1})$ in $\mathbb{Q}[x, x^{-1}]$. -/
noncomputable def modSternGG14Q : LaurentPolynomial ℚ :=
  AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ)
    (modSternLaurent 14 * LaurentPolynomial.invert (modSternLaurent 14))

/-- Definitional unfolding of `modSternGG14Q`. -/
theorem modSternGG14Q_def : modSternGG14Q =
    AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ)
      (modSternLaurent 14 * LaurentPolynomial.invert (modSternLaurent 14)) := by rfl

private lemma mapRingHom_intCast_T (k : ℤ) :
    AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) (LaurentPolynomial.T k) =
      LaurentPolynomial.T k := by
  ext m
  simp [AddMonoidAlgebra.coeff_mapRingHom]

private lemma mapRingHom_intCast_C (z : ℤ) :
    AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) (LaurentPolynomial.C z) =
      LaurentPolynomial.C (z : ℚ) := by
  ext m; simp

/-- Constant term in $t$ of $\det(I - B t)$ equals $1 \in \mathbb{Q}[x, x^{-1}]$. -/
@[simp, grind =] theorem constantCoeff_det_resolventMatrixB :
    PowerSeries.constantCoeff resolventMatrixB.det = 1 := by
  let φ : PowerSeries (LaurentPolynomial ℚ) →+* LaurentPolynomial ℚ := PowerSeries.constantCoeff
  change φ resolventMatrixB.det = 1
  rw [RingHom.map_det φ resolventMatrixB]
  suffices h : φ.mapMatrix resolventMatrixB = 1 by rw [h, Matrix.det_one]
  ext i j
  rw [resolventMatrixB_def, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, map_sub, map_mul]
  have hX : φ PowerSeries.X = 0 := PowerSeries.constantCoeff_X
  rw [hX, zero_mul, sub_zero]
  by_cases hij : i = j
  · subst hij; simp [φ]
  · simp [φ, Matrix.one_apply_ne hij]

/-- The determinant $\det(I - B t)$ is a unit in $(\mathbb{Q}[x, x^{-1}])[\![t]\!]$. -/
theorem isUnit_det_resolventMatrixB : IsUnit resolventMatrixB.det := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_det_resolventMatrixB]
  exact isUnit_one

/-- Entrywise geometric-series expansion of $(I - B t)^{-1}$: the $t^n$-coefficient of entry
$(i, j)$ equals $(B^n)_{i, j}$ for every $n \in \mathbb{N}$. -/
theorem coeff_inv_resolventMatrixB (n : ℕ) (i j : Fin 5) :
    PowerSeries.coeff n (resolventMatrixB⁻¹ i j) = (transferMatrixBQ ^ n) i j := by
  set S : Matrix (Fin 5) (Fin 5) (PowerSeries (LaurentPolynomial ℚ)) :=
    Matrix.of fun r c ↦ PowerSeries.mk fun m ↦ (transferMatrixBQ ^ m) r c
  suffices hinv : resolventMatrixB⁻¹ = S by rw [hinv]; simp [S]
  have hmul : resolventMatrixB * S = 1 := by
    ext r c m
    rw [resolventMatrixB_def, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, map_sub]
    have hsmul : (((PowerSeries.X : PowerSeries (LaurentPolynomial ℚ)) •
        transferMatrixBQ.map PowerSeries.C) * S) r c =
        ∑ k : Fin 5, (PowerSeries.X : PowerSeries (LaurentPolynomial ℚ)) *
          (PowerSeries.C (transferMatrixBQ r k) * S k c) := by
      simp [Matrix.mul_apply, mul_assoc]
    rw [hsmul, map_sum]
    cases m with
    | zero =>
      simp only [S, Matrix.of_apply, PowerSeries.coeff_mk, pow_zero,
        PowerSeries.coeff_zero_X_mul, Finset.sum_const_zero, sub_zero]
      by_cases hrc : r = c
      · subst hrc; simp
      · simp [Matrix.one_apply_ne hrc]
    | succ d =>
      simp only [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, S, Matrix.of_apply,
        PowerSeries.coeff_mk]
      have hstep : (transferMatrixBQ ^ (d + 1)) r c =
          ∑ k : Fin 5, transferMatrixBQ r k * (transferMatrixBQ ^ d) k c := by
        rw [pow_succ', Matrix.mul_apply]
      rw [hstep, sub_self]
      by_cases hrc : r = c
      · subst hrc; simp
      · simp [Matrix.one_apply_ne hrc]
  calc resolventMatrixB⁻¹
      = resolventMatrixB⁻¹ * (resolventMatrixB * S) := by rw [hmul, Matrix.mul_one]
    _ = (resolventMatrixB⁻¹ * resolventMatrixB) * S := (Matrix.mul_assoc _ _ _).symm
    _ = S := by rw [Matrix.nonsing_inv_mul _ isUnit_det_resolventMatrixB, Matrix.one_mul]

private lemma transferMatrixBQ_pow_apply (n : ℕ) (i j : Fin 5) :
    (transferMatrixBQ ^ n) i j =
      AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) ((transferMatrixB ^ n) i j) := by
  have hmat : transferMatrixBQ =
      (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ)).mapMatrix transferMatrixB := rfl
  rw [hmat, ← map_pow, RingHom.mapMatrix_apply, Matrix.map_apply]

/-- Vector generating-series expansion: the $t^n$-coefficient of $(I - B t)^{-1} \Psi_{14}$ at
component $i$ equals the $\mathbb{Q}$-cast of $(B^n \Psi_{14})_i$. -/
theorem coeff_inv_resolventMatrixB_mulVec_psiState14 (n : ℕ) (i : Fin 5) :
    PowerSeries.coeff n
      ((resolventMatrixB⁻¹ *ᵥ fun j ↦
        PowerSeries.C (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) (psiState 14 j))) i) =
      AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ)
        (((transferMatrixB ^ n) *ᵥ psiState 14) i) := by
  simp only [Matrix.mulVec, dotProduct, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm (resolventMatrixB⁻¹ i j), PowerSeries.coeff_C_mul, coeff_inv_resolventMatrixB,
    transferMatrixBQ_pow_apply, ← map_mul, mul_comm]

/-- Scalar factorization of $G_{14}(x) G_{14}(x^{-1})$ out of $(I - B t)^{-1} \Psi_{14}$. -/
theorem inv_resolventMatrixB_mulVec_psiState14 :
    (resolventMatrixB⁻¹ *ᵥ fun j ↦
      PowerSeries.C (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) (psiState 14 j))) =
    PowerSeries.C modSternGG14Q •
      (resolventMatrixB⁻¹ *ᵥ fun j ↦ PowerSeries.C (unitShiftVec14 j)) := by
  have hvec : (fun j : Fin 5 ↦
      PowerSeries.C (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) (psiState 14 j))) =
      PowerSeries.C modSternGG14Q • fun j ↦ PowerSeries.C (unitShiftVec14 j) := by
    ext j
    rw [Pi.smul_apply, smul_eq_mul, ← map_mul PowerSeries.C]
    congr 1
    rw [psiState_apply, modSternGG14Q_def, unitShiftVec14_apply, map_mul, mapRingHom_intCast_T,
      mul_comm]
  rw [hvec, Matrix.mulVec_smul]

/-! ### Explicit factorization of $\det(I - B t)$, $H(x, t)$, and $L(x, t)$ -/

private noncomputable def resolventPolyInt :
    Matrix (Fin 5) (Fin 5) (Polynomial (LaurentPolynomial ℤ)) :=
  1 - (Polynomial.X : Polynomial (LaurentPolynomial ℤ)) •
    transferMatrixB.map (Polynomial.C : LaurentPolynomial ℤ →+* Polynomial (LaurentPolynomial ℤ))

private lemma det_resolventPolyInt :
    resolventPolyInt.det =
      -(Polynomial.C (LaurentPolynomial.T (-1)) * Polynomial.X - 1) *
        (Polynomial.C (LaurentPolynomial.T 1) * Polynomial.X - 1) *
        ((Polynomial.X ^ 3 - 3 * Polynomial.X ^ 2 + Polynomial.X) *
            Polynomial.C (LaurentPolynomial.T 1) +
          (2 * Polynomial.X ^ 3 - 6 * Polynomial.X ^ 2 + 5 * Polynomial.X - 1) +
          (Polynomial.X ^ 3 - 3 * Polynomial.X ^ 2 + Polynomial.X) *
            Polynomial.C (LaurentPolynomial.T (-1))) := by
  set M := resolventPolyInt
  set x1 : Polynomial (LaurentPolynomial ℤ) := Polynomial.C (LaurentPolynomial.T 1)
  set xm1 : Polynomial (LaurentPolynomial ℤ) := Polynomial.C (LaurentPolynomial.T (-1))
  set t : Polynomial (LaurentPolynomial ℤ) := Polynomial.X
  have hxinv : x1 * xm1 = 1 := by
    dsimp [x1, xm1]
    rw [← Polynomial.C_mul, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero,
      Polynomial.C_1]
  have hM00 : M 0 0 = 1 - x1 * t := by
    simp only [M, resolventPolyInt, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply,
      Matrix.map_apply, transferMatrixB_zero, Matrix.cons_val_zero, smul_eq_mul, x1, t]; ring
  have hM0_ne : ∀ j : Fin 5, j ≠ 0 → M 0 j = 0 := by
    intro j hj; fin_cases j
    · exact absurd rfl hj
    all_goals simp [M, resolventPolyInt]
  rw [Matrix.det_succ_row_zero, Finset.sum_eq_single 0 _ (by simp)]
  swap
  · intro j _ hj; rw [hM0_ne j hj, mul_zero, zero_mul]
  set N := M.submatrix Fin.succ (0 : Fin 5).succAbove
  have hN3_ne : ∀ j : Fin 4, j ≠ 3 → N 3 j = 0 := by
    intro j hj; fin_cases j
    · simp [N, M, resolventPolyInt]
    · simp [N, M, resolventPolyInt]
    · simp [N, M, resolventPolyInt]
    · exact absurd rfl hj
  have hN33 : N 3 3 = 1 - xm1 * t := by
    simp only [N, M, resolventPolyInt, Matrix.submatrix_apply, Fin.zero_succAbove,
      show Fin.succ (3 : Fin 4) = 4 from rfl, Matrix.sub_apply, Matrix.one_apply_eq,
      Matrix.smul_apply, Matrix.map_apply, transferMatrixB_four, smul_eq_mul, xm1, t]
    norm_num
  have hdetN :
      N.det = (1 - xm1 * t) * (N.submatrix (3 : Fin 4).succAbove (3 : Fin 4).succAbove).det := by
    rw [Matrix.det_succ_row N 3, Finset.sum_eq_single 3 _ (by simp)]
    · rw [hN33]; norm_num
    · intro j _ hj; rw [hN3_ne j hj, mul_zero, zero_mul]
  set C := N.submatrix (3 : Fin 4).succAbove (3 : Fin 4).succAbove
  have hdetC : C.det =
      -((t ^ 3 - 3 * t ^ 2 + t) * x1 + (2 * t ^ 3 - 6 * t ^ 2 + 5 * t - 1) +
        (t ^ 3 - 3 * t ^ 2 + t) * xm1) := by
    rw [Matrix.det_fin_three]
    simp only [C, N, M, resolventPolyInt, Matrix.submatrix_apply, Fin.succAbove, Fin.lt_def,
      Fin.val_zero, show ((3 : Fin 4) : ℕ) = 3 from rfl, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.map_apply, smul_eq_mul]
    norm_num [Matrix.one_apply, transferMatrixB_one, transferMatrixB_two, transferMatrixB_three,
      map_add, map_one, map_zero, map_ofNat]
    calc _ = -((t ^ 3 - 3 * t ^ 2 + t) * x1 + (2 * t ^ 3 - 6 * t ^ 2 + 5 * t - 1) +
            (t ^ 3 - 3 * t ^ 2 + t) * xm1) +
            ((x1 + xm1 + 1) * t ^ 3 - t ^ 2) * (x1 * xm1 - 1) := by
          dsimp [x1, xm1, t]; ring
      _ = _ := by rw [hxinv]; ring
  simp only [Fin.val_zero, pow_zero, one_mul, hM00, hdetN]
  change (1 - x1 * t) * ((1 - xm1 * t) * C.det) = _
  rw [hdetC]; ring

/-- Factored denominator polynomial of $H(x, t)$ in $(\mathbb{Q}[x, x^{-1}])[t]$:
$-(x^{-1} t - 1)(x t - 1)\big((t^3 - 3 t^2 + t) x + (2 t^3 - 6 t^2 + 5 t - 1) +
(t^3 - 3 t^2 + t) x^{-1}\big)$. -/
noncomputable def denomHPoly : Polynomial (LaurentPolynomial ℚ) :=
  -(Polynomial.C (LaurentPolynomial.T (-1)) * Polynomial.X - 1) *
    (Polynomial.C (LaurentPolynomial.T 1) * Polynomial.X - 1) *
    ((Polynomial.X ^ 3 - 3 * Polynomial.X ^ 2 + Polynomial.X) *
        Polynomial.C (LaurentPolynomial.T 1) +
      (2 * Polynomial.X ^ 3 - 6 * Polynomial.X ^ 2 + 5 * Polynomial.X - 1) +
      (Polynomial.X ^ 3 - 3 * Polynomial.X ^ 2 + Polynomial.X) *
        Polynomial.C (LaurentPolynomial.T (-1)))

/-- Definitional unfolding of `denomHPoly`. -/
theorem denomHPoly_def : denomHPoly =
    -(Polynomial.C (LaurentPolynomial.T (-1)) * Polynomial.X - 1) *
      (Polynomial.C (LaurentPolynomial.T 1) * Polynomial.X - 1) *
      ((Polynomial.X ^ 3 - 3 * Polynomial.X ^ 2 + Polynomial.X) *
          Polynomial.C (LaurentPolynomial.T 1) +
        (2 * Polynomial.X ^ 3 - 6 * Polynomial.X ^ 2 + 5 * Polynomial.X - 1) +
        (Polynomial.X ^ 3 - 3 * Polynomial.X ^ 2 + Polynomial.X) *
          Polynomial.C (LaurentPolynomial.T (-1))) := by rfl

/-- Factored denominator series of $H(x, t)$ in $(\mathbb{Q}[x, x^{-1}])[\![t]\!]$. -/
noncomputable def denomHSeries : PowerSeries (LaurentPolynomial ℚ) :=
  -(PowerSeries.C (LaurentPolynomial.T (-1)) * PowerSeries.X - 1) *
    (PowerSeries.C (LaurentPolynomial.T 1) * PowerSeries.X - 1) *
    ((PowerSeries.X ^ 3 - 3 * PowerSeries.X ^ 2 + PowerSeries.X) *
        PowerSeries.C (LaurentPolynomial.T 1) +
      (2 * PowerSeries.X ^ 3 - 6 * PowerSeries.X ^ 2 + 5 * PowerSeries.X - 1) +
      (PowerSeries.X ^ 3 - 3 * PowerSeries.X ^ 2 + PowerSeries.X) *
        PowerSeries.C (LaurentPolynomial.T (-1)))

/-- Definitional unfolding of `denomHSeries`. -/
theorem denomHSeries_def : denomHSeries =
    -(PowerSeries.C (LaurentPolynomial.T (-1)) * PowerSeries.X - 1) *
      (PowerSeries.C (LaurentPolynomial.T 1) * PowerSeries.X - 1) *
      ((PowerSeries.X ^ 3 - 3 * PowerSeries.X ^ 2 + PowerSeries.X) *
          PowerSeries.C (LaurentPolynomial.T 1) +
        (2 * PowerSeries.X ^ 3 - 6 * PowerSeries.X ^ 2 + 5 * PowerSeries.X - 1) +
        (PowerSeries.X ^ 3 - 3 * PowerSeries.X ^ 2 + PowerSeries.X) *
          PowerSeries.C (LaurentPolynomial.T (-1))) := by rfl

/-- Coercing `denomHPoly` from $(\mathbb{Q}[x, x^{-1}])[t]$ to $(\mathbb{Q}[x, x^{-1}])[\![t]\!]$
yields `denomHSeries`. -/
theorem coe_denomHPoly : (denomHPoly : PowerSeries (LaurentPolynomial ℚ)) = denomHSeries := by
  rw [← Polynomial.coeToPowerSeries.ringHom_apply, denomHPoly_def, denomHSeries_def]
  simp only [map_mul, map_add, map_sub, map_neg, map_one, map_pow, map_ofNat,
    Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X]

private noncomputable def polyIntToSeriesQRingHom :
    Polynomial (LaurentPolynomial ℤ) →+* PowerSeries (LaurentPolynomial ℚ) :=
  (Polynomial.coeToPowerSeries.ringHom (R := LaurentPolynomial ℚ)).comp
    (Polynomial.mapRingHom (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ)))

private lemma polyIntToSeriesQRingHom_X :
    polyIntToSeriesQRingHom Polynomial.X = PowerSeries.X := by
  simp [polyIntToSeriesQRingHom]

private lemma polyIntToSeriesQRingHom_C (L : LaurentPolynomial ℤ) :
    polyIntToSeriesQRingHom (Polynomial.C L) =
      PowerSeries.C (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) L) := by
  simp [polyIntToSeriesQRingHom]

private lemma mapMatrix_resolventPolyInt :
    polyIntToSeriesQRingHom.mapMatrix resolventPolyInt = resolventMatrixB := by
  ext i j
  rw [resolventPolyInt, resolventMatrixB_def, transferMatrixBQ_def, RingHom.mapMatrix_apply]
  simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, map_sub, map_mul,
    polyIntToSeriesQRingHom_X, polyIntToSeriesQRingHom_C]
  by_cases hij : i = j
  · subst hij; simp
  · simp [Matrix.one_apply_ne hij]

/-- Exact factorization of $\det(I - B t)$ in $(\mathbb{Q}[x, x^{-1}])[\![t]\!]$ matching the
denominator of $H(x, t)$. -/
theorem det_resolventMatrixB_eq : resolventMatrixB.det = denomHSeries := by
  rw [← mapMatrix_resolventPolyInt, ← RingHom.map_det, det_resolventPolyInt, denomHSeries_def]
  simp only [map_mul, map_add, map_sub, map_neg, map_one, map_pow, map_ofNat,
    polyIntToSeriesQRingHom_X, polyIntToSeriesQRingHom_C, mapRingHom_intCast_T]

/-- Constant term in $t$ of `denomHSeries` equals $1$. -/
@[simp, grind =] theorem constantCoeff_denomHSeries :
    PowerSeries.constantCoeff denomHSeries = 1 := by
  rw [← det_resolventMatrixB_eq, constantCoeff_det_resolventMatrixB]

/-- The rational bivariate generating series $H(x, t) = \det(I - B t)^{-1}$ in
$(\mathbb{Q}[x, x^{-1}])[\![t]\!]$. -/
noncomputable def seriesH : PowerSeries (LaurentPolynomial ℚ) :=
  PowerSeries.invOfUnit denomHSeries 1

/-- Definitional unfolding of `seriesH`. -/
theorem seriesH_def : seriesH = PowerSeries.invOfUnit denomHSeries 1 := by rfl

/-- Right inverse identity `denomHSeries * seriesH = 1` in $(\mathbb{Q}[x, x^{-1}])[\![t]\!]$. -/
theorem denomHSeries_mul_seriesH : denomHSeries * seriesH = 1 :=
  PowerSeries.mul_invOfUnit denomHSeries 1 (by simp)

/-- Left inverse identity `seriesH * denomHSeries = 1` in $(\mathbb{Q}[x, x^{-1}])[\![t]\!]$. -/
theorem seriesH_mul_denomHSeries : seriesH * denomHSeries = 1 :=
  PowerSeries.invOfUnit_mul denomHSeries 1 (by simp)

/-- Constant term in $t$ of $H(x, t)$ equals $1 \in \mathbb{Q}[x, x^{-1}]$. -/
@[simp, grind =] theorem constantCoeff_seriesH : PowerSeries.constantCoeff seriesH = 1 := by
  simp [seriesH_def]

/-- `Ring.inverse` of `denomHSeries` agrees with `seriesH`. -/
theorem ringInverse_denomHSeries : Ring.inverse denomHSeries = seriesH := by
  have hu : IsUnit denomHSeries := by
    rw [← det_resolventMatrixB_eq]; exact isUnit_det_resolventMatrixB
  exact hu.mul_left_cancel ((Ring.mul_inverse_cancel _ hu).trans denomHSeries_mul_seriesH.symm)

/-- Adjugate inverse formula $(I - B t)^{-1} = H(x, t) \cdot \mathrm{adj}(I - B t)$ over
$(\mathbb{Q}[x, x^{-1}])[\![t]\!]$. -/
theorem inv_resolventMatrixB_eq_adjugate :
    resolventMatrixB⁻¹ = seriesH • resolventMatrixB.adjugate := by
  rw [Matrix.inv_def, det_resolventMatrixB_eq, ringInverse_denomHSeries]

/-- Integer-coefficient numerator polynomial $L(x, t) \in (\mathbb{Z}[x, x^{-1}])[t]$ defined as
the middle component (index `2`) of $\mathrm{adj}(I - B t)$ applied to the shift vector
$(x^{-2 \cdot 2^{14}}, x^{-2^{14}}, 1, x^{2^{14}}, x^{2 \cdot 2^{14}})^{\mathsf{T}}$. -/
noncomputable def polyLInt : Polynomial (LaurentPolynomial ℤ) :=
  (((1 : Matrix (Fin 5) (Fin 5) (Polynomial (LaurentPolynomial ℤ))) -
      (Polynomial.X : Polynomial (LaurentPolynomial ℤ)) •
        transferMatrixB.map
          (Polynomial.C : LaurentPolynomial ℤ →+* Polynomial (LaurentPolynomial ℤ))).adjugate *ᵥ
    fun j ↦ Polynomial.C (LaurentPolynomial.T (psiIdx j * (2 ^ 14 : ℤ)))) 2

/-- Definitional unfolding of `polyLInt`. -/
theorem polyLInt_def : polyLInt =
    (((1 : Matrix (Fin 5) (Fin 5) (Polynomial (LaurentPolynomial ℤ))) -
        (Polynomial.X : Polynomial (LaurentPolynomial ℤ)) •
          transferMatrixB.map
            (Polynomial.C : LaurentPolynomial ℤ →+* Polynomial (LaurentPolynomial ℤ))).adjugate *ᵥ
      fun j ↦ Polynomial.C (LaurentPolynomial.T (psiIdx j * (2 ^ 14 : ℤ)))) 2 := by rfl

/-- Rational-coefficient numerator polynomial $L(x, t) \in (\mathbb{Q}[x, x^{-1}])[t]$. -/
noncomputable def polyL : Polynomial (LaurentPolynomial ℚ) :=
  polyLInt.map (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ))

/-- Definitional unfolding of `polyL`. -/
theorem polyL_def : polyL =
    polyLInt.map (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ)) := by rfl

/-- Rational decomposition of the middle component of $(I - B t)^{-1}$ applied to the shift
vector: $\big((I - B t)^{-1} (x^{-2 \cdot 2^{14}}, \dots, x^{2 \cdot 2^{14}})^{\mathsf{T}}\big)_2 =
L(x, t) H(x, t)$. -/
theorem inv_resolventMatrixB_mulVec_unitShiftVec14_two :
    (resolventMatrixB⁻¹ *ᵥ fun j ↦ PowerSeries.C (unitShiftVec14 j)) 2 =
      (polyL : PowerSeries (LaurentPolynomial ℚ)) * seriesH := by
  have hadj : resolventMatrixB.adjugate = polyIntToSeriesQRingHom.mapMatrix
      resolventPolyInt.adjugate := by
    rw [RingHom.map_adjugate, mapMatrix_resolventPolyInt]
  have hpoly : (polyL : PowerSeries (LaurentPolynomial ℚ)) = polyIntToSeriesQRingHom polyLInt := by
    rw [polyL_def]; rfl
  rw [inv_resolventMatrixB_eq_adjugate, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
    mul_comm seriesH, hpoly, polyLInt_def]
  congr 1
  change (resolventMatrixB.adjugate *ᵥ fun j ↦ PowerSeries.C (unitShiftVec14 j)) 2 =
    polyIntToSeriesQRingHom
      ((resolventPolyInt.adjugate *ᵥ
        fun j ↦ Polynomial.C (LaurentPolynomial.T (psiIdx j * (2 ^ 14 : ℤ)))) 2)
  rw [hadj]
  simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, RingHom.mapMatrix_apply,
    Matrix.map_apply, polyIntToSeriesQRingHom_C, mapRingHom_intCast_T, unitShiftVec14_apply]

/-! #### Explicit cofactors of $I - B t$ and degree/support properties of $L(x, t)$ -/

private lemma det_fin_four {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) :
    A.det =
      A 0 0 * (A.submatrix Fin.succ (0 : Fin 4).succAbove).det -
        A 0 1 * (A.submatrix Fin.succ (1 : Fin 4).succAbove).det +
        A 0 2 * (A.submatrix Fin.succ (2 : Fin 4).succAbove).det -
        A 0 3 * (A.submatrix Fin.succ (3 : Fin 4).succAbove).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl]
  ring

private lemma poly_C_T_one_mul_neg_one :
    (Polynomial.C (LaurentPolynomial.T 1) : Polynomial (LaurentPolynomial ℤ)) *
      Polynomial.C (LaurentPolynomial.T (-1)) = 1 := by
  rw [← Polynomial.C_mul, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero,
    Polynomial.C_1]

private lemma adjugate_resolventPolyInt_two_zero :
    resolventPolyInt.adjugate 2 0 =
      (Polynomial.C (LaurentPolynomial.T (-1)) * Polynomial.X +
          (2 * Polynomial.C (LaurentPolynomial.T (-1)) + 2) * Polynomial.X ^ 2) *
        (1 - (Polynomial.C (LaurentPolynomial.T (-1)) + 1) * Polynomial.X) *
        (1 - Polynomial.C (LaurentPolynomial.T (-1)) * Polynomial.X) := by
  set x1 : Polynomial (LaurentPolynomial ℤ) := Polynomial.C (LaurentPolynomial.T 1)
  set xm1 : Polynomial (LaurentPolynomial ℤ) := Polynomial.C (LaurentPolynomial.T (-1))
  set t : Polynomial (LaurentPolynomial ℤ) := Polynomial.X
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix, det_fin_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove, Fin.lt_def,
    Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl,
    resolventPolyInt, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  norm_num [Matrix.one_apply, transferMatrixB_one, transferMatrixB_two, transferMatrixB_three,
    transferMatrixB_four, map_add, map_one, map_zero, map_ofNat]
  calc _ = (xm1 * t + (2 * xm1 + 2) * t ^ 2) * (1 - (xm1 + 1) * t) * (1 - xm1 * t) -
          t ^ 2 * (1 - (xm1 + 1) * t) * (1 - xm1 * t) * (x1 * xm1 - 1) := by
        dsimp [x1, xm1, t]; ring
    _ = _ := by rw [show x1 * xm1 = 1 from poly_C_T_one_mul_neg_one]; ring

private lemma adjugate_resolventPolyInt_two_one :
    resolventPolyInt.adjugate 2 1 =
      (Polynomial.C (LaurentPolynomial.T (-1)) + 1) * Polynomial.X *
        (1 - Polynomial.C (LaurentPolynomial.T 1) * Polynomial.X) *
        (1 - (Polynomial.C (LaurentPolynomial.T (-1)) + 1) * Polynomial.X) *
        (1 - Polynomial.C (LaurentPolynomial.T (-1)) * Polynomial.X) := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix, det_fin_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove, Fin.lt_def,
    Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl,
    resolventPolyInt, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  norm_num [Matrix.one_apply, transferMatrixB_zero, transferMatrixB_two, transferMatrixB_three,
    transferMatrixB_four, map_add, map_one, map_zero, map_ofNat]
  ring

private lemma adjugate_resolventPolyInt_two_two :
    resolventPolyInt.adjugate 2 2 =
      (1 - Polynomial.C (LaurentPolynomial.T 1) * Polynomial.X) *
        (1 - (Polynomial.C (LaurentPolynomial.T 1) + 1) * Polynomial.X) *
        (1 - (Polynomial.C (LaurentPolynomial.T (-1)) + 1) * Polynomial.X) *
        (1 - Polynomial.C (LaurentPolynomial.T (-1)) * Polynomial.X) := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix, det_fin_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove, Fin.lt_def,
    Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl,
    resolventPolyInt, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  norm_num [Matrix.one_apply, transferMatrixB_zero, transferMatrixB_one, transferMatrixB_three,
    transferMatrixB_four, map_add, map_one, map_zero, map_ofNat]
  ring

private lemma adjugate_resolventPolyInt_two_three :
    resolventPolyInt.adjugate 2 3 =
      (Polynomial.C (LaurentPolynomial.T 1) + 1) * Polynomial.X *
        (1 - Polynomial.C (LaurentPolynomial.T 1) * Polynomial.X) *
        (1 - (Polynomial.C (LaurentPolynomial.T 1) + 1) * Polynomial.X) *
        (1 - Polynomial.C (LaurentPolynomial.T (-1)) * Polynomial.X) := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix, det_fin_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove, Fin.lt_def,
    Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl,
    show ((3 : Fin 5) : ℕ) = 3 from rfl, resolventPolyInt, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.map_apply, smul_eq_mul]
  norm_num [Matrix.one_apply, transferMatrixB_zero, transferMatrixB_one, transferMatrixB_two,
    transferMatrixB_four, map_add, map_one, map_zero, map_ofNat]
  ring

private lemma adjugate_resolventPolyInt_two_four :
    resolventPolyInt.adjugate 2 4 =
      (Polynomial.C (LaurentPolynomial.T 1) * Polynomial.X +
          (2 * Polynomial.C (LaurentPolynomial.T 1) + 2) * Polynomial.X ^ 2) *
        (1 - (Polynomial.C (LaurentPolynomial.T 1) + 1) * Polynomial.X) *
        (1 - Polynomial.C (LaurentPolynomial.T 1) * Polynomial.X) := by
  set x1 : Polynomial (LaurentPolynomial ℤ) := Polynomial.C (LaurentPolynomial.T 1)
  set xm1 : Polynomial (LaurentPolynomial ℤ) := Polynomial.C (LaurentPolynomial.T (-1))
  set t : Polynomial (LaurentPolynomial ℤ) := Polynomial.X
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix, det_fin_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove, Fin.lt_def,
    Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl,
    show ((4 : Fin 5) : ℕ) = 4 from rfl, resolventPolyInt, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.map_apply, smul_eq_mul]
  norm_num [Matrix.one_apply, transferMatrixB_zero, transferMatrixB_one, transferMatrixB_two,
    transferMatrixB_three, map_add, map_one, map_zero, map_ofNat]
  calc _ = (x1 * t + (2 * x1 + 2) * t ^ 2) * (1 - (x1 + 1) * t) * (1 - x1 * t) -
          t ^ 2 * (1 - (x1 + 1) * t) * (1 - x1 * t) * (x1 * xm1 - 1) := by
        dsimp [x1, xm1, t]; ring
    _ = _ := by rw [show x1 * xm1 = 1 from poly_C_T_one_mul_neg_one]; ring

private lemma polyLInt_eq_sum_cofactors :
    polyLInt =
      resolventPolyInt.adjugate 2 0 * Polynomial.C (LaurentPolynomial.T (-32768)) +
        resolventPolyInt.adjugate 2 1 * Polynomial.C (LaurentPolynomial.T (-16384)) +
        resolventPolyInt.adjugate 2 2 +
        resolventPolyInt.adjugate 2 3 * Polynomial.C (LaurentPolynomial.T 16384) +
        resolventPolyInt.adjugate 2 4 * Polynomial.C (LaurentPolynomial.T 32768) := by
  rw [polyLInt_def]
  change (resolventPolyInt.adjugate *ᵥ
    fun j ↦ Polynomial.C (LaurentPolynomial.T (psiIdx j * (2 ^ 14 : ℤ)))) 2 = _
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five, psiIdx_zero, psiIdx_one, psiIdx_two,
    psiIdx_three, psiIdx_four]
  norm_num [LaurentPolynomial.T_zero]

private lemma natDegree_one_sub_C_mul_X_le (b : LaurentPolynomial ℤ) :
    (1 - Polynomial.C b * Polynomial.X).natDegree ≤ 1 := by
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
  exact (Polynomial.natDegree_C_mul_le b Polynomial.X).trans Polynomial.natDegree_X_le

private lemma natDegree_quad_factor_le (b c : LaurentPolynomial ℤ) :
    (Polynomial.C b * Polynomial.X + Polynomial.C c * Polynomial.X ^ 2).natDegree ≤ 2 := by
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · exact (Polynomial.natDegree_C_mul_le b Polynomial.X).trans
      (Polynomial.natDegree_X_le.trans (by omega))
  · exact (Polynomial.natDegree_C_mul_le c (Polynomial.X ^ 2)).trans
      (Polynomial.natDegree_X_pow_le 2)

private lemma natDegree_mul_four_le {R : Type*} [Semiring R] {p₁ p₂ p₃ p₄ : Polynomial R}
    (h₁ : p₁.natDegree ≤ 1) (h₂ : p₂.natDegree ≤ 1) (h₃ : p₃.natDegree ≤ 1)
    (h₄ : p₄.natDegree ≤ 1) : (p₁ * p₂ * p₃ * p₄).natDegree ≤ 4 := by
  refine Polynomial.natDegree_mul_le.trans ((add_le_add Polynomial.natDegree_mul_le h₄).trans ?_)
  exact (add_le_add (add_le_add Polynomial.natDegree_mul_le h₃) le_rfl).trans (by omega)

/-- The numerator polynomial $L(x, t) \in (\mathbb{Z}[x, x^{-1}])[t]$ has degree at most $4$ in
$t$. -/
theorem natDegree_polyLInt_le : polyLInt.natDegree ≤ 4 := by
  rw [polyLInt_eq_sum_cofactors]
  have hc1p : (Polynomial.C (LaurentPolynomial.T 1) : Polynomial (LaurentPolynomial ℤ)) + 1 =
      Polynomial.C (LaurentPolynomial.T 1 + 1) := by simp
  have hc1m : (Polynomial.C (LaurentPolynomial.T (-1)) : Polynomial (LaurentPolynomial ℤ)) + 1 =
      Polynomial.C (LaurentPolynomial.T (-1) + 1) := by simp
  have hc2p : 2 * (Polynomial.C (LaurentPolynomial.T 1) : Polynomial (LaurentPolynomial ℤ)) + 2 =
      Polynomial.C (2 * LaurentPolynomial.T 1 + 2) := by simp [map_ofNat]
  have hc2m :
      2 * (Polynomial.C (LaurentPolynomial.T (-1)) : Polynomial (LaurentPolynomial ℤ)) + 2 =
      Polynomial.C (2 * LaurentPolynomial.T (-1) + 2) := by simp [map_ofNat]
  have hd0 : (resolventPolyInt.adjugate 2 0 *
      Polynomial.C (LaurentPolynomial.T (-32768))).natDegree ≤ 4 := by
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [Polynomial.natDegree_C, add_zero, adjugate_resolventPolyInt_two_zero, hc1m, hc2m]
    refine Polynomial.natDegree_mul_le.trans ((add_le_add Polynomial.natDegree_mul_le
      (natDegree_one_sub_C_mul_X_le _)).trans ?_)
    have hq :=
      natDegree_quad_factor_le (LaurentPolynomial.T (-1)) (2 * LaurentPolynomial.T (-1) + 2)
    have hl := natDegree_one_sub_C_mul_X_le (LaurentPolynomial.T (-1) + 1)
    omega
  have hd1 : (resolventPolyInt.adjugate 2 1 *
      Polynomial.C (LaurentPolynomial.T (-16384))).natDegree ≤ 4 := by
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [Polynomial.natDegree_C, add_zero, adjugate_resolventPolyInt_two_one, hc1m]
    exact natDegree_mul_four_le
      ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le)
      (natDegree_one_sub_C_mul_X_le _) (natDegree_one_sub_C_mul_X_le _)
      (natDegree_one_sub_C_mul_X_le _)
  have hd2 : (resolventPolyInt.adjugate 2 2).natDegree ≤ 4 := by
    rw [adjugate_resolventPolyInt_two_two, hc1p, hc1m]
    exact natDegree_mul_four_le (natDegree_one_sub_C_mul_X_le _) (natDegree_one_sub_C_mul_X_le _)
      (natDegree_one_sub_C_mul_X_le _) (natDegree_one_sub_C_mul_X_le _)
  have hd3 : (resolventPolyInt.adjugate 2 3 *
      Polynomial.C (LaurentPolynomial.T 16384)).natDegree ≤ 4 := by
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [Polynomial.natDegree_C, add_zero, adjugate_resolventPolyInt_two_three, hc1p]
    exact natDegree_mul_four_le
      ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le)
      (natDegree_one_sub_C_mul_X_le _) (natDegree_one_sub_C_mul_X_le _)
      (natDegree_one_sub_C_mul_X_le _)
  have hd4 : (resolventPolyInt.adjugate 2 4 *
      Polynomial.C (LaurentPolynomial.T 32768)).natDegree ≤ 4 := by
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [Polynomial.natDegree_C, add_zero, adjugate_resolventPolyInt_two_four, hc1p, hc2p]
    refine Polynomial.natDegree_mul_le.trans ((add_le_add Polynomial.natDegree_mul_le
      (natDegree_one_sub_C_mul_X_le _)).trans ?_)
    have hq := natDegree_quad_factor_le (LaurentPolynomial.T 1) (2 * LaurentPolynomial.T 1 + 2)
    have hl := natDegree_one_sub_C_mul_X_le (LaurentPolynomial.T 1 + 1)
    omega
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ hd4)
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ hd3)
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ hd2)
  exact (Polynomial.natDegree_add_le _ _).trans (max_le hd0 hd1)

/-- The $\mathbb{Q}$-cast numerator polynomial $L(x, t) \in (\mathbb{Q}[x, x^{-1}])[t]$ has degree
at most $4$ in $t$. -/
theorem natDegree_polyL_le : polyL.natDegree ≤ 4 := by
  rw [polyL_def]
  exact Polynomial.natDegree_map_le.trans natDegree_polyLInt_le

/-- Constant coefficient $L_0(x) = 1$ in $\mathbb{Z}[x, x^{-1}]$. -/
@[simp, grind =] theorem coeff_zero_polyLInt : polyLInt.coeff 0 = 1 := by
  rw [polyLInt_eq_sum_cofactors, adjugate_resolventPolyInt_two_zero,
    adjugate_resolventPolyInt_two_one, adjugate_resolventPolyInt_two_two,
    adjugate_resolventPolyInt_two_three, adjugate_resolventPolyInt_two_four]
  simp [Polynomial.mul_coeff_zero]

/-- Constant coefficient $L_0(x) = 1$ in $\mathbb{Q}[x, x^{-1}]$. -/
@[simp, grind =] theorem coeff_zero_polyL : polyL.coeff 0 = 1 := by
  rw [polyL_def, Polynomial.coeff_map, coeff_zero_polyLInt, map_one]

private def SuppIn {R : Type*} [Semiring R] (a b : ℤ) (L : LaurentPolynomial R) : Prop :=
  ∀ k : ℤ, (k < a ∨ b < k) → L.coeff k = 0

private lemma SuppIn.mono {R : Type*} [Semiring R] {a₁ b₁ a₂ b₂ : ℤ} {L : LaurentPolynomial R}
    (h : SuppIn a₁ b₁ L) (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) : SuppIn a₂ b₂ L :=
  fun k hk ↦ h k (by omega)

private lemma SuppIn.zero {R : Type*} [Semiring R] (a b : ℤ) :
    SuppIn a b (0 : LaurentPolynomial R) := fun _ _ ↦ rfl

private lemma SuppIn.one {R : Type*} [Semiring R] : SuppIn 0 0 (1 : LaurentPolynomial R) :=
  fun k hk ↦ by simp [show k ≠ 0 by omega]

private lemma SuppIn.of_C {R : Type*} [Semiring R] (r : R) : SuppIn 0 0 (LaurentPolynomial.C r) :=
  fun k hk ↦ by simp [show k ≠ 0 by omega]

private lemma SuppIn.of_T {R : Type*} [Semiring R] (m : ℤ) :
    SuppIn m m (LaurentPolynomial.T m : LaurentPolynomial R) :=
  fun k hk ↦ by simp [show m ≠ k by omega]

private lemma SuppIn.add {R : Type*} [Semiring R] {a b : ℤ} {L₁ L₂ : LaurentPolynomial R}
    (h₁ : SuppIn a b L₁) (h₂ : SuppIn a b L₂) : SuppIn a b (L₁ + L₂) :=
  fun k hk ↦ by simp [h₁ k hk, h₂ k hk]

private lemma SuppIn.sub {R : Type*} [Ring R] {a b : ℤ} {L₁ L₂ : LaurentPolynomial R}
    (h₁ : SuppIn a b L₁) (h₂ : SuppIn a b L₂) : SuppIn a b (L₁ - L₂) :=
  fun k hk ↦ by simp [h₁ k hk, h₂ k hk]

private lemma SuppIn.sum {R ι : Type*} [Semiring R] {a b : ℤ} (s : Finset ι)
    (f : ι → LaurentPolynomial R) (hf : ∀ x ∈ s, SuppIn a b (f x)) :
    SuppIn a b (∑ x ∈ s, f x) := fun k hk ↦ by
  rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  exact Finset.sum_eq_zero fun x hx ↦ hf x hx k hk

private lemma SuppIn.mul {R : Type*} [Semiring R] {a₁ b₁ a₂ b₂ : ℤ}
    {L₁ L₂ : LaurentPolynomial R} (h₁ : SuppIn a₁ b₁ L₁) (h₂ : SuppIn a₂ b₂ L₂) :
    SuppIn (a₁ + a₂) (b₁ + b₂) (L₁ * L₂) := by
  intro k hk
  rw [AddMonoidAlgebra.coeff_mul]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  dsimp only
  by_cases hij : i + j = k
  · rw [ite_eq_left hij]
    by_cases hi : i < a₁ ∨ b₁ < i
    · rw [h₁ i hi, zero_mul]
    · rw [h₂ j (by omega), mul_zero]
  · exact ite_eq_right hij

private def PolySuppIn (a b : ℤ) (P : Polynomial (LaurentPolynomial ℤ)) : Prop :=
  ∀ n : ℕ, SuppIn a b (P.coeff n)

private lemma PolySuppIn.mono {a₁ b₁ a₂ b₂ : ℤ} {P : Polynomial (LaurentPolynomial ℤ)}
    (h : PolySuppIn a₁ b₁ P) (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) : PolySuppIn a₂ b₂ P :=
  fun n ↦ (h n).mono ha hb

private lemma PolySuppIn.one : PolySuppIn 0 0 1 := fun n ↦ by
  by_cases hn : n = 0
  · subst hn; simpa using SuppIn.one
  · simp [Polynomial.coeff_one, hn, SuppIn.zero]

private lemma PolySuppIn.X : PolySuppIn 0 0 Polynomial.X := fun n ↦ by
  by_cases hn : n = 1
  · subst hn; simpa using SuppIn.one
  · rw [Polynomial.coeff_X, ite_eq_right (Ne.symm hn)]; exact SuppIn.zero _ _

private lemma PolySuppIn.of_C {a b : ℤ} {L : LaurentPolynomial ℤ} (hL : SuppIn a b L) :
    PolySuppIn a b (Polynomial.C L) := fun n ↦ by
  by_cases hn : n = 0
  · subst hn; simpa using hL
  · simp [Polynomial.coeff_C, hn, SuppIn.zero]

private lemma PolySuppIn.add {a b : ℤ} {P₁ P₂ : Polynomial (LaurentPolynomial ℤ)}
    (h₁ : PolySuppIn a b P₁) (h₂ : PolySuppIn a b P₂) : PolySuppIn a b (P₁ + P₂) :=
  fun n ↦ by rw [Polynomial.coeff_add]; exact (h₁ n).add (h₂ n)

private lemma PolySuppIn.sub {a b : ℤ} {P₁ P₂ : Polynomial (LaurentPolynomial ℤ)}
    (h₁ : PolySuppIn a b P₁) (h₂ : PolySuppIn a b P₂) : PolySuppIn a b (P₁ - P₂) :=
  fun n ↦ by rw [Polynomial.coeff_sub]; exact (h₁ n).sub (h₂ n)

private lemma PolySuppIn.mul {a₁ b₁ a₂ b₂ : ℤ} {P₁ P₂ : Polynomial (LaurentPolynomial ℤ)}
    (h₁ : PolySuppIn a₁ b₁ P₁) (h₂ : PolySuppIn a₂ b₂ P₂) :
    PolySuppIn (a₁ + a₂) (b₁ + b₂) (P₁ * P₂) := fun n ↦ by
  rw [Polynomial.coeff_mul]; exact SuppIn.sum _ _ fun ij _ ↦ (h₁ ij.1).mul (h₂ ij.2)

private lemma poly_coeff_one_mul {R : Type*} [Semiring R] (p q : Polynomial R) :
    (p * q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 := by
  have hant : Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} := by decide
  rw [Polynomial.coeff_mul, hant]; simp

private lemma coeff_one_polyLInt_eq :
    polyLInt.coeff 1 =
      LaurentPolynomial.T (-32769) + LaurentPolynomial.T (-16385) + LaurentPolynomial.T (-16384) -
        LaurentPolynomial.T (-1) - LaurentPolynomial.T (-1) - 1 - 1 -
        LaurentPolynomial.T 1 - LaurentPolynomial.T 1 +
        LaurentPolynomial.T 16384 + LaurentPolynomial.T 16385 + LaurentPolynomial.T 32769 := by
  rw [polyLInt_eq_sum_cofactors, adjugate_resolventPolyInt_two_zero,
    adjugate_resolventPolyInt_two_one, adjugate_resolventPolyInt_two_two,
    adjugate_resolventPolyInt_two_three, adjugate_resolventPolyInt_two_four]
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, poly_coeff_one_mul,
    Polynomial.mul_coeff_zero, Polynomial.coeff_one, Polynomial.coeff_C, Polynomial.coeff_X,
    Polynomial.coeff_X_pow, Polynomial.coeff_ofNat_mul, mul_zero, add_zero, mul_one, ↓reduceIte,
    one_ne_zero, OfNat.zero_ne_ofNat, show (1 : ℕ) ≠ 2 by decide]
  set u : LaurentPolynomial ℤ := LaurentPolynomial.T 1
  set v : LaurentPolynomial ℤ := LaurentPolynomial.T (-1)
  set a14 : LaurentPolynomial ℤ := LaurentPolynomial.T 16384
  set m14 : LaurentPolynomial ℤ := LaurentPolynomial.T (-16384)
  set a15 : LaurentPolynomial ℤ := LaurentPolynomial.T 32768
  set m15 : LaurentPolynomial ℤ := LaurentPolynomial.T (-32768)
  have hm1 : v * m15 = LaurentPolynomial.T (-32769) := by
    dsimp [v, m15]; rw [← LaurentPolynomial.T_add]; norm_num
  have hm2 : v * m14 = LaurentPolynomial.T (-16385) := by
    dsimp [v, m14]; rw [← LaurentPolynomial.T_add]; norm_num
  have hp1 : u * a14 = LaurentPolynomial.T 16385 := by
    dsimp [u, a14]; rw [← LaurentPolynomial.T_add]; norm_num
  have hp2 : u * a15 = LaurentPolynomial.T 32769 := by
    dsimp [u, a15]; rw [← LaurentPolynomial.T_add]; norm_num
  calc _ = v * m15 + v * m14 + m14 - v - v - 1 - 1 - u - u + a14 + u * a14 + u * a15 := by
        dsimp [u, v, a14, m14, a15, m15]; ring
    _ = _ := by rw [hm1, hm2, hp1, hp2]

/-- Exact $x$-exponent support bound at $t^1$: all $x^k$-coefficients of $L_1(x)$ vanish for
$|k| > 32769$. -/
theorem coeff_polyLInt_one_eq_zero_of_abs_gt (k : ℤ) (hk : 32769 < |k|) :
    (polyLInt.coeff 1).coeff k = 0 := by
  have hk' : k < -32769 ∨ 32769 < k := by rcases lt_abs.mp hk with h | h <;> omega
  rw [coeff_one_polyLInt_eq]
  simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub, Finsupp.add_apply,
    Finsupp.sub_apply, LaurentPolynomial.coeff_one, LaurentPolynomial.T_apply]
  simp [show (-32769 : ℤ) ≠ k by omega, show (-16385 : ℤ) ≠ k by omega,
    show (-16384 : ℤ) ≠ k by omega, show (-1 : ℤ) ≠ k by omega, show k ≠ 0 by omega,
    show (1 : ℤ) ≠ k by omega, show (16384 : ℤ) ≠ k by omega, show (16385 : ℤ) ≠ k by omega,
    show (32769 : ℤ) ≠ k by omega]

/-- Sharpness witness at $t^1$: the boundary coefficient of $x^{32769}$ in $L_1(x)$ equals $1$. -/
theorem coeff_polyLInt_one_top : (polyLInt.coeff 1).coeff 32769 = 1 := by
  rw [coeff_one_polyLInt_eq]
  simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub, Finsupp.add_apply,
    Finsupp.sub_apply, LaurentPolynomial.coeff_one, LaurentPolynomial.T_apply]
  norm_num

private lemma polySuppIn_one_sub_X {a b : ℤ} {P : Polynomial (LaurentPolynomial ℤ)}
    (hP : PolySuppIn a b P) (ha : a ≤ 0) (hb : 0 ≤ b) :
    PolySuppIn a b (1 - P * Polynomial.X) :=
  (PolySuppIn.one.mono ha hb).sub ((hP.mul PolySuppIn.X).mono (by omega) (by omega))

private lemma polySuppIn_polyLInt : PolySuppIn (-32771) 32771 polyLInt := by
  have hx1 : PolySuppIn 1 1 (Polynomial.C (LaurentPolynomial.T 1)) :=
    PolySuppIn.of_C (SuppIn.of_T 1)
  have hxm1 : PolySuppIn (-1) (-1) (Polynomial.C (LaurentPolynomial.T (-1))) :=
    PolySuppIn.of_C (SuppIn.of_T (-1))
  have hx1p1 : PolySuppIn 0 1 (Polynomial.C (LaurentPolynomial.T 1) + 1) :=
    (hx1.mono (by omega) le_rfl).add (PolySuppIn.one.mono le_rfl (by omega))
  have hxm1p1 : PolySuppIn (-1) 0 (Polynomial.C (LaurentPolynomial.T (-1)) + 1) :=
    (hxm1.mono le_rfl (by omega)).add (PolySuppIn.one.mono (by omega) le_rfl)
  have hf_x1 := polySuppIn_one_sub_X (hx1.mono (by omega) le_rfl) le_rfl (by omega)
  have hf_xm1 := polySuppIn_one_sub_X (hxm1.mono le_rfl (by omega)) (by omega) le_rfl
  have hf_x1p1 := polySuppIn_one_sub_X hx1p1 le_rfl (by omega)
  have hf_xm1p1 := polySuppIn_one_sub_X hxm1p1 (by omega) le_rfl
  have h2 : PolySuppIn 0 0 (2 : Polynomial (LaurentPolynomial ℤ)) := by
    rw [show (2 : Polynomial (LaurentPolynomial ℤ)) = Polynomial.C (LaurentPolynomial.C 2) by
      simp [map_ofNat]]
    exact PolySuppIn.of_C (SuppIn.of_C 2)
  have hX2 : PolySuppIn 0 0 (Polynomial.X ^ 2) := by
    rw [sq]; exact (PolySuppIn.X.mul PolySuppIn.X).mono (by omega) (by omega)
  have h2m : PolySuppIn (-1) 0 (2 * Polynomial.C (LaurentPolynomial.T (-1)) + 2) :=
    ((h2.mul hxm1).mono (by omega) (by omega)).add (h2.mono (by omega) le_rfl)
  have h2p : PolySuppIn 0 1 (2 * Polynomial.C (LaurentPolynomial.T 1) + 2) :=
    ((h2.mul hx1).mono (by omega) (by omega)).add (h2.mono le_rfl (by omega))
  have hq_m : PolySuppIn (-1) 0
      (Polynomial.C (LaurentPolynomial.T (-1)) * Polynomial.X +
        (2 * Polynomial.C (LaurentPolynomial.T (-1)) + 2) * Polynomial.X ^ 2) :=
    ((hxm1.mul PolySuppIn.X).mono le_rfl (by omega)).add ((h2m.mul hX2).mono (by omega) (by omega))
  have hq_p : PolySuppIn 0 1
      (Polynomial.C (LaurentPolynomial.T 1) * Polynomial.X +
        (2 * Polynomial.C (LaurentPolynomial.T 1) + 2) * Polynomial.X ^ 2) :=
    ((hx1.mul PolySuppIn.X).mono (by omega) le_rfl).add ((h2p.mul hX2).mono (by omega) (by omega))
  have ht0 : PolySuppIn (-32771) 32771
      (resolventPolyInt.adjugate 2 0 * Polynomial.C (LaurentPolynomial.T (-32768))) := by
    rw [adjugate_resolventPolyInt_two_zero]
    exact (((hq_m.mul hf_xm1p1).mul hf_xm1).mul
      (PolySuppIn.of_C (SuppIn.of_T (-32768)))).mono (by omega) (by omega)
  have ht1 : PolySuppIn (-32771) 32771
      (resolventPolyInt.adjugate 2 1 * Polynomial.C (LaurentPolynomial.T (-16384))) := by
    rw [adjugate_resolventPolyInt_two_one]
    exact (((((hxm1p1.mul PolySuppIn.X).mul hf_x1).mul hf_xm1p1).mul hf_xm1).mul
      (PolySuppIn.of_C (SuppIn.of_T (-16384)))).mono (by omega) (by omega)
  have ht2 : PolySuppIn (-32771) 32771 (resolventPolyInt.adjugate 2 2) := by
    rw [adjugate_resolventPolyInt_two_two]
    exact (((hf_x1.mul hf_x1p1).mul hf_xm1p1).mul hf_xm1).mono (by omega) (by omega)
  have ht3 : PolySuppIn (-32771) 32771
      (resolventPolyInt.adjugate 2 3 * Polynomial.C (LaurentPolynomial.T 16384)) := by
    rw [adjugate_resolventPolyInt_two_three]
    exact (((((hx1p1.mul PolySuppIn.X).mul hf_x1).mul hf_x1p1).mul hf_xm1).mul
      (PolySuppIn.of_C (SuppIn.of_T 16384))).mono (by omega) (by omega)
  have ht4 : PolySuppIn (-32771) 32771
      (resolventPolyInt.adjugate 2 4 * Polynomial.C (LaurentPolynomial.T 32768)) := by
    rw [adjugate_resolventPolyInt_two_four]
    exact (((hq_p.mul hf_x1p1).mul hf_x1).mul
      (PolySuppIn.of_C (SuppIn.of_T 32768))).mono (by omega) (by omega)
  rw [polyLInt_eq_sum_cofactors]
  exact (((ht0.add ht1).add ht2).add ht3).add ht4

/-- Exact $x$-exponent support bound across $t^1, \dots, t^4$: for every $i \in \{1, 2, 3, 4\}$,
all $x^k$-coefficients of $L_i(x)$ vanish for $|k| > 32771$. -/
theorem coeff_polyLInt_eq_zero_of_abs_gt :
    ∀ i ∈ Finset.Icc 1 4, ∀ k : ℤ, 32771 < |k| → (polyLInt.coeff i).coeff k = 0 := by
  intro i _ k hk
  exact polySuppIn_polyLInt i k (by rcases lt_abs.mp hk with h | h <;> omega)

/-! ### Bivariate constant-term expansion, symmetry of $H(x, t)$, and folded reduction -/

/-- Bivariate constant-term representation of $\mathrm{CT}_x (B^{9986} \Psi_{14})_2$ over
$\mathbb{Q}$ in terms of $t^{-9986} H(x, t) L(x, t) G_{14}(x) G_{14}(x^{-1})$. -/
theorem constTerm_transferMatrixB_9986_eq_ctXT :
    (constTerm ℤ (((transferMatrixB ^ 9986) *ᵥ psiState 14) 2) : ℚ) =
      ctXT (HahnSeries.single (-9986 : ℤ) 1 *
        (seriesH : LaurentSeries (LaurentPolynomial ℚ)) *
        ((((polyL : PowerSeries (LaurentPolynomial ℚ)) * PowerSeries.C modSternGG14Q) :
          PowerSeries (LaurentPolynomial ℚ)) : LaurentSeries (LaurentPolynomial ℚ))) := by
  rw [mul_assoc, ← PowerSeries.coe_mul, ctXT_apply, HahnSeries.coeff_single_mul, one_mul]
  have hsub : (0 : ℤ) - (-9986 : ℤ) = ((9986 : ℕ) : ℤ) := by norm_num
  rw [hsub, LaurentSeries.coeff_coe_powerSeries]
  have hcomm : seriesH * ((polyL : PowerSeries (LaurentPolynomial ℚ)) *
      PowerSeries.C modSternGG14Q) =
      PowerSeries.C modSternGG14Q * ((polyL : PowerSeries (LaurentPolynomial ℚ)) * seriesH) := by
    ring
  rw [hcomm, ← inv_resolventMatrixB_mulVec_unitShiftVec14_two]
  have hpsi := congr_fun inv_resolventMatrixB_mulVec_psiState14 2
  rw [Pi.smul_apply, smul_eq_mul] at hpsi
  rw [← hpsi, coeff_inv_resolventMatrixB_mulVec_psiState14, constTerm_apply, constTerm_apply,
    AddMonoidAlgebra.coeff_mapRingHom, Int.coe_castRingHom]

/-- Integer coefficient $c_{k, m}$ of $t^k x^m$ in the product
$L(x, t) G_{14}(x) G_{14}(x^{-1}) \in (\mathbb{Z}[x, x^{-1}])[t]$. -/
noncomputable def coeffC (k : ℕ) (m : ℤ) : ℤ :=
  ((polyLInt *
    Polynomial.C (modSternLaurent 14 * LaurentPolynomial.invert (modSternLaurent 14))).coeff
      k).coeff m

/-- Definitional unfolding of `coeffC`. -/
theorem coeffC_def (k : ℕ) (m : ℤ) : coeffC k m =
    ((polyLInt *
      Polynomial.C (modSternLaurent 14 * LaurentPolynomial.invert (modSternLaurent 14))).coeff
        k).coeff m := by rfl

private lemma suppIn_modSternGG14 :
    SuppIn (-32780) 32780
      (modSternLaurent 14 * LaurentPolynomial.invert (modSternLaurent 14)) := by
  have hG : SuppIn 0 32780 (modSternLaurent 14) := by
    intro k hk
    rcases hk with hlt | hgt
    · exact coeff_modSternLaurent_eq_zero_of_lt_zero hlt
    · exact coeff_modSternLaurent_eq_zero_of_gt (by omega)
  have hGinv : SuppIn (-32780) 0 (LaurentPolynomial.invert (modSternLaurent 14)) := by
    intro k hk; rw [LaurentPolynomial.invert_apply]; exact hG (-k) (by omega)
  exact (hG.mul hGinv).mono (by omega) (by omega)

/-- Support bound on $c_{k, m}$: `coeffC k m = 0` whenever $k > 4$ or $|m| > 65551$
($32771 + (2^{15} - 2 + 14) = 65551$). -/
theorem coeffC_eq_zero_of_gt {k : ℕ} {m : ℤ} (h : k > 4 ∨ 65551 < |m|) : coeffC k m = 0 := by
  rw [coeffC_def]
  rcases h with hk | hm
  · have hdeg : (polyLInt *
        Polynomial.C
          (modSternLaurent 14 * LaurentPolynomial.invert (modSternLaurent 14))).natDegree ≤ 4 := by
      refine Polynomial.natDegree_mul_le.trans ?_
      rw [Polynomial.natDegree_C, add_zero]
      exact natDegree_polyLInt_le
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hk)]; rfl
  · have hsupp : PolySuppIn (-65551) 65551
        (polyLInt *
          Polynomial.C (modSternLaurent 14 * LaurentPolynomial.invert (modSternLaurent 14))) :=
      (polySuppIn_polyLInt.mul (PolySuppIn.of_C suppIn_modSternGG14)).mono (by omega) (by omega)
    exact hsupp k m (by rcases lt_abs.mp hm with hlt | hgt <;> omega)

private lemma laurent_eq_sum_Icc_of_suppIn {a b : ℤ} {L : LaurentPolynomial ℤ}
    (hL : SuppIn a b L) :
    L = ∑ m ∈ Finset.Icc a b, LaurentPolynomial.C (L.coeff m) * LaurentPolynomial.T m := by
  ext m
  simp_rw [← LaurentPolynomial.single_eq_C_mul_T]
  simp only [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single, Finset.sum_apply']
  by_cases hm : m ∈ Finset.Icc a b
  · rw [Finset.sum_eq_single m]
    · simp
    · intro n _ hnm; exact Finsupp.single_eq_of_ne' hnm
    · intro hm'; exact absurd hm hm'
  · rw [Finset.mem_Icc] at hm
    rw [hL m (by omega), Finset.sum_eq_zero]
    intro n hn; exact Finsupp.single_eq_of_ne' fun h ↦ hm (h ▸ Finset.mem_Icc.mp hn)

private noncomputable def polyIntToLaurentQRingHom :
    Polynomial (LaurentPolynomial ℤ) →+* LaurentSeries (LaurentPolynomial ℚ) :=
  (HahnSeries.ofPowerSeries ℤ (LaurentPolynomial ℚ)).comp polyIntToSeriesQRingHom

private lemma polyIntToSeriesQRingHom_eq_coe_map (P : Polynomial (LaurentPolynomial ℤ)) :
    polyIntToSeriesQRingHom P =
      ((P.map (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ)) :
        Polynomial (LaurentPolynomial ℚ)) : PowerSeries (LaurentPolynomial ℚ)) := rfl

private lemma coe_polyL_mul_modSternGG14Q :
    ((((polyL : PowerSeries (LaurentPolynomial ℚ)) * PowerSeries.C modSternGG14Q) :
      PowerSeries (LaurentPolynomial ℚ)) : LaurentSeries (LaurentPolynomial ℚ)) =
    polyIntToLaurentQRingHom
      (polyLInt *
        Polynomial.C (modSternLaurent 14 * LaurentPolynomial.invert (modSternLaurent 14))) := by
  rw [polyIntToLaurentQRingHom, RingHom.comp_apply]
  congr 1
  rw [map_mul, polyIntToSeriesQRingHom_C, ← modSternGG14Q_def,
    polyIntToSeriesQRingHom_eq_coe_map, ← polyL_def]

private lemma polyIntToLaurentQRingHom_monomial (c : ℤ) (k : ℕ) (m : ℤ) :
    polyIntToLaurentQRingHom
      (Polynomial.C (LaurentPolynomial.C c * LaurentPolynomial.T m) * Polynomial.X ^ k) =
      (c : ℚ) • HahnSeries.single (k : ℤ) (LaurentPolynomial.T m) := by
  rw [polyIntToLaurentQRingHom, RingHom.comp_apply, map_mul, map_pow, polyIntToSeriesQRingHom_X,
    polyIntToSeriesQRingHom_C, map_mul (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ)),
    mapRingHom_intCast_C, mapRingHom_intCast_T, map_mul, map_pow, HahnSeries.ofPowerSeries_C,
    HahnSeries.ofPowerSeries_X, HahnSeries.C_apply, HahnSeries.single_pow, nsmul_one, one_pow,
    HahnSeries.single_mul_single, zero_add, mul_one, ← LaurentPolynomial.smul_eq_C_mul]
  refine HahnSeries.ext (funext fun d ↦ ?_)
  rw [HahnSeries.coeff_smul]
  by_cases hdk : d = (k : ℤ)
  · subst hdk; rw [HahnSeries.coeff_single_same, HahnSeries.coeff_single_same]
  · rw [HahnSeries.coeff_single_of_ne hdk, HahnSeries.coeff_single_of_ne hdk, smul_zero]

private lemma ctXT_single_mul_monomial (s : ℤ) (F : LaurentSeries (LaurentPolynomial ℚ))
    (c : ℤ) (k : ℕ) (m : ℤ) :
    ctXT (HahnSeries.single s 1 * F *
      polyIntToLaurentQRingHom
        (Polynomial.C (LaurentPolynomial.C c * LaurentPolynomial.T m) * Polynomial.X ^ k)) =
      (c : ℚ) * ctXT (HahnSeries.single (s + (k : ℤ)) (LaurentPolynomial.T m) * F) := by
  rw [polyIntToLaurentQRingHom_monomial, mul_smul_comm, map_smul, smul_eq_mul]
  congr 2
  rw [mul_right_comm, HahnSeries.single_mul_single, one_mul]

private lemma poly_eq_sum_Icc_four_of_natDegree_le {P : Polynomial (LaurentPolynomial ℤ)}
    (hP : P.natDegree ≤ 4) :
    P = ∑ k ∈ Finset.Icc (0 : ℕ) 4, Polynomial.C (P.coeff k) * Polynomial.X ^ k := by
  have hIcc : Finset.Icc (0 : ℕ) 4 = Finset.range 5 := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_range]; omega
  rw [hIcc]; simp_rw [Polynomial.C_mul_X_pow_eq_monomial]
  exact Polynomial.as_sum_range' P 5 (Nat.lt_succ_of_le hP)

private lemma ctXT_polyIntToLaurent_of_bounds {a b : ℤ} (s : ℤ)
    (F : LaurentSeries (LaurentPolynomial ℚ)) (P : Polynomial (LaurentPolynomial ℤ))
    (hdeg : P.natDegree ≤ 4) (hsupp : ∀ k : ℕ, SuppIn a b (P.coeff k)) :
    ctXT (HahnSeries.single s 1 * F * polyIntToLaurentQRingHom P) =
      ∑ k ∈ Finset.Icc (0 : ℕ) 4, ∑ m ∈ Finset.Icc a b,
        (((P.coeff k).coeff m : ℤ) : ℚ) *
          ctXT (HahnSeries.single (s + (k : ℤ)) (LaurentPolynomial.T m) * F) := by
  nth_rw 1 [poly_eq_sum_Icc_four_of_natDegree_le hdeg]
  rw [map_sum polyIntToLaurentQRingHom, Finset.mul_sum, map_sum ctXT]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  nth_rw 1 [laurent_eq_sum_Icc_of_suppIn (hsupp k)]
  rw [map_sum Polynomial.C, Finset.sum_mul, map_sum polyIntToLaurentQRingHom, Finset.mul_sum,
    map_sum ctXT]
  exact Finset.sum_congr rfl fun m _ ↦ ctXT_single_mul_monomial s F ((P.coeff k).coeff m) k m

/-- Expanded finite double-sum representation of $\mathrm{CT}_x (B^{9986} \Psi_{14})_2$ over
$0 \le k \le 4$ and $-65551 \le m \le 65551$. -/
theorem constTerm_transferMatrixB_9986_eq_expandedSum :
    (constTerm ℤ (((transferMatrixB ^ 9986) *ᵥ psiState 14) 2) : ℚ) =
      ∑ k ∈ Finset.Icc (0 : ℕ) 4, ∑ m ∈ Finset.Icc (-65551 : ℤ) 65551,
        (coeffC k m : ℚ) *
          ctXT (HahnSeries.single (-9986 + (k : ℤ)) (LaurentPolynomial.T m) *
            (seriesH : LaurentSeries (LaurentPolynomial ℚ))) := by
  rw [constTerm_transferMatrixB_9986_eq_ctXT, coe_polyL_mul_modSternGG14Q]
  refine ctXT_polyIntToLaurent_of_bounds (-9986) _ _ ?_ fun k m hm ↦ ?_
  · exact Polynomial.natDegree_mul_le.trans
      (by rw [Polynomial.natDegree_C, add_zero]; exact natDegree_polyLInt_le)
  · exact coeffC_eq_zero_of_gt (Or.inr (by rcases hm with h | h <;> exact lt_abs.mpr (by omega)))

/-- The $n$-th Laurent-polynomial coefficient $h_n(x) = [t^n] H(x, t) \in \mathbb{Q}[x, x^{-1}]$.
-/
noncomputable def hCoeff (n : ℕ) : LaurentPolynomial ℚ := PowerSeries.coeff n seriesH

/-- Definitional unfolding of `hCoeff`. -/
theorem hCoeff_def (n : ℕ) : hCoeff n = PowerSeries.coeff n seriesH := by rfl

/-- Initial coefficient $h_0(x) = 1$. -/
@[simp, grind =] theorem hCoeff_zero : hCoeff 0 = 1 := by
  rw [hCoeff_def, PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_seriesH]

private lemma invert_denomHSeries :
    PowerSeries.map (LaurentPolynomial.invert (R := ℚ)).toRingHom denomHSeries = denomHSeries := by
  let invR : LaurentPolynomial ℚ →+* LaurentPolynomial ℚ :=
    (LaurentPolynomial.invert (R := ℚ)).toRingHom
  have hT1 : invR (LaurentPolynomial.T 1) = LaurentPolynomial.T (-1) :=
    LaurentPolynomial.invert_T 1
  have hTm1 : invR (LaurentPolynomial.T (-1)) = LaurentPolynomial.T 1 := by
    change LaurentPolynomial.invert (LaurentPolynomial.T (-1)) = _
    simp
  change PowerSeries.map invR denomHSeries = denomHSeries
  rw [denomHSeries_def]
  simp only [map_mul, map_add, map_sub, map_neg, map_one, map_pow, map_ofNat, PowerSeries.map_C,
    PowerSeries.map_X, hT1, hTm1]
  ring

/-- Laurent-inversion symmetry $H(x^{-1}, t) = H(x, t)$ in $(\mathbb{Q}[x, x^{-1}])[\![t]\!]$. -/
theorem invert_seriesH :
    PowerSeries.map (LaurentPolynomial.invert (R := ℚ)).toRingHom seriesH = seriesH := by
  have h1 : denomHSeries *
      PowerSeries.map (LaurentPolynomial.invert (R := ℚ)).toRingHom seriesH = 1 := by
    calc denomHSeries * PowerSeries.map (LaurentPolynomial.invert (R := ℚ)).toRingHom seriesH
        = PowerSeries.map (LaurentPolynomial.invert (R := ℚ)).toRingHom denomHSeries *
            PowerSeries.map (LaurentPolynomial.invert (R := ℚ)).toRingHom seriesH := by
          rw [invert_denomHSeries]
      _ = PowerSeries.map (LaurentPolynomial.invert (R := ℚ)).toRingHom
            (denomHSeries * seriesH) := (map_mul _ _ _).symm
      _ = 1 := by rw [denomHSeries_mul_seriesH, map_one]
  calc PowerSeries.map (LaurentPolynomial.invert (R := ℚ)).toRingHom seriesH
      = (seriesH * denomHSeries) *
          PowerSeries.map (LaurentPolynomial.invert (R := ℚ)).toRingHom seriesH := by
        rw [seriesH_mul_denomHSeries, one_mul]
    _ = seriesH *
          (denomHSeries *
            PowerSeries.map (LaurentPolynomial.invert (R := ℚ)).toRingHom seriesH) :=
        mul_assoc _ _ _
    _ = seriesH := by rw [h1, mul_one]

/-- Coefficientwise Laurent-inversion symmetry $h_n(x^{-1}) = h_n(x)$ for every $n \in \mathbb{N}$.
-/
theorem invert_hCoeff (n : ℕ) : LaurentPolynomial.invert (hCoeff n) = hCoeff n := by
  have h := congr_arg (PowerSeries.coeff n) invert_seriesH
  simpa [PowerSeries.coeff_map, hCoeff_def] using h

/-- Monomial sign symmetry $\mathrm{CT}_{x, t}[t^k x^m H(x, t)] =
\mathrm{CT}_{x, t}[t^k x^{-m} H(x, t)]$ for all $k, m \in \mathbb{Z}$. -/
theorem ctXT_T_neg (k m : ℤ) :
    ctXT (HahnSeries.single k (LaurentPolynomial.T m) *
      (seriesH : LaurentSeries (LaurentPolynomial ℚ))) =
    ctXT (HahnSeries.single k (LaurentPolynomial.T (-m)) *
      (seriesH : LaurentSeries (LaurentPolynomial ℚ))) := by
  simp only [ctXT_apply, HahnSeries.coeff_single_mul, zero_sub]
  have hinv_coeff : LaurentPolynomial.invert
      ((seriesH : LaurentSeries (LaurentPolynomial ℚ)).coeff (-k)) =
      ((seriesH : LaurentSeries (LaurentPolynomial ℚ)).coeff (-k)) := by
    rw [PowerSeries.coeff_coe]
    split_ifs with hk
    · simp
    · exact invert_hCoeff (-k).natAbs
  rw [← constTerm_invert (LaurentPolynomial.T m * _), map_mul, LaurentPolynomial.invert_T,
    hinv_coeff]

private noncomputable def cubicFactorQ : PowerSeries (LaurentPolynomial ℚ) :=
  1 - PowerSeries.C (LaurentPolynomial.T 1 + 5 + LaurentPolynomial.T (-1)) * PowerSeries.X +
    PowerSeries.C (3 * LaurentPolynomial.T 1 + 6 + 3 * LaurentPolynomial.T (-1)) *
      PowerSeries.X ^ 2 -
    PowerSeries.C (LaurentPolynomial.T 1 + 2 + LaurentPolynomial.T (-1)) * PowerSeries.X ^ 3

private lemma denomHSeries_eq_three_factors :
    denomHSeries =
      (1 - PowerSeries.C (LaurentPolynomial.T 1) * PowerSeries.X) *
        (1 - PowerSeries.C (LaurentPolynomial.T (-1)) * PowerSeries.X) * cubicFactorQ := by
  rw [denomHSeries_def, cubicFactorQ]
  simp only [map_add, map_mul, map_ofNat]
  ring

private noncomputable def geomSeriesT (s : ℤ) : PowerSeries (LaurentPolynomial ℚ) :=
  PowerSeries.mk fun n ↦ LaurentPolynomial.T ((n : ℤ) * s)

private lemma mul_geomSeriesT (s : ℤ) :
    (1 - PowerSeries.C (LaurentPolynomial.T s) * PowerSeries.X) * geomSeriesT s = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub]
  cases n with
  | zero =>
    rw [mul_comm (PowerSeries.C _) PowerSeries.X, mul_assoc, PowerSeries.coeff_zero_X_mul,
      sub_zero]
    simp [geomSeriesT, LaurentPolynomial.T_zero]
  | succ d =>
    rw [mul_comm (PowerSeries.C _) PowerSeries.X, mul_assoc, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_C_mul]
    simp only [geomSeriesT, PowerSeries.coeff_mk, ← LaurentPolynomial.T_add, PowerSeries.coeff_one,
      Nat.succ_ne_zero, ↓reduceIte]
    have hexp : ((d + 1 : ℕ) : ℤ) * s = s + (d : ℤ) * s := by push_cast; ring
    rw [hexp, sub_self]

private lemma cubicFactorQ_mul_seriesH :
    cubicFactorQ * seriesH = geomSeriesT 1 * geomSeriesT (-1) := by
  have hprod : ((1 - PowerSeries.C (LaurentPolynomial.T 1) * PowerSeries.X) *
      (1 - PowerSeries.C (LaurentPolynomial.T (-1)) * PowerSeries.X)) *
      (geomSeriesT 1 * geomSeriesT (-1)) = 1 := by
    calc ((1 - PowerSeries.C (LaurentPolynomial.T 1) * PowerSeries.X) *
            (1 - PowerSeries.C (LaurentPolynomial.T (-1)) * PowerSeries.X)) *
            (geomSeriesT 1 * geomSeriesT (-1))
        = ((1 - PowerSeries.C (LaurentPolynomial.T 1) * PowerSeries.X) * geomSeriesT 1) *
            ((1 - PowerSeries.C (LaurentPolynomial.T (-1)) * PowerSeries.X) * geomSeriesT (-1)) :=
          by ring
      _ = 1 := by rw [mul_geomSeriesT 1, mul_geomSeriesT (-1), one_mul]
  have hd := denomHSeries_mul_seriesH
  rw [denomHSeries_eq_three_factors] at hd
  calc cubicFactorQ * seriesH
      = (geomSeriesT 1 * geomSeriesT (-1)) *
          (((1 - PowerSeries.C (LaurentPolynomial.T 1) * PowerSeries.X) *
            (1 - PowerSeries.C (LaurentPolynomial.T (-1)) * PowerSeries.X)) *
            (cubicFactorQ * seriesH)) := by
        rw [← mul_assoc _ _ (cubicFactorQ * seriesH), mul_comm (geomSeriesT 1 * _), hprod, one_mul]
    _ = (geomSeriesT 1 * geomSeriesT (-1)) * 1 := by
        rw [← mul_assoc ((1 - _) * (1 - _)) cubicFactorQ seriesH, hd]
    _ = geomSeriesT 1 * geomSeriesT (-1) := mul_one _

private lemma coeff_geomProd_suppIn (n : ℕ) :
    SuppIn (-(n : ℤ)) (n : ℤ) (PowerSeries.coeff n (geomSeriesT 1 * geomSeriesT (-1))) := by
  intro m hm
  rw [PowerSeries.coeff_mul, AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  refine Finset.sum_eq_zero fun ab hab ↦ ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
  simp only [geomSeriesT, PowerSeries.coeff_mk, mul_one, mul_neg, ← LaurentPolynomial.T_add,
    LaurentPolynomial.T_apply]
  exact ite_eq_right (by omega)

private lemma coeff_geomProd_self (n : ℕ) :
    (PowerSeries.coeff n (geomSeriesT 1 * geomSeriesT (-1))).coeff (n : ℤ) = 1 := by
  rw [PowerSeries.coeff_mul, AddMonoidAlgebra.coeff_sum, Finset.sum_apply',
    Finset.sum_eq_single (n, 0)]
  · simp [geomSeriesT]
  · intro ab hab hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    have hexp : (ab.1 : ℤ) + -(ab.2 : ℤ) ≠ (n : ℤ) := by
      intro heq; apply hne; ext <;> omega
    simp only [geomSeriesT, PowerSeries.coeff_mk, mul_one, mul_neg, ← LaurentPolynomial.T_add,
      LaurentPolynomial.T_apply, hexp, ↓reduceIte]
  · intro hmem
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero n)) hmem

private lemma hCoeff_succ (d : ℕ) :
    hCoeff (d + 1) =
      PowerSeries.coeff (d + 1) (geomSeriesT 1 * geomSeriesT (-1)) +
        (LaurentPolynomial.T 1 + 5 + LaurentPolynomial.T (-1)) * hCoeff d -
        (if 1 ≤ d then
          (3 * LaurentPolynomial.T 1 + 6 + 3 * LaurentPolynomial.T (-1)) * hCoeff (d - 1) else 0) +
        (if 2 ≤ d then
          (LaurentPolynomial.T 1 + 2 + LaurentPolynomial.T (-1)) * hCoeff (d - 2) else 0) := by
  set c1 : LaurentPolynomial ℚ := LaurentPolynomial.T 1 + 5 + LaurentPolynomial.T (-1)
  set c2 : LaurentPolynomial ℚ := 3 * LaurentPolynomial.T 1 + 6 + 3 * LaurentPolynomial.T (-1)
  set c3 : LaurentPolynomial ℚ := LaurentPolynomial.T 1 + 2 + LaurentPolynomial.T (-1)
  have hrec := congr_arg (PowerSeries.coeff (d + 1)) cubicFactorQ_mul_seriesH
  have hexp : cubicFactorQ * seriesH =
      seriesH - PowerSeries.C c1 * (PowerSeries.X * seriesH) +
        PowerSeries.C c2 * (PowerSeries.X * (PowerSeries.X * seriesH)) -
        PowerSeries.C c3 * (PowerSeries.X * (PowerSeries.X * (PowerSeries.X * seriesH))) := by
    dsimp [cubicFactorQ, c1, c2, c3]; ring
  rw [hexp, map_sub, map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_succ_X_mul, ← hCoeff_def (d + 1), ← hCoeff_def d] at hrec
  have hx2 : PowerSeries.coeff d (PowerSeries.X * seriesH) =
      if 1 ≤ d then hCoeff (d - 1) else 0 := by
    cases d <;> simp [PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_succ_X_mul, hCoeff_def]
  have hx3 : PowerSeries.coeff d (PowerSeries.X * (PowerSeries.X * seriesH)) =
      if 2 ≤ d then hCoeff (d - 2) else 0 := by
    rcases d with _ | _ | e <;>
      simp [PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_succ_X_mul, hCoeff_def]
  rw [hx2, hx3] at hrec
  have hif2 : c2 * (if 1 ≤ d then hCoeff (d - 1) else 0) =
      if 1 ≤ d then c2 * hCoeff (d - 1) else 0 := by split_ifs <;> simp
  have hif3 : c3 * (if 2 ≤ d then hCoeff (d - 2) else 0) =
      if 2 ≤ d then c3 * hCoeff (d - 2) else 0 := by split_ifs <;> simp
  rw [hif2, hif3] at hrec
  change hCoeff (d + 1) =
    PowerSeries.coeff (d + 1) (geomSeriesT 1 * geomSeriesT (-1)) + c1 * hCoeff d -
      (if 1 ≤ d then c2 * hCoeff (d - 1) else 0) +
      (if 2 ≤ d then c3 * hCoeff (d - 2) else 0)
  calc hCoeff (d + 1)
      = ((hCoeff (d + 1) - c1 * hCoeff d +
            if 1 ≤ d then c2 * hCoeff (d - 1) else 0) -
          if 2 ≤ d then c3 * hCoeff (d - 2) else 0) +
          c1 * hCoeff d -
          (if 1 ≤ d then c2 * hCoeff (d - 1) else 0) +
          (if 2 ≤ d then c3 * hCoeff (d - 2) else 0) := by abel
    _ = _ := by rw [hrec]

private lemma suppIn_trinomial_q (a b c : ℚ) :
    SuppIn (-1) 1
      (LaurentPolynomial.C a * LaurentPolynomial.T 1 + LaurentPolynomial.C b +
        LaurentPolynomial.C c * LaurentPolynomial.T (-1)) :=
  ((((SuppIn.of_C a).mul (SuppIn.of_T 1)).mono (by omega) (by omega)).add
    ((SuppIn.of_C b).mono (by omega) (by omega))).add
    (((SuppIn.of_C c).mul (SuppIn.of_T (-1))).mono (by omega) (by omega))

private lemma suppIn_c1 :
    SuppIn (-1) 1 (LaurentPolynomial.T 1 + 5 + LaurentPolynomial.T (-1) : LaurentPolynomial ℚ) := by
  simpa [map_ofNat] using suppIn_trinomial_q 1 5 1

private lemma suppIn_c2 :
    SuppIn (-1) 1
      (3 * LaurentPolynomial.T 1 + 6 + 3 * LaurentPolynomial.T (-1) : LaurentPolynomial ℚ) := by
  simpa [map_ofNat] using suppIn_trinomial_q 3 6 3

private lemma suppIn_c3 :
    SuppIn (-1) 1 (LaurentPolynomial.T 1 + 2 + LaurentPolynomial.T (-1) : LaurentPolynomial ℚ) := by
  simpa [map_ofNat] using suppIn_trinomial_q 1 2 1

private lemma suppIn_hCoeff (n : ℕ) : SuppIn (-(n : ℤ)) (n : ℤ) (hCoeff n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simpa using SuppIn.one
    | succ d =>
      rw [hCoeff_succ d]
      have hs0 := coeff_geomProd_suppIn (d + 1)
      have hs1 : SuppIn (-((d + 1 : ℕ) : ℤ)) ((d + 1 : ℕ) : ℤ)
          ((LaurentPolynomial.T 1 + 5 + LaurentPolynomial.T (-1)) * hCoeff d) :=
        (suppIn_c1.mul (ih d (Nat.lt_succ_self d))).mono (by omega) (by omega)
      have hs2 : SuppIn (-((d + 1 : ℕ) : ℤ)) ((d + 1 : ℕ) : ℤ)
          (if 1 ≤ d then
            (3 * LaurentPolynomial.T 1 + 6 + 3 * LaurentPolynomial.T (-1)) * hCoeff (d - 1)
          else 0) := by
        split_ifs with h1
        · exact (suppIn_c2.mul (ih (d - 1) (by omega))).mono (by omega) (by omega)
        · exact SuppIn.zero _ _
      have hs3 : SuppIn (-((d + 1 : ℕ) : ℤ)) ((d + 1 : ℕ) : ℤ)
          (if 2 ≤ d then
            (LaurentPolynomial.T 1 + 2 + LaurentPolynomial.T (-1)) * hCoeff (d - 2)
          else 0) := by
        split_ifs with h2
        · exact (suppIn_c3.mul (ih (d - 2) (by omega))).mono (by omega) (by omega)
        · exact SuppIn.zero _ _
      exact ((hs0.add hs1).sub hs2).add hs3

/-- Support bound on $h_n(x)$: all $x^m$-coefficients of $h_n(x)$ vanish for $|m| > n$. -/
theorem coeff_hCoeff_eq_zero_of_abs_gt {n : ℕ} {m : ℤ} (hm : (n : ℤ) < |m|) :
    (hCoeff n).coeff m = 0 :=
  suppIn_hCoeff n m (by rcases lt_abs.mp hm with h | h <;> omega)

/-- Vanishing of $\mathrm{CT}_x [h_n(x) x^{-m}]$ whenever $m > n$. -/
theorem constTerm_hCoeff_mul_T_neg_eq_zero {n : ℕ} {m : ℤ} (hm : (n : ℤ) < m) :
    constTerm ℚ (hCoeff n * LaurentPolynomial.T (-m)) = 0 := by
  rw [constTerm_apply, mul_comm, LaurentPolynomial.coeff_T_mul, zero_sub, neg_neg]
  exact coeff_hCoeff_eq_zero_of_abs_gt (lt_of_lt_of_le hm (le_abs_self m))

/-- Top coefficient $[x^n] h_n(x) = n + 1$ for every $n \in \mathbb{N}$. -/
theorem coeff_hCoeff_self (n : ℕ) : (hCoeff n).coeff (n : ℤ) = (n : ℚ) + 1 := by
  induction n with
  | zero => simp
  | succ d ih =>
    have hz2 : (if 1 ≤ d then
        (3 * LaurentPolynomial.T 1 + 6 + 3 * LaurentPolynomial.T (-1)) * hCoeff (d - 1)
        else 0).coeff ((d + 1 : ℕ) : ℤ) = 0 := by
      split_ifs with h1
      · exact (suppIn_c2.mul (suppIn_hCoeff (d - 1))) ((d + 1 : ℕ) : ℤ) (by omega)
      · rfl
    have hz3 : (if 2 ≤ d then
        (LaurentPolynomial.T 1 + 2 + LaurentPolynomial.T (-1)) * hCoeff (d - 2)
        else 0).coeff ((d + 1 : ℕ) : ℤ) = 0 := by
      split_ifs with h2
      · exact (suppIn_c3.mul (suppIn_hCoeff (d - 2))) ((d + 1 : ℕ) : ℤ) (by omega)
      · rfl
    have hz1 : ((LaurentPolynomial.T 1 + 5 + LaurentPolynomial.T (-1)) *
        hCoeff d).coeff ((d + 1 : ℕ) : ℤ) = (d : ℚ) + 1 := by
      rw [show (LaurentPolynomial.T 1 + 5 + LaurentPolynomial.T (-1)) * hCoeff d =
          LaurentPolynomial.T 1 * hCoeff d + LaurentPolynomial.C 5 * hCoeff d +
            LaurentPolynomial.T (-1) * hCoeff d by simp [map_ofNat]; ring]
      simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, LaurentPolynomial.coeff_T_mul,
        LaurentPolynomial.coeff_C_mul]
      have hsub1 : ((d + 1 : ℕ) : ℤ) - 1 = (d : ℤ) := by omega
      rw [hsub1, ih, suppIn_hCoeff d ((d + 1 : ℕ) : ℤ) (by omega),
        suppIn_hCoeff d (((d + 1 : ℕ) : ℤ) - (-1)) (by omega)]
      ring
    rw [hCoeff_succ d]
    simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub, Finsupp.add_apply,
      Finsupp.sub_apply]
    rw [coeff_geomProd_self (d + 1), hz1, hz2, hz3]
    push_cast; ring

/-- Exact boundary constant-term evaluation $\mathrm{CT}_x [h_n(x) x^{-n}] = n + 1$ for every
$n \in \mathbb{N}$. -/
theorem constTerm_hCoeff_mul_T_neg_self (n : ℕ) :
    constTerm ℚ (hCoeff n * LaurentPolynomial.T (-(n : ℤ))) = (n : ℚ) + 1 := by
  rw [constTerm_apply, mul_comm, LaurentPolynomial.coeff_T_mul, zero_sub, neg_neg,
    coeff_hCoeff_self]

/-- Symmetry-folded integer coefficient $a_{i, j}$ combining $c_{i, j}$ and $c_{i, -j}$ on
$j < 0$ and retaining $c_{i, 0}$ at $j = 0$. -/
noncomputable def foldedCoeffA (i : ℕ) (j : ℤ) : ℤ :=
  if j = 0 then coeffC i 0 else if j < 0 then coeffC i j + coeffC i (-j) else 0

/-- Definitional unfolding of `foldedCoeffA`. -/
theorem foldedCoeffA_def (i : ℕ) (j : ℤ) : foldedCoeffA i j =
    if j = 0 then coeffC i 0 else if j < 0 then coeffC i j + coeffC i (-j) else 0 := by rfl

/-- Folded reduction formula expressing $\mathrm{CT}_x (B^{9986} \Psi_{14})_2$ as a sum of at most
$5 \times 9987$ subproblems over $0 \le i \le 4$ and $-9986 + i \le j \le 0$. -/
theorem constTerm_transferMatrixB_9986_eq_foldedSum :
    (constTerm ℤ (((transferMatrixB ^ 9986) *ᵥ psiState 14) 2) : ℚ) =
      ∑ i ∈ Finset.Icc (0 : ℕ) 4, ∑ j ∈ Finset.Icc (-9986 + (i : ℤ)) 0,
        (foldedCoeffA i j : ℚ) *
          ctXT (HahnSeries.single (-9986 + (i : ℤ)) (LaurentPolynomial.T j) *
            (seriesH : LaurentSeries (LaurentPolynomial ℚ))) := by
  rw [constTerm_transferMatrixB_9986_eq_expandedSum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  set F : ℤ → ℚ := fun m ↦
    ctXT (HahnSeries.single (-9986 + (i : ℤ)) (LaurentPolynomial.T m) *
      (seriesH : LaurentSeries (LaurentPolynomial ℚ)))
  have hsymm : ∀ m : ℤ, F (-m) = F m := fun m ↦ (ctXT_T_neg (-9986 + (i : ℤ)) m).symm
  have hpart1 : Finset.Icc (-65551 : ℤ) 65551 =
      Finset.Icc (-65551 : ℤ) 0 ∪ Finset.Icc 1 65551 := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj1 : Disjoint (Finset.Icc (-65551 : ℤ) 0) (Finset.Icc 1 65551) := by
    rw [Finset.disjoint_left]; intro m hm1 hm2
    simp only [Finset.mem_Icc] at hm1 hm2; omega
  have hpart2 : Finset.Icc (-65551 : ℤ) 0 = Finset.Icc (-65551 : ℤ) (-1) ∪ {0} := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega
  have hdisj2 : Disjoint (Finset.Icc (-65551 : ℤ) (-1)) ({0} : Finset ℤ) := by
    rw [Finset.disjoint_singleton_right, Finset.mem_Icc]; omega
  have hpos_eq : ∑ m ∈ Finset.Icc (1 : ℤ) 65551, (coeffC i m : ℚ) * F m =
      ∑ j ∈ Finset.Icc (-65551 : ℤ) (-1), (coeffC i (-j) : ℚ) * F j := by
    refine Finset.sum_bij (fun m _ ↦ -m) (fun m hm ↦ ?_) (fun a _ b _ h ↦ neg_inj.mp h)
      (fun j hj ↦ ⟨-j, ?_, neg_neg j⟩) (fun m _ ↦ ?_)
    · rw [Finset.mem_Icc] at hm ⊢; omega
    · rw [Finset.mem_Icc] at hj ⊢; omega
    · rw [neg_neg, hsymm m]
  have hfold_full : ∑ m ∈ Finset.Icc (-65551 : ℤ) 65551, (coeffC i m : ℚ) * F m =
      ∑ j ∈ Finset.Icc (-65551 : ℤ) 0, (foldedCoeffA i j : ℚ) * F j := by
    rw [hpart1, Finset.sum_union hdisj1, hpos_eq, hpart2, Finset.sum_union hdisj2,
      Finset.sum_union hdisj2, Finset.sum_singleton, Finset.sum_singleton]
    have hneg_congr : ∑ j ∈ Finset.Icc (-65551 : ℤ) (-1),
        ((coeffC i j : ℚ) * F j + (coeffC i (-j) : ℚ) * F j) =
        ∑ j ∈ Finset.Icc (-65551 : ℤ) (-1), (foldedCoeffA i j : ℚ) * F j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      rw [foldedCoeffA_def, ite_eq_right (by omega : ¬j = 0), ite_eq_left (by omega : j < 0)]
      push_cast; ring
    rw [← hneg_congr, Finset.sum_add_distrib, foldedCoeffA_def, ite_eq_left rfl]
    ring
  rw [hfold_full]; symm
  refine Finset.sum_subset (fun j hj ↦ ?_) (fun j hj hnot ↦ ?_)
  · rw [Finset.mem_Icc] at hj ⊢; omega
  · rw [Finset.mem_Icc] at hj hnot
    have hFz : F j = 0 := by
      dsimp [F]
      rw [ctXT_apply, HahnSeries.coeff_single_mul]
      have hidx : (0 : ℤ) - (-9986 + (i : ℤ)) = ((9986 - i : ℕ) : ℤ) := by omega
      rw [hidx, LaurentSeries.coeff_coe_powerSeries, ← hCoeff_def, mul_comm,
        show j = -(-j) from (neg_neg j).symm]
      exact constTerm_hCoeff_mul_T_neg_eq_zero (by omega)
    change (foldedCoeffA i j : ℚ) * F j = 0
    rw [hFz, mul_zero]

/-- Bridge from bivariate constant terms $\mathrm{CT}_{x, t}[t^k x^j H(x, t)]$ to univariate
Laurent-series constant terms $\mathrm{CT}_t[t^k \cdot \mathrm{CT}_x(x^j H(x, t))]$. -/
theorem ctXT_single_T_mul_seriesH (k j : ℤ) :
    ctXT (HahnSeries.single k (LaurentPolynomial.T j) *
      (seriesH : LaurentSeries (LaurentPolynomial ℚ))) =
    ((HahnSeries.single k 1 : LaurentSeries ℚ) *
      ((PowerSeries.mk fun n ↦ constTerm ℚ (LaurentPolynomial.T j * hCoeff n) : PowerSeries ℚ) :
        LaurentSeries ℚ)).coeff 0 := by
  rw [ctXT_apply, HahnSeries.coeff_single_mul, HahnSeries.coeff_single_mul, zero_sub, one_mul,
    PowerSeries.coeff_coe, PowerSeries.coeff_coe]
  split_ifs with hk
  · simp
  · simp [hCoeff_def]

end Papers.arxiv_2506_13375
