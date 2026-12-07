module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Pierre Fouque, Tomoyuki Ichiba, Ka Lok
   Lam, "Feynman Formula for Discrete-time Quantum Walks", arXiv:2510.12038 (v2),
   https://arxiv.org/abs/2510.12038. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2510_12038.PositionMarginal
public import Papers.arxiv_2510_12038.SpectralDecomposition

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Grimmett Basis, Theorem 3.3 (`B`-Branch Walk Formula), and Konno Density

This file proves Remark 3.5 (relating `P_k|_B` in the basis `{e₀ - e₂, i(e₁ - e₃)}` to the `2 × 2`
unitary Fourier walk matrix `diag(e^{ik}, e^{-ik}) e^{i θ σ₁}`), Theorem 3.3 (expressing rotation
quantum walk amplitudes solely via `spectralIntegralB`, both probabilistically from `(3.10)` and
unconditionally for all `θ : ℝ`), and the properties of Konno's ballistic density `f_θ` and Bloch
weight `w(a) = 1 + (|R|² - |L|² + 2 tan θ Im(R conj L)) a` (nonnegativity, integrability, and
normalization `∫ f_θ = ∫ f_θ w = 1`) via the dispersion-slope change of variables
`ω'(k) = sin k |cos θ| / √(1 - cos² k cos² θ)`, under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2510.12038».grimmettEmbedB`, `Papers.«arxiv-2510.12038».fourierRotCoin`,
  `Papers.«arxiv-2510.12038».fourierWalkMat`,
  `Papers.«arxiv-2510.12038».tiltedMatrix_mul_grimmettEmbedB`,
  `Papers.«arxiv-2510.12038».rotQuantumWalk_basisVec_eq_fourierWalkMat`: Remark 3.5 Grimmett basis
  intertwining and unitary `2 × 2` Fourier walk representation.
* `Papers.«arxiv-2510.12038».rotQuantumWalk_basisVec_eq_spectralIntegralB`,
  `Papers.«arxiv-2510.12038».rotQuantumWalk_basisVec_eq_spectralIntegralB_of_hasLaw`: Theorem 3.3
  (`B`-branch amplitude representation).
* `Papers.«arxiv-2510.12038».konnoDensityLiteral`, `Papers.«arxiv-2510.12038».konnoDensity`,
  `Papers.«arxiv-2510.12038».konnoWeight`, `Papers.«arxiv-2510.12038».konnoDensity_nonneg`,
  `Papers.«arxiv-2510.12038».konnoDensity_mul_konnoWeight_nonneg`,
  `Papers.«arxiv-2510.12038».integrable_konnoDensity`,
  `Papers.«arxiv-2510.12038».integral_konnoDensity_eq_one`,
  `Papers.«arxiv-2510.12038».integral_konnoDensity_mul_konnoWeight_eq_one`: Konno density and
  weight properties and exact moment evaluation via `ω'(k)`.

## Source correspondence

Formalizes Theorem 3.3 (`\label{thm: absence_of_A_j}`), Remark 3.5
(`\label{remark: Relation_with_Grimmet}`), and `(3.2)`/`(3.22)–(3.24)` of `arXiv:2510.12038v2`.
-/

public section

open scoped NNReal ENNReal Nat ComplexConjugate Matrix
open MeasureTheory ProbabilityTheory Filter Topology

namespace Papers.arxiv_2510_12038

/-! ### Grimmett–Janson–Scudo `2 × 2` Fourier matrix (Remark 3.5) and Theorem 3.3 -/

private lemma fin2_forall'' {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i : Fin 2, P i
  | 0 => h0
  | 1 => h1

private lemma zmod4_ne_table'' :
    (0 : ZMod 4) ≠ 1 ∧ (0 : ZMod 4) ≠ 2 ∧ (0 : ZMod 4) ≠ 3 ∧
    (1 : ZMod 4) ≠ 0 ∧ (1 : ZMod 4) ≠ 2 ∧ (1 : ZMod 4) ≠ 3 ∧
    (2 : ZMod 4) ≠ 0 ∧ (2 : ZMod 4) ≠ 1 ∧ (2 : ZMod 4) ≠ 3 ∧
    (3 : ZMod 4) ≠ 0 ∧ (3 : ZMod 4) ≠ 1 ∧ (3 : ZMod 4) ≠ 2 := by decide

/-- `4 × 2` embedding matrix with columns `e₀ - e₂` and `i (e₁ - e₃)` spanning `subspaceB`. -/
def grimmettEmbedB : Matrix (ZMod 4) (Fin 2) ℂ :=
  Matrix.of fun s j ↦ match j with | 0 => vecB 0 s | 1 => Complex.I * vecB 1 s

/-- `2 × 2` rotation coin matrix `e^{i θ σ₁}` indexed by `Fin 2` (`0 ↔ +1`, `1 ↔ -1`). -/
noncomputable def fourierRotCoin (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦ if i = j then (Real.cos θ : ℂ) else Complex.I * (Real.sin θ : ℂ)

/-- Grimmett–Janson–Scudo `2 × 2` Fourier walk matrix `diag(e^{ik}, e^{-ik}) e^{i θ σ₁}`. -/
noncomputable def fourierWalkMat (θ k : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![Complex.exp (Complex.I * (k : ℂ)), Complex.exp (-Complex.I * (k : ℂ))] *
    fourierRotCoin θ

theorem fourierWalkMat_def (θ k : ℝ) :
    fourierWalkMat θ k =
      Matrix.diagonal ![Complex.exp (Complex.I * (k : ℂ)), Complex.exp (-Complex.I * (k : ℂ))] *
        fourierRotCoin θ := by rfl

/-- Chirality bijection `ℤˣ → Fin 2` mapping `+1 ↦ 0` and `-1 ↦ 1`. -/
def fin2OfUnitsInt (z : ℤˣ) : Fin 2 := if z = 1 then 0 else 1

@[simp] theorem fin2OfUnitsInt_one : fin2OfUnitsInt 1 = 0 := by rfl
@[simp] theorem fin2OfUnitsInt_neg_one : fin2OfUnitsInt (-1) = 1 := by decide

/-- Remark 3.5 intertwining identity: in the basis `{e₀ - e₂, i(e₁ - e₃)}` of `subspaceB`,
`tiltedMatrix θ k` acts as `e^{-θ} • fourierWalkMat θ k`. -/
theorem tiltedMatrix_mul_grimmettEmbedB (θ k : ℝ) :
    tiltedMatrix θ k * grimmettEmbedB =
      grimmettEmbedB * ((Real.exp (-θ) : ℂ) • fourierWalkMat θ k) := by
  have hfactor : grimmettEmbedB = embedMatB * Matrix.diagonal ![1, Complex.I] := by
    refine Matrix.ext fun s ↦ fin2_forall'' ?_ ?_ <;>
      simp [grimmettEmbedB, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hfactor, ← Matrix.mul_assoc, tiltedMatrix_mul_embedMatB, Matrix.mul_assoc,
    Matrix.mul_assoc embedMatB]
  congr 1
  refine Matrix.ext (fin2_forall'' ?_ ?_) <;> refine fin2_forall'' ?_ ?_
  · simp [fourierWalkMat, fourierRotCoin, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [fourierWalkMat, fourierRotCoin, Matrix.mul_apply, Fin.sum_univ_two]; ring
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, ↓reduceIte,
      show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide, Matrix.cons_val_zero,
      Matrix.cons_val_one, matrixB_one_zero, fourierWalkMat, fourierRotCoin, Matrix.of_apply,
      Matrix.smul_apply, smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add, mul_one,
      Complex.ofReal_sin]
    have hI : -(1 : ℂ) = Complex.I ^ 2 := by rw [Complex.I_sq]
    calc
      (Real.exp (-θ) : ℂ) * (-Complex.exp (-Complex.I * ↑k) * Complex.sin ↑θ)
        = ((Real.exp (-θ) : ℂ) * (Complex.exp (-Complex.I * ↑k) * Complex.sin ↑θ)) * (-1) :=
          by ring
      _ = ((Real.exp (-θ) : ℂ) * (Complex.exp (-Complex.I * ↑k) * Complex.sin ↑θ)) *
            Complex.I ^ 2 := by rw [← hI]
      _ = Complex.I * ((Real.exp (-θ) : ℂ) * (Complex.exp (-Complex.I * ↑k) *
            (Complex.I * Complex.sin ↑θ))) := by ring
  · simp [fourierWalkMat, fourierRotCoin, Matrix.mul_apply, Fin.sum_univ_two]; ring

private lemma fourierWalkMat_pow_conj_matrixB (θ k : ℝ) (n : ℕ) :
    Matrix.diagonal ![1, Complex.I] * (fourierWalkMat θ k) ^ n *
        Matrix.diagonal ![1, -Complex.I] =
      ((Real.exp θ : ℂ) • matrixB θ k) ^ n := by
  have h1 : Matrix.diagonal ![(1 : ℂ), -Complex.I] * Matrix.diagonal ![1, Complex.I] = 1 := by
    refine Matrix.ext (fin2_forall'' ?_ ?_) <;> refine fin2_forall'' ?_ ?_ <;> simp
  have hstep : Matrix.diagonal ![1, Complex.I] * fourierWalkMat θ k *
      Matrix.diagonal ![1, -Complex.I] = (Real.exp θ : ℂ) • matrixB θ k := by
    have hexp : (Real.exp θ : ℂ) * (Real.exp (-θ) : ℂ) = 1 := by
      exact_mod_cast (Real.exp_add θ (-θ)).symm.trans (by simp)
    refine Matrix.ext (fin2_forall'' ?_ ?_) <;> refine fin2_forall'' ?_ ?_
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, ↓reduceIte,
        show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide,
        Matrix.cons_val_zero, Matrix.cons_val_one, fourierWalkMat, fourierRotCoin,
        Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, matrixB_zero_zero,
        mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]
      calc
        Complex.exp (Complex.I * (k : ℂ)) * (Real.cos θ : ℂ)
          = Complex.exp (Complex.I * (k : ℂ)) * (Real.cos θ : ℂ) *
              ((Real.exp θ : ℂ) * (Real.exp (-θ) : ℂ)) := by rw [hexp, mul_one]
        _ = _ := by ring
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, ↓reduceIte,
        show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide,
        Matrix.cons_val_zero, Matrix.cons_val_one, fourierWalkMat, fourierRotCoin,
        Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, matrixB_zero_one,
        mul_zero, zero_mul, add_zero, zero_add, one_mul]
      calc
        Complex.exp (Complex.I * (k : ℂ)) * (Complex.I * (Real.sin θ : ℂ)) * -Complex.I
          = -(Complex.I ^ 2) * (Complex.exp (Complex.I * (k : ℂ)) * (Real.sin θ : ℂ)) := by ring
        _ = Complex.exp (Complex.I * (k : ℂ)) * (Real.sin θ : ℂ) *
              ((Real.exp θ : ℂ) * (Real.exp (-θ) : ℂ)) := by rw [Complex.I_sq, hexp]; ring
        _ = _ := by ring
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, ↓reduceIte,
        show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide,
        Matrix.cons_val_zero, Matrix.cons_val_one, fourierWalkMat, fourierRotCoin,
        Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, matrixB_one_zero,
        mul_zero, zero_mul, add_zero, zero_add, mul_one]
      calc
        Complex.I * (Complex.exp (-Complex.I * (k : ℂ)) * (Complex.I * (Real.sin θ : ℂ)))
          = Complex.I ^ 2 * (Complex.exp (-Complex.I * (k : ℂ)) * (Real.sin θ : ℂ)) := by ring
        _ = -(Complex.exp (-Complex.I * (k : ℂ)) * (Real.sin θ : ℂ)) *
              ((Real.exp θ : ℂ) * (Real.exp (-θ) : ℂ)) := by rw [Complex.I_sq, hexp]; ring
        _ = _ := by ring
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, ↓reduceIte,
        show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide,
        Matrix.cons_val_zero, Matrix.cons_val_one, fourierWalkMat, fourierRotCoin,
        Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, matrixB_one_one,
        mul_zero, zero_mul, add_zero, zero_add]
      calc
        Complex.I * (Complex.exp (-Complex.I * (k : ℂ)) * (Real.cos θ : ℂ)) * -Complex.I
          = -(Complex.I ^ 2) * (Complex.exp (-Complex.I * (k : ℂ)) * (Real.cos θ : ℂ)) := by ring
        _ = Complex.exp (-Complex.I * (k : ℂ)) * (Real.cos θ : ℂ) *
              ((Real.exp θ : ℂ) * (Real.exp (-θ) : ℂ)) := by rw [Complex.I_sq, hexp]; ring
        _ = _ := by ring
  induction n with
  | zero =>
    simp only [pow_zero, Matrix.mul_one]
    refine Matrix.ext (fin2_forall'' ?_ ?_) <;> refine fin2_forall'' ?_ ?_ <;> simp
  | succ n ih =>
    rw [pow_succ, pow_succ, ← ih]
    calc
      Matrix.diagonal ![1, Complex.I] * ((fourierWalkMat θ k) ^ n * fourierWalkMat θ k) *
          Matrix.diagonal ![1, -Complex.I]
        = (Matrix.diagonal ![1, Complex.I] * (fourierWalkMat θ k) ^ n *
            Matrix.diagonal ![1, -Complex.I]) *
            (Matrix.diagonal ![1, Complex.I] * fourierWalkMat θ k *
              Matrix.diagonal ![1, -Complex.I]) := by
          calc
            Matrix.diagonal ![1, Complex.I] * ((fourierWalkMat θ k) ^ n * fourierWalkMat θ k) *
                Matrix.diagonal ![1, -Complex.I]
              = (Matrix.diagonal ![1, Complex.I] * (fourierWalkMat θ k) ^ n) *
                  (Matrix.diagonal ![1, -Complex.I] * Matrix.diagonal ![1, Complex.I]) *
                  fourierWalkMat θ k * Matrix.diagonal ![1, -Complex.I] := by
                rw [h1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = _ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hstep]

private lemma integral_exp_neg_I_mul_int (m : ℤ) :
    (1 / (2 * (Real.pi : ℂ))) *
      ∫ k in (-Real.pi)..Real.pi, Complex.exp (-Complex.I * (k : ℂ) * (m : ℂ)) =
      if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp only [Int.cast_zero, mul_zero, Complex.exp_zero, intervalIntegral.integral_const,
      sub_neg_eq_add, ← two_mul, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat,
      ↓reduceIte]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hpi]
  · simp only [hm, ↓reduceIte]
    let c : ℂ := -Complex.I * (m : ℂ)
    have hc : c ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Int.cast_ne_zero.mpr hm)
    let F : ℝ → ℂ := fun k ↦ c⁻¹ * Complex.exp (c * (k : ℂ))
    have hderiv : ∀ k ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt F (Complex.exp (-Complex.I * (k : ℂ) * (m : ℂ))) k := fun k _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ c * (x : ℂ)) c k := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := k)).const_mul c
      have h2 := h1.cexp.const_mul c⁻¹
      refine h2.congr_deriv ?_
      dsimp only [c]
      rw [show (-Complex.I * (m : ℂ))⁻¹ * (Complex.exp (-Complex.I * (m : ℂ) * (k : ℂ)) *
          (-Complex.I * (m : ℂ))) =
        Complex.exp (-Complex.I * (m : ℂ) * (k : ℂ)) *
          ((-Complex.I * (m : ℂ))⁻¹ * (-Complex.I * (m : ℂ))) by ring, inv_mul_cancel₀ hc, mul_one]
      congr 1; ring
    have hint : IntervalIntegrable (fun k : ℝ ↦ Complex.exp (-Complex.I * (k : ℂ) * (m : ℂ)))
        volume (-Real.pi) Real.pi := (by fun_prop : Continuous _).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hper : F Real.pi - F (-Real.pi) = 0 := by
      dsimp only [F, c]
      have h1 : -Complex.I * (m : ℂ) * (Real.pi : ℂ) =
          -Complex.I * (m : ℂ) * ((-Real.pi : ℝ) : ℂ) +
            ((-m : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        rw [Int.cast_neg, Complex.ofReal_neg]; ring
      rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, sub_self]
    rw [hper, mul_zero]

private lemma continuous_fourierWalkMat_pow (θ : ℝ) (n : ℕ) (i j : Fin 2) :
    Continuous (fun k ↦ ((fourierWalkMat θ k) ^ n) i j) := by
  induction n generalizing i j with
  | zero => simp only [pow_zero]; exact continuous_const
  | succ n ih =>
    simp only [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, fourierWalkMat, fourierRotCoin,
      Matrix.diagonal_apply, Matrix.of_apply]
    have h0 := ih i 0; have h1 := ih i 1
    revert j; refine fin2_forall'' ?_ ?_ <;>
      (simp only [↓reduceIte, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide,
        Matrix.cons_val_zero, Matrix.cons_val_one]; fun_prop)

/-- **Remark 3.5 (`\label{remark: Relation_with_Grimmet}`)**: exact Fourier integral representation
of `rotQuantumWalk θ (basisVec 0 ξ) n (x, z)` via the `2 × 2` unitary Fourier walk matrix
`fourierWalkMat θ k = diag(e^{ik}, e^{-ik}) e^{i θ σ₁}` for all `θ : ℝ`. -/
theorem rotQuantumWalk_basisVec_eq_fourierWalkMat (θ : ℝ) (ξ : ℤˣ) (n : ℕ) (x : ℤ) (z : ℤˣ) :
    rotQuantumWalk θ (basisVec 0 ξ) n (x, z) =
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ k in (-Real.pi)..Real.pi,
          ((fourierWalkMat θ k) ^ n) (fin2OfUnitsInt z) (fin2OfUnitsInt ξ) *
            Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) := by
  induction n generalizing x z with
  | zero =>
    rw [rotQuantumWalk_zero, basisVec_apply]
    simp only [pow_zero, Matrix.one_apply]
    by_cases hz : fin2OfUnitsInt z = fin2OfUnitsInt ξ
    · have hzx : z = ξ := by
        rcases unitsInt_cases z with rfl | rfl <;> rcases unitsInt_cases ξ with rfl | rfl <;>
          simp_all
      simp only [hzx, ↓reduceIte, one_mul, and_true, integral_exp_neg_I_mul_int x, Prod.mk.injEq]
    · have hzx : z ≠ ξ := fun h ↦ hz (congrArg fin2OfUnitsInt h)
      simp [hz, hzx]
  | succ n ih =>
    rw [rotQuantumWalk_succ, rotWalkOp_apply, ih (x - z) z, ih (x - z) (-z)]
    have hint1 : IntervalIntegrable
        (fun k : ℝ ↦ ((fourierWalkMat θ k) ^ n) (fin2OfUnitsInt z) (fin2OfUnitsInt ξ) *
          Complex.exp (-Complex.I * (k : ℂ) * ((x - (z : ℤ) : ℤ) : ℂ)))
        volume (-Real.pi) Real.pi :=
      ((continuous_fourierWalkMat_pow θ n _ _).mul (by fun_prop)).intervalIntegrable _ _
    have hint2 : IntervalIntegrable
        (fun k : ℝ ↦ ((fourierWalkMat θ k) ^ n) (fin2OfUnitsInt (-z)) (fin2OfUnitsInt ξ) *
          Complex.exp (-Complex.I * (k : ℂ) * ((x - (z : ℤ) : ℤ) : ℂ)))
        volume (-Real.pi) Real.pi :=
      ((continuous_fourierWalkMat_pow θ n _ _).mul (by fun_prop)).intervalIntegrable _ _
    rw [show (Real.cos θ : ℂ) * ((1 / (2 * (Real.pi : ℂ))) * ∫ k in (-Real.pi)..Real.pi, _) +
          Complex.I * (Real.sin θ : ℂ) * ((1 / (2 * (Real.pi : ℂ))) *
            ∫ k in (-Real.pi)..Real.pi, _) =
        (1 / (2 * (Real.pi : ℂ))) *
          ((Real.cos θ : ℂ) * (∫ k in (-Real.pi)..Real.pi,
              ((fourierWalkMat θ k) ^ n) (fin2OfUnitsInt z) (fin2OfUnitsInt ξ) *
                Complex.exp (-Complex.I * (k : ℂ) * ((x - (z : ℤ) : ℤ) : ℂ))) +
            (Complex.I * (Real.sin θ : ℂ)) * (∫ k in (-Real.pi)..Real.pi,
              ((fourierWalkMat θ k) ^ n) (fin2OfUnitsInt (-z)) (fin2OfUnitsInt ξ) *
                Complex.exp (-Complex.I * (k : ℂ) * ((x - (z : ℤ) : ℤ) : ℂ)))) by ring,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hint1.const_mul _) (hint2.const_mul _)]
    congr 1; refine intervalIntegral.integral_congr fun k _ ↦ ?_
    rw [pow_succ']
    rcases unitsInt_cases z with rfl | rfl
    · have hexp : Complex.exp (-Complex.I * (k : ℂ) * ((x - ((1 : ℤˣ) : ℤ) : ℤ) : ℂ)) =
          Complex.exp (Complex.I * (k : ℂ)) * Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; rw [Units.val_one]; push_cast; ring
      rw [hexp]
      simp [fourierWalkMat, fourierRotCoin, Matrix.mul_apply, Fin.sum_univ_two]; ring
    · have hexp : Complex.exp (-Complex.I * (k : ℂ) * ((x - ((-1 : ℤˣ) : ℤ) : ℤ) : ℂ)) =
          Complex.exp (-Complex.I * (k : ℂ)) * Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; rw [Units.val_neg, Units.val_one]; push_cast; ring
      rw [hexp, show (- -1 : ℤˣ) = 1 by decide]
      simp [fourierWalkMat, fourierRotCoin, Matrix.mul_apply, Fin.sum_univ_two]; ring

private lemma scaledMatrixB_neg_k_pow (θ k : ℝ) (n : ℕ) :
    (((Real.exp θ : ℂ) • matrixB θ (-k)) ^ n) 0 0 =
      (((Real.exp θ : ℂ) • matrixB θ k) ^ n) 1 1 ∧
    (((Real.exp θ : ℂ) • matrixB θ (-k)) ^ n) 0 1 =
      -(((Real.exp θ : ℂ) • matrixB θ k) ^ n) 1 0 := by
  let Q : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦
    match i, j with | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => -1 | 1, 1 => 0
  let Qinv : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦
    match i, j with | 0, 0 => 0 | 0, 1 => -1 | 1, 0 => 1 | 1, 1 => 0
  have hQQ : Qinv * Q = 1 := by
    refine Matrix.ext (fin2_forall'' ?_ ?_) <;> refine fin2_forall'' ?_ ?_ <;>
      simp [Q, Qinv, Matrix.mul_apply, Fin.sum_univ_two]
  have hstep : Q * ((Real.exp θ : ℂ) • matrixB θ k) * Qinv =
      (Real.exp θ : ℂ) • matrixB θ (-k) := by
    refine Matrix.ext (fin2_forall'' ?_ ?_) <;> refine fin2_forall'' ?_ ?_ <;>
      simp [Q, Qinv, Matrix.mul_apply, Fin.sum_univ_two]
  have hpow : Q * ((Real.exp θ : ℂ) • matrixB θ k) ^ n * Qinv =
      ((Real.exp θ : ℂ) • matrixB θ (-k)) ^ n := by
    induction n with
    | zero =>
      simp only [pow_zero, Matrix.mul_one]
      refine Matrix.ext (fin2_forall'' ?_ ?_) <;> refine fin2_forall'' ?_ ?_ <;>
        simp [Q, Qinv, Matrix.mul_apply, Fin.sum_univ_two]
    | succ n ih =>
      rw [pow_succ, pow_succ, ← ih]
      calc
        Q * (((Real.exp θ : ℂ) • matrixB θ k) ^ n * ((Real.exp θ : ℂ) • matrixB θ k)) * Qinv
          = (Q * ((Real.exp θ : ℂ) • matrixB θ k) ^ n * Qinv) *
              (Q * ((Real.exp θ : ℂ) • matrixB θ k) * Qinv) := by
            calc
              Q * (((Real.exp θ : ℂ) • matrixB θ k) ^ n * ((Real.exp θ : ℂ) • matrixB θ k)) * Qinv
                = (Q * ((Real.exp θ : ℂ) • matrixB θ k) ^ n) * (Qinv * Q) *
                    ((Real.exp θ : ℂ) • matrixB θ k) * Qinv := by
                  rw [hQQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
              _ = _ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hstep]
  rw [← hpow]
  exact ⟨by simp [Q, Qinv, Matrix.mul_apply, Fin.sum_univ_two],
    by simp [Q, Qinv, Matrix.mul_apply, Fin.sum_univ_two]⟩

private lemma embedMatB_mul_mat_mul_transpose (M : Matrix (Fin 2) (Fin 2) ℂ) (s : Fin 2) :
    (embedMatB * M * embedMatBᵀ) 0 (if s = 0 then 0 else 1) = M 0 s := by
  revert s; refine fin2_forall'' ?_ ?_ <;>
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, zmod4_ne_table'']

/-- **Theorem 3.3 (`\label{thm: absence_of_A_j}`)**, unconditional form: for every angle `θ : ℝ`,
initial chirality `ξ : ℤˣ`, step `n : ℕ`, position `x : ℤ`, and chirality `z : ℤˣ`, the rotation
quantum walk amplitude is given solely by the `B`-branch spectral integrals `B_{n, j}`. -/
theorem rotQuantumWalk_basisVec_eq_spectralIntegralB (θ : ℝ) (ξ : ℤˣ) (n : ℕ) (x : ℤ)
    (z : ℤˣ) :
    rotQuantumWalk θ (basisVec 0 ξ) n (x, z) =
      if z = ξ then
        2 * Complex.exp ((n : ℂ) * (θ : ℂ)) *
          ∑ j : Fin 2, spectralIntegralB θ n 0 (x * (z : ℤ)) j
      else
        2 * Complex.I * Complex.exp ((n : ℂ) * (θ : ℂ)) *
          ∑ j : Fin 2, spectralIntegralB θ n 1 (x * (z : ℤ)) j := by
  have hexp_pow : ∀ k : ℝ, ((Real.exp θ : ℂ) • matrixB θ k) ^ n =
      Complex.exp ((n : ℂ) * (θ : ℂ)) • (matrixB θ k) ^ n := fun k ↦ by
    rw [smul_pow]
    have h1 : (Real.exp θ : ℂ) ^ n = Complex.exp ((n : ℂ) * (θ : ℂ)) := by
      have hr : Real.exp θ ^ n = Real.exp ((n : ℝ) * θ) := by rw [Real.exp_nat_mul]
      exact_mod_cast hr
    rw [h1]
  have hspec : ∀ (s : Fin 2) (t : ℤ),
      2 * Complex.exp ((n : ℂ) * (θ : ℂ)) *
          ∑ j : Fin 2, spectralIntegralB θ n (if s = 0 then 0 else 1) t j =
        (1 / (2 * (Real.pi : ℂ))) *
          ∫ k in (-Real.pi)..Real.pi,
            (((Real.exp θ : ℂ) • matrixB θ k) ^ n) 0 s *
              Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ)) := fun s t ↦ by
    simp only [spectralIntegralB_def, Fin.sum_univ_two, mul_add]
    have hmul_const : ∀ a : ℂ, 2 * Complex.exp ((n : ℂ) * (θ : ℂ)) *
        ((1 / (2 * (Real.pi : ℂ))) * a) =
        (1 / (2 * (Real.pi : ℂ))) * (2 * Complex.exp ((n : ℂ) * (θ : ℂ)) * a) := fun a ↦ by ring
    rw [hmul_const, hmul_const, ← mul_add]
    congr 1
    have hB0 := intervalIntegrable_spectralIntegrandB θ n 0 (if s = 0 then 0 else 1) t 0
    have hB1 := intervalIntegrable_spectralIntegrandB θ n 0 (if s = 0 then 0 else 1) t 1
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hB0.const_mul _) (hB1.const_mul _)]
    refine intervalIntegral.integral_congr fun k _ ↦ ?_
    have hsum := sum_eigvecB_mul_eigenvalB_pow θ k n 0 (if s = 0 then 0 else 1)
    simp only [Fin.sum_univ_two] at hsum
    calc
      2 * Complex.exp ((n : ℂ) * (θ : ℂ)) *
            (rightEigvecB θ k 0 0 * leftEigvecB θ k 0 (if s = 0 then 0 else 1) *
              eigenvalB θ k 0 ^ n * Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ))) +
          2 * Complex.exp ((n : ℂ) * (θ : ℂ)) *
            (rightEigvecB θ k 1 0 * leftEigvecB θ k 1 (if s = 0 then 0 else 1) *
              eigenvalB θ k 1 ^ n * Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ)))
        = 2 * Complex.exp ((n : ℂ) * (θ : ℂ)) *
            ((rightEigvecB θ k 0 0 * leftEigvecB θ k 0 (if s = 0 then 0 else 1) *
              eigenvalB θ k 0 ^ n +
              rightEigvecB θ k 1 0 * leftEigvecB θ k 1 (if s = 0 then 0 else 1) *
              eigenvalB θ k 1 ^ n) * Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ))) := by ring
      _ = 2 * Complex.exp ((n : ℂ) * (θ : ℂ)) *
            (((1 : ℂ) / 2) * (embedMatB * matrixB θ k ^ n * embedMatBᵀ) 0
              (if s = 0 then 0 else 1)) * Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ)) := by
          rw [hsum]; ring
      _ = (((Real.exp θ : ℂ) • matrixB θ k) ^ n) 0 s *
            Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ)) := by
          rw [hexp_pow k, Matrix.smul_apply, smul_eq_mul, embedMatB_mul_mat_mul_transpose]; ring
  rw [rotQuantumWalk_basisVec_eq_fourierWalkMat]
  have hconj := fun k ↦ fourierWalkMat_pow_conj_matrixB θ k n
  rcases unitsInt_cases z with rfl | rfl <;> rcases unitsInt_cases ξ with rfl | rfl
  · simp only [↓reduceIte, Units.val_one, mul_one]
    have hs0 := hspec 0 x; simp only [↓reduceIte] at hs0; rw [hs0]
    congr 1; refine intervalIntegral.integral_congr fun k _ ↦ ?_
    have h00 := congr_arg (fun M ↦ M 0 0) (hconj k)
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, ↓reduceIte,
      show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide,
      Matrix.cons_val_zero, mul_zero, add_zero, one_mul, mul_one] at h00
    rw [← h00, fin2OfUnitsInt_one]
    simp
  · simp only [show (1 : ℤˣ) ≠ -1 by decide, ↓reduceIte, Units.val_one, mul_one]
    have hs1 := hspec 1 x; simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte] at hs1
    rw [show 2 * Complex.I * Complex.exp ((n : ℂ) * (θ : ℂ)) *
          ∑ j : Fin 2, spectralIntegralB θ n 1 x j =
        Complex.I * (2 * Complex.exp ((n : ℂ) * (θ : ℂ)) *
          ∑ j : Fin 2, spectralIntegralB θ n 1 x j) by ring, hs1,
      show Complex.I * ((1 / (2 * (Real.pi : ℂ))) * ∫ k in (-Real.pi)..Real.pi, _) =
        (1 / (2 * (Real.pi : ℂ))) * (Complex.I * ∫ k in (-Real.pi)..Real.pi, _) by ring]
    conv_rhs => rw [← intervalIntegral.integral_const_mul]
    congr 1; refine intervalIntegral.integral_congr fun k _ ↦ ?_
    have h01 := congr_arg (fun M ↦ M 0 1) (hconj k)
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, ↓reduceIte,
      show (0 : Fin 2) ≠ 1 by decide,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_add, one_mul] at h01
    rw [← h01, fin2OfUnitsInt_one, fin2OfUnitsInt_neg_one]
    ring_nf; rw [Complex.I_sq]; ring
  · simp only [show (-1 : ℤˣ) ≠ 1 by decide, ↓reduceIte, Units.val_neg, Units.val_one, mul_neg,
      mul_one]
    have hs1 := hspec 1 (-x); simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte] at hs1
    rw [show 2 * Complex.I * Complex.exp ((n : ℂ) * (θ : ℂ)) *
          ∑ j : Fin 2, spectralIntegralB θ n 1 (-x) j =
        Complex.I * (2 * Complex.exp ((n : ℂ) * (θ : ℂ)) *
          ∑ j : Fin 2, spectralIntegralB θ n 1 (-x) j) by ring, hs1,
      show Complex.I * ((1 / (2 * (Real.pi : ℂ))) * ∫ k in (-Real.pi)..Real.pi, _) =
        (1 / (2 * (Real.pi : ℂ))) * (Complex.I * ∫ k in (-Real.pi)..Real.pi, _) by ring]
    conv_rhs => rw [← intervalIntegral.integral_const_mul]
    congr 1
    have hneg_int :
        (∫ k in (-Real.pi)..Real.pi,
          Complex.I * ((((Real.exp θ : ℂ) • matrixB θ k) ^ n) 0 1 *
            Complex.exp (-Complex.I * (k : ℂ) * ((-x : ℤ) : ℂ)))) =
        ∫ k in (-Real.pi)..Real.pi,
          Complex.I * ((((Real.exp θ : ℂ) • matrixB θ (-k)) ^ n) 0 1 *
            Complex.exp (-Complex.I * ((-k : ℝ) : ℂ) * ((-x : ℤ) : ℂ))) := by
      simpa using (intervalIntegral.integral_comp_neg
        (fun k : ℝ ↦ Complex.I * ((((Real.exp θ : ℂ) • matrixB θ k) ^ n) 0 1 *
          Complex.exp (-Complex.I * (k : ℂ) * ((-x : ℤ) : ℂ))))
        (a := -Real.pi) (b := Real.pi)).symm
    rw [hneg_int]; refine intervalIntegral.integral_congr fun k _ ↦ ?_
    have h10 := congr_arg (fun M ↦ M 1 0) (hconj k)
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, ↓reduceIte,
      show (1 : Fin 2) ≠ 0 by decide,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero, mul_one] at h10
    rw [(scaledMatrixB_neg_k_pow θ k n).2, ← h10]
    simp only [fin2OfUnitsInt_one, fin2OfUnitsInt_neg_one, Complex.ofReal_neg, Int.cast_neg]
    have hexp_eq : -Complex.I * -(k : ℂ) * -(x : ℂ) = -Complex.I * (k : ℂ) * (x : ℂ) := by ring
    rw [hexp_eq]; ring_nf; rw [Complex.I_sq]; ring
  · simp only [↓reduceIte, Units.val_neg, Units.val_one, mul_neg, mul_one]
    have hs0 := hspec 0 (-x); simp only [↓reduceIte] at hs0; rw [hs0]
    congr 1
    have hneg_int :
        (∫ k in (-Real.pi)..Real.pi,
          (((Real.exp θ : ℂ) • matrixB θ k) ^ n) 0 0 *
            Complex.exp (-Complex.I * (k : ℂ) * ((-x : ℤ) : ℂ))) =
        ∫ k in (-Real.pi)..Real.pi,
          (((Real.exp θ : ℂ) • matrixB θ (-k)) ^ n) 0 0 *
            Complex.exp (-Complex.I * ((-k : ℝ) : ℂ) * ((-x : ℤ) : ℂ)) := by
      simpa using (intervalIntegral.integral_comp_neg
        (fun k : ℝ ↦ (((Real.exp θ : ℂ) • matrixB θ k) ^ n) 0 0 *
          Complex.exp (-Complex.I * (k : ℂ) * ((-x : ℤ) : ℂ)))
        (a := -Real.pi) (b := Real.pi)).symm
    rw [hneg_int]; refine intervalIntegral.integral_congr fun k _ ↦ ?_
    have h11 := congr_arg (fun M ↦ M 1 1) (hconj k)
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, ↓reduceIte,
      show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_add] at h11
    rw [(scaledMatrixB_neg_k_pow θ k n).1, ← h11]
    simp only [fin2OfUnitsInt_neg_one, Complex.ofReal_neg, Int.cast_neg]
    have hexp_eq : -Complex.I * -(k : ℂ) * -(x : ℂ) = -Complex.I * (k : ℂ) * (x : ℂ) := by ring
    rw [hexp_eq]; ring_nf; rw [Complex.I_sq]; ring

/-- **Theorem 3.3 (`\label{thm: absence_of_A_j}`)** via the Section 3.2 probabilistic proof:
substituting the spectral decomposition `(3.10)` into Proposition 3.1 cancels `A_{n, j}` by even
parity and doubles `B_{n, j}` by odd parity. -/
theorem rotQuantumWalk_basisVec_eq_spectralIntegralB_of_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (θ : ℝ≥0) (N : ℕ → Ω → ℕ)
    (hInd : iIndepFun N P) (hLaw : ∀ m, HasLaw (N m) (poissonMeasure θ) P)
    (ξ : ℤˣ) (n : ℕ) (x : ℤ) (z : ℤˣ) :
    rotQuantumWalk (θ : ℝ) (basisVec 0 ξ) n (x, z) =
      if z = ξ then
        2 * Complex.exp ((n : ℂ) * (θ : ℂ)) *
          ∑ j : Fin 2, spectralIntegralB (θ : ℝ) n 0 (x * (z : ℤ)) j
      else
        2 * Complex.I * Complex.exp ((n : ℂ) * (θ : ℂ)) *
          ∑ j : Fin 2, spectralIntegralB (θ : ℝ) n 1 (x * (z : ℤ)) j := by
  rw [rotQuantumWalk_basisVec_eq_prob_sub θ N hInd hLaw ξ n x z]
  have hcomm : ∀ s : ZMod 4,
      P.real {ω | maAdditive N n ω = x * (z : ℤ) ∧ maState N n ω = s} =
        jointPMF P N n s (x * (z : ℤ)) := fun s ↦ by
    rw [jointPMF_def]; congr 1; ext ω; exact and_comm
  simp only [hcomm, jointPMF_eq_sum_spectralIntegrals θ N hInd hLaw]
  split_ifs
  · simp only [Fin.sum_univ_two, spectralIntegralA_two, spectralIntegralB_two]; ring
  · simp only [Fin.sum_univ_two, spectralIntegralA_three, spectralIntegralB_three]; ring

/-! ### Konno ballistic density `f_θ` and Bloch weight `w(a)` -/

/-- Literal Konno density from `Section3.tex` line 20:
`f_θ(a) = 1_{(-cos θ, cos θ)}(a) sin θ / (π (1 - a²) √(cos² θ - a²))`. -/
noncomputable def konnoDensityLiteral (θ y : ℝ) : ℝ :=
  if |y| < Real.cos θ then
    Real.sin θ / (Real.pi * (1 - y ^ 2) * Real.sqrt (Real.cos θ ^ 2 - y ^ 2))
  else 0

/-- Canonical Konno ballistic density across all angles with `cos θ ≠ 0, sin θ ≠ 0`:
`f_θ(a) = 1_{(-|cos θ|, |cos θ|)}(a) |sin θ| / (π (1 - a²) √(cos² θ - a²))`. -/
noncomputable def konnoDensity (θ y : ℝ) : ℝ :=
  if |y| < |Real.cos θ| then
    |Real.sin θ| / (Real.pi * (1 - y ^ 2) * Real.sqrt (Real.cos θ ^ 2 - y ^ 2))
  else 0

/-- Linear Bloch weight `w_{θ, R, L}(a) = 1 + (‖R‖² - ‖L‖² + 2 tan θ Im(R conj L)) a`
appearing in Theorem 3.7 (`(3.23)`). -/
noncomputable def konnoWeight (θ : ℝ) (R L : ℂ) (y : ℝ) : ℝ :=
  1 + (‖R‖ ^ 2 - ‖L‖ ^ 2 + 2 * Real.tan θ * (R * conj L).im) * y

theorem konnoDensityLiteral_def (θ y : ℝ) :
    konnoDensityLiteral θ y =
      if |y| < Real.cos θ then
        Real.sin θ / (Real.pi * (1 - y ^ 2) * Real.sqrt (Real.cos θ ^ 2 - y ^ 2))
      else 0 := by rfl

theorem konnoDensity_def (θ y : ℝ) :
    konnoDensity θ y =
      if |y| < |Real.cos θ| then
        |Real.sin θ| / (Real.pi * (1 - y ^ 2) * Real.sqrt (Real.cos θ ^ 2 - y ^ 2))
      else 0 := by rfl

theorem konnoWeight_def (θ : ℝ) (R L : ℂ) (y : ℝ) :
    konnoWeight θ R L y = 1 + (‖R‖ ^ 2 - ‖L‖ ^ 2 + 2 * Real.tan θ * (R * conj L).im) * y := by
  rfl

/-- On quadrants with `0 ≤ sin θ` and `0 ≤ cos θ` (in particular `0 < θ < π / 2`), `konnoDensity`
and `konnoDensityLiteral` agree pointwise everywhere. -/
theorem konnoDensity_eq_literal {θ : ℝ} (hsin : 0 ≤ Real.sin θ) (hcos : 0 ≤ Real.cos θ) (y : ℝ) :
    konnoDensity θ y = konnoDensityLiteral θ y := by
  simp only [konnoDensity_def, konnoDensityLiteral_def, abs_of_nonneg hsin, abs_of_nonneg hcos]

/-- `konnoDensity θ y` is everywhere nonnegative. -/
theorem konnoDensity_nonneg (θ y : ℝ) : 0 ≤ konnoDensity θ y := by
  rw [konnoDensity_def]; split_ifs with hy
  · have h1 : 0 < 1 - y ^ 2 := by
      have hsq : y ^ 2 < |Real.cos θ| ^ 2 := sq_lt_sq.mpr (by rwa [abs_abs])
      rw [sq_abs] at hsq; linarith [Real.cos_sq_le_one θ]
    exact div_nonneg (abs_nonneg _) (mul_nonneg (mul_nonneg Real.pi_pos.le h1.le)
      (Real.sqrt_nonneg _))
  · exact le_rfl

/-- Cauchy–Schwarz bound on the Bloch vector: `|w(a) - 1| ≤ 1` for all `|a| ≤ |cos θ|` whenever
`‖R‖² + ‖L‖² = 1` and `cos θ ≠ 0`. -/
theorem abs_konnoWeight_sub_one_le {θ : ℝ} (hcos : Real.cos θ ≠ 0) {R L : ℂ}
    (hRL : ‖R‖ ^ 2 + ‖L‖ ^ 2 = 1) {y : ℝ} (hy : |y| ≤ |Real.cos θ|) :
    |(‖R‖ ^ 2 - ‖L‖ ^ 2 + 2 * Real.tan θ * (R * conj L).im) * y| ≤ 1 := by
  have him_le : |((R * conj L).im)| ≤ ‖R‖ * ‖L‖ := by
    calc
      |((R * conj L).im)| ≤ ‖R * conj L‖ := Complex.abs_im_le_norm _
      _ = ‖R‖ * ‖L‖ := by rw [norm_mul, Complex.norm_conj]
  have hnorm_b : (‖R‖ ^ 2 - ‖L‖ ^ 2) ^ 2 + (2 * (R * conj L).im) ^ 2 ≤ 1 := by
    have h4 : (2 * (R * conj L).im) ^ 2 ≤ 4 * ‖R‖ ^ 2 * ‖L‖ ^ 2 := by
      have hsq : (2 * (R * conj L).im) ^ 2 ≤ (2 * (‖R‖ * ‖L‖)) ^ 2 := by
        rw [← sq_abs (2 * (R * conj L).im), abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        exact pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_left him_le (by norm_num : (0 : ℝ) ≤ 2)) 2
      linarith
    nlinarith [sq_nonneg (‖R‖ ^ 2 - ‖L‖ ^ 2)]
  have hcos_sq_pos : 0 < Real.cos θ ^ 2 := sq_pos_of_ne_zero hcos
  have hcs : ((‖R‖ ^ 2 - ‖L‖ ^ 2 + 2 * Real.tan θ * (R * conj L).im) * Real.cos θ) ^ 2 ≤ 1 := by
    have htan : Real.tan θ * Real.cos θ = Real.sin θ := by
      rw [Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ hcos]
    have heq : (‖R‖ ^ 2 - ‖L‖ ^ 2 + 2 * Real.tan θ * (R * conj L).im) * Real.cos θ =
        (‖R‖ ^ 2 - ‖L‖ ^ 2) * Real.cos θ + 2 * (R * conj L).im * Real.sin θ := by
      linear_combination (2 * (R * conj L).im) * htan
    rw [heq]
    have hlag : ((‖R‖ ^ 2 - ‖L‖ ^ 2) * Real.cos θ + 2 * (R * conj L).im * Real.sin θ) ^ 2 ≤
        ((‖R‖ ^ 2 - ‖L‖ ^ 2) ^ 2 + (2 * (R * conj L).im) ^ 2) *
          (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by
      nlinarith [sq_nonneg ((‖R‖ ^ 2 - ‖L‖ ^ 2) * Real.sin θ - 2 * (R * conj L).im * Real.cos θ)]
    rw [Real.cos_sq_add_sin_sq, mul_one] at hlag
    exact hlag.trans hnorm_b
  have hprod_le : |‖R‖ ^ 2 - ‖L‖ ^ 2 + 2 * Real.tan θ * (R * conj L).im| * |Real.cos θ| ≤ 1 := by
    rw [← abs_mul]; exact (abs_le_of_sq_le_sq' (by simpa [sq_abs] using hcs) zero_le_one).2
  calc
    |(‖R‖ ^ 2 - ‖L‖ ^ 2 + 2 * Real.tan θ * (R * conj L).im) * y|
      = |‖R‖ ^ 2 - ‖L‖ ^ 2 + 2 * Real.tan θ * (R * conj L).im| * |y| := abs_mul _ _
    _ ≤ |‖R‖ ^ 2 - ‖L‖ ^ 2 + 2 * Real.tan θ * (R * conj L).im| * |Real.cos θ| :=
        mul_le_mul_of_nonneg_left hy (abs_nonneg _)
    _ ≤ 1 := hprod_le

/-- The weighted Konno integrand `w_{θ, R, L}(y) * f_θ(y)` is everywhere nonnegative whenever
`cos θ ≠ 0` and `‖R‖² + ‖L‖² = 1`. -/
theorem konnoDensity_mul_konnoWeight_nonneg {θ : ℝ} (hcos : Real.cos θ ≠ 0) {R L : ℂ}
    (hRL : ‖R‖ ^ 2 + ‖L‖ ^ 2 = 1) (y : ℝ) :
    0 ≤ konnoDensity θ y * konnoWeight θ R L y := by
  by_cases hy : |y| < |Real.cos θ|
  · have hw : 0 ≤ konnoWeight θ R L y := by
      rw [konnoWeight_def]
      linarith [(abs_le.mp (abs_konnoWeight_sub_one_le hcos hRL hy.le)).1]
    exact mul_nonneg (konnoDensity_nonneg θ y) hw
  · simp [konnoDensity_def, hy]

/-- Group-velocity dispersion slope `ω'(k) = sin k * |cos θ| / √(1 - cos² k * cos² θ)`. -/
noncomputable def dispersionSlope (θ k : ℝ) : ℝ :=
  Real.sin k * |Real.cos θ| / Real.sqrt (1 - Real.cos k ^ 2 * Real.cos θ ^ 2)

theorem dispersionSlope_def (θ k : ℝ) :
    dispersionSlope θ k =
      Real.sin k * |Real.cos θ| / Real.sqrt (1 - Real.cos k ^ 2 * Real.cos θ ^ 2) := by rfl

private lemma hasDerivAt_dispersionSlope {θ : ℝ} (hsin : Real.sin θ ≠ 0) (k : ℝ) :
    HasDerivAt (dispersionSlope θ)
      (Real.cos k * |Real.cos θ| * Real.sin θ ^ 2 /
        (1 - Real.cos k ^ 2 * Real.cos θ ^ 2) ^ (3 / 2 : ℝ)) k := by
  have hpos : 0 < 1 - Real.cos k ^ 2 * Real.cos θ ^ 2 := by
    nlinarith [Real.cos_sq_le_one k, Real.cos_sq' θ, sq_pos_of_ne_zero hsin]
  let u : ℝ → ℝ := fun x ↦ 1 - Real.cos x ^ 2 * Real.cos θ ^ 2
  have hu : HasDerivAt u (2 * Real.cos k * Real.sin k * Real.cos θ ^ 2) k := by
    have hc2 : HasDerivAt (fun x ↦ Real.cos x ^ 2) (2 * Real.cos k * (-Real.sin k)) k := by
      simpa [mul_comm] using (Real.hasDerivAt_cos k).fun_pow 2
    simpa [u] using ((hasDerivAt_const k (1 : ℝ)).fun_sub
      (hc2.mul_const (Real.cos θ ^ 2))).congr_deriv (by ring)
  have hsqrt : HasDerivAt (fun x ↦ Real.sqrt (u x))
      ((2 * Real.cos k * Real.sin k * Real.cos θ ^ 2) / (2 * Real.sqrt (u k))) k :=
    hu.sqrt hpos.ne'
  have hnum : HasDerivAt (fun x ↦ Real.sin x * |Real.cos θ|) (Real.cos k * |Real.cos θ|) k :=
    (Real.hasDerivAt_sin k).mul_const |Real.cos θ|
  have hdiv := hnum.div hsqrt (Real.sqrt_pos.mpr hpos).ne'
  refine hdiv.congr_deriv ?_
  have hS_ne : Real.sqrt (u k) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hS_sq : Real.sqrt (u k) ^ 2 = u k := Real.sq_sqrt hpos.le
  have h32 : (u k) ^ (3 / 2 : ℝ) = u k * Real.sqrt (u k) := by
    have hpow : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
    rw [hpow, Real.rpow_add hpos, Real.rpow_one, Real.sqrt_eq_rpow]
  change (Real.cos k * |Real.cos θ| * √(u k) -
      Real.sin k * |Real.cos θ| * (2 * Real.cos k * Real.sin k * Real.cos θ ^ 2 / (2 * √(u k)))) /
      √(u k) ^ 2 =
    Real.cos k * |Real.cos θ| * Real.sin θ ^ 2 / (u k) ^ (3 / 2 : ℝ)
  rw [h32]
  have hcs : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by nlinarith [Real.cos_sq_add_sin_sq θ]
  have hdiff : Real.sqrt (u k) ^ 2 - Real.sin k ^ 2 * Real.cos θ ^ 2 = Real.sin θ ^ 2 := by
    rw [hS_sq]; dsimp only [u]
    calc
      1 - Real.cos k ^ 2 * Real.cos θ ^ 2 - Real.sin k ^ 2 * Real.cos θ ^ 2
        = 1 - (Real.cos k ^ 2 + Real.sin k ^ 2) * Real.cos θ ^ 2 := by ring
      _ = Real.sin θ ^ 2 := by rw [Real.cos_sq_add_sin_sq k, one_mul, hcs]
  have hnum_eq :
      (Real.cos k * |Real.cos θ| * √(u k) -
          Real.sin k * |Real.cos θ| *
            (2 * Real.cos k * Real.sin k * Real.cos θ ^ 2 / (2 * √(u k)))) /
        √(u k) ^ 2 =
      Real.cos k * |Real.cos θ| * Real.sin θ ^ 2 / (u k * √(u k)) := by
    have hsub_u : u k - Real.sin k ^ 2 * Real.cos θ ^ 2 = Real.sin θ ^ 2 := by
      simpa only [hS_sq] using hdiff
    have hu_ne : u k ≠ 0 := hpos.ne'
    have hden_ne : √(u k) ^ 2 ≠ 0 := pow_ne_zero 2 hS_ne
    rw [div_eq_div_iff hden_ne (mul_ne_zero hu_ne hS_ne)]
    calc
      (Real.cos k * |Real.cos θ| * √(u k) -
          Real.sin k * |Real.cos θ| *
            (2 * Real.cos k * Real.sin k * Real.cos θ ^ 2 / (2 * √(u k)))) *
          (u k * √(u k))
        = Real.cos k * |Real.cos θ| * (√(u k) * √(u k)) * u k -
            Real.sin k * |Real.cos θ| * (Real.cos k * Real.sin k * Real.cos θ ^ 2) *
              ((2 * √(u k)) / (2 * √(u k))) * u k := by ring
      _ = Real.cos k * |Real.cos θ| * u k * u k -
            Real.cos k * |Real.cos θ| * (Real.sin k ^ 2 * Real.cos θ ^ 2) * 1 * u k := by
          rw [Real.mul_self_sqrt hpos.le, div_self (mul_ne_zero two_ne_zero hS_ne)]; ring
      _ = Real.cos k * |Real.cos θ| * u k * (u k - Real.sin k ^ 2 * Real.cos θ ^ 2) := by ring
      _ = Real.cos k * |Real.cos θ| * u k * Real.sin θ ^ 2 := by rw [hsub_u]
      _ = Real.cos k * |Real.cos θ| * Real.sin θ ^ 2 * √(u k) ^ 2 := by rw [hS_sq]; ring
  exact hnum_eq

private lemma dispersionSlope_neg_pi_div_two {θ : ℝ} (_hsin : Real.sin θ ≠ 0) :
    dispersionSlope θ (-(Real.pi / 2)) = -|Real.cos θ| := by
  simp [dispersionSlope_def, Real.sin_neg, Real.cos_neg]

private lemma dispersionSlope_pi_div_two {θ : ℝ} (_hsin : Real.sin θ ≠ 0) :
    dispersionSlope θ (Real.pi / 2) = |Real.cos θ| := by
  simp [dispersionSlope_def]

private lemma dispersionSlope_abs_lt {θ : ℝ} (hcos : Real.cos θ ≠ 0) (hsin : Real.sin θ ≠ 0)
    {k : ℝ} (hk : k ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    |dispersionSlope θ k| < |Real.cos θ| := by
  have hpos : 0 < 1 - Real.cos k ^ 2 * Real.cos θ ^ 2 := by
    nlinarith [Real.cos_sq_le_one k, Real.cos_sq' θ, sq_pos_of_ne_zero hsin]
  have hcos_k_pos : 0 < Real.cos k := Real.cos_pos_of_mem_Ioo hk
  have hsq_lt : dispersionSlope θ k ^ 2 < |Real.cos θ| ^ 2 := by
    rw [dispersionSlope_def, div_pow, mul_pow, Real.sq_sqrt hpos.le]
    have hlt1 : Real.sin k ^ 2 < 1 - Real.cos k ^ 2 * Real.cos θ ^ 2 := by
      nlinarith [sq_pos_of_pos hcos_k_pos, sq_pos_of_ne_zero hsin,
        Real.cos_sq_add_sin_sq k, Real.cos_sq_add_sin_sq θ]
    rw [div_lt_iff₀ hpos]
    calc
      Real.sin k ^ 2 * |Real.cos θ| ^ 2
        < (1 - Real.cos k ^ 2 * Real.cos θ ^ 2) * |Real.cos θ| ^ 2 :=
          mul_lt_mul_of_pos_right hlt1 (sq_pos_of_pos (abs_pos.mpr hcos))
      _ = |Real.cos θ| ^ 2 * (1 - Real.cos k ^ 2 * Real.cos θ ^ 2) := mul_comm _ _
  exact sq_lt_sq.mp (by simpa [sq_abs] using hsq_lt)

private lemma konnoDensity_comp_dispersionSlope {θ : ℝ} (hcos : Real.cos θ ≠ 0)
    (hsin : Real.sin θ ≠ 0) {k : ℝ} (hk : k ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    konnoDensity θ (dispersionSlope θ k) *
        (Real.cos k * |Real.cos θ| * Real.sin θ ^ 2 /
          (1 - Real.cos k ^ 2 * Real.cos θ ^ 2) ^ (3 / 2 : ℝ)) =
      1 / Real.pi := by
  have hpos : 0 < 1 - Real.cos k ^ 2 * Real.cos θ ^ 2 := by
    nlinarith [Real.cos_sq_le_one k, Real.cos_sq' θ, sq_pos_of_ne_zero hsin]
  have hcos_k_pos : 0 < Real.cos k := Real.cos_pos_of_mem_Ioo hk
  have h1_sub : 1 - dispersionSlope θ k ^ 2 =
      Real.sin θ ^ 2 / (1 - Real.cos k ^ 2 * Real.cos θ ^ 2) := by
    rw [dispersionSlope_def, div_pow, mul_pow, Real.sq_sqrt hpos.le, sq_abs, one_sub_div hpos.ne']
    congr 1
    calc
      1 - Real.cos k ^ 2 * Real.cos θ ^ 2 - Real.sin k ^ 2 * Real.cos θ ^ 2
        = 1 - (Real.cos k ^ 2 + Real.sin k ^ 2) * Real.cos θ ^ 2 := by ring
      _ = 1 - Real.cos θ ^ 2 := by rw [Real.cos_sq_add_sin_sq k, one_mul]
      _ = Real.sin θ ^ 2 := by nlinarith [Real.cos_sq_add_sin_sq θ]
  have hcos_sub : Real.cos θ ^ 2 - dispersionSlope θ k ^ 2 =
      Real.cos k ^ 2 * Real.cos θ ^ 2 * Real.sin θ ^ 2 /
        (1 - Real.cos k ^ 2 * Real.cos θ ^ 2) := by
    rw [dispersionSlope_def, div_pow, mul_pow, Real.sq_sqrt hpos.le, sq_abs, sub_div' hpos.ne']
    congr 1
    have hk2 : 1 - Real.sin k ^ 2 = Real.cos k ^ 2 := by nlinarith [Real.cos_sq_add_sin_sq k]
    have ht2 : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by nlinarith [Real.cos_sq_add_sin_sq θ]
    calc
      Real.cos θ ^ 2 * (1 - Real.cos k ^ 2 * Real.cos θ ^ 2) - Real.sin k ^ 2 * Real.cos θ ^ 2
        = Real.cos θ ^ 2 * ((1 - Real.sin k ^ 2) - Real.cos k ^ 2 * Real.cos θ ^ 2) := by ring
      _ = Real.cos k ^ 2 * Real.cos θ ^ 2 * (1 - Real.cos θ ^ 2) := by rw [hk2]; ring
      _ = Real.cos k ^ 2 * Real.cos θ ^ 2 * Real.sin θ ^ 2 := by rw [ht2]
  have hsqrt_sub : Real.sqrt (Real.cos θ ^ 2 - dispersionSlope θ k ^ 2) =
      Real.cos k * |Real.cos θ| * |Real.sin θ| /
        Real.sqrt (1 - Real.cos k ^ 2 * Real.cos θ ^ 2) := by
    rw [hcos_sub, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by positivity), Real.sqrt_sq hcos_k_pos.le, Real.sqrt_sq_eq_abs,
      Real.sqrt_sq_eq_abs]
  have h32 : (1 - Real.cos k ^ 2 * Real.cos θ ^ 2) ^ (3 / 2 : ℝ) =
      (1 - Real.cos k ^ 2 * Real.cos θ ^ 2) * Real.sqrt (1 - Real.cos k ^ 2 * Real.cos θ ^ 2) := by
    have hpow : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
    rw [hpow, Real.rpow_add hpos, Real.rpow_one, Real.sqrt_eq_rpow]
  simp only [konnoDensity_def, dispersionSlope_abs_lt hcos hsin hk, ↓reduceIte]
  rw [h1_sub, hsqrt_sub, h32]
  have hS_ne : Real.sqrt (1 - Real.cos k ^ 2 * Real.cos θ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have habs_sin : |Real.sin θ| ≠ 0 := abs_ne_zero.mpr hsin
  have habs_cos : |Real.cos θ| ≠ 0 := abs_ne_zero.mpr hcos
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [← sq_abs (Real.sin θ)]
  field_simp [hpos.ne', hS_ne, hcos_k_pos.ne', habs_sin, habs_cos, hpi_ne]

/-- Exact change-of-variables formula on `(-|cos θ|)..|cos θ|`:
`∫ a in (-|cos θ|)..|cos θ|, g a * konnoDensity θ a = (1 / π) * ∫ k in (-π/2)..(π/2), g (ω'(k))`
for every `g : ℝ → ℝ` whenever `cos θ ≠ 0` and `sin θ ≠ 0`. -/
theorem intervalIntegral_konnoDensity_mul {θ : ℝ} (hcos : Real.cos θ ≠ 0) (hsin : Real.sin θ ≠ 0)
    (g : ℝ → ℝ) :
    (∫ y in (-|Real.cos θ|)..|Real.cos θ|, g y * konnoDensity θ y) =
      (1 / Real.pi) * ∫ k in (-(Real.pi / 2))..(Real.pi / 2), g (dispersionSlope θ k) := by
  let φ' : ℝ → ℝ := fun k ↦
    Real.cos k * |Real.cos θ| * Real.sin θ ^ 2 /
      (1 - Real.cos k ^ 2 * Real.cos θ ^ 2) ^ (3 / 2 : ℝ)
  have hpi2 : -(Real.pi / 2) ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have hcont_slope :
      ContinuousOn (dispersionSlope θ) (Set.uIcc (-(Real.pi / 2)) (Real.pi / 2)) := by
    refine Continuous.continuousOn ?_
    have hpos : ∀ k : ℝ, 0 < 1 - Real.cos k ^ 2 * Real.cos θ ^ 2 := fun k ↦ by
      nlinarith [Real.cos_sq_le_one k, Real.cos_sq' θ, sq_pos_of_ne_zero hsin]
    exact (by fun_prop : Continuous fun k ↦ Real.sin k * |Real.cos θ|).div
      (Continuous.sqrt (by fun_prop)) fun k ↦ (Real.sqrt_pos.mpr (hpos k)).ne'
  have hderiv : ∀ k ∈ Set.Ioo (min (-(Real.pi / 2)) (Real.pi / 2))
      (max (-(Real.pi / 2)) (Real.pi / 2)),
      HasDerivAt (dispersionSlope θ) (φ' k) k := fun k _ ↦ hasDerivAt_dispersionSlope hsin k
  have hnonneg : ∀ k ∈ Set.Ioo (min (-(Real.pi / 2)) (Real.pi / 2))
      (max (-(Real.pi / 2)) (Real.pi / 2)), 0 ≤ φ' k := by
    rw [min_eq_left hpi2, max_eq_right hpi2]
    intro k hk
    have hpos : 0 < 1 - Real.cos k ^ 2 * Real.cos θ ^ 2 := by
      nlinarith [Real.cos_sq_le_one k, Real.cos_sq' θ, sq_pos_of_ne_zero hsin]
    exact div_nonneg (mul_nonneg (mul_nonneg (Real.cos_pos_of_mem_Ioo hk).le (abs_nonneg _))
      (sq_nonneg _)) (Real.rpow_nonneg hpos.le _)
  have hcomp := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg hcont_slope hderiv hnonneg
    (g := fun y ↦ g y * konnoDensity θ y)
  rw [dispersionSlope_neg_pi_div_two hsin, dispersionSlope_pi_div_two hsin] at hcomp
  rw [← hcomp, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae ?_
  have hae_ne : ∀ᵐ k ∂(volume : Measure ℝ), k ≠ Real.pi / 2 := by
    rw [MeasureTheory.ae_iff]
    simp
  filter_upwards [hae_ne] with k hk_ne hk_mem
  rw [Set.uIoc_of_le hpi2] at hk_mem
  have hk_Ioo : k ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨hk_mem.1, lt_of_le_of_ne hk_mem.2 hk_ne⟩
  dsimp only [Function.comp_apply]
  calc
    g (dispersionSlope θ k) * konnoDensity θ (dispersionSlope θ k) * φ' k
      = g (dispersionSlope θ k) * (konnoDensity θ (dispersionSlope θ k) * φ' k) := by ring
    _ = g (dispersionSlope θ k) * (1 / Real.pi) := by
        rw [konnoDensity_comp_dispersionSlope hcos hsin hk_Ioo]
    _ = 1 / Real.pi * g (dispersionSlope θ k) := by ring

/-- When `cos θ ≠ 0` and `sin θ ≠ 0`, `konnoDensity θ` is interval-integrable on
`(-|cos θ|)..|cos θ|`. -/
theorem intervalIntegrable_konnoDensity {θ : ℝ} (hcos : Real.cos θ ≠ 0) (hsin : Real.sin θ ≠ 0) :
    IntervalIntegrable (konnoDensity θ) volume (-|Real.cos θ|) |Real.cos θ| := by
  let φ' : ℝ → ℝ := fun k ↦
    Real.cos k * |Real.cos θ| * Real.sin θ ^ 2 /
      (1 - Real.cos k ^ 2 * Real.cos θ ^ 2) ^ (3 / 2 : ℝ)
  have hpi2 : -(Real.pi / 2) ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have hcont_slope :
      ContinuousOn (dispersionSlope θ) (Set.uIcc (-(Real.pi / 2)) (Real.pi / 2)) := by
    refine Continuous.continuousOn ?_
    have hpos : ∀ k : ℝ, 0 < 1 - Real.cos k ^ 2 * Real.cos θ ^ 2 := fun k ↦ by
      nlinarith [Real.cos_sq_le_one k, Real.cos_sq' θ, sq_pos_of_ne_zero hsin]
    exact (by fun_prop : Continuous fun k ↦ Real.sin k * |Real.cos θ|).div
      (Continuous.sqrt (by fun_prop)) fun k ↦ (Real.sqrt_pos.mpr (hpos k)).ne'
  have hderiv : ∀ k ∈ Set.Ioo (min (-(Real.pi / 2)) (Real.pi / 2))
      (max (-(Real.pi / 2)) (Real.pi / 2)),
      HasDerivAt (dispersionSlope θ) (φ' k) k := fun k _ ↦ hasDerivAt_dispersionSlope hsin k
  have hnonneg : ∀ k ∈ Set.Ioo (min (-(Real.pi / 2)) (Real.pi / 2))
      (max (-(Real.pi / 2)) (Real.pi / 2)), 0 ≤ φ' k := by
    rw [min_eq_left hpi2, max_eq_right hpi2]
    intro k hk
    have hpos : 0 < 1 - Real.cos k ^ 2 * Real.cos θ ^ 2 := by
      nlinarith [Real.cos_sq_le_one k, Real.cos_sq' θ, sq_pos_of_ne_zero hsin]
    exact div_nonneg (mul_nonneg (mul_nonneg (Real.cos_pos_of_mem_Ioo hk).le (abs_nonneg _))
      (sq_nonneg _)) (Real.rpow_nonneg hpos.le _)
  have hint_comp : IntervalIntegrable (fun k ↦ (konnoDensity θ ∘ dispersionSlope θ) k * φ' k)
      volume (-(Real.pi / 2)) (Real.pi / 2) := by
    have h1 : IntervalIntegrable (fun _ : ℝ ↦ (1 / Real.pi : ℝ)) volume
        (-(Real.pi / 2)) (Real.pi / 2) := intervalIntegrable_const
    refine h1.congr_ae ?_
    change ∀ᵐ k ∂(volume.restrict (Set.uIoc (-(Real.pi / 2)) (Real.pi / 2))), _
    rw [ae_restrict_iff' measurableSet_uIoc]
    have hae_ne : ∀ᵐ k ∂(volume : Measure ℝ), k ≠ Real.pi / 2 := by
      rw [MeasureTheory.ae_iff]
      simp
    filter_upwards [hae_ne] with k hk_ne hk_mem
    rw [Set.uIoc_of_le hpi2] at hk_mem
    exact (konnoDensity_comp_dispersionSlope hcos hsin
      ⟨hk_mem.1, lt_of_le_of_ne hk_mem.2 hk_ne⟩).symm
  have hiff := intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg
    hcont_slope hderiv hnonneg (g := konnoDensity θ)
  rw [dispersionSlope_neg_pi_div_two hsin, dispersionSlope_pi_div_two hsin] at hiff
  exact hiff.mp hint_comp

/-- Outside `(-|cos θ|, |cos θ|)`, `konnoDensity θ` vanishes identically. -/
theorem konnoDensity_eq_zero_of_le_abs {θ y : ℝ} (hy : |Real.cos θ| ≤ |y|) :
    konnoDensity θ y = 0 := by
  simp [konnoDensity_def, not_lt.mpr hy]

private lemma abs_ge_cos_of_not_mem_Ioc (θ y : ℝ)
    (hy : y ∉ Set.Ioc (-|Real.cos θ|) |Real.cos θ|) : |Real.cos θ| ≤ |y| := by
  rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hy
  rcases hy with h | h
  · rw [abs_of_nonpos (h.trans (neg_nonpos.mpr (abs_nonneg _)))]; linarith
  · exact h.le.trans (le_abs_self _)

/-- Whenever `cos θ ≠ 0` and `sin θ ≠ 0`, `konnoDensity θ` is globally Bochner integrable
on `ℝ`. -/
theorem integrable_konnoDensity {θ : ℝ} (hcos : Real.cos θ ≠ 0) (hsin : Real.sin θ ≠ 0) :
    Integrable (konnoDensity θ) volume := by
  have hle : -|Real.cos θ| ≤ |Real.cos θ| := neg_le_self (abs_nonneg _)
  have hon : IntegrableOn (konnoDensity θ) (Set.Ioc (-|Real.cos θ|) |Real.cos θ|) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mp
      (intervalIntegrable_konnoDensity hcos hsin)
  have hind : Integrable
      ((Set.Ioc (-|Real.cos θ|) |Real.cos θ|).indicator (konnoDensity θ)) volume :=
    (integrable_indicator_iff measurableSet_Ioc).mpr hon
  refine hind.congr (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [Set.indicator_apply]
  split_ifs with hy
  · rfl
  · exact (konnoDensity_eq_zero_of_le_abs (abs_ge_cos_of_not_mem_Ioc θ y hy)).symm

/-- Continuous-multiplier integrability against `konnoDensity θ`: any function continuous on
`[-|cos θ|, |cos θ|]` is integrable against `konnoDensity θ` both on the interval and on `ℝ`. -/
theorem intervalIntegrable_konnoDensity_mul_continuousOn {θ : ℝ} (hcos : Real.cos θ ≠ 0)
    (hsin : Real.sin θ ≠ 0) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (-|Real.cos θ|) |Real.cos θ|)) :
    IntervalIntegrable (fun y ↦ g y * konnoDensity θ y) volume
      (-|Real.cos θ|) |Real.cos θ| := by
  have hle : -|Real.cos θ| ≤ |Real.cos θ| := neg_le_self (abs_nonneg _)
  obtain ⟨M, hM⟩ := (isCompact_Icc : IsCompact (Set.Icc (-|Real.cos θ|) |Real.cos θ|))
    |>.exists_bound_of_continuousOn hg
  have hdom : IntervalIntegrable (fun y ↦ max M 0 * konnoDensity θ y) volume
      (-|Real.cos θ|) |Real.cos θ| :=
    (intervalIntegrable_konnoDensity hcos hsin).const_mul (max M 0)
  have hmeas : AEStronglyMeasurable (fun y ↦ g y * konnoDensity θ y)
      (volume.restrict (Set.uIoc (-|Real.cos θ|) |Real.cos θ|)) := by
    rw [Set.uIoc_of_le hle]
    have hg_meas : AEStronglyMeasurable g
        (volume.restrict (Set.Ioc (-|Real.cos θ|) |Real.cos θ|)) :=
      (hg.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    have hf_meas : AEStronglyMeasurable (konnoDensity θ)
        (volume.restrict (Set.Ioc (-|Real.cos θ|) |Real.cos θ|)) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mp
        (intervalIntegrable_konnoDensity hcos hsin)).aestronglyMeasurable
    exact hg_meas.mul hf_meas
  refine hdom.mono_fun' hmeas ?_
  rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
  refine Filter.Eventually.of_forall fun y hy ↦ ?_
  rw [Set.uIoc_of_le hle] at hy
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (konnoDensity_nonneg θ y)]
  exact mul_le_mul_of_nonneg_right
    ((hM y (Set.Ioc_subset_Icc_self hy)).trans (le_max_left M 0)) (konnoDensity_nonneg θ y)

/-- Global Bochner integrability of `g * konnoDensity θ` for any function `g : ℝ → ℝ`
continuous on `[-|cos θ|, |cos θ|]`. -/
theorem integrable_konnoDensity_mul_continuousOn {θ : ℝ} (hcos : Real.cos θ ≠ 0)
    (hsin : Real.sin θ ≠ 0) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (-|Real.cos θ|) |Real.cos θ|)) :
    Integrable (fun y ↦ g y * konnoDensity θ y) volume := by
  have hle : -|Real.cos θ| ≤ |Real.cos θ| := neg_le_self (abs_nonneg _)
  have hon : IntegrableOn (fun y ↦ g y * konnoDensity θ y)
      (Set.Ioc (-|Real.cos θ|) |Real.cos θ|) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mp
      (intervalIntegrable_konnoDensity_mul_continuousOn hcos hsin hg)
  have hind : Integrable
      ((Set.Ioc (-|Real.cos θ|) |Real.cos θ|).indicator (fun y ↦ g y * konnoDensity θ y))
      volume :=
    (integrable_indicator_iff measurableSet_Ioc).mpr hon
  refine hind.congr (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [Set.indicator_apply]
  split_ifs with hy
  · rfl
  · simp [konnoDensity_eq_zero_of_le_abs (abs_ge_cos_of_not_mem_Ioc θ y hy)]

/-- Exact global integral evaluation `∫ y, g y * konnoDensity θ y =
(1 / π) * ∫ k in (-π/2)..(π/2), g (ω'(k))` for any `g : ℝ → ℝ` on `[-|cos θ|, |cos θ|]`. -/
theorem integral_konnoDensity_mul_continuousOn {θ : ℝ} (hcos : Real.cos θ ≠ 0)
    (hsin : Real.sin θ ≠ 0) {g : ℝ → ℝ}
    (_hg : ContinuousOn g (Set.Icc (-|Real.cos θ|) |Real.cos θ|)) :
    (∫ y : ℝ, g y * konnoDensity θ y) =
      (1 / Real.pi) * ∫ k in (-(Real.pi / 2))..(Real.pi / 2), g (dispersionSlope θ k) := by
  have hle : -|Real.cos θ| ≤ |Real.cos θ| := neg_le_self (abs_nonneg _)
  have h_eq : (∫ y : ℝ, g y * konnoDensity θ y) =
      ∫ y in (-|Real.cos θ|)..|Real.cos θ|, g y * konnoDensity θ y := by
    rw [intervalIntegral.integral_of_le hle, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [Set.indicator_apply]
    split_ifs with hy
    · rfl
    · simp [konnoDensity_eq_zero_of_le_abs (abs_ge_cos_of_not_mem_Ioc θ y hy)]
  rw [h_eq]
  exact intervalIntegral_konnoDensity_mul hcos hsin g

/-- Konno's density `konnoDensity θ` integrates to `1` over `ℝ` whenever `cos θ ≠ 0` and
`sin θ ≠ 0`. -/
theorem integral_konnoDensity_eq_one {θ : ℝ} (hcos : Real.cos θ ≠ 0) (hsin : Real.sin θ ≠ 0) :
    (∫ y : ℝ, konnoDensity θ y) = 1 := by
  have h1 := integral_konnoDensity_mul_continuousOn hcos hsin
    (g := fun _ ↦ (1 : ℝ)) continuousOn_const
  simp only [one_mul, intervalIntegral.integral_const, sub_neg_eq_add, add_halves,
    smul_eq_mul, mul_one] at h1
  rw [h1, one_div, inv_mul_cancel₀ Real.pi_ne_zero]

/-- Weighted Konno density `konnoDensity θ * konnoWeight θ R L` is globally integrable on `ℝ` and
integrates to `1` whenever `cos θ ≠ 0` and `sin θ ≠ 0`. -/
theorem integrable_konnoDensity_mul_konnoWeight {θ : ℝ} (hcos : Real.cos θ ≠ 0)
    (hsin : Real.sin θ ≠ 0) (R L : ℂ) :
    Integrable (fun y ↦ konnoDensity θ y * konnoWeight θ R L y) volume := by
  have heq : (fun y ↦ konnoDensity θ y * konnoWeight θ R L y) =
      fun y ↦ konnoWeight θ R L y * konnoDensity θ y := funext fun y ↦ mul_comm _ _
  rw [heq]
  exact integrable_konnoDensity_mul_continuousOn hcos hsin
    (by unfold konnoWeight; fun_prop : Continuous (konnoWeight θ R L)).continuousOn

theorem integral_konnoDensity_mul_konnoWeight_eq_one {θ : ℝ} (hcos : Real.cos θ ≠ 0)
    (hsin : Real.sin θ ≠ 0) (R L : ℂ) :
    (∫ y : ℝ, konnoDensity θ y * konnoWeight θ R L y) = 1 := by
  have hmul : (fun y ↦ konnoDensity θ y * konnoWeight θ R L y) =
      fun y ↦ konnoWeight θ R L y * konnoDensity θ y := funext fun y ↦ mul_comm _ _
  rw [hmul, integral_konnoDensity_mul_continuousOn hcos hsin
    (by unfold konnoWeight; fun_prop : Continuous (konnoWeight θ R L)).continuousOn]
  let c : ℝ := ‖R‖ ^ 2 - ‖L‖ ^ 2 + 2 * Real.tan θ * (R * conj L).im
  have hcont_slope : Continuous (dispersionSlope θ) := by
    have hpos : ∀ k : ℝ, 0 < 1 - Real.cos k ^ 2 * Real.cos θ ^ 2 := fun k ↦ by
      nlinarith [Real.cos_sq_le_one k, Real.cos_sq' θ, sq_pos_of_ne_zero hsin]
    exact (by fun_prop : Continuous fun k ↦ Real.sin k * |Real.cos θ|).div
      (Continuous.sqrt (by fun_prop)) fun k ↦ (Real.sqrt_pos.mpr (hpos k)).ne'
  have hint_slope : IntervalIntegrable (dispersionSlope θ) volume (-(Real.pi / 2)) (Real.pi / 2) :=
    hcont_slope.intervalIntegrable _ _
  have hodd : ∫ k in (-(Real.pi / 2))..(Real.pi / 2), dispersionSlope θ k = 0 := by
    have hneg : ∀ k : ℝ, dispersionSlope θ (-k) = -dispersionSlope θ k := fun k ↦ by
      simp only [dispersionSlope_def, Real.sin_neg, Real.cos_neg]; ring
    have hcomp := intervalIntegral.integral_comp_neg (dispersionSlope θ)
      (a := -(Real.pi / 2)) (b := Real.pi / 2)
    simp only [neg_neg] at hcomp
    have heq0 : ∫ k in (-(Real.pi / 2))..(Real.pi / 2), dispersionSlope θ (-k) =
        -∫ k in (-(Real.pi / 2))..(Real.pi / 2), dispersionSlope θ k := by
      simp_rw [hneg, intervalIntegral.integral_neg]
    linarith
  have hsplit : (∫ k in (-(Real.pi / 2))..(Real.pi / 2), konnoWeight θ R L (dispersionSlope θ k)) =
      (∫ _ in (-(Real.pi / 2))..(Real.pi / 2), (1 : ℝ)) +
        c * ∫ k in (-(Real.pi / 2))..(Real.pi / 2), dispersionSlope θ k := by
    simp only [konnoWeight_def]
    change (∫ k in (-(Real.pi / 2))..(Real.pi / 2), 1 + c * dispersionSlope θ k) = _
    rw [intervalIntegral.integral_add intervalIntegrable_const (hint_slope.const_mul c),
      intervalIntegral.integral_const_mul]
  rw [hsplit, hodd, mul_zero, add_zero, intervalIntegral.integral_const, sub_neg_eq_add,
    add_halves, smul_eq_mul, mul_one, one_div, inv_mul_cancel₀ Real.pi_ne_zero]

/-! ### Source discrepancy counterexamples for Section 3.1 (`(3.2)`) and degenerate angles -/

/-- Counterexample in quadrant IV (`θ = 7π / 4`): `konnoDensityLiteral (7π / 4) 0 < 0` because
`(3.2)` omits `|sin θ|`. -/
theorem konnoDensityLiteral_seven_pi_div_four_neg :
    konnoDensityLiteral (7 * Real.pi / 4) 0 < 0 := by
  have hcos : Real.cos (7 * Real.pi / 4) = Real.sqrt 2 / 2 := by
    have h : 7 * Real.pi / 4 = 2 * Real.pi - Real.pi / 4 := by ring
    rw [h, Real.cos_two_pi_sub, Real.cos_pi_div_four]
  have hsin : Real.sin (7 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    have h : 7 * Real.pi / 4 = 2 * Real.pi - Real.pi / 4 := by ring
    rw [h, Real.sin_two_pi_sub, Real.sin_pi_div_four]
  have hcos_pos : 0 < Real.cos (7 * Real.pi / 4) := by rw [hcos]; positivity
  have hsin_neg : Real.sin (7 * Real.pi / 4) < 0 := by
    rw [hsin]; exact neg_lt_zero.mpr (by positivity)
  simp only [konnoDensityLiteral_def, abs_zero, hcos_pos, ↓reduceIte, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
  have hden_pos : 0 < Real.pi * 1 * Real.sqrt (Real.cos (7 * Real.pi / 4) ^ 2) :=
    mul_pos (mul_pos Real.pi_pos one_pos) (Real.sqrt_pos.mpr (sq_pos_of_pos hcos_pos))
  exact div_neg_of_neg_of_pos hsin_neg hden_pos

/-- Counterexample in quadrant II (`θ = 3π / 4`): `konnoDensityLiteral (3π / 4) y = 0` everywhere
because `cos (3π / 4) < 0` in the support test `|y| < cos θ`. -/
theorem konnoDensityLiteral_three_pi_div_four_eq_zero (y : ℝ) :
    konnoDensityLiteral (3 * Real.pi / 4) y = 0 := by
  have hcos : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    have h : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
    rw [h, Real.cos_pi_sub, Real.cos_pi_div_four]
  have hnot : ¬ |y| < Real.cos (3 * Real.pi / 4) := by
    rw [hcos]; linarith [abs_nonneg y, Real.sqrt_nonneg 2]
  simp only [konnoDensityLiteral_def, hnot, ↓reduceIte]

/-- At the degenerate angle `θ = π / 2` (`cos θ = 0`), `konnoDensity (π / 2)` vanishes identically
and fails to integrate to `1`, showing Theorem 3.7 and Corollary 5.2 require `cos θ ≠ 0`. -/
theorem integral_konnoDensity_pi_div_two_ne_one :
    (∫ y : ℝ, konnoDensity (Real.pi / 2) y) ≠ 1 := by
  have hzero : ∀ y : ℝ, konnoDensity (Real.pi / 2) y = 0 := fun y ↦ by
    simp [konnoDensity_def, Real.cos_pi_div_two]
  simp [hzero]

end Papers.arxiv_2510_12038
