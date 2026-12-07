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

public import Papers.arxiv_2510_12038.KonnoDensity

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Fourier Unitary Spectral Calculus and Parseval Moments for Rotation Quantum Walks

This file builds the Fourier-space unitary spectral toolkit supporting Section 3.3.2 Lemma 3.6
of `arXiv:2510.12038v2`: finite propagation speed (`rotQuantumWalk θ (basisVec 0 ξ) n (x, z) = 0`
for `|x| > n`), the exact `B`-branch amplitude bridges, the `2 × 2` Fourier walk matrix
`walkFourierMat θ k` and its Parseval moment formula for `(scaledDeriv n)^[m]`, and the smooth
dispersion phase `dispPhase θ k = arccos(cos k * cos θ)` and spectral eigenprojections
`walkProj θ (±1) k` diagonalizing `(walkFourierMat θ k) ^ n`.

## Main declarations

* `Papers.«arxiv-2510.12038».rotQuantumWalk_basisVec_eq_zero_of_abs_gt`,
  `Papers.«arxiv-2510.12038».sum_norm_sq_rotQuantumWalk_basisVec_le_one`: light-cone finite
  propagation speed and `ℓ²` mass bound.
* `Papers.«arxiv-2510.12038».exp_mul_sum_spectralIntegralB_zero`,
  `Papers.«arxiv-2510.12038».exp_mul_sum_spectralIntegralB_one`: exact bridges between
  `spectralIntegralB` and `rotQuantumWalk θ (basisVec 0 (±1)) n (x, 1)`.
* `Papers.«arxiv-2510.12038».walkFourierMat`, `Papers.«arxiv-2510.12038».scaledDeriv`,
  `Papers.«arxiv-2510.12038».sum_moment_rotQuantumWalk_eq_integral`: Fourier matrix polynomial,
  scaled differentiation `-(I / n) deriv`, and exact moment Parseval identity.
* `Papers.«arxiv-2510.12038».dispDen`, `Papers.«arxiv-2510.12038».dispPhase`,
  `Papers.«arxiv-2510.12038».dispDeriv`, `Papers.«arxiv-2510.12038».walkInvolution`,
  `Papers.«arxiv-2510.12038».walkProj`,
  `Papers.«arxiv-2510.12038».walkFourierMat_pow_eq_spectral`: smooth `C^∞` spectral
  diagonalization of `(walkFourierMat θ k) ^ n` whenever `sin θ ≠ 0`.

## Source correspondence

Supports the stationary-phase / Appendix Fourier proof of Section 3.3.2 Lemma 3.6
(`Section3.tex`, lines 270–294) of `arXiv:2510.12038v2`.
-/

public section

open scoped NNReal ENNReal ComplexConjugate Matrix ContDiff
open MeasureTheory Filter Topology

namespace Papers.arxiv_2510_12038

/-! ### Finite propagation speed, `B`-branch bridge, and Fourier polynomials -/

private lemma fin2_forall_ba {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i : Fin 2, P i
  | 0 => h0
  | 1 => h1

/-- Basis-started homogeneous rotation quantum walks propagate at speed at most `1`:
`rotQuantumWalk θ (basisVec 0 ξ) n (x, z) = 0` whenever `(n : ℤ) < |x|`. -/
theorem rotQuantumWalk_basisVec_eq_zero_of_abs_gt (θ : ℝ) (ξ : ℤˣ) (n : ℕ) (x : ℤ) (z : ℤˣ)
    (hx : (n : ℤ) < |x|) : rotQuantumWalk θ (basisVec 0 ξ) n (x, z) = 0 := by
  induction n generalizing x z with
  | zero =>
    have hx0 : x ≠ 0 := by intro h; simp [h] at hx
    simp [rotQuantumWalk_zero, hx0]
  | succ n ih =>
    rw [rotQuantumWalk_succ, rotWalkOp_apply]
    have habs : (n : ℤ) < |x - (z : ℤ)| := by
      rw [lt_abs] at hx ⊢
      rcases unitsInt_cases z with rfl | rfl <;>
        simp only [Units.val_one, Units.val_neg] <;>
        rcases hx with h | h <;> [left; right; left; right] <;> omega
    rw [ih (x - (z : ℤ)) z habs, ih (x - (z : ℤ)) (-z) habs]
    simp

/-- For any finite set `S : Finset ℤ`, the sum of squared amplitudes over `S` at fixed chirality
is at most `1`. -/
theorem sum_norm_sq_rotQuantumWalk_basisVec_le_one (θ : ℝ) (ξ : ℤˣ) (n : ℕ) (z : ℤˣ)
    (S : Finset ℤ) :
    ∑ x ∈ S, ‖rotQuantumWalk θ (basisVec 0 ξ) n (x, z)‖ ^ 2 ≤ 1 := by
  let ψ : StateSpace := rotQuantumWalk θ (basisVec 0 ξ) n
  have hnorm : ‖ψ‖ = 1 := by simp [ψ]
  have htsum : ∑' p : ℤ × ℤˣ, ‖ψ p‖ ^ 2 = 1 := by
    rw [← norm_sq_eq_tsum_state ψ, hnorm, one_pow]
  have hsum_img : ∑ x ∈ S, ‖ψ (x, z)‖ ^ 2 =
      ∑ p ∈ S.image (fun x : ℤ ↦ (x, z)), ‖ψ p‖ ^ 2 := by
    rw [Finset.sum_image]
    intro a _ b _ hab
    exact (Prod.mk.inj hab).1
  rw [hsum_img, ← htsum]
  exact (summable_norm_sq_state ψ).sum_le_tsum _ (fun _ _ ↦ sq_nonneg _)

/-- Exact `B`-branch bridge for `s = 0`:
`exp(n θ) * ∑ j, spectralIntegralB θ n 0 x j = (1 / 2) * rotQuantumWalk θ (basisVec 0 1) n (x, 1)`.
-/
theorem exp_mul_sum_spectralIntegralB_zero (θ : ℝ) (n : ℕ) (x : ℤ) :
    Complex.exp ((n : ℂ) * (θ : ℂ)) * ∑ j : Fin 2, spectralIntegralB θ n 0 x j =
      (1 / 2 : ℂ) * rotQuantumWalk θ (basisVec 0 1) n (x, 1) := by
  have h := rotQuantumWalk_basisVec_eq_spectralIntegralB θ 1 n x 1
  simp only [↓reduceIte, Units.val_one, mul_one] at h
  rw [h]; ring

/-- Exact `B`-branch bridge for `s = 1`:
`exp(n θ) * ∑ j, spectralIntegralB θ n 1 x j` equals
`(-I / 2) * rotQuantumWalk θ (basisVec 0 (-1)) n (x, 1)`. -/
theorem exp_mul_sum_spectralIntegralB_one (θ : ℝ) (n : ℕ) (x : ℤ) :
    Complex.exp ((n : ℂ) * (θ : ℂ)) * ∑ j : Fin 2, spectralIntegralB θ n 1 x j =
      (-Complex.I / 2 : ℂ) * rotQuantumWalk θ (basisVec 0 (-1)) n (x, 1) := by
  have h := rotQuantumWalk_basisVec_eq_spectralIntegralB θ (-1) n x 1
  simp only [show (1 : ℤˣ) ≠ -1 by decide, ↓reduceIte, Units.val_one, mul_one] at h
  rw [h]
  calc
    Complex.exp ((n : ℂ) * (θ : ℂ)) * ∑ j : Fin 2, spectralIntegralB θ n 1 x j
      = (-Complex.I ^ 2) *
          (Complex.exp ((n : ℂ) * (θ : ℂ)) * ∑ j : Fin 2, spectralIntegralB θ n 1 x j) := by
            rw [Complex.I_sq]; ring
    _ = (-Complex.I / 2) *
          (2 * Complex.I * Complex.exp ((n : ℂ) * (θ : ℂ)) *
            ∑ j : Fin 2, spectralIntegralB θ n 1 x j) := by ring

/-- Explicit `2 × 2` Fourier walk matrix `diag(e^{ik}, e^{-ik}) e^{i θ σ₁}` for spectral
calculus. -/
noncomputable def walkFourierMat (θ k : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦ match i, j with
    | 0, 0 => Complex.exp (Complex.I * (k : ℂ)) * (Real.cos θ : ℂ)
    | 0, 1 => Complex.exp (Complex.I * (k : ℂ)) * (Complex.I * (Real.sin θ : ℂ))
    | 1, 0 => Complex.exp (-Complex.I * (k : ℂ)) * (Complex.I * (Real.sin θ : ℂ))
    | 1, 1 => Complex.exp (-Complex.I * (k : ℂ)) * (Real.cos θ : ℂ)

theorem walkFourierMat_def (θ k : ℝ) :
    walkFourierMat θ k = Matrix.of fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => Complex.exp (Complex.I * (k : ℂ)) * (Real.cos θ : ℂ)
      | 0, 1 => Complex.exp (Complex.I * (k : ℂ)) * (Complex.I * (Real.sin θ : ℂ))
      | 1, 0 => Complex.exp (-Complex.I * (k : ℂ)) * (Complex.I * (Real.sin θ : ℂ))
      | 1, 1 => Complex.exp (-Complex.I * (k : ℂ)) * (Real.cos θ : ℂ) := by rfl

/-- Exact finite-sum Fourier polynomial representation of `(walkFourierMat θ k) ^ n`. -/
theorem walkFourierMat_pow_eq_sum_rotQuantumWalk (θ k : ℝ) (ξ : ℤˣ) (n : ℕ) (z : ℤˣ) :
    ((walkFourierMat θ k) ^ n) (fin2OfUnitsInt z) (fin2OfUnitsInt ξ) =
      ∑ x ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        rotQuantumWalk θ (basisVec 0 ξ) n (x, z) *
          Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) := by
  induction n generalizing z with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, Nat.cast_zero, neg_zero, Finset.Icc_self,
      Finset.sum_singleton, rotQuantumWalk_zero, basisVec_apply, Prod.mk.injEq, true_and,
      Int.cast_zero, mul_zero, Complex.exp_zero, mul_one]
    rcases unitsInt_cases z with rfl | rfl <;> rcases unitsInt_cases ξ with rfl | rfl <;> simp
  | succ n ih =>
    have hshift : ∀ w : ℤˣ,
        ∑ x ∈ Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ),
            rotQuantumWalk θ (basisVec 0 ξ) n (x - (z : ℤ), w) *
              Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) =
          Complex.exp (Complex.I * (k : ℂ) * ((z : ℤ) : ℂ)) *
            ∑ y ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
              rotQuantumWalk θ (basisVec 0 ξ) n (y, w) *
                Complex.exp (Complex.I * (k : ℂ) * (y : ℂ)) := fun w ↦ by
      have hsub : (Finset.Icc (-(n : ℤ)) (n : ℤ)).image (fun y : ℤ ↦ y + (z : ℤ)) ⊆
          Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ) := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
        rw [Finset.mem_Icc] at hy ⊢
        rcases unitsInt_cases z with rfl | rfl <;>
          simp only [Units.val_one, Units.val_neg] at * <;> omega
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_image (fun a _ b _ hab ↦ by omega), Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        have hyz : y + (z : ℤ) - (z : ℤ) = y := by ring
        rw [hyz, Int.cast_add, mul_add, Complex.exp_add]; ring
      · intro x hx hnot
        have hgt : (n : ℤ) < |x - (z : ℤ)| := by
          by_contra hle
          apply hnot
          refine Finset.mem_image.mpr ⟨x - (z : ℤ), Finset.mem_Icc.mpr ?_, by ring⟩
          exact abs_le.mp (not_lt.mp hle)
        rw [rotQuantumWalk_basisVec_eq_zero_of_abs_gt θ ξ n (x - (z : ℤ)) w hgt, zero_mul]
    have hstep :
        ∑ x ∈ Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ),
            rotQuantumWalk θ (basisVec 0 ξ) (n + 1) (x, z) *
              Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) =
          (Real.cos θ : ℂ) * (Complex.exp (Complex.I * (k : ℂ) * ((z : ℤ) : ℂ)) *
              ((walkFourierMat θ k) ^ n) (fin2OfUnitsInt z) (fin2OfUnitsInt ξ)) +
            (Complex.I * (Real.sin θ : ℂ)) *
              (Complex.exp (Complex.I * (k : ℂ) * ((z : ℤ) : ℂ)) *
                ((walkFourierMat θ k) ^ n) (fin2OfUnitsInt (-z)) (fin2OfUnitsInt ξ)) := by
      simp only [rotQuantumWalk_succ, rotWalkOp_apply, add_mul, Finset.sum_add_distrib]
      have hlhs1 :
          ∑ x ∈ Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ),
              (Real.cos θ : ℂ) * rotQuantumWalk θ (basisVec 0 ξ) n (x - (z : ℤ), z) *
                Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) =
            (Real.cos θ : ℂ) * (Complex.exp (Complex.I * (k : ℂ) * ((z : ℤ) : ℂ)) *
              ((walkFourierMat θ k) ^ n) (fin2OfUnitsInt z) (fin2OfUnitsInt ξ)) := by
        rw [Finset.sum_congr rfl (fun x _ ↦ mul_assoc _ _ _), ← Finset.mul_sum, hshift z, ih z]
      have hlhs2 :
          ∑ x ∈ Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ),
              Complex.I * (Real.sin θ : ℂ) * rotQuantumWalk θ (basisVec 0 ξ) n (x - (z : ℤ), -z) *
                Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) =
            (Complex.I * (Real.sin θ : ℂ)) *
              (Complex.exp (Complex.I * (k : ℂ) * ((z : ℤ) : ℂ)) *
                ((walkFourierMat θ k) ^ n) (fin2OfUnitsInt (-z)) (fin2OfUnitsInt ξ)) := by
        rw [Finset.sum_congr rfl (fun x _ ↦ mul_assoc _ _ _), ← Finset.mul_sum, hshift (-z),
          ih (-z)]
      rw [hlhs1, hlhs2]
    rw [hstep, pow_succ', Matrix.mul_apply, Fin.sum_univ_two]
    rcases unitsInt_cases z with rfl | rfl
    · simp only [fin2OfUnitsInt_one, fin2OfUnitsInt_neg_one, Units.val_one, Int.cast_one, mul_one,
        walkFourierMat, Matrix.of_apply]
      ring
    · simp only [fin2OfUnitsInt_neg_one, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
        mul_neg, mul_one, show (-(-1 : ℤˣ)) = 1 by decide, fin2OfUnitsInt_one,
        walkFourierMat, Matrix.of_apply]
      have hneg : -(Complex.I * (k : ℂ)) = -Complex.I * (k : ℂ) := by ring
      rw [hneg]; ring

/-! ### Exact Parseval identity and iterated Fourier differentiation -/

private lemma intervalIntegral_finset_sum_ba {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → ℝ → E} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hfi : IntervalIntegrable (f i) volume a b := hf i (Finset.mem_insert_self i s)
    have hfs : IntervalIntegrable (fun x ↦ ∑ j ∈ s, f j x) volume a b := by
      convert IntervalIntegrable.sum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj) using 1
      ext x; simp
    simp_rw [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add hfi hfs, ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))]

private lemma integral_exp_I_mul_int (m : ℤ) :
    (1 / (2 * (Real.pi : ℂ))) *
      ∫ k in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (k : ℂ) * (m : ℂ)) =
      if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp only [Int.cast_zero, mul_zero, Complex.exp_zero, intervalIntegral.integral_const,
      sub_neg_eq_add, ← two_mul, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat,
      ↓reduceIte]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hpi]
  · simp only [hm, ↓reduceIte]
    let c : ℂ := Complex.I * (m : ℂ)
    have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)
    let F : ℝ → ℂ := fun k ↦ c⁻¹ * Complex.exp (c * (k : ℂ))
    have hderiv : ∀ k ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt F (Complex.exp (Complex.I * (k : ℂ) * (m : ℂ))) k := fun k _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ c * (x : ℂ)) c k := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := k)).const_mul c
      refine (h1.cexp.const_mul c⁻¹).congr_deriv ?_
      dsimp only [c]
      rw [show (Complex.I * (m : ℂ))⁻¹ * (Complex.exp (Complex.I * (m : ℂ) * (k : ℂ)) *
          (Complex.I * (m : ℂ))) =
        Complex.exp (Complex.I * (m : ℂ) * (k : ℂ)) *
          ((Complex.I * (m : ℂ))⁻¹ * (Complex.I * (m : ℂ))) by ring,
        inv_mul_cancel₀ hc, mul_one]
      congr 1; ring
    have hint : IntervalIntegrable (fun k : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (m : ℂ)))
        volume (-Real.pi) Real.pi := (by fun_prop : Continuous _).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hper : F Real.pi - F (-Real.pi) = 0 := by
      dsimp only [F, c]
      have h1 : Complex.I * (m : ℂ) * (Real.pi : ℂ) =
          Complex.I * (m : ℂ) * ((-Real.pi : ℝ) : ℂ) +
            (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        rw [Complex.ofReal_neg]; ring
      rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, sub_self]
    rw [hper, mul_zero]

private lemma parseval_finset_trig (S : Finset ℤ) (c d : ℤ → ℂ) :
    (1 / (2 * (Real.pi : ℂ))) *
      ∫ k in (-Real.pi)..Real.pi,
        (∑ x ∈ S, c x * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) *
          conj (∑ y ∈ S, d y * Complex.exp (Complex.I * (k : ℂ) * (y : ℂ))) =
      ∑ x ∈ S, c x * conj (d x) := by
  have hprod : ∀ k : ℝ,
      (∑ x ∈ S, c x * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) *
        conj (∑ y ∈ S, d y * Complex.exp (Complex.I * (k : ℂ) * (y : ℂ))) =
      ∑ x ∈ S, ∑ y ∈ S,
        (c x * conj (d y)) * Complex.exp (Complex.I * (k : ℂ) * ((x - y : ℤ) : ℂ)) := fun k ↦ by
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [map_mul, ← Complex.exp_conj]
    have hconj : conj (Complex.I * (k : ℂ) * (y : ℂ)) = -(Complex.I * (k : ℂ) * (y : ℂ)) := by
      simp
    rw [hconj]
    calc
      c x * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) *
          (conj (d y) * Complex.exp (-(Complex.I * (k : ℂ) * (y : ℂ))))
        = (c x * conj (d y)) *
            (Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) *
              Complex.exp (-(Complex.I * (k : ℂ) * (y : ℂ)))) := by ring
      _ = (c x * conj (d y)) * Complex.exp (Complex.I * (k : ℂ) * ((x - y : ℤ) : ℂ)) := by
          rw [← Complex.exp_add]; congr 2; push_cast; ring
  simp_rw [hprod]
  rw [intervalIntegral_finset_sum_ba]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [intervalIntegral_finset_sum_ba]
    · rw [Finset.mul_sum]
      have hterm : ∀ y ∈ S,
          (1 / (2 * (Real.pi : ℂ))) *
            ∫ k in (-Real.pi)..Real.pi,
              c x * conj (d y) * Complex.exp (Complex.I * (k : ℂ) * ((x - y : ℤ) : ℂ)) =
            if y = x then c x * conj (d x) else 0 := fun y _ ↦ by
        rw [intervalIntegral.integral_const_mul,
          show (1 / (2 * (Real.pi : ℂ))) * (c x * conj (d y) *
              ∫ k in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (k : ℂ) * ((x - y : ℤ) : ℂ))) =
            c x * conj (d y) * ((1 / (2 * (Real.pi : ℂ))) *
              ∫ k in (-Real.pi)..Real.pi,
                Complex.exp (Complex.I * (k : ℂ) * ((x - y : ℤ) : ℂ))) by ring,
          integral_exp_I_mul_int (x - y)]
        by_cases hyx : y = x
        · subst hyx; simp
        · have hne : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hyx)
          simp [hyx, hne]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' S x]
      simp [hx]
    · intro y _
      exact (by fun_prop : Continuous _).intervalIntegrable _ _
  · intro x _
    exact (by fun_prop : Continuous _).intervalIntegrable _ _

/-- Scaled Fourier differentiation operator `D_n f = -(I / n) * deriv f`. -/
noncomputable def scaledDeriv (n : ℕ) (f : ℝ → ℂ) : ℝ → ℂ :=
  fun k ↦ -(Complex.I / (n : ℂ)) * deriv f k

theorem scaledDeriv_def (n : ℕ) (f : ℝ → ℂ) (k : ℝ) :
    scaledDeriv n f k = -(Complex.I / (n : ℂ)) * deriv f k := by rfl

private lemma scaledDeriv_iter_trig (S : Finset ℤ) (c : ℤ → ℂ) {n : ℕ} (_hn : 1 ≤ n) (m : ℕ) :
    (scaledDeriv n)^[m] (fun k : ℝ ↦ ∑ x ∈ S, c x * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) =
      fun k : ℝ ↦ ∑ x ∈ S,
        (((x : ℝ) / (n : ℝ)) ^ m : ℂ) * c x * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) := by
  induction m with
  | zero =>
    ext k; simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    ext k
    dsimp only [scaledDeriv]
    have hderiv_term : ∀ x ∈ S,
        HasDerivAt (fun t : ℝ ↦ (((x : ℝ) / (n : ℝ)) ^ m : ℂ) * c x *
            Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)))
          ((((x : ℝ) / (n : ℝ)) ^ m : ℂ) * c x *
            (Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) * (Complex.I * (x : ℂ)))) k :=
      fun x _ ↦ by
        have h1 : HasDerivAt (fun t : ℝ ↦ Complex.I * (t : ℂ) * (x : ℂ))
            (Complex.I * (x : ℂ)) k := by
          have h0 := (Complex.ofRealCLM.hasDerivAt (x := k)).const_mul Complex.I |>.mul_const
            (x : ℂ)
          simpa using h0
        exact h1.cexp.const_mul _
    rw [(HasDerivAt.fun_sum hderiv_term).deriv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hI2 : -(Complex.I * Complex.I) = (1 : ℂ) := by
      rw [show Complex.I * Complex.I = Complex.I ^ 2 by ring, Complex.I_sq]; ring
    push_cast
    rw [pow_succ]
    calc
      -(Complex.I / (n : ℂ)) *
          (((x : ℂ) / (n : ℂ)) ^ m * c x *
            (Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) * (Complex.I * (x : ℂ))))
        = (-(Complex.I * Complex.I)) *
            (((x : ℂ) / (n : ℂ)) ^ m * ((x : ℂ) / (n : ℂ)) * c x *
              Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) := by ring
      _ = _ := by rw [hI2, one_mul]

/-- Exact moment Parseval formula for basis-started rotation walk amplitudes at `z = 1`. -/
theorem sum_moment_rotQuantumWalk_eq_integral (θ : ℝ) (ξ₁ ξ₂ : ℤˣ) {n : ℕ} (hn : 1 ≤ n)
    (m : ℕ) :
    ∑ x ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        (((x : ℝ) / (n : ℝ)) ^ m : ℂ) *
          (rotQuantumWalk θ (basisVec 0 ξ₁) n (x, 1) *
            conj (rotQuantumWalk θ (basisVec 0 ξ₂) n (x, 1))) =
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ k in (-Real.pi)..Real.pi,
          ((scaledDeriv n)^[m]
              (fun t ↦ ((walkFourierMat θ t) ^ n) 0 (fin2OfUnitsInt ξ₁)) k) *
            conj (((walkFourierMat θ k) ^ n) 0 (fin2OfUnitsInt ξ₂)) := by
  have h1 : (fun t : ℝ ↦ ((walkFourierMat θ t) ^ n) 0 (fin2OfUnitsInt ξ₁)) =
      fun t : ℝ ↦ ∑ x ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        rotQuantumWalk θ (basisVec 0 ξ₁) n (x, 1) *
          Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) := by
    ext t
    simpa [fin2OfUnitsInt_one] using walkFourierMat_pow_eq_sum_rotQuantumWalk θ t ξ₁ n 1
  have h2 : ∀ k : ℝ, ((walkFourierMat θ k) ^ n) 0 (fin2OfUnitsInt ξ₂) =
      ∑ x ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        rotQuantumWalk θ (basisVec 0 ξ₂) n (x, 1) *
          Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) := fun k ↦ by
    simpa [fin2OfUnitsInt_one] using walkFourierMat_pow_eq_sum_rotQuantumWalk θ k ξ₂ n 1
  rw [h1, scaledDeriv_iter_trig _ _ hn m]
  simp_rw [h2]
  have hp := parseval_finset_trig (Finset.Icc (-(n : ℤ)) (n : ℤ))
    (fun x ↦ (((x : ℝ) / (n : ℝ)) ^ m : ℂ) * rotQuantumWalk θ (basisVec 0 ξ₁) n (x, 1))
    (fun x ↦ rotQuantumWalk θ (basisVec 0 ξ₂) n (x, 1))
  rw [hp]
  refine Finset.sum_congr rfl fun x _ ↦ by ring

/-! ### Spectral decomposition of `walkFourierMat θ k` -/

/-- Dispersion denominator `√(1 - cos² k * cos² θ)`. -/
noncomputable def dispDen (θ k : ℝ) : ℝ :=
  Real.sqrt (1 - Real.cos k ^ 2 * Real.cos θ ^ 2)

/-- Dispersion phase `ω(k) = arccos(cos k * cos θ)`. -/
noncomputable def dispPhase (θ k : ℝ) : ℝ :=
  Real.arccos (Real.cos k * Real.cos θ)

/-- Signed group-velocity derivative `ω'(k) = sin k * cos θ / dispDen θ k`. -/
noncomputable def dispDeriv (θ k : ℝ) : ℝ :=
  Real.sin k * Real.cos θ / dispDen θ k

theorem dispDen_def (θ k : ℝ) :
    dispDen θ k = Real.sqrt (1 - Real.cos k ^ 2 * Real.cos θ ^ 2) := by rfl

theorem dispPhase_def (θ k : ℝ) :
    dispPhase θ k = Real.arccos (Real.cos k * Real.cos θ) := by rfl

theorem dispDeriv_def (θ k : ℝ) :
    dispDeriv θ k = Real.sin k * Real.cos θ / dispDen θ k := by rfl

private lemma one_sub_cos_sq_cos_sq_pos {θ : ℝ} (hsin : Real.sin θ ≠ 0) (k : ℝ) :
    0 < 1 - Real.cos k ^ 2 * Real.cos θ ^ 2 := by
  nlinarith [Real.cos_sq_le_one k, Real.cos_sq' θ, sq_pos_of_ne_zero hsin]

/-- Positivity of `dispDen θ k` when `sin θ ≠ 0`. -/
theorem dispDen_pos {θ : ℝ} (hsin : Real.sin θ ≠ 0) (k : ℝ) : 0 < dispDen θ k :=
  Real.sqrt_pos.mpr (one_sub_cos_sq_cos_sq_pos hsin k)

/-- Exact square of `dispDen θ k` when `sin θ ≠ 0`. -/
theorem dispDen_sq {θ : ℝ} (hsin : Real.sin θ ≠ 0) (k : ℝ) :
    dispDen θ k ^ 2 = 1 - Real.cos k ^ 2 * Real.cos θ ^ 2 :=
  Real.sq_sqrt (one_sub_cos_sq_cos_sq_pos hsin k).le

/-- Strict bound `|cos k * cos θ| < 1` when `sin θ ≠ 0`. -/
theorem abs_cos_mul_cos_lt_one {θ : ℝ} (hsin : Real.sin θ ≠ 0) (k : ℝ) :
    |Real.cos k * Real.cos θ| < 1 := by
  have hsq : (Real.cos k * Real.cos θ) ^ 2 < 1 ^ 2 := by
    have hpos := one_sub_cos_sq_cos_sq_pos hsin k
    nlinarith
  have hlt := sq_lt_sq.mp hsq
  rwa [abs_one] at hlt

/-- Identity `cos (dispPhase θ k) = cos k * cos θ` when `sin θ ≠ 0`. -/
theorem cos_dispPhase {θ : ℝ} (hsin : Real.sin θ ≠ 0) (k : ℝ) :
    Real.cos (dispPhase θ k) = Real.cos k * Real.cos θ := by
  have h := abs_le.mp (abs_cos_mul_cos_lt_one hsin k).le
  exact Real.cos_arccos h.1 h.2

/-- Identity `sin (dispPhase θ k) = dispDen θ k`. -/
theorem sin_dispPhase {θ : ℝ} (k : ℝ) :
    Real.sin (dispPhase θ k) = dispDen θ k := by
  rw [dispPhase, Real.sin_arccos, dispDen, mul_pow]

/-- Differentiability of `dispPhase θ` with derivative `dispDeriv θ` when `sin θ ≠ 0`. -/
theorem hasDerivAt_dispPhase {θ : ℝ} (hsin : Real.sin θ ≠ 0) (k : ℝ) :
    HasDerivAt (dispPhase θ) (dispDeriv θ k) k := by
  have hlt := abs_cos_mul_cos_lt_one hsin k
  have hne1 : Real.cos k * Real.cos θ ≠ -1 := by linarith [(abs_lt.mp hlt).1]
  have hne2 : Real.cos k * Real.cos θ ≠ 1 := by linarith [(abs_lt.mp hlt).2]
  have hinner : HasDerivAt (fun t : ℝ ↦ Real.cos t * Real.cos θ) (-Real.sin k * Real.cos θ) k :=
    (Real.hasDerivAt_cos k).mul_const (Real.cos θ)
  have hcomp := (Real.hasDerivAt_arccos hne1 hne2).comp k hinner
  refine hcomp.congr_deriv ?_
  dsimp only [dispDeriv, dispDen]
  rw [mul_pow]; ring

/-- `C^∞` smoothness of `dispDen θ` when `sin θ ≠ 0`. -/
theorem contDiff_dispDen {θ : ℝ} (hsin : Real.sin θ ≠ 0) : ContDiff ℝ ∞ (dispDen θ) := by
  refine ContDiff.sqrt ?_ (fun k ↦ (one_sub_cos_sq_cos_sq_pos hsin k).ne')
  exact contDiff_const.sub ((Real.contDiff_cos.pow 2).mul contDiff_const)

/-- `C^∞` smoothness of `dispDeriv θ` when `sin θ ≠ 0`. -/
theorem contDiff_dispDeriv {θ : ℝ} (hsin : Real.sin θ ≠ 0) : ContDiff ℝ ∞ (dispDeriv θ) := by
  exact (Real.contDiff_sin.mul contDiff_const).div (contDiff_dispDen hsin)
    (fun k ↦ (dispDen_pos hsin k).ne')

/-- Odd symmetry `dispDeriv θ (-k) = -dispDeriv θ k`. -/
theorem dispDeriv_neg (θ k : ℝ) : dispDeriv θ (-k) = -dispDeriv θ k := by
  simp only [dispDeriv, dispDen, Real.sin_neg, Real.cos_neg]; ring

/-- Self-adjoint involution factor in the spectral decomposition of `walkFourierMat θ k`. -/
noncomputable def walkInvolution (θ k : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / (dispDen θ k : ℂ))) •
    Matrix.of fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => ((Real.sin k * Real.cos θ : ℝ) : ℂ)
      | 0, 1 => Complex.exp (Complex.I * (k : ℂ)) * (Real.sin θ : ℂ)
      | 1, 0 => Complex.exp (-Complex.I * (k : ℂ)) * (Real.sin θ : ℂ)
      | 1, 1 => -((Real.sin k * Real.cos θ : ℝ) : ℂ)

/-- Spectral eigenprojection `(1 / 2) • (I + σ • walkInvolution θ k)` of `walkFourierMat θ k`. -/
noncomputable def walkProj (θ : ℝ) (σ : ℝ) (k : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / 2 : ℂ)) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + (σ : ℂ) • walkInvolution θ k)

theorem walkProj_zero_zero (θ σ k : ℝ) :
    walkProj θ σ k 0 0 = (1 / 2 : ℂ) * (1 + (σ : ℂ) * (dispDeriv θ k : ℂ)) := by
  simp only [walkProj, walkInvolution, dispDeriv, Matrix.smul_apply, Matrix.add_apply,
    Matrix.one_apply, ↓reduceIte, Matrix.of_apply, smul_eq_mul, Complex.ofReal_div,
    Complex.ofReal_mul]
  ring

theorem walkProj_zero_one (θ σ k : ℝ) :
    walkProj θ σ k 0 1 =
      (1 / 2 : ℂ) * ((σ : ℂ) * ((1 / (dispDen θ k : ℂ)) *
        (Complex.exp (Complex.I * (k : ℂ)) * (Real.sin θ : ℂ)))) := by
  simp only [walkProj, walkInvolution, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
    show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte, Matrix.of_apply, smul_eq_mul, zero_add]

private lemma walkInvolution_sq {θ : ℝ} (hsin : Real.sin θ ≠ 0) (k : ℝ) :
    walkInvolution θ k * walkInvolution θ k = 1 := by
  have hden_ne : (dispDen θ k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (dispDen_pos hsin k).ne'
  have hsq : (dispDen θ k : ℂ) ^ 2 =
      (Real.sin k : ℂ) ^ 2 * (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 := by
    have hr : dispDen θ k ^ 2 = Real.sin k ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2 := by
      rw [dispDen_sq hsin k]
      nlinarith [Real.cos_sq_add_sin_sq k, Real.cos_sq_add_sin_sq θ]
    exact_mod_cast hr
  have hexp : Complex.exp (Complex.I * (k : ℂ)) * Complex.exp (-Complex.I * (k : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  refine Matrix.ext (fin2_forall_ba ?_ ?_) <;> refine fin2_forall_ba ?_ ?_ <;>
    simp only [walkInvolution, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply,
      Matrix.of_apply, Matrix.one_apply, ↓reduceIte, show (0 : Fin 2) ≠ 1 by decide,
      show (1 : Fin 2) ≠ 0 by decide, smul_eq_mul, Complex.ofReal_mul]
  · calc
      1 / (dispDen θ k : ℂ) * ((Real.sin k : ℂ) * (Real.cos θ : ℂ)) *
            (1 / (dispDen θ k : ℂ) * ((Real.sin k : ℂ) * (Real.cos θ : ℂ))) +
          1 / (dispDen θ k : ℂ) * (Complex.exp (Complex.I * (k : ℂ)) * (Real.sin θ : ℂ)) *
            (1 / (dispDen θ k : ℂ) * (Complex.exp (-Complex.I * (k : ℂ)) * (Real.sin θ : ℂ)))
        = ((Real.sin k : ℂ) ^ 2 * (Real.cos θ : ℂ) ^ 2 +
            (Complex.exp (Complex.I * (k : ℂ)) * Complex.exp (-Complex.I * (k : ℂ))) *
              (Real.sin θ : ℂ) ^ 2) / (dispDen θ k : ℂ) ^ 2 := by ring
      _ = 1 := by rw [hexp, one_mul, ← hsq, div_self (pow_ne_zero 2 hden_ne)]
  · ring
  · ring
  · calc
      1 / (dispDen θ k : ℂ) * (Complex.exp (-Complex.I * (k : ℂ)) * (Real.sin θ : ℂ)) *
            (1 / (dispDen θ k : ℂ) * (Complex.exp (Complex.I * (k : ℂ)) * (Real.sin θ : ℂ))) +
          1 / (dispDen θ k : ℂ) * -((Real.sin k : ℂ) * (Real.cos θ : ℂ)) *
            (1 / (dispDen θ k : ℂ) * -((Real.sin k : ℂ) * (Real.cos θ : ℂ)))
        = ((Real.sin k : ℂ) ^ 2 * (Real.cos θ : ℂ) ^ 2 +
            (Complex.exp (Complex.I * (k : ℂ)) * Complex.exp (-Complex.I * (k : ℂ))) *
              (Real.sin θ : ℂ) ^ 2) / (dispDen θ k : ℂ) ^ 2 := by ring
      _ = 1 := by rw [hexp, one_mul, ← hsq, div_self (pow_ne_zero 2 hden_ne)]

private lemma walkFourierMat_eq_spectral {θ : ℝ} (hsin : Real.sin θ ≠ 0) (k : ℝ) :
    walkFourierMat θ k =
      Complex.exp (Complex.I * (dispPhase θ k : ℂ)) • walkProj θ 1 k +
        Complex.exp (-Complex.I * (dispPhase θ k : ℂ)) • walkProj θ (-1) k := by
  have hden_ne : (dispDen θ k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (dispDen_pos hsin k).ne'
  have heul_p : Complex.exp (Complex.I * (dispPhase θ k : ℂ)) =
      (Real.cos (dispPhase θ k) : ℂ) + Complex.I * (Real.sin (dispPhase θ k) : ℂ) := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
  have heul_m : Complex.exp (-Complex.I * (dispPhase θ k : ℂ)) =
      (Real.cos (dispPhase θ k) : ℂ) - Complex.I * (Real.sin (dispPhase θ k) : ℂ) := by
    rw [show -Complex.I * (dispPhase θ k : ℂ) = ((-(dispPhase θ k) : ℝ) : ℂ) * Complex.I by
      simp [mul_comm], Complex.exp_mul_I]
    simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
  have hek_p : Complex.exp (Complex.I * (k : ℂ)) =
      (Real.cos k : ℂ) + Complex.I * (Real.sin k : ℂ) := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
  have hek_m : Complex.exp (-Complex.I * (k : ℂ)) =
      (Real.cos k : ℂ) - Complex.I * (Real.sin k : ℂ) := by
    rw [show -Complex.I * (k : ℂ) = ((-k : ℝ) : ℂ) * Complex.I by simp [mul_comm],
      Complex.exp_mul_I]
    simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
  have hsum : Complex.exp (Complex.I * (dispPhase θ k : ℂ)) • walkProj θ 1 k +
      Complex.exp (-Complex.I * (dispPhase θ k : ℂ)) • walkProj θ (-1) k =
      (Real.cos (dispPhase θ k) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (Complex.I * (Real.sin (dispPhase θ k) : ℂ)) • walkInvolution θ k := by
    rw [heul_p, heul_m]
    refine Matrix.ext (fin2_forall_ba ?_ ?_) <;> refine fin2_forall_ba ?_ ?_ <;>
      (simp [walkProj]; ring)
  rw [hsum, cos_dispPhase hsin k, sin_dispPhase k]
  refine Matrix.ext (fin2_forall_ba ?_ ?_) <;> refine fin2_forall_ba ?_ ?_ <;>
    simp only [walkFourierMat, walkInvolution, Matrix.of_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, show (0 : Fin 2) ≠ 1 by decide,
      show (1 : Fin 2) ≠ 0 by decide, smul_eq_mul, mul_zero, zero_add, mul_one,
      Complex.ofReal_mul]
  · rw [hek_p]; field_simp [hden_ne]
  · field_simp [hden_ne]
  · field_simp [hden_ne]
  · rw [hek_m]; field_simp [hden_ne]; ring

/-- Spectral power formula diagonalizing `(walkFourierMat θ k) ^ n` when `sin θ ≠ 0`. -/
theorem walkFourierMat_pow_eq_spectral {θ : ℝ} (hsin : Real.sin θ ≠ 0) (k : ℝ) (n : ℕ) :
    (walkFourierMat θ k) ^ n =
      Complex.exp (Complex.I * (n : ℂ) * (dispPhase θ k : ℂ)) • walkProj θ 1 k +
        Complex.exp (-Complex.I * (n : ℂ) * (dispPhase θ k : ℂ)) • walkProj θ (-1) k := by
  have hH2 := walkInvolution_sq hsin k
  have hpp : walkProj θ 1 k * walkProj θ 1 k = walkProj θ 1 k := by
    simp only [walkProj, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add,
      Matrix.one_mul, Matrix.mul_one, Complex.ofReal_one, one_smul, hH2]
    ext i j; simp; ring
  have hmm : walkProj θ (-1) k * walkProj θ (-1) k = walkProj θ (-1) k := by
    simp only [walkProj, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add,
      Matrix.one_mul, Matrix.mul_one, Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul,
      Matrix.neg_mul, Matrix.mul_neg, hH2]
    ext i j; simp; ring
  have hpm : walkProj θ 1 k * walkProj θ (-1) k = 0 := by
    simp only [walkProj, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add,
      Matrix.one_mul, Matrix.mul_one, Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul,
      Matrix.mul_neg, hH2]
    ext i j; simp; ring
  have hmp : walkProj θ (-1) k * walkProj θ 1 k = 0 := by
    simp only [walkProj, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add,
      Matrix.one_mul, Matrix.mul_one, Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul,
      Matrix.neg_mul, hH2]
    ext i j; simp
  have hadd : walkProj θ 1 k + walkProj θ (-1) k = 1 := by
    ext i j; simp [walkProj]; ring
  induction n with
  | zero =>
    simp [hadd]
  | succ n ih =>
    rw [pow_succ, ih, walkFourierMat_eq_spectral hsin k]
    simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hpp, hmm, hpm, hmp,
      smul_zero, add_zero, zero_add]
    have h1 : Complex.exp (Complex.I * (dispPhase θ k : ℂ)) *
        Complex.exp (Complex.I * (n : ℂ) * (dispPhase θ k : ℂ)) =
        Complex.exp (Complex.I * ((n + 1 : ℕ) : ℂ) * (dispPhase θ k : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have h2 : Complex.exp (-Complex.I * (dispPhase θ k : ℂ)) *
        Complex.exp (-Complex.I * (n : ℂ) * (dispPhase θ k : ℂ)) =
        Complex.exp (-Complex.I * ((n + 1 : ℕ) : ℂ) * (dispPhase θ k : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [h1, h2]

/-- `C^∞` smoothness of the first-row eigenprojection entries `k ↦ walkProj θ σ k 0 j`. -/
theorem contDiff_walkProj_entry {θ : ℝ} (hsin : Real.sin θ ≠ 0) (σ : ℝ) (j : Fin 2) :
    ContDiff ℝ ∞ (fun k : ℝ ↦ walkProj θ σ k 0 j) := by
  have hinv_r : ContDiff ℝ ∞ (fun k : ℝ ↦ (1 : ℝ) / dispDen θ k) :=
    contDiff_const.div (contDiff_dispDen hsin) (fun k ↦ (dispDen_pos hsin k).ne')
  have hinv : ContDiff ℝ ∞ (fun k : ℝ ↦ (1 : ℂ) / (dispDen θ k : ℂ)) := by
    have heq : (fun k : ℝ ↦ (1 : ℂ) / (dispDen θ k : ℂ)) =
        fun k ↦ (((1 : ℝ) / dispDen θ k : ℝ) : ℂ) := by ext k; push_cast; rfl
    rw [heq]
    exact Complex.ofRealCLM.contDiff.comp hinv_r
  revert j; refine fin2_forall_ba ?_ ?_
  · have hnum : ContDiff ℝ ∞ (fun k : ℝ ↦ ((Real.sin k * Real.cos θ : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.mul contDiff_const)
    have heq : (fun k : ℝ ↦ walkProj θ σ k 0 0) =
        fun k ↦ (1 / 2 : ℂ) * (1 + (σ : ℂ) * ((1 / (dispDen θ k : ℂ)) *
          ((Real.sin k * Real.cos θ : ℝ) : ℂ))) := by
      ext k; simp [walkProj, walkInvolution]
    rw [heq]
    exact contDiff_const.mul (contDiff_const.add (contDiff_const.mul (hinv.mul hnum)))
  · have hexp : ContDiff ℝ ∞ (fun k : ℝ ↦ Complex.exp (Complex.I * (k : ℂ))) :=
      Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)
    have heq : (fun k : ℝ ↦ walkProj θ σ k 0 1) =
        fun k ↦ (1 / 2 : ℂ) * ((σ : ℂ) * ((1 / (dispDen θ k : ℂ)) *
          (Complex.exp (Complex.I * (k : ℂ)) * (Real.sin θ : ℂ)))) := by
      ext k; simp [walkProj, walkInvolution]
    rw [heq]
    exact contDiff_const.mul (contDiff_const.mul (hinv.mul (hexp.mul contDiff_const)))

end Papers.arxiv_2510_12038
