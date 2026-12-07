module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alice C. Quillen, Nathan Skerrett,
Damian R. Sowinski, and Abobakar Sediq Miakhel, "Notions of Adiabatic Drift in the Quantized
Harper model", arXiv:2507.11696 (v2), https://arxiv.org/abs/2507.11696.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Interlacing
public import Papers.arxiv_2507_11696.Operators

import Mathlib.Analysis.Complex.Trigonometric

/-!
# Trigonometric Operators, Quantized Harper Hamiltonian, and Free-Rotor Spectrum

This module formalizes the trigonometric operators `cos φ̂`, `sin φ̂`, `cos p̂`, `sin p̂`,
`cos(p̂ - b)`, and `sin(p̂ - b)`, the quantized shifted Harper operator (finite almost Mathieu
operator) `ĥ(a, b, ε) = a cos(p̂ - b) + ε cos φ̂`, its periodic tridiagonal matrix forms in the
conventional and Fourier bases, nearest-neighbor eigenvalue gaps, and the free-rotor spectrum and
degeneracy counts at `ε = 0` from Section 2 and Appendices A.1 and A.6 of Quillen, Skerrett,
Sowinski, and Miakhel (arXiv:2507.11696v2).

## Main declarations

- `cosAngleOp`, `sinAngleOp`, `cosMomentumOp`, `sinMomentumOp`, `cosShiftedMomentumOp`,
  `sinShiftedMomentumOp`, `harperOp`: trigonometric operators and shifted quantized Harper
  operator, with Hermiticity, tracelessness (`N ≥ 2`), and self-dual QFT commutation.
- `periodicTridiag`, `harperOp_eq_periodicTridiag`,
  `conjTranspose_qftMatrix_mul_harperOp_mul_qftMatrix`: periodic tridiagonal matrix forms in the
  conventional and Fourier bases.
- `spectrum_complex_unitary_conj`, `spectrum_real_unitary_conj`,
  `eigenvaluesInc_unitary_conj`: unitary invariance of spectrum and ascending eigenvalues.
- `nearestEigGap`, `minEigGap`, `heuristicMinEigGap`: nearest-neighbor eigenvalue spacing `dE_j`
  and minimum spacing.
- `rotorEigenvalue`, `spectrum_real_harperOp_eps_zero`, `rotorEigenvalue_sub_neg`,
  `rotorEigenvalue_multiplicity_even`, `rotorEigenvalue_multiplicity_odd`: exact free-rotor
  spectrum, first-order splitting, and `ε = 0, b = 0` multiplicity counts.

## Source correspondence

- Section 2 (`sec:spacing`, `sec:heu`): `eqn:h0`, `eqn:dEj`, `eqn:min_dist`, free-rotor spectrum
  and first-order splitting.
- Appendix A.1 (`ap:defs`): `eqn:h0abe`, `eqn:h0_short`, `eqn:tridiag_ab`, `eqn:cofs_j`, and the
  repaired Fourier-basis formula for `eqn:cofs_k`.
- Appendix A.6 (`ap:degen`): free-rotor multiplicity counts at `ε = 0, b = 0, a ≠ 0`.

## Source notes

See `Papers/arxiv_2507_11696/README.md` (`## Formalization Notes`) regarding `eqn:cofs_k`
(`cos(2π k / N - b)` vs `cos((2π k - b) / N)`).
-/

@[expose] public section

open scoped BigOperators Matrix InnerProductSpace

namespace Papers.arxiv_2507_11696

/-! ### Trigonometric Operators and the Quantized Harper Hamiltonian -/

/-- Discrete angle cosine operator `cos φ̂ = (1/2) * (Ẑ + Ẑ†)`. -/
noncomputable def cosAngleOp (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  (1 / 2 : ℂ) • (clockOp N + (clockOp N)ᴴ)

/-- Discrete angle sine operator `sin φ̂ = (1/(2i)) * (Ẑ - Ẑ†)`. -/
noncomputable def sinAngleOp (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  (1 / (2 * Complex.I)) • (clockOp N - (clockOp N)ᴴ)

/-- Discrete momentum cosine operator `cos p̂ = (1/2) * (X̂ + X̂†)`. -/
noncomputable def cosMomentumOp (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  (1 / 2 : ℂ) • (shiftOp N + (shiftOp N)ᴴ)

/-- Discrete momentum sine operator `sin p̂ = (1/(2i)) * (-X̂ + X̂†)`. -/
noncomputable def sinMomentumOp (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  (1 / (2 * Complex.I)) • (-shiftOp N + (shiftOp N)ᴴ)

/-- Shifted momentum cosine operator `cos(p̂ - b) = cos b * cos p̂ + sin b * sin p̂`. -/
noncomputable def cosShiftedMomentumOp (N : ℕ) (b : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  (Real.cos b : ℂ) • cosMomentumOp N + (Real.sin b : ℂ) • sinMomentumOp N

/-- Shifted momentum sine operator `sin(p̂ - b) = cos b * sin p̂ - sin b * cos p̂`. -/
noncomputable def sinShiftedMomentumOp (N : ℕ) (b : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  (Real.cos b : ℂ) • sinMomentumOp N - (Real.sin b : ℂ) • cosMomentumOp N

theorem cosAngleOp_def (N : ℕ) :
    cosAngleOp N = (1 / 2 : ℂ) • (clockOp N + (clockOp N)ᴴ) := rfl

theorem sinAngleOp_def (N : ℕ) :
    sinAngleOp N = (1 / (2 * Complex.I)) • (clockOp N - (clockOp N)ᴴ) := rfl

theorem cosMomentumOp_def (N : ℕ) :
    cosMomentumOp N = (1 / 2 : ℂ) • (shiftOp N + (shiftOp N)ᴴ) := rfl

theorem sinMomentumOp_def (N : ℕ) :
    sinMomentumOp N = (1 / (2 * Complex.I)) • (-shiftOp N + (shiftOp N)ᴴ) := rfl

theorem cosShiftedMomentumOp_def (N : ℕ) (b : ℝ) :
    cosShiftedMomentumOp N b =
      (Real.cos b : ℂ) • cosMomentumOp N + (Real.sin b : ℂ) • sinMomentumOp N := rfl

theorem sinShiftedMomentumOp_def (N : ℕ) (b : ℝ) :
    sinShiftedMomentumOp N b =
      (Real.cos b : ℂ) • sinMomentumOp N - (Real.sin b : ℂ) • cosMomentumOp N := rfl

@[simp]
theorem cosShiftedMomentumOp_zero (N : ℕ) :
    cosShiftedMomentumOp N 0 = cosMomentumOp N := by
  simp [cosShiftedMomentumOp_def]

@[simp]
theorem sinShiftedMomentumOp_zero (N : ℕ) :
    sinShiftedMomentumOp N 0 = sinMomentumOp N := by
  simp [sinShiftedMomentumOp_def]

private lemma isHermitian_ofReal_smul {n : Type*} {A : Matrix n n ℂ}
    (hA : A.IsHermitian) (r : ℝ) : ((r : ℂ) • A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hA.eq, Complex.star_def,
    Complex.conj_ofReal]

private lemma exp_I_mul_real (b : ℝ) :
    Complex.exp (Complex.I * (b : ℂ)) = (Real.cos b : ℂ) + Complex.I * (Real.sin b : ℂ) := by
  rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    mul_comm (Real.sin b : ℂ)]

private lemma exp_neg_I_mul_real (b : ℝ) :
    Complex.exp (-Complex.I * (b : ℂ)) = (Real.cos b : ℂ) - Complex.I * (Real.sin b : ℂ) := by
  rw [show (-Complex.I * (b : ℂ)) = (((-b : ℝ) : ℂ)) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast
  ring

private lemma exp_add_exp_neg_mul_I (z : ℂ) :
    Complex.exp (z * Complex.I) + Complex.exp (-z * Complex.I) = 2 * Complex.cos z := by
  rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  ring

private lemma conj_one_div_two_mul_I :
    starRingEnd ℂ (1 / (2 * Complex.I)) = -(1 / (2 * Complex.I)) := by
  simp only [one_div, map_inv₀, map_mul, map_ofNat, Complex.conj_I]
  ring

theorem isHermitian_cosAngleOp (N : ℕ) : (cosAngleOp N).IsHermitian := by
  rw [Matrix.IsHermitian, cosAngleOp_def, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
    Matrix.conjTranspose_conjTranspose]
  have hhalf : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by norm_num
  rw [hhalf, add_comm (clockOp N)ᴴ (clockOp N)]

theorem isHermitian_sinAngleOp (N : ℕ) : (sinAngleOp N).IsHermitian := by
  rw [Matrix.IsHermitian, sinAngleOp_def, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_conjTranspose, RCLike.star_def, conj_one_div_two_mul_I, neg_smul,
    ← smul_neg, neg_sub]

theorem isHermitian_cosMomentumOp (N : ℕ) : (cosMomentumOp N).IsHermitian := by
  rw [Matrix.IsHermitian, cosMomentumOp_def, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
    Matrix.conjTranspose_conjTranspose]
  have hhalf : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by norm_num
  rw [hhalf, add_comm (shiftOp N)ᴴ (shiftOp N)]

theorem isHermitian_sinMomentumOp (N : ℕ) : (sinMomentumOp N).IsHermitian := by
  rw [Matrix.IsHermitian, sinMomentumOp_def, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
    Matrix.conjTranspose_neg, Matrix.conjTranspose_conjTranspose, RCLike.star_def,
    conj_one_div_two_mul_I, neg_smul, ← smul_neg]
  congr 1
  abel

theorem isHermitian_cosShiftedMomentumOp (N : ℕ) (b : ℝ) :
    (cosShiftedMomentumOp N b).IsHermitian :=
  (isHermitian_ofReal_smul (isHermitian_cosMomentumOp N) (Real.cos b)).add
    (isHermitian_ofReal_smul (isHermitian_sinMomentumOp N) (Real.sin b))

theorem isHermitian_sinShiftedMomentumOp (N : ℕ) (b : ℝ) :
    (sinShiftedMomentumOp N b).IsHermitian :=
  (isHermitian_ofReal_smul (isHermitian_sinMomentumOp N) (Real.cos b)).sub
    (isHermitian_ofReal_smul (isHermitian_cosMomentumOp N) (Real.sin b))

/-- Exponential expansion of `cos(p̂ - b)`:
`cos(p̂ - b) = (1/2) * (e^{ib} X̂ + e^{-ib} X̂†)`. -/
theorem cosShiftedMomentumOp_eq_shiftOp (N : ℕ) (b : ℝ) :
    cosShiftedMomentumOp N b =
      (1 / 2 : ℂ) • (Complex.exp (Complex.I * b) • shiftOp N +
        Complex.exp (-Complex.I * b) • (shiftOp N)ᴴ) := by
  rw [cosShiftedMomentumOp_def, cosMomentumOp_def, sinMomentumOp_def, exp_I_mul_real,
    exp_neg_I_mul_real]
  have hdiv : (1 / (2 * Complex.I) : ℂ) = (2 : ℂ)⁻¹ * (-Complex.I) := by
    rw [one_div, mul_inv, Complex.inv_I]
  rw [hdiv]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
  ring_nf

/-- Exponential expansion of `sin(p̂ - b)`:
`sin(p̂ - b) = (1/(2i)) * (-e^{ib} X̂ + e^{-ib} X̂†)`. -/
theorem sinShiftedMomentumOp_eq_shiftOp (N : ℕ) (b : ℝ) :
    sinShiftedMomentumOp N b =
      (1 / (2 * Complex.I)) • (-Complex.exp (Complex.I * b) • shiftOp N +
        Complex.exp (-Complex.I * b) • (shiftOp N)ᴴ) := by
  rw [sinShiftedMomentumOp_def, cosMomentumOp_def, sinMomentumOp_def, exp_I_mul_real,
    exp_neg_I_mul_real]
  have hdiv : (1 / (2 * Complex.I) : ℂ) = (2 : ℂ)⁻¹ * (-Complex.I) := by
    rw [one_div, mul_inv, Complex.inv_I]
  rw [hdiv]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Diagonal representation of `cos φ̂`: `cos φ̂ = diag(cos(2π j / N))`. -/
theorem cosAngleOp_eq_diagonal (N : ℕ) :
    cosAngleOp N =
      Matrix.diagonal fun j : Fin N ↦ ((Real.cos (2 * Real.pi * (j : ℝ) / N) : ℝ) : ℂ) := by
  rw [cosAngleOp_def, conjTranspose_clockOp_eq_diagonal, clockOp_def]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_apply, smul_eq_mul]
  split_ifs with hij
  · subst hij
    rw [inv_pow, omega_def, ← Complex.exp_nat_mul, ← Complex.exp_neg,
      show ((i : ℕ) : ℂ) * (2 * Real.pi * Complex.I / (N : ℂ)) =
        ((2 * Real.pi * (i : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      show -(((2 * Real.pi * (i : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) =
        -((2 * Real.pi * (i : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I by ring,
      exp_add_exp_neg_mul_I, ← Complex.ofReal_cos]
    ring
  · simp

private lemma conj_by_parityOp_involution {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℂ}
    (h : parityOp N * A * parityOp N = B) :
    parityOp N * B * parityOp N = A := by
  subst h
  calc parityOp N * (parityOp N * A * parityOp N) * parityOp N
      = (parityOp N * parityOp N) * A * (parityOp N * parityOp N) := by
          simp only [Matrix.mul_assoc]
    _ = A := by rw [parityOp_mul_self, Matrix.one_mul, Matrix.mul_one]

/-- Parity conjugation of `cos p̂`, `cos φ̂`, `sin p̂`, and `sin φ̂` (`eqn:PsP`). -/
@[simp]
theorem parityOp_mul_cosMomentumOp_mul_parityOp (N : ℕ) :
    parityOp N * cosMomentumOp N * parityOp N = cosMomentumOp N := by
  rw [cosMomentumOp_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
    parityOp_mul_shiftOp_mul_parityOp,
    conj_by_parityOp_involution (parityOp_mul_shiftOp_mul_parityOp N), add_comm]

@[simp]
theorem parityOp_mul_cosAngleOp_mul_parityOp (N : ℕ) :
    parityOp N * cosAngleOp N * parityOp N = cosAngleOp N := by
  rw [cosAngleOp_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
    parityOp_mul_clockOp_mul_parityOp,
    conj_by_parityOp_involution (parityOp_mul_clockOp_mul_parityOp N), add_comm]

@[simp]
theorem parityOp_mul_sinMomentumOp_mul_parityOp (N : ℕ) :
    parityOp N * sinMomentumOp N * parityOp N = -sinMomentumOp N := by
  rw [sinMomentumOp_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_neg, Matrix.neg_mul, parityOp_mul_shiftOp_mul_parityOp,
    conj_by_parityOp_involution (parityOp_mul_shiftOp_mul_parityOp N), ← smul_neg]
  congr 1
  abel

@[simp]
theorem parityOp_mul_sinAngleOp_mul_parityOp (N : ℕ) :
    parityOp N * sinAngleOp N * parityOp N = -sinAngleOp N := by
  rw [sinAngleOp_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
    parityOp_mul_clockOp_mul_parityOp,
    conj_by_parityOp_involution (parityOp_mul_clockOp_mul_parityOp N), ← smul_neg, neg_sub]

/-- Quantized shifted Harper operator (finite almost Mathieu operator)
`ĥ(a, b, ε) = a * cos(p̂ - b) + ε * cos φ̂` (`eqn:h0` / `eqn:h0abe`). -/
noncomputable def harperOp (N : ℕ) (a b ε : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  (a : ℂ) • cosShiftedMomentumOp N b + (ε : ℂ) • cosAngleOp N

theorem harperOp_def (N : ℕ) (a b ε : ℝ) :
    harperOp N a b ε = (a : ℂ) • cosShiftedMomentumOp N b + (ε : ℂ) • cosAngleOp N := rfl

/-- Clock-and-shift expansion of `ĥ(a, b, ε)` (`eqn:h0_short`). -/
theorem harperOp_eq_clock_shift (N : ℕ) (a b ε : ℝ) :
    harperOp N a b ε =
      ((a / 2 : ℝ) : ℂ) • (Complex.exp (Complex.I * b) • shiftOp N +
        Complex.exp (-Complex.I * b) • (shiftOp N)ᴴ) +
      ((ε / 2 : ℝ) : ℂ) • (clockOp N + (clockOp N)ᴴ) := by
  rw [harperOp_def, cosShiftedMomentumOp_eq_shiftOp, cosAngleOp_def, smul_smul, smul_smul]
  push_cast
  ring_nf

theorem isHermitian_harperOp (N : ℕ) (a b ε : ℝ) : (harperOp N a b ε).IsHermitian :=
  (isHermitian_ofReal_smul (isHermitian_cosShiftedMomentumOp N b) a).add
    (isHermitian_ofReal_smul (isHermitian_cosAngleOp N) ε)

/-- Tracelessness of the quantized Harper operator: `tr ĥ(a, b, ε) = 0` for `2 ≤ N`. -/
theorem trace_harperOp {N : ℕ} (hN : 2 ≤ N) (a b ε : ℝ) :
    Matrix.trace (harperOp N a b ε) = 0 := by
  have hnz : NeZero N := ⟨by omega⟩
  have hZ : Matrix.trace (clockOp N) = 0 := by
    rw [clockOp_def, Matrix.trace_diagonal]
    exact sum_omega_pow_eq_zero hN
  have hZadj : Matrix.trace (clockOp N)ᴴ = 0 := by
    rw [Matrix.trace_conjTranspose, hZ, star_zero]
  have hX : Matrix.trace (shiftOp N) = 0 := by
    rw [Matrix.trace, Finset.sum_eq_zero]
    intro i _
    rw [Matrix.diag_apply, shiftOp_apply_mod, ite_eq_right_iff.mpr]
    intro hi
    by_cases hi1 : (i : ℕ) + 1 < N
    · rw [Nat.mod_eq_of_lt hi1] at hi; omega
    · have hiN : (i : ℕ) + 1 = N := by have := i.isLt; omega
      rw [hiN, Nat.mod_self] at hi; omega
  have hXadj : Matrix.trace (shiftOp N)ᴴ = 0 := by
    rw [Matrix.trace_conjTranspose, hX, star_zero]
  rw [harperOp_eq_clock_shift]
  simp only [Matrix.trace_add, Matrix.trace_smul, hX, hXadj, hZ, hZadj, smul_zero, add_zero]

/-- Periodic tridiagonal `N × N` matrix with diagonal `α` and off-diagonal `β`, `β*`
(`eqn:tridiag_ab`). -/
def periodicTridiag (N : ℕ) (α : Fin N → ℂ) (β : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal α + β • shiftOp N + star β • (shiftOp N)ᴴ

theorem periodicTridiag_def (N : ℕ) (α : Fin N → ℂ) (β : ℂ) :
    periodicTridiag N α β = Matrix.diagonal α + β • shiftOp N + star β • (shiftOp N)ᴴ := rfl

/-- Entrywise formula for `periodicTridiag N α β` when `3 ≤ N`, matching `eqn:tridiag_ab`. -/
theorem periodicTridiag_apply_of_three_le {N : ℕ} (hN : 3 ≤ N) (α : Fin N → ℂ) (β : ℂ)
    (i j : Fin N) :
    periodicTridiag N α β i j =
      if i = j then α i
      else if (i : ℕ) = (j : ℕ) + 1 ∨ ((i : ℕ) = 0 ∧ (j : ℕ) + 1 = N) then β
      else if (j : ℕ) = (i : ℕ) + 1 ∨ ((j : ℕ) = 0 ∧ (i : ℕ) + 1 = N) then star β
      else 0 := by
  rw [periodicTridiag_def]
  simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply, Matrix.conjTranspose_apply,
    shiftOp_apply, smul_eq_mul]
  have hi := i.isLt
  have hj := j.isLt
  split_ifs with h1 h2 h3 <;>
    simp only [star_zero, star_one, mul_zero, mul_one, add_zero, zero_add] <;>
    first
    | (exfalso; have : (i : ℕ) = (j : ℕ) := Fin.ext_iff.mp h1; omega)
    | (exfalso; omega)

/-- Conventional-basis matrix representation of `ĥ(a, b, ε)` (`eqn:cofs_j`). -/
theorem harperOp_eq_periodicTridiag (N : ℕ) (a b ε : ℝ) :
    harperOp N a b ε =
      periodicTridiag N
        (fun j : Fin N ↦ ((ε * Real.cos (2 * Real.pi * (j : ℝ) / N) : ℝ) : ℂ))
        (((a / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * b)) := by
  rw [harperOp_def, cosShiftedMomentumOp_eq_shiftOp, cosAngleOp_eq_diagonal, periodicTridiag_def]
  have hstar : star (((a / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * b)) =
      ((a / 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * b) := by
    rw [RCLike.star_def, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    congr 2
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
  rw [hstar]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
  push_cast
  split_ifs <;> ring

/-- Repaired Fourier-basis matrix representation of `ĥ(a, b, ε)` (`eqn:cofs_k`):
`Q_FT† * ĥ(a, b, ε) * Q_FT` is periodic tridiagonal with diagonal `a * cos(2π k / N - b)`
and off-diagonal `ε / 2` (correcting `(2π k - b) / N` in `eqn:cofs_k`). -/
theorem conjTranspose_qftMatrix_mul_harperOp_mul_qftMatrix (N : ℕ) [NeZero N] (a b ε : ℝ) :
    (qftMatrix N)ᴴ * harperOp N a b ε * qftMatrix N =
      periodicTridiag N
        (fun k : Fin N ↦ ((a * Real.cos (2 * Real.pi * (k : ℝ) / N - b) : ℝ) : ℂ))
        ((ε / 2 : ℝ) : ℂ) := by
  have h1 : (qftMatrix N)ᴴ * shiftOp N * qftMatrix N = (clockOp N)ᴴ :=
    conjTranspose_qftMatrix_mul_shiftOp_mul_qftMatrix N
  have h2 : (qftMatrix N)ᴴ * (shiftOp N)ᴴ * qftMatrix N = clockOp N := by
    have h := congrArg Matrix.conjTranspose h1
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc] using h
  have h3 : (qftMatrix N)ᴴ * clockOp N * qftMatrix N = shiftOp N :=
    conjTranspose_qftMatrix_mul_clockOp_mul_qftMatrix N
  have h4 : (qftMatrix N)ᴴ * (clockOp N)ᴴ * qftMatrix N = (shiftOp N)ᴴ := by
    have h := congrArg Matrix.conjTranspose h3
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc] using h
  rw [harperOp_eq_clock_shift]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, h1, h2, h3, h4]
  rw [periodicTridiag_def]
  have hstar : star ((ε / 2 : ℝ) : ℂ) = ((ε / 2 : ℝ) : ℂ) := by
    rw [RCLike.star_def, Complex.conj_ofReal]
  rw [hstar]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, clockOp_apply,
    conjTranspose_clockOp_eq_diagonal, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    have hcos : ((a * Real.cos (2 * Real.pi * (i : ℝ) / N - b) : ℝ) : ℂ) =
        ((a / 2 : ℝ) : ℂ) * (Complex.exp (Complex.I * b) * (omega N)⁻¹ ^ (i : ℕ) +
          Complex.exp (-Complex.I * b) * omega N ^ (i : ℕ)) := by
      have hexp : (Complex.exp (Complex.I * b) * (omega N)⁻¹ ^ (i : ℕ) +
          Complex.exp (-Complex.I * b) * omega N ^ (i : ℕ)) =
          2 * Complex.cos ((2 * Real.pi * (i : ℝ) / N - b : ℝ) : ℂ) := by
        rw [inv_pow, omega_def, ← Complex.exp_nat_mul, ← Complex.exp_neg,
          ← Complex.exp_add, ← Complex.exp_add, ← exp_add_exp_neg_mul_I]
        have ha1 : Complex.I * (b : ℂ) + -(((i : ℕ) : ℂ) * (2 * Real.pi * Complex.I / (N : ℂ))) =
            -((2 * Real.pi * (i : ℝ) / (N : ℝ) - b : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        have ha2 : -Complex.I * (b : ℂ) + ((i : ℕ) : ℂ) * (2 * Real.pi * Complex.I / (N : ℂ)) =
            ((2 * Real.pi * (i : ℝ) / (N : ℝ) - b : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [ha1, ha2, add_comm]
      rw [hexp, ← Complex.ofReal_cos]
      push_cast
      ring
    rw [hcos]
    push_cast
    ring
  · simp only [hij, ↓reduceIte, mul_zero, add_zero, zero_add]
    push_cast
    ring

/-- Self-dual QFT commutation `[Q_FT, ĥ(a, 0, a)] = 0` (`N ≠ 0`). -/
theorem commute_qftMatrix_harperOp_self (N : ℕ) [NeZero N] (a : ℝ) :
    Commute (qftMatrix N) (harperOp N a 0 a) := by
  have hdiag : (qftMatrix N)ᴴ * harperOp N a 0 a * qftMatrix N = harperOp N a 0 a := by
    rw [conjTranspose_qftMatrix_mul_harperOp_mul_qftMatrix, harperOp_eq_periodicTridiag]
    simp only [sub_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  calc qftMatrix N * harperOp N a 0 a
      = qftMatrix N * ((qftMatrix N)ᴴ * harperOp N a 0 a * qftMatrix N) := by rw [hdiag]
    _ = (qftMatrix N * (qftMatrix N)ᴴ) * harperOp N a 0 a * qftMatrix N := by
        simp only [Matrix.mul_assoc]
    _ = harperOp N a 0 a * qftMatrix N := by
        rw [qftMatrix_mul_conjTranspose_self, Matrix.one_mul]

/-! ### Unitary Spectrum Conjugation, Nearest-Neighbor Spacing, and Free-Rotor Limit -/

/-- Unitary conjugation `Uᴴ * A * U` preserves the complex spectrum. -/
theorem spectrum_complex_unitary_conj {N : ℕ} {U A : Matrix (Fin N) (Fin N) ℂ}
    (hU1 : Uᴴ * U = 1) :
    spectrum ℂ (Uᴴ * A * U) = spectrum ℂ A := by
  ext x
  rw [spectrum.mem_iff, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
  have heq : x • (1 : Matrix (Fin N) (Fin N) ℂ) - Uᴴ * A * U =
      Uᴴ * (x • (1 : Matrix (Fin N) (Fin N) ℂ) - A) * U := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU1]
  rw [heq, Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det,
    Matrix.det_mul, Matrix.det_mul, mul_right_comm]
  have hdet : (Uᴴ * U).det = 1 := by rw [hU1, Matrix.det_one]
  rw [← Matrix.det_mul, hdet, one_mul]

/-- Unitary conjugation `Uᴴ * A * U` preserves the real spectrum. -/
theorem spectrum_real_unitary_conj {N : ℕ} {U A : Matrix (Fin N) (Fin N) ℂ}
    (hU1 : Uᴴ * U = 1) :
    spectrum ℝ (Uᴴ * A * U) = spectrum ℝ A := by
  ext x
  rw [← spectrum.algebraMap_mem_iff ℂ, spectrum_complex_unitary_conj hU1,
    spectrum.algebraMap_mem_iff ℂ]

/-- Unitary conjugation `Uᴴ * A * U` preserves the ascending Hermitian eigenvalue list. -/
theorem eigenvaluesInc_unitary_conj {N : ℕ} {U A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (hU1 : Uᴴ * U = 1) (i : Fin (Fintype.card (Fin N))) :
    (Matrix.isHermitian_conjTranspose_mul_mul U hA).eigenvaluesInc i = hA.eigenvaluesInc i :=
  Matrix.IsHermitian.eigenvaluesInc_conjTranspose_mul_mul_of_unitary hA hU1 i

/-- Nearest-neighbor eigenvalue spacing `dE_j = min_{k ≠ j} |λ_j - λ_k|` (`eqn:dEj`). -/
noncomputable def nearestEigGap {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (j : Fin N) : ℝ :=
  if h : (Finset.univ.erase j).Nonempty then
    (Finset.univ.erase j).inf' h
      (fun k ↦ |hA.eigenvaluesInc (Fin.cast (Fintype.card_fin N).symm j) -
        hA.eigenvaluesInc (Fin.cast (Fintype.card_fin N).symm k)|)
  else 0

theorem nearestEigGap_def {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (j : Fin N) :
    nearestEigGap hA j =
      if h : (Finset.univ.erase j).Nonempty then
        (Finset.univ.erase j).inf' h
          (fun k ↦ |hA.eigenvaluesInc (Fin.cast (Fintype.card_fin N).symm j) -
            hA.eigenvaluesInc (Fin.cast (Fintype.card_fin N).symm k)|)
      else 0 := rfl

theorem nearestEigGap_nonneg {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (j : Fin N) :
    0 ≤ nearestEigGap hA j := by
  rw [nearestEigGap_def]
  split_ifs with h
  · exact Finset.le_inf' h _ fun _ _ ↦ abs_nonneg _
  · exact le_rfl

theorem nearestEigGap_le {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) {j k : Fin N} (hkj : k ≠ j) :
    nearestEigGap hA j ≤
      |hA.eigenvaluesInc (Fin.cast (Fintype.card_fin N).symm j) -
        hA.eigenvaluesInc (Fin.cast (Fintype.card_fin N).symm k)| := by
  have hmem : k ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩
  have hne : (Finset.univ.erase j).Nonempty := ⟨k, hmem⟩
  rw [nearestEigGap_def]
  simp only [hne, ↓reduceDIte]
  exact Finset.inf'_le _ hmem

theorem exists_ne_nearestEigGap_eq {N : ℕ} (hN : 2 ≤ N) {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (j : Fin N) :
    ∃ k : Fin N, k ≠ j ∧
      nearestEigGap hA j =
        |hA.eigenvaluesInc (Fin.cast (Fintype.card_fin N).symm j) -
          hA.eigenvaluesInc (Fin.cast (Fintype.card_fin N).symm k)| := by
  have hcard : 1 < (Finset.univ : Finset (Fin N)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact hN
  obtain ⟨a, _, b, _, hab⟩ := Finset.one_lt_card.mp hcard
  have hne : (Finset.univ.erase j).Nonempty := by
    by_cases ha : a = j
    · exact ⟨b, Finset.mem_erase.mpr ⟨fun h ↦ hab (ha.trans h.symm), Finset.mem_univ b⟩⟩
    · exact ⟨a, Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩⟩
  rw [nearestEigGap_def]
  simp only [hne, ↓reduceDIte]
  obtain ⟨m, hm, hmin⟩ := Finset.exists_mem_eq_inf' hne
    (fun r ↦ |hA.eigenvaluesInc (Fin.cast (Fintype.card_fin N).symm j) -
      hA.eigenvaluesInc (Fin.cast (Fintype.card_fin N).symm r)|)
  exact ⟨m, (Finset.mem_erase.mp hm).1, hmin⟩

theorem nearestEigGap_pos_iff {N : ℕ} (hN : 2 ≤ N) {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (j : Fin N) :
    0 < nearestEigGap hA j ↔
      ∀ k : Fin N, k ≠ j →
        hA.eigenvaluesInc (Fin.cast (Fintype.card_fin N).symm k) ≠
          hA.eigenvaluesInc (Fin.cast (Fintype.card_fin N).symm j) := by
  constructor
  · intro hpos k hkj heq
    have hle := nearestEigGap_le hA hkj
    rw [heq, sub_self, abs_zero] at hle
    linarith
  · intro hne
    obtain ⟨k, hkj, heq⟩ := exists_ne_nearestEigGap_eq hN hA j
    rw [heq]
    exact abs_pos.mpr (sub_ne_zero.mpr (hne k hkj).symm)

/-- Minimum nearest-neighbor eigenvalue gap `dE_min = min_j dE_j`. -/
noncomputable def minEigGap {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) : ℝ :=
  if h : (Finset.univ : Finset (Fin N)).Nonempty then
    Finset.univ.inf' h (nearestEigGap hA)
  else 0

theorem minEigGap_def {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) :
    minEigGap hA =
      if h : (Finset.univ : Finset (Fin N)).Nonempty then
        Finset.univ.inf' h (nearestEigGap hA)
      else 0 := rfl

/-- Heuristic minimum eigenvalue spacing formula (`eqn:min_dist`). -/
noncomputable def heuristicMinEigGap (N : ℕ) (ε : ℝ) : ℝ :=
  if N % 4 = 0 then 0
  else if N % 2 = 1 then ε ^ ((N - 1) / 2) * (3 / (N : ℝ))
  else ε ^ ((N - 2) / 2) * (5 / (N : ℝ))

theorem heuristicMinEigGap_def (N : ℕ) (ε : ℝ) :
    heuristicMinEigGap N ε =
      if N % 4 = 0 then 0
      else if N % 2 = 1 then ε ^ ((N - 1) / 2) * (3 / (N : ℝ))
      else ε ^ ((N - 2) / 2) * (5 / (N : ℝ)) := rfl

/-- Free-rotor eigenvalue `E_k(b) = a * cos(2π k / N - b)` for `ε = 0`. -/
noncomputable def rotorEigenvalue (N : ℕ) (a b : ℝ) (k : Fin N) : ℝ :=
  a * Real.cos (2 * Real.pi * (k : ℝ) / N - b)

theorem rotorEigenvalue_def (N : ℕ) (a b : ℝ) (k : Fin N) :
    rotorEigenvalue N a b k = a * Real.cos (2 * Real.pi * (k : ℝ) / N - b) := rfl

/-- At `ε = 0`, `Q_FT† * ĥ(a, b, 0) * Q_FT` is diagonal with entries `a * cos(2π k / N - b)`. -/
theorem conjTranspose_qftMatrix_mul_harperOp_eps_zero_mul_qftMatrix
    (N : ℕ) [NeZero N] (a b : ℝ) :
    (qftMatrix N)ᴴ * harperOp N a b 0 * qftMatrix N =
      Matrix.diagonal fun k : Fin N ↦ ((rotorEigenvalue N a b k : ℝ) : ℂ) := by
  rw [conjTranspose_qftMatrix_mul_harperOp_mul_qftMatrix, periodicTridiag_def]
  simp only [zero_div, Complex.ofReal_zero, star_zero, zero_smul, add_zero, rotorEigenvalue_def]

/-- Exact real spectrum of `ĥ(a, b, 0)` for `N ≠ 0`:
`spectrum ℝ (ĥ(a, b, 0)) = {a * cos(2π k / N - b) | k : Fin N}`. -/
theorem spectrum_real_harperOp_eps_zero (N : ℕ) [NeZero N] (a b : ℝ) :
    spectrum ℝ (harperOp N a b 0) = Set.range (rotorEigenvalue N a b) := by
  have hspec : spectrum ℂ (harperOp N a b 0) =
      spectrum ℂ (Matrix.diagonal fun k : Fin N ↦ ((rotorEigenvalue N a b k : ℝ) : ℂ)) := by
    rw [← conjTranspose_qftMatrix_mul_harperOp_eps_zero_mul_qftMatrix]
    exact (spectrum_complex_unitary_conj (qftMatrix_conjTranspose_mul_self N)).symm
  ext x
  rw [← spectrum.algebraMap_mem_iff ℂ, hspec, spectrum_diagonal]
  simp only [Set.mem_range]
  constructor
  · rintro ⟨k, hkx⟩
    exact ⟨k, Complex.ofReal_injective hkx⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, rfl⟩

/-- First-order splitting formula `E_k(b) - E_{-k}(b) = 2 * a * sin(2π k / N) * sin b`. -/
theorem rotorEigenvalue_sub_neg (N : ℕ) [NeZero N] (a b : ℝ) (k : Fin N) :
    rotorEigenvalue N a b k - rotorEigenvalue N a b (-k) =
      2 * a * Real.sin (2 * Real.pi * (k : ℝ) / N) * Real.sin b := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [rotorEigenvalue_def, rotorEigenvalue_def]
  have hneg : Real.cos (2 * Real.pi * ((-k : Fin N) : ℝ) / N - b) =
      Real.cos (2 * Real.pi * (k : ℝ) / N + b) := by
    by_cases hk0 : (k : ℕ) = 0
    · obtain rfl : k = 0 := Fin.ext hk0
      simp [Real.cos_neg]
    · have hklt : (k : ℕ) < N := k.isLt
      rw [Fin.val_neg' k, Nat.mod_eq_of_lt (by omega), Nat.cast_sub hklt.le]
      have harg : 2 * Real.pi * ((N : ℝ) - (k : ℝ)) / N - b =
          2 * Real.pi - (2 * Real.pi * (k : ℝ) / N + b) := by
        field_simp [hNne]
        ring
      rw [harg, Real.cos_two_pi_sub]
  rw [hneg, Real.cos_sub, Real.cos_add]
  ring

private lemma cos_two_pi_div_eq_iff {N : ℕ} [NeZero N] (j k : Fin N) :
    Real.cos (2 * Real.pi * (j : ℝ) / N) = Real.cos (2 * Real.pi * (k : ℝ) / N) ↔
      j = k ∨ j = -k := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hcos_neg : ∀ m : Fin N,
      Real.cos (2 * Real.pi * ((-m : Fin N) : ℝ) / N) = Real.cos (2 * Real.pi * (m : ℝ) / N) := by
    intro m
    by_cases hm0 : (m : ℕ) = 0
    · obtain rfl : m = 0 := Fin.ext hm0; simp
    · have hmlt : (m : ℕ) < N := m.isLt
      rw [Fin.val_neg' m, Nat.mod_eq_of_lt (by omega), Nat.cast_sub hmlt.le]
      have harg : 2 * Real.pi * ((N : ℝ) - (m : ℝ)) / N =
          2 * Real.pi - 2 * Real.pi * (m : ℝ) / N := by
        field_simp [hNne]
      rw [harg, Real.cos_two_pi_sub]
  constructor
  · intro h
    rw [Real.cos_eq_cos_iff] at h
    obtain ⟨m, hm | hm⟩ := h
    · have h1 : 2 * Real.pi * ((k : ℝ) / N) = 2 * Real.pi * ((m : ℝ) + (j : ℝ) / N) := by
        linear_combination hm
      have h2 : (k : ℝ) / N = (m : ℝ) + (j : ℝ) / N := mul_left_cancel₀ hpi h1
      have h3 : (k : ℝ) - (j : ℝ) = (m : ℝ) * (N : ℝ) := by
        have := congrArg (· * (N : ℝ)) h2
        field_simp [hNne] at this
        linarith
      have hlt1 : -(N : ℝ) < (k : ℝ) - (j : ℝ) := by
        have : (j : ℝ) < N := Nat.cast_lt.mpr j.isLt
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg _
        linarith
      have hlt2 : (k : ℝ) - (j : ℝ) < N := by
        have : (k : ℝ) < N := Nat.cast_lt.mpr k.isLt
        have : (0 : ℝ) ≤ j := Nat.cast_nonneg _
        linarith
      have hm1 : (-1 : ℤ) < m := by exact_mod_cast (show (-1 : ℝ) < m by nlinarith)
      have hm2 : m < (1 : ℤ) := by exact_mod_cast (show (m : ℝ) < 1 by nlinarith)
      have hm0 : m = 0 := by omega
      subst hm0
      have hkj : (j : ℝ) = (k : ℝ) := by simp at h3; linarith
      exact Or.inl (Fin.ext (by exact_mod_cast hkj))
    · have h1 : 2 * Real.pi * ((k : ℝ) / N) = 2 * Real.pi * ((m : ℝ) - (j : ℝ) / N) := by
        linear_combination hm
      have h2 : (k : ℝ) / N = (m : ℝ) - (j : ℝ) / N := mul_left_cancel₀ hpi h1
      have h3 : (j : ℝ) + (k : ℝ) = (m : ℝ) * (N : ℝ) := by
        have := congrArg (· * (N : ℝ)) h2
        field_simp [hNne] at this
        linarith
      have hge : (0 : ℝ) ≤ (j : ℝ) + (k : ℝ) := by positivity
      have hlt : (j : ℝ) + (k : ℝ) < 2 * N := by
        have : (j : ℝ) < N := Nat.cast_lt.mpr j.isLt
        have : (k : ℝ) < N := Nat.cast_lt.mpr k.isLt
        linarith
      have hm0 : (0 : ℤ) ≤ m := by exact_mod_cast (show (0 : ℝ) ≤ m by nlinarith)
      have hm2 : m < (2 : ℤ) := by exact_mod_cast (show (m : ℝ) < 2 by nlinarith)
      have hcases : m = 0 ∨ m = 1 := by omega
      rcases hcases with rfl | rfl
      · have hjk0 : (j : ℕ) + (k : ℕ) = 0 := by
          have : ((j : ℕ) + (k : ℕ) : ℝ) = 0 := by simp at h3; linarith
          exact_mod_cast this
        have hj0 : (j : ℕ) = 0 := by omega
        have hk0 : (k : ℕ) = 0 := by omega
        exact Or.inl (Fin.ext (hj0.trans hk0.symm))
      · have hjkN : (j : ℕ) + (k : ℕ) = N := by
          have : ((j : ℕ) + (k : ℕ) : ℝ) = N := by simp at h3; linarith
          exact_mod_cast this
        right
        apply Fin.ext
        have hk0 : (k : ℕ) ≠ 0 := by have := j.isLt; omega
        rw [Fin.val_neg' k, Nat.mod_eq_of_lt (by omega)]
        omega
  · rintro (rfl | rfl)
    · rfl
    · exact hcos_neg k

/-- At `ε = 0, b = 0, a ≠ 0`, two rotor indices `j, k : Fin N` have equal eigenvalues if and only
if `j = k` or `j = -k`. -/
theorem rotorEigenvalue_zero_eq_iff {N : ℕ} [NeZero N] {a : ℝ} (ha : a ≠ 0) (j k : Fin N) :
    rotorEigenvalue N a 0 j = rotorEigenvalue N a 0 k ↔ j = k ∨ j = -k := by
  simp only [rotorEigenvalue_def, sub_zero, mul_eq_mul_left_iff, ha, or_false]
  exact cos_two_pi_div_eq_iff j k

/-- Free-rotor multiplicity counts for even dimension `N` (`ε = 0, b = 0, a ≠ 0`, Section 2 and
Appendix A.6): exactly `2` simple indices (`0` and `N / 2`) and `N - 2` indices pairing into
`N / 2 - 1` degenerate pairs of multiplicity `2`. -/
theorem rotorEigenvalue_multiplicity_even {N : ℕ} (hN : Even N) [NeZero N] {a : ℝ} (ha : a ≠ 0) :
    (Finset.univ.filter fun k : Fin N ↦
      (Finset.univ.filter fun j : Fin N ↦
        rotorEigenvalue N a 0 j = rotorEigenvalue N a 0 k).card = 1).card = 2 ∧
    (Finset.univ.filter fun k : Fin N ↦
      (Finset.univ.filter fun j : Fin N ↦
        rotorEigenvalue N a 0 j = rotorEigenvalue N a 0 k).card = 2).card = N - 2 := by
  have hfiber : ∀ k : Fin N,
      (Finset.univ.filter fun j : Fin N ↦
        rotorEigenvalue N a 0 j = rotorEigenvalue N a 0 k) = {k, -k} := fun k ↦ by
    ext j
    simp [rotorEigenvalue_zero_eq_iff ha]
  have hfixed : ∀ k : Fin N, k = -k ↔ (k : ℕ) = 0 ∨ (k : ℕ) = N / 2 := fun k ↦ by
    obtain ⟨m, rfl⟩ := hN
    have hm : m ≠ 0 := fun h ↦ NeZero.ne (m + m) (by omega)
    rw [show (m + m) / 2 = m by omega]
    by_cases hk0 : (k : ℕ) = 0
    · obtain rfl : k = 0 := Fin.ext hk0; simp
    · have hklt : (k : ℕ) < m + m := k.isLt
      rw [Fin.ext_iff, Fin.val_neg' k, Nat.mod_eq_of_lt (by omega)]
      omega
  have hcard1 : ∀ k : Fin N,
      (Finset.univ.filter fun j : Fin N ↦
        rotorEigenvalue N a 0 j = rotorEigenvalue N a 0 k).card =
      if (k : ℕ) = 0 ∨ (k : ℕ) = N / 2 then 1 else 2 := fun k ↦ by
    rw [hfiber k]
    by_cases h : k = -k
    · have hp : (k : ℕ) = 0 ∨ (k : ℕ) = N / 2 := (hfixed k).mp h
      simp only [hp, ↓reduceIte, ← h, Finset.pair_eq_singleton, Finset.card_singleton]
    · have hnp : ¬((k : ℕ) = 0 ∨ (k : ℕ) = N / 2) := mt (hfixed k).mpr h
      simp only [hnp, ↓reduceIte, Finset.card_pair h]
  have hN2 : 2 ≤ N := by
    obtain ⟨m, rfl⟩ := hN
    have hm : m ≠ 0 := fun h ↦ NeZero.ne (m + m) (by omega)
    omega
  let k0 : Fin N := ⟨0, NeZero.pos N⟩
  let kh : Fin N := ⟨N / 2, by omega⟩
  have hne : k0 ≠ kh := fun h ↦ by
    have := congrArg Fin.val h
    dsimp [k0, kh] at this
    omega
  have hmem_pair : ∀ k : Fin N, k ∈ ({k0, kh} : Finset (Fin N)) ↔
      (k : ℕ) = 0 ∨ (k : ℕ) = N / 2 := fun k ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, k0, kh]
  have hset1 : (Finset.univ.filter fun k : Fin N ↦
      (Finset.univ.filter fun j : Fin N ↦
        rotorEigenvalue N a 0 j = rotorEigenvalue N a 0 k).card = 1) = {k0, kh} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcard1, hmem_pair]
    split_ifs with h
    · exact iff_of_true rfl h
    · exact iff_of_false (by decide) h
  have hset2 : (Finset.univ.filter fun k : Fin N ↦
      (Finset.univ.filter fun j : Fin N ↦
        rotorEigenvalue N a 0 j = rotorEigenvalue N a 0 k).card = 2) =
      Finset.univ \ {k0, kh} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcard1, Finset.mem_sdiff, hmem_pair]
    split_ifs with h
    · exact iff_of_false (by decide) (not_not.mpr h)
    · exact iff_of_true rfl h
  refine ⟨by rw [hset1, Finset.card_pair hne], ?_⟩
  rw [hset2, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
    Finset.card_pair hne]

/-- Free-rotor multiplicity counts for odd dimension `N` (`ε = 0, b = 0, a ≠ 0`, Section 2 and
Appendix A.6): exactly `1` simple index (`0`) and `N - 1` indices pairing into `(N - 1) / 2`
degenerate pairs of multiplicity `2`. -/
theorem rotorEigenvalue_multiplicity_odd {N : ℕ} (hN : Odd N) {a : ℝ} (ha : a ≠ 0) :
    (Finset.univ.filter fun k : Fin N ↦
      (Finset.univ.filter fun j : Fin N ↦
        rotorEigenvalue N a 0 j = rotorEigenvalue N a 0 k).card = 1).card = 1 ∧
    (Finset.univ.filter fun k : Fin N ↦
      (Finset.univ.filter fun j : Fin N ↦
        rotorEigenvalue N a 0 j = rotorEigenvalue N a 0 k).card = 2).card = N - 1 := by
  have hnz : NeZero N := ⟨by obtain ⟨m, rfl⟩ := hN; omega⟩
  have hfiber : ∀ k : Fin N,
      (Finset.univ.filter fun j : Fin N ↦
        rotorEigenvalue N a 0 j = rotorEigenvalue N a 0 k) = {k, -k} := fun k ↦ by
    ext j
    simp [rotorEigenvalue_zero_eq_iff ha]
  have hfixed : ∀ k : Fin N, k = -k ↔ (k : ℕ) = 0 := fun k ↦ by
    obtain ⟨m, rfl⟩ := hN
    by_cases hk0 : (k : ℕ) = 0
    · obtain rfl : k = 0 := Fin.ext hk0; simp
    · have hklt : (k : ℕ) < 2 * m + 1 := k.isLt
      rw [Fin.ext_iff, Fin.val_neg' k, Nat.mod_eq_of_lt (by omega)]
      omega
  have hcard1 : ∀ k : Fin N,
      (Finset.univ.filter fun j : Fin N ↦
        rotorEigenvalue N a 0 j = rotorEigenvalue N a 0 k).card =
      if (k : ℕ) = 0 then 1 else 2 := fun k ↦ by
    rw [hfiber k]
    by_cases h : k = -k
    · have hp : (k : ℕ) = 0 := (hfixed k).mp h
      simp only [hp, ↓reduceIte, ← h, Finset.pair_eq_singleton, Finset.card_singleton]
    · have hnp : (k : ℕ) ≠ 0 := mt (hfixed k).mpr h
      simp only [hnp, ↓reduceIte, Finset.card_pair h]
  let k0 : Fin N := ⟨0, NeZero.pos N⟩
  have hmem_sing : ∀ k : Fin N, k ∈ ({k0} : Finset (Fin N)) ↔ (k : ℕ) = 0 := fun k ↦ by
    simp only [Finset.mem_singleton, Fin.ext_iff, k0]
  have hset1 : (Finset.univ.filter fun k : Fin N ↦
      (Finset.univ.filter fun j : Fin N ↦
        rotorEigenvalue N a 0 j = rotorEigenvalue N a 0 k).card = 1) = {k0} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcard1, hmem_sing]
    split_ifs with h
    · exact iff_of_true rfl h
    · exact iff_of_false (by decide) h
  have hset2 : (Finset.univ.filter fun k : Fin N ↦
      (Finset.univ.filter fun j : Fin N ↦
        rotorEigenvalue N a 0 j = rotorEigenvalue N a 0 k).card = 2) =
      Finset.univ \ {k0} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcard1, Finset.mem_sdiff, hmem_sing]
    split_ifs with h
    · exact iff_of_false (by decide) (not_not.mpr h)
    · exact iff_of_true rfl h
  refine ⟨by rw [hset1, Finset.card_singleton], ?_⟩
  rw [hset2, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
    Finset.card_singleton]

end Papers.arxiv_2507_11696
