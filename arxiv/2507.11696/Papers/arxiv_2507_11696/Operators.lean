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

public import PaperLib.LinearAlgebra.Matrix.TwistedCirculant

import Mathlib.Analysis.Complex.Trigonometric

/-!
# Discrete Fourier Transform and Weyl-Heisenberg Operators

This module formalizes the finite-dimensional Hilbert-space primitives for the quantized shifted
Harper model from Appendix A.1 (`ap:defs`) of Quillen, Skerrett, Sowinski, and Miakhel
(arXiv:2507.11696v2): the primitive root of unity `ω = exp(2πi / N)`, the unitary discrete Fourier
transform `Q_FT`, the Fourier orthonormal basis `{|m⟩_F}`, the discrete angle and momentum
operators `φ̂`, `p̂`, the Schwinger clock and shift operators `Ẑ`, `X̂`, and the discrete parity
operator `P̂`, together with their unitarity, integer-power, Weyl-Heisenberg commutation, DFT
conjugation, and parity-involution identities.

## Main declarations

- `omega`: primitive `N`-th root of unity `exp(2 * π * I / N)`.
- `qftMatrix`, `fourierBasisVec`, `fourierOrthonormalBasis`: unitary discrete Fourier transform
  `Q_FT` and the orthonormal Fourier basis `|m⟩_F = Q_FT |m⟩`.
- `angleOp`, `momentumOp`: discrete angle and momentum operators `φ̂` and `p̂`.
- `clockOp`, `shiftOp`, `parityOp`: Schwinger clock `Ẑ`, shift `X̂`, and parity `P̂` operators,
  with Weyl-Heisenberg commutation relations (`eqn:ZflipX`, `eqn:ZXZk`), DFT conjugation
  identities (`eqn:QFTstuff`), and parity conjugations (`eqn:Par_com`,
  `commute_qftMatrix_parityOp`).

## Source correspondence

- Appendix A.1 (`ap:defs`): `eqn:fbasis`, `eqn:phi_p`, `eqn:clock_shift`, `eqn:ZflipX`,
  `eqn:QFTstuff`, `eqn:parity`.
- Appendix A.2 (`ap:bshift`): `eqn:ZXZk`, `eqn:Par_com`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix InnerProductSpace

namespace Papers.arxiv_2507_11696

/-! ### Primitive Root of Unity and Discrete Fourier Transform -/

/-- Complex `N`-th root of unity `ω = exp(2 * π * I / N)`. -/
noncomputable def omega (N : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))

theorem omega_def (N : ℕ) : omega N = Complex.exp (2 * Real.pi * Complex.I / (N : ℂ)) := rfl

theorem omega_ne_zero (N : ℕ) : omega N ≠ 0 :=
  Complex.exp_ne_zero _

@[simp]
theorem omega_pow_self (N : ℕ) [NeZero N] : omega N ^ N = 1 := by
  rw [omega_def, ← Complex.exp_nat_mul]
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hmul : (N : ℂ) * (2 * Real.pi * Complex.I / (N : ℂ)) = 2 * Real.pi * Complex.I := by
    field_simp [hN]
  rw [hmul, Complex.exp_two_pi_mul_I]

theorem omega_zpow_self (N : ℕ) [NeZero N] : omega N ^ (N : ℤ) = 1 := by
  rw [zpow_natCast, omega_pow_self]

@[simp]
theorem star_omega (N : ℕ) : star (omega N) = (omega N)⁻¹ := by
  rw [omega_def, RCLike.star_def, ← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    Complex.conj_natCast]
  ring

@[simp]
theorem conj_omega (N : ℕ) : starRingEnd ℂ (omega N) = (omega N)⁻¹ :=
  star_omega N

theorem omega_mul_inv (N : ℕ) : omega N * (omega N)⁻¹ = 1 :=
  mul_inv_cancel₀ (omega_ne_zero N)

theorem inv_omega_mul (N : ℕ) : (omega N)⁻¹ * omega N = 1 :=
  inv_mul_cancel₀ (omega_ne_zero N)

/-- For `2 ≤ N`, the sum of all `N`-th roots of unity vanishes: `∑ j : Fin N, ω^j = 0`. -/
theorem sum_omega_pow_eq_zero {N : ℕ} (hN : 2 ≤ N) :
    ∑ j : Fin N, omega N ^ (j : ℕ) = 0 := by
  have : NeZero N := ⟨by omega⟩
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ omega N ^ j)]
  have hne1 : omega N ≠ 1 := by
    intro h1
    rw [omega_def, Complex.exp_eq_one_iff] at h1
    obtain ⟨k, hk⟩ := h1
    have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hkN : (k : ℂ) * (N : ℂ) = 1 := by
      have hmul := congrArg (· * (N : ℂ)) hk
      have h1' : (2 * Real.pi * Complex.I / (N : ℂ)) * (N : ℂ) = 2 * Real.pi * Complex.I := by
        field_simp [hNne]
      rw [h1'] at hmul
      have h2 : (k : ℂ) * (N : ℂ) * (2 * Real.pi * Complex.I) =
          1 * (2 * Real.pi * Complex.I) := by
        calc (k : ℂ) * (N : ℂ) * (2 * Real.pi * Complex.I)
            = (k : ℂ) * (2 * Real.pi * Complex.I) * (N : ℂ) := by ring
          _ = 1 * (2 * Real.pi * Complex.I) := by rw [one_mul, ← hmul]
      exact mul_right_cancel₀ hpi h2
    have hkZ : k * (N : ℤ) = 1 := by exact_mod_cast hkN
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hkZ with ⟨_, hN1⟩ | ⟨_, hN1⟩ <;> omega
  rw [geom_sum_eq hne1, omega_pow_self, sub_self, zero_div]

/-- For even `N ≠ 0`, `ω ^ (N / 2) = -1`. -/
theorem omega_pow_half_of_even {N : ℕ} (hN : Even N) [NeZero N] :
    omega N ^ (N / 2) = -1 := by
  obtain ⟨m, rfl⟩ := hN
  have hm : m ≠ 0 := fun h ↦ NeZero.ne (m + m) (by omega)
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  rw [show (m + m) / 2 = m by omega, omega_def, ← Complex.exp_nat_mul]
  have harg : (m : ℂ) * (2 * Real.pi * Complex.I / ((m + m : ℕ) : ℂ)) = Real.pi * Complex.I := by
    push_cast
    field_simp [hmC]
    ring
  rw [harg, Complex.exp_pi_mul_I]

/-- Discrete Fourier transform unitary matrix `Q_FT` with entries `(Q_FT)_{j,k} = ω^{jk} / √N`. -/
noncomputable def qftMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.posDFTMatrix N

theorem qftMatrix_def (N : ℕ) : qftMatrix N = Matrix.posDFTMatrix N := rfl

@[simp, grind =]
theorem qftMatrix_apply (N : ℕ) (j k : Fin N) :
    qftMatrix N j k = ((Real.sqrt N : ℂ)⁻¹) * omega N ^ ((j : ℕ) * (k : ℕ)) := by
  rw [qftMatrix_def, Matrix.posDFTMatrix_apply, omega_def, ← Complex.exp_nat_mul]
  congr 2
  push_cast
  ring

@[simp]
theorem qftMatrix_transpose (N : ℕ) : (qftMatrix N)ᵀ = qftMatrix N :=
  Matrix.transpose_posDFTMatrix N

@[simp]
theorem qftMatrix_conjTranspose_mul_self (N : ℕ) [NeZero N] :
    (qftMatrix N)ᴴ * qftMatrix N = 1 :=
  Matrix.posDFTMatrix_conjTranspose_mul_self N

@[simp]
theorem qftMatrix_mul_conjTranspose_self (N : ℕ) [NeZero N] :
    qftMatrix N * (qftMatrix N)ᴴ = 1 :=
  Matrix.posDFTMatrix_mul_conjTranspose_self N

theorem isUnit_qftMatrix (N : ℕ) [NeZero N] : IsUnit (qftMatrix N) :=
  ⟨⟨qftMatrix N, (qftMatrix N)ᴴ, qftMatrix_mul_conjTranspose_self N,
    qftMatrix_conjTranspose_mul_self N⟩, rfl⟩

/-- The `m`-th Fourier basis vector `|m⟩_F = Q_FT |m⟩` in `EuclideanSpace ℂ (Fin N)`. -/
noncomputable def fourierBasisVec (N : ℕ) (m : Fin N) : EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 (fun j : Fin N ↦ qftMatrix N j m)

theorem fourierBasisVec_def (N : ℕ) (m : Fin N) :
    fourierBasisVec N m = WithLp.toLp 2 (fun j : Fin N ↦ qftMatrix N j m) := rfl

@[simp, grind =]
theorem fourierBasisVec_apply (N : ℕ) (m j : Fin N) :
    fourierBasisVec N m j = qftMatrix N j m := rfl

/-- Orthonormality of the Fourier basis vectors `|m⟩_F` for `N ≠ 0`. -/
theorem orthonormal_fourierBasisVec (N : ℕ) [NeZero N] :
    Orthonormal ℂ (fourierBasisVec N) := by
  rw [orthonormal_iff_ite]
  intro m₁ m₂
  have hmul : ((qftMatrix N)ᴴ * qftMatrix N) m₁ m₂ = (1 : Matrix (Fin N) (Fin N) ℂ) m₁ m₂ :=
    congrArg (fun M : Matrix (Fin N) (Fin N) ℂ ↦ M m₁ m₂) (qftMatrix_conjTranspose_mul_self N)
  rw [PiLp.inner_apply]
  simp_rw [RCLike.inner_apply, fourierBasisVec_apply]
  simpa [Matrix.mul_apply, Matrix.one_apply, mul_comm] using hmul

/-- The Fourier basis vectors `{|m⟩_F}` span `EuclideanSpace ℂ (Fin N)` for `N ≠ 0`. -/
theorem span_fourierBasisVec_eq_top (N : ℕ) [NeZero N] :
    ⊤ ≤ Submodule.span ℂ (Set.range (fourierBasisVec N)) := by
  intro x _
  have hx : x = ∑ m : Fin N, ⟪fourierBasisVec N m, x⟫_ℂ • fourierBasisVec N m := by
    ext j
    have hmul : (qftMatrix N * (qftMatrix N)ᴴ) j = (1 : Matrix (Fin N) (Fin N) ℂ) j :=
      congrFun (qftMatrix_mul_conjTranspose_self N) j
    have hrhs : (∑ m : Fin N, ⟪fourierBasisVec N m, x⟫_ℂ • fourierBasisVec N m) j =
        ∑ m : Fin N, (∑ i : Fin N, starRingEnd ℂ (qftMatrix N i m) * x i) * qftMatrix N j m := by
      simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply,
        RCLike.inner_apply, fourierBasisVec_apply]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hrhs]
    calc x j = ∑ i : Fin N, (1 : Matrix (Fin N) (Fin N) ℂ) j i * x i := by
          simp [Matrix.one_apply]
      _ = ∑ i : Fin N, (∑ m : Fin N, qftMatrix N j m * star (qftMatrix N i m)) * x i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hij : ∑ m : Fin N, qftMatrix N j m * star (qftMatrix N i m) =
              (1 : Matrix (Fin N) (Fin N) ℂ) j i := by
            have h0 := congrFun hmul i
            rw [Matrix.mul_apply] at h0
            simpa only [Matrix.conjTranspose_apply] using h0
          rw [hij]
      _ = ∑ m : Fin N, (∑ i : Fin N, starRingEnd ℂ (qftMatrix N i m) * x i) *
            qftMatrix N j m := by
          calc ∑ i : Fin N, (∑ m : Fin N, qftMatrix N j m * star (qftMatrix N i m)) * x i
              = ∑ i : Fin N, ∑ m : Fin N, (qftMatrix N j m * star (qftMatrix N i m)) * x i :=
                  Finset.sum_congr rfl fun i _ ↦ Finset.sum_mul _ _ _
            _ = ∑ m : Fin N, ∑ i : Fin N, (qftMatrix N j m * star (qftMatrix N i m)) * x i :=
                  Finset.sum_comm
            _ = ∑ m : Fin N, ∑ i : Fin N, (starRingEnd ℂ (qftMatrix N i m) * x i) *
                  qftMatrix N j m :=
                  Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun i _ ↦ by
                    rw [RCLike.star_def]; ring
            _ = ∑ m : Fin N, (∑ i : Fin N, starRingEnd ℂ (qftMatrix N i m) * x i) *
                  qftMatrix N j m :=
                  Finset.sum_congr rfl fun m _ ↦ (Finset.sum_mul _ _ _).symm
  rw [hx]
  exact Submodule.sum_mem _ fun m _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)

/-- The orthonormal Fourier basis `{|m⟩_F}` of `EuclideanSpace ℂ (Fin N)` for `N ≠ 0`. -/
noncomputable def fourierOrthonormalBasis (N : ℕ) [NeZero N] :
    OrthonormalBasis (Fin N) ℂ (EuclideanSpace ℂ (Fin N)) :=
  OrthonormalBasis.mk (orthonormal_fourierBasisVec N) (span_fourierBasisVec_eq_top N)

@[simp]
theorem fourierOrthonormalBasis_apply (N : ℕ) [NeZero N] (m : Fin N) :
    fourierOrthonormalBasis N m = fourierBasisVec N m :=
  congrFun
    (OrthonormalBasis.coe_mk (orthonormal_fourierBasisVec N) (span_fourierBasisVec_eq_top N)) m

/-! ### Angle, Momentum, Clock, Shift, and Parity Operators -/

/-- Discrete angle operator `φ̂ = ∑ j, (2 * π * j / N) |j⟩⟨j|`. -/
noncomputable def angleOp (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun j : Fin N ↦ ((2 * Real.pi * (j : ℝ) / (N : ℝ) : ℝ) : ℂ)

theorem angleOp_def (N : ℕ) :
    angleOp N = Matrix.diagonal fun j : Fin N ↦ ((2 * Real.pi * (j : ℝ) / (N : ℝ) : ℝ) : ℂ) :=
  rfl

@[simp, grind =]
theorem angleOp_apply (N : ℕ) (i j : Fin N) :
    angleOp N i j = if i = j then ((2 * Real.pi * (i : ℝ) / (N : ℝ) : ℝ) : ℂ) else 0 := by
  rw [angleOp_def, Matrix.diagonal_apply]

theorem isHermitian_angleOp (N : ℕ) : (angleOp N).IsHermitian := by
  ext i j
  rw [Matrix.conjTranspose_apply, angleOp_apply, angleOp_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

/-- Discrete momentum operator `p̂ = Q_FT * φ̂ * Q_FT† = ∑ k, (2 * π * k / N) |k⟩_F ⟨k|_F`. -/
noncomputable def momentumOp (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  qftMatrix N * angleOp N * (qftMatrix N)ᴴ

theorem momentumOp_def (N : ℕ) :
    momentumOp N = qftMatrix N * angleOp N * (qftMatrix N)ᴴ := rfl

theorem isHermitian_momentumOp (N : ℕ) : (momentumOp N).IsHermitian := by
  rw [momentumOp_def]
  exact Matrix.isHermitian_mul_mul_conjTranspose (qftMatrix N) (isHermitian_angleOp N)

/-- Schwinger clock operator `Ẑ = ∑ j, ω^j |j⟩⟨j|`. -/
noncomputable def clockOp (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun j : Fin N ↦ omega N ^ (j : ℕ)

theorem clockOp_def (N : ℕ) :
    clockOp N = Matrix.diagonal fun j : Fin N ↦ omega N ^ (j : ℕ) := rfl

@[simp, grind =]
theorem clockOp_apply (N : ℕ) (i j : Fin N) :
    clockOp N i j = if i = j then omega N ^ (i : ℕ) else 0 := by
  rw [clockOp_def, Matrix.diagonal_apply]

theorem conjTranspose_clockOp_eq_diagonal (N : ℕ) :
    (clockOp N)ᴴ = Matrix.diagonal fun j : Fin N ↦ (omega N)⁻¹ ^ (j : ℕ) := by
  rw [clockOp_def, Matrix.diagonal_conjTranspose]
  congr 1
  ext j
  simp only [Pi.star_apply, RCLike.star_def, map_pow, conj_omega, inv_pow]

/-- Schwinger shift operator `X̂ = ∑ j, |(j + 1) mod N⟩⟨j|`. -/
def shiftOp (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.twistedShift N (1 : ℂ)

theorem shiftOp_def (N : ℕ) : shiftOp N = Matrix.twistedShift N (1 : ℂ) := rfl

@[simp, grind =]
theorem shiftOp_apply (N : ℕ) (i j : Fin N) :
    shiftOp N i j =
      if (i : ℕ) = (j : ℕ) + 1 then 1
      else if (i : ℕ) = 0 ∧ (j : ℕ) + 1 = N then 1 else 0 := by
  rw [shiftOp_def, Matrix.twistedShift_apply]

theorem shiftOp_apply_mod (N : ℕ) (i j : Fin N) :
    shiftOp N i j = if (i : ℕ) = ((j : ℕ) + 1) % N then 1 else 0 := by
  rw [shiftOp_apply]
  have hj := j.isLt
  by_cases h1 : (j : ℕ) + 1 < N
  · rw [Nat.mod_eq_of_lt h1]
    split_ifs <;> first | omega | rfl
  · have hjN : (j : ℕ) + 1 = N := by omega
    rw [hjN, Nat.mod_self]
    split_ifs <;> first | omega | rfl

private lemma mul_shiftOp_apply {N : ℕ} [NeZero N] (A : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) :
    (A * shiftOp N) i j = A i ⟨((j : ℕ) + 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩ := by
  rw [Matrix.mul_apply]
  let j1 : Fin N := ⟨((j : ℕ) + 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩
  rw [Finset.sum_eq_single j1]
  · rw [shiftOp_apply_mod]
    simp [j1]
  · intro k _ hk
    have hne : (k : ℕ) ≠ ((j : ℕ) + 1) % N := fun h ↦ hk (Fin.ext h)
    rw [shiftOp_apply_mod, ite_eq_right_iff.mpr fun h ↦ absurd h hne, mul_zero]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

@[simp]
theorem clockOp_conjTranspose_mul_self (N : ℕ) : (clockOp N)ᴴ * clockOp N = 1 := by
  rw [conjTranspose_clockOp_eq_diagonal, clockOp_def, Matrix.diagonal_mul_diagonal]
  ext i j
  rw [Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with h
  · rw [← mul_pow, inv_omega_mul, one_pow]
  · rfl

@[simp]
theorem clockOp_mul_conjTranspose_self (N : ℕ) : clockOp N * (clockOp N)ᴴ = 1 := by
  rw [conjTranspose_clockOp_eq_diagonal, clockOp_def, Matrix.diagonal_mul_diagonal]
  ext i j
  rw [Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with h
  · rw [← mul_pow, omega_mul_inv, one_pow]
  · rfl

theorem isUnit_clockOp (N : ℕ) : IsUnit (clockOp N) :=
  ⟨⟨clockOp N, (clockOp N)ᴴ, clockOp_mul_conjTranspose_self N,
    clockOp_conjTranspose_mul_self N⟩, rfl⟩

@[simp]
theorem clockOp_pow_self (N : ℕ) [NeZero N] : clockOp N ^ N = 1 := by
  rw [clockOp_def, Matrix.diagonal_pow]
  ext i j
  rw [Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with h
  · dsimp
    rw [← pow_mul, mul_comm (i : ℕ) N, pow_mul, omega_pow_self, one_pow]
  · rfl

@[simp]
theorem shiftOp_pow_self (N : ℕ) [NeZero N] : shiftOp N ^ N = 1 := by
  rw [shiftOp_def, Matrix.twistedShift_pow_self, one_smul]

@[simp]
theorem shiftOp_conjTranspose_mul_self (N : ℕ) : (shiftOp N)ᴴ * shiftOp N = 1 := by
  by_cases hN : N = 0
  · subst hN; ext i; exact Fin.elim0 i
  · have hnz : NeZero N := ⟨hN⟩
    ext i j
    rw [mul_shiftOp_apply, Matrix.conjTranspose_apply, shiftOp_apply_mod, Matrix.one_apply]
    have hiff : (((j : ℕ) + 1) % N = ((i : ℕ) + 1) % N) ↔ i = j := by
      have hi := i.isLt
      have hj := j.isLt
      constructor
      · intro hmod
        apply Fin.ext
        by_cases hi1 : (i : ℕ) + 1 < N <;> by_cases hj1 : (j : ℕ) + 1 < N
        · rw [Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt hj1] at hmod; omega
        · have hjN : (j : ℕ) + 1 = N := by omega
          rw [Nat.mod_eq_of_lt hi1, hjN, Nat.mod_self] at hmod; omega
        · have hiN : (i : ℕ) + 1 = N := by omega
          rw [hiN, Nat.mod_self, Nat.mod_eq_of_lt hj1] at hmod; omega
        · omega
      · intro hij; subst hij; rfl
    split_ifs with h1 h2 h2
    · simp
    · exact absurd (hiff.mp h1) h2
    · exact absurd (hiff.mpr h2) h1
    · simp

@[simp]
theorem shiftOp_mul_conjTranspose_self (N : ℕ) : shiftOp N * (shiftOp N)ᴴ = 1 := by
  cases N with
  | zero => ext i; exact Fin.elim0 i
  | succ M =>
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    let iPrev : Fin (M + 1) := ⟨((i : ℕ) + M) % (M + 1), Nat.mod_lt _ (Nat.succ_pos M)⟩
    have hiPrev : (i : ℕ) = ((iPrev : ℕ) + 1) % (M + 1) := by
      dsimp [iPrev]
      by_cases hi0 : (i : ℕ) = 0
      · rw [hi0, zero_add, Nat.mod_eq_of_lt (Nat.lt_succ_self M), Nat.mod_self]
      · have hiLt := i.isLt
        have hle : M + 1 ≤ (i : ℕ) + M := by omega
        have hsub : (i : ℕ) + M - (M + 1) = (i : ℕ) - 1 := by omega
        have hlt1 : (i : ℕ) - 1 < M + 1 := by omega
        rw [Nat.mod_eq_sub_mod hle, hsub, Nat.mod_eq_of_lt hlt1,
          Nat.sub_add_cancel (Nat.pos_of_ne_zero hi0), Nat.mod_eq_of_lt hiLt]
    rw [Finset.sum_eq_single iPrev]
    · simp only [Matrix.conjTranspose_apply, shiftOp_apply_mod, ← hiPrev]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : (j : ℕ) ≠ (i : ℕ) := fun h ↦ hij (Fin.ext h.symm)
        simp [hij, hne]
    · intro k _ hk
      rw [shiftOp_apply_mod]
      have hne : (i : ℕ) ≠ ((k : ℕ) + 1) % (M + 1) := by
        intro heq
        apply hk
        apply Fin.ext
        dsimp [iPrev]
        have hkLt := k.isLt
        by_cases hk1 : (k : ℕ) + 1 < M + 1
        · rw [Nat.mod_eq_of_lt hk1] at heq
          rw [heq, show (k : ℕ) + 1 + M = (k : ℕ) + (M + 1) by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hkLt]
        · have hkM : (k : ℕ) = M := by omega
          rw [hkM, Nat.mod_self] at heq
          rw [heq, zero_add, Nat.mod_eq_of_lt (Nat.lt_succ_self M), hkM]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, zero_mul]
    · exact fun h ↦ absurd (Finset.mem_univ _) h

theorem isUnit_shiftOp (N : ℕ) : IsUnit (shiftOp N) :=
  ⟨⟨shiftOp N, (shiftOp N)ᴴ, shiftOp_mul_conjTranspose_self N,
    shiftOp_conjTranspose_mul_self N⟩, rfl⟩

private lemma unitary_inv_eq_conjTranspose {N : ℕ} {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : Uᴴ * U = 1) : U⁻¹ = Uᴴ :=
  Matrix.inv_eq_left_inv hU

private lemma unitary_pow_conjTranspose {N : ℕ} {U : Matrix (Fin N) (Fin N) ℂ}
    (m : ℕ) : (U ^ m)ᴴ = Uᴴ ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', Matrix.conjTranspose_mul, ih, ← pow_succ]

private lemma unitary_pow_inv_eq_conjTranspose_pow {N : ℕ} {U : Matrix (Fin N) (Fin N) ℂ}
    (hU1 : Uᴴ * U = 1) (m : ℕ) :
    (U ^ m)⁻¹ = Uᴴ ^ m := by
  refine Matrix.inv_eq_left_inv ?_
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ', Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, hU1, Matrix.one_mul, ih]

private lemma unitary_zpow_eq_pow_or_conjTranspose_pow {N : ℕ} {U : Matrix (Fin N) (Fin N) ℂ}
    (hU1 : Uᴴ * U = 1) :
    ∀ k : ℤ, match k with
      | Int.ofNat m => U ^ k = U ^ m ∧ U ^ (-k) = Uᴴ ^ m
      | Int.negSucc m => U ^ k = Uᴴ ^ (m + 1) ∧ U ^ (-k) = U ^ (m + 1)
  | Int.ofNat m => by
    refine ⟨zpow_natCast U m, ?_⟩
    cases m with
    | zero => simp
    | succ m =>
      change U ^ (Int.negSucc m) = Uᴴ ^ (m + 1)
      rw [zpow_negSucc, unitary_pow_inv_eq_conjTranspose_pow hU1]
  | Int.negSucc m => by
    refine ⟨?_, ?_⟩
    · rw [zpow_negSucc, unitary_pow_inv_eq_conjTranspose_pow hU1]
    · change U ^ ((m + 1 : ℕ) : ℤ) = U ^ (m + 1)
      exact zpow_natCast U (m + 1)

private lemma unitary_zpow_conjTranspose {N : ℕ} {U : Matrix (Fin N) (Fin N) ℂ}
    (hU1 : Uᴴ * U = 1) (k : ℤ) :
    (U ^ k)ᴴ = U ^ (-k) := by
  have hk := unitary_zpow_eq_pow_or_conjTranspose_pow hU1 k
  cases k with
  | ofNat m => rw [hk.1, hk.2, unitary_pow_conjTranspose]
  | negSucc m => rw [hk.1, hk.2, unitary_pow_conjTranspose, Matrix.conjTranspose_conjTranspose]

private lemma unitary_zpow_mul_neg {N : ℕ} {U : Matrix (Fin N) (Fin N) ℂ}
    (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1) (k : ℤ) :
    U ^ k * U ^ (-k) = 1 := by
  have hpow1 : ∀ m : ℕ, Uᴴ ^ m * U ^ m = 1 := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, pow_succ', Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, hU1, Matrix.one_mul, ih]
  have hpow2 : ∀ m : ℕ, U ^ m * Uᴴ ^ m = 1 := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, pow_succ', Matrix.mul_assoc, ← Matrix.mul_assoc U Uᴴ, hU2, Matrix.one_mul, ih]
  have hk := unitary_zpow_eq_pow_or_conjTranspose_pow hU1 k
  cases k with
  | ofNat m => rw [hk.1, hk.2]; exact hpow2 m
  | negSucc m => rw [hk.1, hk.2]; exact hpow1 (m + 1)

@[simp]
theorem clockOp_inv_eq_conjTranspose (N : ℕ) :
    (clockOp N : Matrix (Fin N) (Fin N) ℂ)⁻¹ = (clockOp N)ᴴ :=
  unitary_inv_eq_conjTranspose (clockOp_conjTranspose_mul_self N)

@[simp]
theorem shiftOp_inv_eq_conjTranspose (N : ℕ) :
    (shiftOp N : Matrix (Fin N) (Fin N) ℂ)⁻¹ = (shiftOp N)ᴴ :=
  unitary_inv_eq_conjTranspose (shiftOp_conjTranspose_mul_self N)

theorem clockOp_zpow_conjTranspose (N : ℕ) (k : ℤ) :
    ((clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ k)ᴴ =
      (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ (-k) :=
  unitary_zpow_conjTranspose (clockOp_conjTranspose_mul_self N) k

theorem shiftOp_zpow_conjTranspose (N : ℕ) (k : ℤ) :
    ((shiftOp N : Matrix (Fin N) (Fin N) ℂ) ^ k)ᴴ =
      (shiftOp N : Matrix (Fin N) (Fin N) ℂ) ^ (-k) :=
  unitary_zpow_conjTranspose (shiftOp_conjTranspose_mul_self N) k

@[simp]
theorem clockOp_zpow_mul_neg (N : ℕ) (k : ℤ) :
    (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ k *
      (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ (-k) = 1 :=
  unitary_zpow_mul_neg (clockOp_conjTranspose_mul_self N) (clockOp_mul_conjTranspose_self N) k

@[simp]
theorem shiftOp_zpow_mul_neg (N : ℕ) (k : ℤ) :
    (shiftOp N : Matrix (Fin N) (Fin N) ℂ) ^ k *
      (shiftOp N : Matrix (Fin N) (Fin N) ℂ) ^ (-k) = 1 :=
  unitary_zpow_mul_neg (shiftOp_conjTranspose_mul_self N) (shiftOp_mul_conjTranspose_self N) k

private lemma unitary_zpow_add {N : ℕ} {U : Matrix (Fin N) (Fin N) ℂ}
    (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1) (j k : ℤ) :
    U ^ (j + k) = U ^ j * U ^ k := by
  let u : (Matrix (Fin N) (Fin N) ℂ)ˣ := ⟨U, Uᴴ, hU2, hU1⟩
  have hval : ∀ z : ℤ, U ^ z = (u ^ z : (Matrix (Fin N) (Fin N) ℂ)ˣ) := fun z ↦ by
    have hz := unitary_zpow_eq_pow_or_conjTranspose_pow hU1 z
    cases z with
    | ofNat m =>
      rw [hz.1]
      change U ^ m = ↑(u ^ (m : ℤ))
      rw [zpow_natCast, Units.val_pow_eq_pow_val]
    | negSucc m =>
      rw [hz.1, zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val]
      rfl
  rw [hval (j + k), hval j, hval k, zpow_add, Units.val_mul]

theorem clockOp_zpow_add (N : ℕ) (j k : ℤ) :
    (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ (j + k) =
      (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ j * (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ k :=
  unitary_zpow_add (clockOp_conjTranspose_mul_self N) (clockOp_mul_conjTranspose_self N) j k

theorem shiftOp_zpow_add (N : ℕ) (j k : ℤ) :
    (shiftOp N : Matrix (Fin N) (Fin N) ℂ) ^ (j + k) =
      (shiftOp N : Matrix (Fin N) (Fin N) ℂ) ^ j * (shiftOp N : Matrix (Fin N) (Fin N) ℂ) ^ k :=
  unitary_zpow_add (shiftOp_conjTranspose_mul_self N) (shiftOp_mul_conjTranspose_self N) j k

/-- Weyl-Heisenberg commutation relation `Ẑ * X̂ = ω * X̂ * Ẑ`. -/
theorem clockOp_mul_shiftOp (N : ℕ) :
    clockOp N * shiftOp N = omega N • (shiftOp N * clockOp N) := by
  by_cases hN : N = 0
  · subst hN; ext i; exact Fin.elim0 i
  · have hnz : NeZero N := ⟨hN⟩
    ext i j
    rw [clockOp_def, Matrix.diagonal_mul, Matrix.smul_apply, Matrix.mul_diagonal, smul_eq_mul,
      shiftOp_apply_mod]
    split_ifs with hij
    · rw [hij]
      by_cases hj1 : (j : ℕ) + 1 < N
      · rw [Nat.mod_eq_of_lt hj1, pow_succ']; ring
      · have hjN : (j : ℕ) + 1 = N := by have := j.isLt; omega
        rw [hjN, Nat.mod_self, pow_zero, mul_one, one_mul, ← pow_succ', hjN, omega_pow_self]
    · simp

/-- Adjoint Weyl-Heisenberg commutation relation `Ẑ * X̂† = ω⁻¹ * X̂† * Ẑ`. -/
theorem clockOp_mul_shiftOp_conjTranspose (N : ℕ) :
    clockOp N * (shiftOp N)ᴴ = (omega N)⁻¹ • ((shiftOp N)ᴴ * clockOp N) := by
  calc clockOp N * (shiftOp N)ᴴ
      = ((shiftOp N)ᴴ * shiftOp N) * clockOp N * (shiftOp N)ᴴ := by
          rw [shiftOp_conjTranspose_mul_self, Matrix.one_mul]
    _ = (shiftOp N)ᴴ * (shiftOp N * clockOp N) * (shiftOp N)ᴴ := by
          simp only [Matrix.mul_assoc]
    _ = (shiftOp N)ᴴ * ((omega N)⁻¹ • (clockOp N * shiftOp N)) * (shiftOp N)ᴴ := by
          rw [clockOp_mul_shiftOp, smul_smul, inv_omega_mul, one_smul]
    _ = (omega N)⁻¹ • ((shiftOp N)ᴴ * clockOp N * (shiftOp N * (shiftOp N)ᴴ)) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    _ = (omega N)⁻¹ • ((shiftOp N)ᴴ * clockOp N) := by
          rw [shiftOp_mul_conjTranspose_self, Matrix.mul_one]

/-- Integer-power Weyl-Heisenberg commutation `Ẑ^k * X̂ * Ẑ^(-k) = ω^k • X̂` for `k : ℤ`. -/
theorem clockOp_zpow_mul_shiftOp (N : ℕ) (k : ℤ) :
    (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ k * shiftOp N *
        (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ (-k) =
      omega N ^ k • shiftOp N := by
  have hstep1 : ∀ m : ℕ, clockOp N ^ m * shiftOp N = omega N ^ m • (shiftOp N * clockOp N ^ m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Matrix.mul_assoc, ih, Matrix.mul_smul, ← Matrix.mul_assoc,
        clockOp_mul_shiftOp, Matrix.smul_mul, smul_smul, mul_comm (omega N ^ m), ← pow_succ',
        Matrix.mul_assoc]
  have hstep2 : ∀ m : ℕ,
      (clockOp N)ᴴ ^ m * shiftOp N = (omega N)⁻¹ ^ m • (shiftOp N * (clockOp N)ᴴ ^ m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hconj : (clockOp N)ᴴ * shiftOp N = (omega N)⁻¹ • (shiftOp N * (clockOp N)ᴴ) := by
        calc (clockOp N)ᴴ * shiftOp N
            = (clockOp N)ᴴ * shiftOp N * (clockOp N * (clockOp N)ᴴ) := by
                rw [clockOp_mul_conjTranspose_self, Matrix.mul_one]
          _ = (clockOp N)ᴴ * (shiftOp N * clockOp N) * (clockOp N)ᴴ := by
                simp only [Matrix.mul_assoc]
          _ = (clockOp N)ᴴ * ((omega N)⁻¹ • (clockOp N * shiftOp N)) * (clockOp N)ᴴ := by
                rw [clockOp_mul_shiftOp, smul_smul, inv_omega_mul, one_smul]
          _ = (omega N)⁻¹ • (((clockOp N)ᴴ * clockOp N) * shiftOp N * (clockOp N)ᴴ) := by
                simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
          _ = (omega N)⁻¹ • (shiftOp N * (clockOp N)ᴴ) := by
                rw [clockOp_conjTranspose_mul_self, Matrix.one_mul]
      rw [pow_succ', Matrix.mul_assoc, ih, Matrix.mul_smul, ← Matrix.mul_assoc,
        hconj, Matrix.smul_mul, smul_smul, mul_comm ((omega N)⁻¹ ^ m), ← pow_succ',
        Matrix.mul_assoc]
  have hk := unitary_zpow_eq_pow_or_conjTranspose_pow (clockOp_conjTranspose_mul_self N) k
  cases k with
  | ofNat m =>
    have hmul : clockOp N ^ m * (clockOp N)ᴴ ^ m = 1 := by
      simpa only [hk.1, hk.2] using clockOp_zpow_mul_neg N (Int.ofNat m)
    rw [hk.1, hk.2, hstep1 m, Matrix.smul_mul, Matrix.mul_assoc, hmul, Matrix.mul_one]
    rfl
  | negSucc m =>
    have hmul : (clockOp N)ᴴ ^ (m + 1) * clockOp N ^ (m + 1) = 1 := by
      simpa only [hk.1, hk.2] using clockOp_zpow_mul_neg N (Int.negSucc m)
    rw [hk.1, hk.2, hstep2 (m + 1), Matrix.smul_mul, Matrix.mul_assoc, hmul, Matrix.mul_one,
      zpow_negSucc, inv_pow]

/-- Adjoint integer-power Weyl-Heisenberg commutation
`Ẑ^k * X̂† * Ẑ^(-k) = ω^(-k) • X̂†` for `k : ℤ`. -/
theorem clockOp_zpow_mul_shiftOp_conjTranspose (N : ℕ) (k : ℤ) :
    (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ k * (shiftOp N)ᴴ *
        (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ (-k) =
      omega N ^ (-k) • (shiftOp N)ᴴ := by
  have hstep1 : ∀ m : ℕ,
      clockOp N ^ m * (shiftOp N)ᴴ = (omega N)⁻¹ ^ m • ((shiftOp N)ᴴ * clockOp N ^ m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Matrix.mul_assoc, ih, Matrix.mul_smul, ← Matrix.mul_assoc,
        clockOp_mul_shiftOp_conjTranspose, Matrix.smul_mul, smul_smul,
        mul_comm ((omega N)⁻¹ ^ m), ← pow_succ', Matrix.mul_assoc]
  have hstep2 : ∀ m : ℕ,
      (clockOp N)ᴴ ^ m * (shiftOp N)ᴴ = omega N ^ m • ((shiftOp N)ᴴ * (clockOp N)ᴴ ^ m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hconj : (clockOp N)ᴴ * (shiftOp N)ᴴ = omega N • ((shiftOp N)ᴴ * (clockOp N)ᴴ) := by
        have h := congrArg Matrix.conjTranspose (clockOp_mul_shiftOp N)
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, star_omega] at h
        have h' := congrArg (fun M ↦ omega N • M) h
        rw [smul_smul, omega_mul_inv, one_smul] at h'
        exact h'.symm
      rw [pow_succ', Matrix.mul_assoc, ih, Matrix.mul_smul, ← Matrix.mul_assoc,
        hconj, Matrix.smul_mul, smul_smul, mul_comm (omega N ^ m), ← pow_succ', Matrix.mul_assoc]
  have hk := unitary_zpow_eq_pow_or_conjTranspose_pow (clockOp_conjTranspose_mul_self N) k
  cases k with
  | ofNat m =>
    have hmul : clockOp N ^ m * (clockOp N)ᴴ ^ m = 1 := by
      simpa only [hk.1, hk.2] using clockOp_zpow_mul_neg N (Int.ofNat m)
    rw [hk.1, hk.2, hstep1 m, Matrix.smul_mul, Matrix.mul_assoc, hmul, Matrix.mul_one]
    cases m with
    | zero => simp
    | succ m =>
      change (omega N)⁻¹ ^ (m + 1) • (shiftOp N)ᴴ = omega N ^ (Int.negSucc m) • (shiftOp N)ᴴ
      rw [zpow_negSucc, inv_pow]
  | negSucc m =>
    have hmul : (clockOp N)ᴴ ^ (m + 1) * clockOp N ^ (m + 1) = 1 := by
      simpa only [hk.1, hk.2] using clockOp_zpow_mul_neg N (Int.negSucc m)
    rw [hk.1, hk.2, hstep2 (m + 1), Matrix.smul_mul, Matrix.mul_assoc, hmul, Matrix.mul_one]
    rfl

/-- Shift-power conjugation of the clock operator: `X̂^k * Ẑ * X̂^(-k) = ω^(-k) • Ẑ`. -/
theorem shiftOp_zpow_mul_clockOp (N : ℕ) (k : ℤ) :
    (shiftOp N : Matrix (Fin N) (Fin N) ℂ) ^ k * clockOp N *
        (shiftOp N : Matrix (Fin N) (Fin N) ℂ) ^ (-k) =
      omega N ^ (-k) • clockOp N := by
  have h1 : shiftOp N * clockOp N = (omega N)⁻¹ • (clockOp N * shiftOp N) := by
    rw [clockOp_mul_shiftOp, smul_smul, inv_omega_mul, one_smul]
  have h2 : (shiftOp N)ᴴ * clockOp N = omega N • (clockOp N * (shiftOp N)ᴴ) := by
    rw [clockOp_mul_shiftOp_conjTranspose, smul_smul, omega_mul_inv, one_smul]
  have hstep1 : ∀ m : ℕ,
      shiftOp N ^ m * clockOp N = (omega N)⁻¹ ^ m • (clockOp N * shiftOp N ^ m) :=
    fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', Matrix.mul_assoc, ih, Matrix.mul_smul, ← Matrix.mul_assoc,
          h1, Matrix.smul_mul, smul_smul, mul_comm ((omega N)⁻¹ ^ m), ← pow_succ', Matrix.mul_assoc]
  have hstep2 : ∀ m : ℕ,
      (shiftOp N)ᴴ ^ m * clockOp N = omega N ^ m • (clockOp N * (shiftOp N)ᴴ ^ m) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Matrix.mul_assoc, ih, Matrix.mul_smul, ← Matrix.mul_assoc,
        h2, Matrix.smul_mul, smul_smul, mul_comm (omega N ^ m), ← pow_succ', Matrix.mul_assoc]
  have hk := unitary_zpow_eq_pow_or_conjTranspose_pow (shiftOp_conjTranspose_mul_self N) k
  cases k with
  | ofNat m =>
    have hmul : shiftOp N ^ m * (shiftOp N)ᴴ ^ m = 1 := by
      simpa only [hk.1, hk.2] using shiftOp_zpow_mul_neg N (Int.ofNat m)
    rw [hk.1, hk.2, hstep1 m, Matrix.smul_mul, Matrix.mul_assoc, hmul, Matrix.mul_one]
    cases m with
    | zero => simp
    | succ m =>
      change (omega N)⁻¹ ^ (m + 1) • clockOp N = omega N ^ (Int.negSucc m) • clockOp N
      rw [zpow_negSucc, inv_pow]
  | negSucc m =>
    have hmul : (shiftOp N)ᴴ ^ (m + 1) * shiftOp N ^ (m + 1) = 1 := by
      simpa only [hk.1, hk.2] using shiftOp_zpow_mul_neg N (Int.negSucc m)
    rw [hk.1, hk.2, hstep2 (m + 1), Matrix.smul_mul, Matrix.mul_assoc, hmul, Matrix.mul_one]
    rfl

/-! ### Discrete Fourier Transform Conjugation Identities -/

private lemma omega_pow_mul_mod_add_one (N : ℕ) [NeZero N] (i j : Fin N) :
    omega N ^ ((i : ℕ) * (((j : ℕ) + 1) % N)) =
      omega N ^ (i : ℕ) * omega N ^ ((i : ℕ) * (j : ℕ)) := by
  by_cases hj1 : (j : ℕ) + 1 < N
  · rw [Nat.mod_eq_of_lt hj1, mul_add, mul_one, pow_add]; ring
  · have hjN : (j : ℕ) + 1 = N := by have := j.isLt; omega
    rw [hjN, Nat.mod_self, mul_zero, pow_zero]
    have hmul : omega N ^ (i : ℕ) * omega N ^ ((i : ℕ) * (j : ℕ)) = omega N ^ ((i : ℕ) * N) := by
      rw [← pow_add, show (i : ℕ) + (i : ℕ) * (j : ℕ) = (i : ℕ) * ((j : ℕ) + 1) by ring, hjN]
    rw [hmul, mul_comm (i : ℕ) N, pow_mul, omega_pow_self, one_pow]

/-- DFT conjugation of the shift operator: `Q_FT * X̂ * Q_FT† = Ẑ`. -/
theorem qftMatrix_mul_shiftOp_mul_conjTranspose (N : ℕ) [NeZero N] :
    qftMatrix N * shiftOp N * (qftMatrix N)ᴴ = clockOp N := by
  have hmul : qftMatrix N * shiftOp N = clockOp N * qftMatrix N := by
    ext i j
    rw [mul_shiftOp_apply, clockOp_def, Matrix.diagonal_mul, qftMatrix_apply, qftMatrix_apply]
    dsimp
    rw [omega_pow_mul_mod_add_one]
    ring
  rw [hmul, Matrix.mul_assoc, qftMatrix_mul_conjTranspose_self, Matrix.mul_one]

/-- Inverse DFT conjugation of the shift operator: `Q_FT† * X̂ * Q_FT = Ẑ†`. -/
theorem conjTranspose_qftMatrix_mul_shiftOp_mul_qftMatrix (N : ℕ) [NeZero N] :
    (qftMatrix N)ᴴ * shiftOp N * qftMatrix N = (clockOp N)ᴴ := by
  have hmul : (qftMatrix N)ᴴ * shiftOp N = (clockOp N)ᴴ * (qftMatrix N)ᴴ := by
    ext i j
    rw [mul_shiftOp_apply, conjTranspose_clockOp_eq_diagonal, Matrix.diagonal_mul,
      Matrix.conjTranspose_apply, Matrix.conjTranspose_apply, qftMatrix_apply, qftMatrix_apply]
    dsimp
    simp only [map_mul, map_inv₀, Complex.conj_ofReal, map_pow, conj_omega]
    rw [inv_pow, inv_pow, inv_pow, mul_comm (((j : ℕ) + 1) % N) (i : ℕ),
      omega_pow_mul_mod_add_one, mul_inv, mul_comm (j : ℕ) (i : ℕ)]
    ring
  rw [hmul, Matrix.mul_assoc, qftMatrix_conjTranspose_mul_self, Matrix.mul_one]

/-- Inverse DFT conjugation of the clock operator: `Q_FT† * Ẑ * Q_FT = X̂`. -/
theorem conjTranspose_qftMatrix_mul_clockOp_mul_qftMatrix (N : ℕ) [NeZero N] :
    (qftMatrix N)ᴴ * clockOp N * qftMatrix N = shiftOp N := by
  rw [← qftMatrix_mul_shiftOp_mul_conjTranspose N]
  calc (qftMatrix N)ᴴ * (qftMatrix N * shiftOp N * (qftMatrix N)ᴴ) * qftMatrix N
      = ((qftMatrix N)ᴴ * qftMatrix N) * shiftOp N * ((qftMatrix N)ᴴ * qftMatrix N) := by
          simp only [Matrix.mul_assoc]
    _ = shiftOp N := by
          rw [qftMatrix_conjTranspose_mul_self, Matrix.one_mul, Matrix.mul_one]

/-- DFT conjugation of the clock operator: `Q_FT * Ẑ * Q_FT† = X̂†`. -/
theorem qftMatrix_mul_clockOp_mul_conjTranspose (N : ℕ) [NeZero N] :
    qftMatrix N * clockOp N * (qftMatrix N)ᴴ = (shiftOp N)ᴴ := by
  have h1 := congrArg Matrix.conjTranspose (conjTranspose_qftMatrix_mul_shiftOp_mul_qftMatrix N)
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc] at h1
  calc qftMatrix N * clockOp N * (qftMatrix N)ᴴ
      = qftMatrix N * ((qftMatrix N)ᴴ * ((shiftOp N)ᴴ * qftMatrix N)) * (qftMatrix N)ᴴ := by
          rw [h1]
    _ = (qftMatrix N * (qftMatrix N)ᴴ) * (shiftOp N)ᴴ * (qftMatrix N * (qftMatrix N)ᴴ) := by
        simp only [Matrix.mul_assoc]
    _ = (shiftOp N)ᴴ := by
        rw [qftMatrix_mul_conjTranspose_self, Matrix.one_mul, Matrix.mul_one]

/-! ### Parity Operator -/

/-- Discrete parity operator `P̂ = ∑ n, |n⟩⟨-n mod N|`. -/
def parityOp (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j : Fin N ↦ if i = -j then 1 else 0

theorem parityOp_def (N : ℕ) :
    parityOp N = Matrix.of fun i j : Fin N ↦ if i = -j then 1 else 0 := rfl

@[simp, grind =]
theorem parityOp_apply (N : ℕ) (i j : Fin N) :
    parityOp N i j = if i = -j then 1 else 0 := rfl

private lemma fin_eq_neg_comm {N : ℕ} (a b : Fin N) : a = -b ↔ b = -a :=
  ⟨fun h ↦ by rw [h, neg_neg], fun h ↦ by rw [h, neg_neg]⟩

@[simp]
theorem parityOp_transpose (N : ℕ) : (parityOp N)ᵀ = parityOp N := by
  ext i j
  rw [Matrix.transpose_apply, parityOp_apply, parityOp_apply]
  by_cases hij : j = -i
  · have hji : i = -j := (fin_eq_neg_comm j i).mp hij
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hij h, ite_eq_left_iff.mpr fun h ↦ absurd hji h]
  · have hji : i ≠ -j := fun h ↦ hij ((fin_eq_neg_comm i j).mp h)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij, ite_eq_right_iff.mpr fun h ↦ absurd h hji]

@[simp]
theorem parityOp_conjTranspose (N : ℕ) : (parityOp N)ᴴ = parityOp N := by
  ext i j
  rw [Matrix.conjTranspose_apply, parityOp_apply, parityOp_apply]
  by_cases hij : j = -i
  · have hji : i = -j := (fin_eq_neg_comm j i).mp hij
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hij h,
      ite_eq_left_iff.mpr fun h ↦ absurd hji h, star_one]
  · have hji : i ≠ -j := fun h ↦ hij ((fin_eq_neg_comm i j).mp h)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij,
      ite_eq_right_iff.mpr fun h ↦ absurd h hji, star_zero]

theorem isHermitian_parityOp (N : ℕ) : (parityOp N).IsHermitian :=
  parityOp_conjTranspose N

private lemma mul_parityOp_apply (N : ℕ) (A : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) :
    (A * parityOp N) i j = A i (-j) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (-j)]
  · simp [parityOp_apply]
  · intro k _ hk
    rw [parityOp_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hk, mul_zero]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

private lemma parityOp_mul_apply (N : ℕ) (A : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) :
    (parityOp N * A) i j = A (-i) j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (-i)]
  · simp [parityOp_apply]
  · intro k _ hk
    have hne : i ≠ -k := fun h ↦ hk ((fin_eq_neg_comm i k).mp h)
    rw [parityOp_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne, zero_mul]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

@[simp]
theorem parityOp_mul_self (N : ℕ) : parityOp N * parityOp N = 1 := by
  ext i j
  rw [parityOp_mul_apply, parityOp_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : -i ≠ -j := fun h ↦ hij (neg_inj.mp h)
    simp [hne, hij]

theorem isUnit_parityOp (N : ℕ) : IsUnit (parityOp N) :=
  ⟨⟨parityOp N, parityOp N, parityOp_mul_self N, parityOp_mul_self N⟩, rfl⟩

/-- Parity conjugation of the clock operator: `P̂ * Ẑ * P̂ = Ẑ†`. -/
@[simp]
theorem parityOp_mul_clockOp_mul_parityOp (N : ℕ) :
    parityOp N * clockOp N * parityOp N = (clockOp N)ᴴ := by
  by_cases hN : N = 0
  · subst hN; ext i; exact Fin.elim0 i
  · have hnz : NeZero N := ⟨hN⟩
    ext i j
    rw [mul_parityOp_apply, parityOp_mul_apply, clockOp_apply, conjTranspose_clockOp_eq_diagonal,
      Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      by_cases hi0 : (i : ℕ) = 0
      · obtain rfl : i = 0 := Fin.ext hi0
        simp
      · have hlt : (i : ℕ) < N := i.isLt
        rw [Fin.val_neg' i, Nat.mod_eq_of_lt (by omega), inv_pow]
        exact eq_inv_of_mul_eq_one_left
          (by rw [← pow_add, Nat.sub_add_cancel hlt.le, omega_pow_self])
    · have hne : -i ≠ -j := fun h ↦ hij (neg_inj.mp h)
      simp [hne, hij]

/-- Parity conjugation of the shift operator: `P̂ * X̂ * P̂ = X̂†`. -/
@[simp]
theorem parityOp_mul_shiftOp_mul_parityOp (N : ℕ) :
    parityOp N * shiftOp N * parityOp N = (shiftOp N)ᴴ := by
  by_cases hN : N = 0
  · subst hN; ext i; exact Fin.elim0 i
  · have hnz : NeZero N := ⟨hN⟩
    ext i j
    rw [mul_parityOp_apply, parityOp_mul_apply, Matrix.conjTranspose_apply]
    have hmod : ∀ a b : Fin N, ((a : ℕ) = ((b : ℕ) + 1) % N) ↔ a = b + 1 := fun a b ↦ by
      rw [Fin.ext_iff, Fin.val_add]
      by_cases hN1 : N = 1
      · subst hN1; simp [Fin.eq_zero a, Fin.eq_zero b]
      · have h1 : ((1 : Fin N) : ℕ) = 1 := by
          change 1 % N = 1
          exact Nat.mod_eq_of_lt (by omega)
        rw [h1]
    rw [shiftOp_apply_mod, shiftOp_apply_mod]
    have h1 : (((-i : Fin N) : ℕ) = (((-j : Fin N) : ℕ) + 1) % N) ↔ (j = i + 1) := by
      rw [hmod (-i) (-j)]
      constructor <;> intro h
      · have hsub : -j = -i - 1 := eq_sub_of_add_eq h.symm
        calc j = -(-j) := (neg_neg j).symm
          _ = -(-i - 1) := by rw [hsub]
          _ = i + 1 := by rw [sub_eq_add_neg, neg_add, neg_neg, neg_neg, add_comm]
      · rw [h, neg_add, add_assoc, neg_add_cancel, add_zero]
    have h2 : ((j : ℕ) = ((i : ℕ) + 1) % N) ↔ (j = i + 1) := hmod j i
    by_cases hij : j = i + 1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (h1.mpr hij) h,
        ite_eq_left_iff.mpr fun h ↦ absurd (h2.mpr hij) h, star_one]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd (h1.mp h) hij,
        ite_eq_right_iff.mpr fun h ↦ absurd (h2.mp h) hij, star_zero]

/-- Parity conjugation of integer powers of the clock operator: `P̂ * Ẑ^k * P̂ = Ẑ^(-k)`. -/
@[simp]
theorem parityOp_mul_clockOp_zpow_mul_parityOp (N : ℕ) (k : ℤ) :
    parityOp N * (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ k * parityOp N =
      (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ (-k) := by
  have hpow : ∀ m : ℕ, parityOp N * clockOp N ^ m * parityOp N = (clockOp N)ᴴ ^ m := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      calc parityOp N * clockOp N ^ (m + 1) * parityOp N
          = (parityOp N * clockOp N * parityOp N) * (parityOp N * clockOp N ^ m * parityOp N) := by
              rw [pow_succ']
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc (parityOp N) (parityOp N), parityOp_mul_self, Matrix.one_mul]
        _ = (clockOp N)ᴴ ^ (m + 1) := by
              rw [parityOp_mul_clockOp_mul_parityOp, ih, pow_succ']
  have hpowH : ∀ m : ℕ, parityOp N * (clockOp N)ᴴ ^ m * parityOp N = clockOp N ^ m := fun m ↦ by
    rw [← hpow m]
    calc parityOp N * (parityOp N * clockOp N ^ m * parityOp N) * parityOp N
        = (parityOp N * parityOp N) * clockOp N ^ m * (parityOp N * parityOp N) := by
            simp only [Matrix.mul_assoc]
      _ = clockOp N ^ m := by rw [parityOp_mul_self, Matrix.one_mul, Matrix.mul_one]
  have hk := unitary_zpow_eq_pow_or_conjTranspose_pow (clockOp_conjTranspose_mul_self N) k
  cases k with
  | ofNat m => rw [hk.1, hk.2, hpow m]
  | negSucc m => rw [hk.1, hk.2, hpowH (m + 1)]

/-- `Q_FT` commutes with `P̂`, so `P̂` has the same matrix in the Fourier basis. -/
theorem commute_qftMatrix_parityOp (N : ℕ) :
    Commute (qftMatrix N) (parityOp N) := by
  by_cases hN : N = 0
  · subst hN; ext i; exact Fin.elim0 i
  · have hnz : NeZero N := ⟨hN⟩
    ext i j
    rw [mul_parityOp_apply, parityOp_mul_apply, qftMatrix_apply, qftMatrix_apply]
    congr 1
    have him : omega N ^ ((i : ℕ) * ((-j : Fin N) : ℕ)) =
        omega N ^ (-((i : ℕ) * (j : ℕ) : ℤ)) := by
      by_cases hj0 : (j : ℕ) = 0
      · obtain rfl : j = 0 := Fin.ext hj0; simp
      · have hjlt : (j : ℕ) < N := j.isLt
        rw [Fin.val_neg' j, Nat.mod_eq_of_lt (by omega), Nat.mul_sub_left_distrib]
        have hle : (i : ℕ) * (j : ℕ) ≤ (i : ℕ) * N := Nat.mul_le_mul_left _ hjlt.le
        rw [← zpow_natCast, Nat.cast_sub hle, zpow_sub₀ (omega_ne_zero N),
          zpow_natCast, mul_comm (i : ℕ) N, pow_mul, omega_pow_self, one_pow, one_div,
          ← zpow_neg]
        congr 1
    have hmi : omega N ^ (((-i : Fin N) : ℕ) * (j : ℕ)) =
        omega N ^ (-((i : ℕ) * (j : ℕ) : ℤ)) := by
      by_cases hi0 : (i : ℕ) = 0
      · obtain rfl : i = 0 := Fin.ext hi0; simp
      · have hilt : (i : ℕ) < N := i.isLt
        rw [Fin.val_neg' i, Nat.mod_eq_of_lt (by omega), Nat.mul_sub_right_distrib]
        have hle : (i : ℕ) * (j : ℕ) ≤ N * (j : ℕ) := Nat.mul_le_mul_right _ hilt.le
        rw [← zpow_natCast, Nat.cast_sub hle, zpow_sub₀ (omega_ne_zero N),
          zpow_natCast, pow_mul, omega_pow_self, one_pow, one_div, ← zpow_neg]
        congr 1
    rw [him, hmi]

@[simp]
theorem qftMatrix_mul_parityOp_mul_conjTranspose (N : ℕ) [NeZero N] :
    qftMatrix N * parityOp N * (qftMatrix N)ᴴ = parityOp N := by
  rw [(commute_qftMatrix_parityOp N).eq, Matrix.mul_assoc, qftMatrix_mul_conjTranspose_self,
    Matrix.mul_one]

@[simp]
theorem conjTranspose_qftMatrix_mul_parityOp_mul_qftMatrix (N : ℕ) [NeZero N] :
    (qftMatrix N)ᴴ * parityOp N * qftMatrix N = parityOp N := by
  rw [Matrix.mul_assoc, ← (commute_qftMatrix_parityOp N).eq, ← Matrix.mul_assoc,
    qftMatrix_conjTranspose_mul_self, Matrix.one_mul]

end Papers.arxiv_2507_11696
