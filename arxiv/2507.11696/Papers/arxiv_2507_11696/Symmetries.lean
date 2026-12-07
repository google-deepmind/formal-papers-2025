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

public import Papers.arxiv_2507_11696.HarperOp
public import Mathlib.LinearAlgebra.Eigenspace.Basic

import Mathlib.Analysis.Complex.Trigonometric

/-!
# Spectral Linkage, Transition Amplitudes, and Symmetries of the Harper Operator

This module formalizes the Fourier-basis spectral actions of the discrete angle, momentum,
clock, shift, and trigonometric operators, the quantum transition amplitude matrix for unitary
evolution between orthonormal eigenbases, and the shift, parity, half-step reflection,
commutator, QFT duality, and even/odd spectral symmetries of the quantized shifted Harper
operator `ĥ(a, b, ε)` from Section 3 and Appendices A.1, A.2, A.4, and A.5 of Quillen,
Skerrett, Sowinski, and Miakhel (arXiv:2507.11696v2). All proofs use only standard Lean axioms.

## Main declarations

- `momentumOp_toEuclideanLin_fourierBasisVec`, `shiftOp_toEuclideanLin_fourierBasisVec`,
  `clockOp_toEuclideanLin_fourierBasisVec`, `cosMomentumOp_toEuclideanLin_fourierBasisVec`,
  `sinMomentumOp_toEuclideanLin_fourierBasisVec`,
  `cosShiftedMomentumOp_toEuclideanLin_fourierBasisVec`,
  `sinShiftedMomentumOp_toEuclideanLin_fourierBasisVec`: Fourier-basis eigenrelations and QFT
  conjugations of the trigonometric operators.
- `transitionAmplitudeMatrix`, `sum_sq_transitionAmplitudeMatrix_row`,
  `sum_sq_transitionAmplitudeMatrix_col`, `transitionAmplitudeMatrix_zero_or_one_iff`: quantum
  transition amplitude matrix, doubly-stochastic squared-amplitude conservation, and adiabatic
  characterization.
- `clockOp_zpow_neg_mul_harperOp_add_two_pi_mul_div`, `spectrum_real_harperOp_two_pi_mul_div`,
  `spectrum_real_harperOp_add_two_pi_mul_div`, `parityOp_mul_harperOp_mul_parityOp`,
  `commute_parityOp_harperOp_zero`, `spectrum_real_harperOp_neg_b`,
  `parityOp_mul_conjTranspose_clockOp_mul_harperOp_pi_div_add`,
  `spectrum_real_harperOp_odd_pi_div_add`,
  `commute_parityOp_mul_conjTranspose_clockOp_harperOp_pi_div`,
  `commute_parityOp_mul_clockOp_zpow_even_harperOp`,
  `commute_parityOp_mul_clockOp_zpow_odd_harperOp`,
  `qftMatrix_mul_harperOp_zero_mul_conjTranspose`, `spectrum_real_harperOp_zero_swap`:
  parameter-`b` shift, reflection, commutator, and QFT duality symmetries with ascending
  eigenvalue and eigenvector transport corollaries.
- `shiftOp_pow_half_mul_clockOp_pow_half_mul_harperOp_of_even`,
  `neg_mem_spectrum_real_harperOp_of_even`, `eigenvaluesInc_harperOp_rev_of_even`,
  `conjTranspose_shiftOp_pow_half_mul_harperOp_of_even`,
  `spectrum_real_harperOp_neg_eps_of_even`, `clockOp_zpow_neg_half_mul_harperOp_of_odd`,
  `clockOp_zpow_half_mul_harperOp_of_odd`,
  `neg_mem_spectrum_real_harperOp_add_pi_div_neg_eps_of_odd`: even- and odd-dimensional
  spectral symmetries.

## Source correspondence

- Section 3: `eqn:trans` and the adiabatic characterization of the transition matrix.
- Appendix A.1 (`ap:defs`): `eqn:phi_p`, `eqn:clock_shift`, and trigonometric QFT conjugations.
- Appendix A.2 (`ap:bshift`): `th:A1`, `th:h0r`, `th:bmb`, `th:A6`, `th:hhalf`, `th:PZ_com`,
  `th:sym1`, `th:sym2`, `th:Q`, `eqn:ZZ`, `eqn:ZZ2`, `eqn:Ph0_com`, `eqn:Pars`, `eqn:PZhh`,
  `eqn:pzk`, `eqn:Pz2k`, `eqn:Pz1k`, and all four eigenstate transport corollaries.
- Appendix A.4 (`ap:even`): `th:even` and `th:even2` (`eqn:xhx`).
- Appendix A.5: odd-dimension spectral negation theorem and clock-power conjugations.

## Source notes

See `Papers/arxiv_2507_11696/README.md` (`## Formalization Notes`) regarding the inverse-factor
order in the even-`N` conjugation (`(Ẑ†)^{N/2} (X̂†)^{N/2}` vs `X̂^{-N/2} Ẑ^{-N/2}` when
`N ≡ 2 (mod 4)`) and the exponent sign in the odd-`N` conjugation
(`Ẑ^{-k} ĥ(a, b, ε) Ẑ^k = -ĥ(a, b + π/N, -ε)` vs
`Ẑ^k ĥ(a, b, ε) Ẑ^{-k} = -ĥ(a, b - π/N, -ε)` for `k = (N - 1) / 2`).
-/

public section

open scoped BigOperators Matrix InnerProductSpace

namespace Papers.arxiv_2507_11696

/-! ### Private Helpers -/

private lemma toEuclideanLin_apply_entry {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (x : EuclideanSpace ℂ (Fin N)) (i : Fin N) :
    A.toEuclideanLin x i = (A *ᵥ x.ofLp) i := rfl

private lemma toEuclideanLin_mul {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ)
    (x : EuclideanSpace ℂ (Fin N)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i
  exact (congrFun (Matrix.mulVec_mulVec x.ofLp A B) i).symm

private lemma toEuclideanLin_one {N : ℕ} (x : EuclideanSpace ℂ (Fin N)) :
    (1 : Matrix (Fin N) (Fin N) ℂ).toEuclideanLin x = x := by
  ext i
  exact congrFun (Matrix.one_mulVec x.ofLp) i

private lemma toEuclideanLin_fourierBasisVec_apply {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (k i : Fin N) :
    A.toEuclideanLin (fourierBasisVec N k) i = (A * qftMatrix N) i k := by
  rw [toEuclideanLin_apply_entry, Matrix.mulVec, Matrix.mul_apply, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [fourierBasisVec_apply]

private lemma exp_add_exp_neg_mul_I (z : ℂ) :
    Complex.exp (z * Complex.I) + Complex.exp (-z * Complex.I) = 2 * Complex.cos z := by
  rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ring

private lemma exp_sub_exp_neg_mul_I (z : ℂ) :
    Complex.exp (z * Complex.I) - Complex.exp (-z * Complex.I) =
      2 * Complex.I * Complex.sin z := by
  rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ring

private lemma omega_zpow_eq_exp (N : ℕ) (k : ℤ) :
    omega N ^ k = Complex.exp (Complex.I * ((2 * Real.pi * (k : ℝ) / (N : ℝ) : ℝ) : ℂ)) := by
  rw [omega_def, ← Complex.exp_int_mul]; congr 1; push_cast; ring

private lemma pow_conjTranspose {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ) (m : ℕ) :
    (U ^ m)ᴴ = Uᴴ ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', Matrix.conjTranspose_mul, ih, ← pow_succ]

private lemma unitary_pow_conjTranspose_mul_self {N : ℕ} {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : Uᴴ * U = 1) (m : ℕ) :
    Uᴴ ^ m * U ^ m = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ', Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul, ih]

private lemma unitary_pow_mul_conjTranspose_self {N : ℕ} {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U * Uᴴ = 1) (m : ℕ) :
    U ^ m * Uᴴ ^ m = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ', Matrix.mul_assoc, ← Matrix.mul_assoc U Uᴴ, hU, Matrix.one_mul, ih]

private lemma clockOp_zpow_unitary (N : ℕ) (k : ℤ) :
    ((clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ k)ᴴ *
      (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ k = 1 := by
  rw [clockOp_zpow_conjTranspose]
  simpa only [neg_neg] using clockOp_zpow_mul_neg N (-k)

private lemma parityOp_unitary (N : ℕ) : (parityOp N)ᴴ * parityOp N = 1 := by
  rw [parityOp_conjTranspose, parityOp_mul_self]

private lemma clockOp_mul_parityOp_unitary (N : ℕ) :
    (clockOp N * parityOp N)ᴴ * (clockOp N * parityOp N) = 1 := by
  rw [Matrix.conjTranspose_mul, parityOp_conjTranspose, Matrix.mul_assoc,
    ← Matrix.mul_assoc (clockOp N)ᴴ (clockOp N), clockOp_conjTranspose_mul_self,
    Matrix.one_mul, parityOp_mul_self]

private lemma parityOp_mul_conjTranspose_clockOp_unitary (N : ℕ) :
    (parityOp N * (clockOp N)ᴴ)ᴴ * (parityOp N * (clockOp N)ᴴ) = 1 := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, parityOp_conjTranspose,
    Matrix.mul_assoc, ← Matrix.mul_assoc (parityOp N) (parityOp N), parityOp_mul_self,
    Matrix.one_mul, clockOp_mul_conjTranspose_self]

private lemma conj_half_unitary (N : ℕ) :
    ((clockOp N)ᴴ ^ (N / 2) * (shiftOp N)ᴴ ^ (N / 2))ᴴ *
      ((clockOp N)ᴴ ^ (N / 2) * (shiftOp N)ᴴ ^ (N / 2)) = 1 := by
  rw [Matrix.conjTranspose_mul, pow_conjTranspose, pow_conjTranspose,
    Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
    ← Matrix.mul_assoc (clockOp N ^ (N / 2)),
    unitary_pow_mul_conjTranspose_self (clockOp_mul_conjTranspose_self N), Matrix.one_mul,
    unitary_pow_mul_conjTranspose_self (shiftOp_mul_conjTranspose_self N)]

private lemma eigenvaluesInc_eq_of_unitary_conj {N : ℕ} {U A B : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hU : Uᴴ * U = 1) (hconj : Uᴴ * A * U = B)
    (j : Fin (Fintype.card (Fin N))) :
    hA.eigenvaluesInc j = hB.eigenvaluesInc j := by
  rw [← eigenvaluesInc_unitary_conj hA hU j]
  exact congrFun
    (Matrix.IsHermitian.eigenvaluesInc_congr hconj
      (Matrix.isHermitian_conjTranspose_mul_mul U hA) hB) j

private lemma mulVec_eq_smul_of_unitary_conj {N : ℕ} {U A B : Matrix (Fin N) (Fin N) ℂ}
    (hU : Uᴴ * U = 1) (hconj : Uᴴ * A * U = B) {lam : ℂ} {ψ : Fin N → ℂ}
    (hψ : B *ᵥ ψ = lam • ψ) :
    A *ᵥ (U *ᵥ ψ) = lam • (U *ᵥ ψ) := by
  have hU2 : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  have hAU : A * U = U * B := by
    calc A * U = (U * Uᴴ) * A * U := by rw [hU2, Matrix.one_mul]
      _ = U * (Uᴴ * A * U) := by simp only [Matrix.mul_assoc]
      _ = U * B := by rw [hconj]
  rw [Matrix.mulVec_mulVec, hAU, ← Matrix.mulVec_mulVec, hψ, Matrix.mulVec_smul]

private lemma hasEigenvector_of_unitary_conj {N : ℕ} {U A B : Matrix (Fin N) (Fin N) ℂ}
    (hU : Uᴴ * U = 1) (hconj : Uᴴ * A * U = B) {lam : ℂ} {ψ : EuclideanSpace ℂ (Fin N)}
    (hψ : Module.End.HasEigenvector B.toEuclideanLin lam ψ) :
    Module.End.HasEigenvector A.toEuclideanLin lam (U.toEuclideanLin ψ) := by
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff] at hψ ⊢
  have hU2 : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  have hAU : A * U = U * B := by
    calc A * U = (U * Uᴴ) * A * U := by rw [hU2, Matrix.one_mul]
      _ = U * (Uᴴ * A * U) := by simp only [Matrix.mul_assoc]
      _ = U * B := by rw [hconj]
  refine ⟨?_, fun hzero ↦ hψ.2 ?_⟩
  · rw [← toEuclideanLin_mul, hAU, toEuclideanLin_mul, hψ.1, map_smul]
  · have hback := congrArg Uᴴ.toEuclideanLin hzero
    rwa [← toEuclideanLin_mul, hU, toEuclideanLin_one, map_zero] at hback

private lemma commute_of_mul_self_eq_one {N : ℕ} {V H : Matrix (Fin N) (Fin N) ℂ}
    (hV : V * V = 1) (hconj : V * H * V = H) : Commute V H := by
  rw [Commute, SemiconjBy]
  calc V * H = V * H * (V * V) := by rw [hV, Matrix.mul_one]
    _ = (V * H * V) * V := by simp only [Matrix.mul_assoc]
    _ = H * V := by rw [hconj]

private lemma neg_mem_spectrum_real_iff {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (lam : ℝ) :
    -lam ∈ spectrum ℝ A ↔ lam ∈ spectrum ℝ (-A) := by
  rw [← spectrum.neg_eq, Set.mem_neg]

private lemma clockOp_zpow_mul_clockOp (N : ℕ) (k : ℤ) :
    (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ k * clockOp N =
      (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ (k + 1) := by
  rw [clockOp_zpow_add, zpow_one]

private lemma clockOp_zpow_mul_conjTranspose_clockOp (N : ℕ) (k : ℤ) :
    (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ k * (clockOp N)ᴴ =
      (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ (k + -1) := by
  rw [clockOp_zpow_add, zpow_neg_one, clockOp_inv_eq_conjTranspose]

private lemma shiftOp_zpow_mul_shiftOp (N : ℕ) (k : ℤ) :
    (shiftOp N : Matrix (Fin N) (Fin N) ℂ) ^ k * shiftOp N =
      (shiftOp N : Matrix (Fin N) (Fin N) ℂ) ^ (k + 1) := by
  rw [shiftOp_zpow_add, zpow_one]

private lemma shiftOp_zpow_mul_conjTranspose_shiftOp (N : ℕ) (k : ℤ) :
    (shiftOp N : Matrix (Fin N) (Fin N) ℂ) ^ k * (shiftOp N)ᴴ =
      (shiftOp N : Matrix (Fin N) (Fin N) ℂ) ^ (k + -1) := by
  rw [shiftOp_zpow_add, zpow_neg_one, shiftOp_inv_eq_conjTranspose]

private lemma clockOp_zpow_conj_clockOp (N : ℕ) (k : ℤ) :
    (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ k * clockOp N *
        (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ (-k) = clockOp N := by
  rw [clockOp_zpow_mul_clockOp, ← clockOp_zpow_add, show k + 1 + -k = 1 by ring, zpow_one]

private lemma clockOp_zpow_conj_conjTranspose_clockOp (N : ℕ) (k : ℤ) :
    (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ k * (clockOp N)ᴴ *
        (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ (-k) = (clockOp N)ᴴ := by
  rw [clockOp_zpow_mul_conjTranspose_clockOp, ← clockOp_zpow_add, show k + -1 + -k = -1 by ring,
    zpow_neg_one, clockOp_inv_eq_conjTranspose]

private lemma shiftOp_zpow_conj_shiftOp (N : ℕ) (k : ℤ) :
    (shiftOp N : Matrix (Fin N) (Fin N) ℂ) ^ k * shiftOp N *
        (shiftOp N : Matrix (Fin N) (Fin N) ℂ) ^ (-k) = shiftOp N := by
  rw [shiftOp_zpow_mul_shiftOp, ← shiftOp_zpow_add, show k + 1 + -k = 1 by ring, zpow_one]

private lemma shiftOp_zpow_conj_conjTranspose_shiftOp (N : ℕ) (k : ℤ) :
    (shiftOp N : Matrix (Fin N) (Fin N) ℂ) ^ k * (shiftOp N)ᴴ *
        (shiftOp N : Matrix (Fin N) (Fin N) ℂ) ^ (-k) = (shiftOp N)ᴴ := by
  rw [shiftOp_zpow_mul_conjTranspose_shiftOp, ← shiftOp_zpow_add, show k + -1 + -k = -1 by ring,
    zpow_neg_one, shiftOp_inv_eq_conjTranspose]

private lemma clockOp_zpow_neg_mul_shiftOp (N : ℕ) (k : ℤ) :
    (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ (-k) * shiftOp N *
        (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ k = omega N ^ (-k) • shiftOp N := by
  simpa only [neg_neg] using clockOp_zpow_mul_shiftOp N (-k)

private lemma clockOp_zpow_neg_mul_shiftOp_conjTranspose (N : ℕ) (k : ℤ) :
    (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ (-k) * (shiftOp N)ᴴ *
        (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ k = omega N ^ k • (shiftOp N)ᴴ := by
  simpa only [neg_neg] using clockOp_zpow_mul_shiftOp_conjTranspose N (-k)

private lemma clockOp_zpow_neg_conj_clockOp (N : ℕ) (k : ℤ) :
    (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ (-k) * clockOp N *
        (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ k = clockOp N := by
  simpa only [neg_neg] using clockOp_zpow_conj_clockOp N (-k)

private lemma clockOp_zpow_neg_conj_conjTranspose_clockOp (N : ℕ) (k : ℤ) :
    (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ (-k) * (clockOp N)ᴴ *
        (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ k = (clockOp N)ᴴ := by
  simpa only [neg_neg] using clockOp_zpow_conj_conjTranspose_clockOp N (-k)

/-! ### Spectral Actions on the Fourier Basis and QFT Conjugations -/

/-- Action of the discrete momentum operator `p̂` on a Fourier basis vector `|k⟩_F`:
`p̂ |k⟩_F = (2π k / N) |k⟩_F`. -/
theorem momentumOp_toEuclideanLin_fourierBasisVec (N : ℕ) (k : Fin N) :
    (momentumOp N).toEuclideanLin (fourierBasisVec N k) =
      ((2 * Real.pi * (k : ℝ) / N : ℝ) : ℂ) • fourierBasisVec N k := by
  have : NeZero N := ⟨Nat.pos_iff_ne_zero.mp (Fin.pos k)⟩
  ext i
  rw [toEuclideanLin_fourierBasisVec_apply, PiLp.smul_apply, smul_eq_mul, fourierBasisVec_apply,
    momentumOp_def, Matrix.mul_assoc (qftMatrix N * angleOp N),
    qftMatrix_conjTranspose_mul_self, Matrix.mul_one, angleOp_def, Matrix.mul_diagonal]
  ring

/-- Action of the Schwinger shift operator `X̂` on a Fourier basis vector `|k⟩_F`:
`X̂ |k⟩_F = ω⁻ᵏ |k⟩_F`. -/
theorem shiftOp_toEuclideanLin_fourierBasisVec (N : ℕ) (k : Fin N) :
    (shiftOp N).toEuclideanLin (fourierBasisVec N k) =
      (omega N)⁻¹ ^ (k : ℕ) • fourierBasisVec N k := by
  have : NeZero N := ⟨Nat.pos_iff_ne_zero.mp (Fin.pos k)⟩
  have hmul : shiftOp N * qftMatrix N = qftMatrix N * (clockOp N)ᴴ := by
    calc shiftOp N * qftMatrix N
        = qftMatrix N * ((qftMatrix N)ᴴ * shiftOp N * qftMatrix N) := by
            simp only [← Matrix.mul_assoc, qftMatrix_mul_conjTranspose_self, Matrix.one_mul]
      _ = qftMatrix N * (clockOp N)ᴴ := by
            rw [conjTranspose_qftMatrix_mul_shiftOp_mul_qftMatrix]
  ext i
  rw [toEuclideanLin_fourierBasisVec_apply, hmul, conjTranspose_clockOp_eq_diagonal,
    Matrix.mul_diagonal, PiLp.smul_apply, smul_eq_mul, fourierBasisVec_apply]
  ring

/-- Action of the adjoint shift operator `X̂†` on a Fourier basis vector `|k⟩_F`:
`X̂† |k⟩_F = ωᵏ |k⟩_F`. -/
theorem conjTranspose_shiftOp_toEuclideanLin_fourierBasisVec (N : ℕ) (k : Fin N) :
    (shiftOp N)ᴴ.toEuclideanLin (fourierBasisVec N k) =
      omega N ^ (k : ℕ) • fourierBasisVec N k := by
  have : NeZero N := ⟨Nat.pos_iff_ne_zero.mp (Fin.pos k)⟩
  have hconj : (qftMatrix N)ᴴ * (shiftOp N)ᴴ * qftMatrix N = clockOp N := by
    have h := congrArg Matrix.conjTranspose (conjTranspose_qftMatrix_mul_shiftOp_mul_qftMatrix N)
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc] using h
  have hmul : (shiftOp N)ᴴ * qftMatrix N = qftMatrix N * clockOp N := by
    calc (shiftOp N)ᴴ * qftMatrix N
        = qftMatrix N * ((qftMatrix N)ᴴ * (shiftOp N)ᴴ * qftMatrix N) := by
            simp only [← Matrix.mul_assoc, qftMatrix_mul_conjTranspose_self, Matrix.one_mul]
      _ = qftMatrix N * clockOp N := by rw [hconj]
  ext i
  rw [toEuclideanLin_fourierBasisVec_apply, hmul, clockOp_def, Matrix.mul_diagonal,
    PiLp.smul_apply, smul_eq_mul, fourierBasisVec_apply]
  ring

/-- Action of the Schwinger clock operator `Ẑ` on a Fourier basis vector `|k⟩_F`:
`Ẑ |k⟩_F = |(k + 1) mod N⟩_F`. -/
theorem clockOp_toEuclideanLin_fourierBasisVec (N : ℕ) (k : Fin N) :
    (clockOp N).toEuclideanLin (fourierBasisVec N k) =
      fourierBasisVec N ⟨((k : ℕ) + 1) % N, Nat.mod_lt _ (Fin.pos k)⟩ := by
  have : NeZero N := ⟨Nat.pos_iff_ne_zero.mp (Fin.pos k)⟩
  have hmul : clockOp N * qftMatrix N = qftMatrix N * shiftOp N := by
    calc clockOp N * qftMatrix N
        = qftMatrix N * ((qftMatrix N)ᴴ * clockOp N * qftMatrix N) := by
            simp only [← Matrix.mul_assoc, qftMatrix_mul_conjTranspose_self, Matrix.one_mul]
      _ = qftMatrix N * shiftOp N := by
            rw [conjTranspose_qftMatrix_mul_clockOp_mul_qftMatrix]
  let k1 : Fin N := ⟨((k : ℕ) + 1) % N, Nat.mod_lt _ (Fin.pos k)⟩
  ext i
  rw [toEuclideanLin_fourierBasisVec_apply, hmul, Matrix.mul_apply, fourierBasisVec_apply,
    Finset.sum_eq_single k1]
  · rw [shiftOp_apply_mod]; simp [k1]
  · intro r _ hr
    have hne : (r : ℕ) ≠ ((k : ℕ) + 1) % N := fun h ↦ hr (Fin.ext h)
    rw [shiftOp_apply_mod, ite_eq_right_iff.mpr fun h ↦ absurd h hne, mul_zero]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Action of `cos p̂` on a Fourier basis vector `|k⟩_F`:
`cos p̂ |k⟩_F = cos(2π k / N) |k⟩_F`. -/
theorem cosMomentumOp_toEuclideanLin_fourierBasisVec (N : ℕ) (k : Fin N) :
    (cosMomentumOp N).toEuclideanLin (fourierBasisVec N k) =
      ((Real.cos (2 * Real.pi * (k : ℝ) / N) : ℝ) : ℂ) • fourierBasisVec N k := by
  rw [cosMomentumOp_def, map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply,
    shiftOp_toEuclideanLin_fourierBasisVec, conjTranspose_shiftOp_toEuclideanLin_fourierBasisVec,
    ← add_smul, smul_smul]
  congr 1
  rw [inv_pow, omega_def, ← Complex.exp_nat_mul, ← Complex.exp_neg,
    show ((k : ℕ) : ℂ) * (2 * Real.pi * Complex.I / (N : ℂ)) =
      ((2 * Real.pi * (k : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    show -(((2 * Real.pi * (k : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) =
      -((2 * Real.pi * (k : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I by ring,
    add_comm, exp_add_exp_neg_mul_I, ← Complex.ofReal_cos]
  ring

/-- Action of `sin p̂` on a Fourier basis vector `|k⟩_F`:
`sin p̂ |k⟩_F = sin(2π k / N) |k⟩_F`. -/
theorem sinMomentumOp_toEuclideanLin_fourierBasisVec (N : ℕ) (k : Fin N) :
    (sinMomentumOp N).toEuclideanLin (fourierBasisVec N k) =
      ((Real.sin (2 * Real.pi * (k : ℝ) / N) : ℝ) : ℂ) • fourierBasisVec N k := by
  rw [sinMomentumOp_def, map_smul, map_add, map_neg, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.neg_apply, shiftOp_toEuclideanLin_fourierBasisVec,
    conjTranspose_shiftOp_toEuclideanLin_fourierBasisVec, ← neg_smul, ← add_smul, smul_smul]
  congr 1
  rw [inv_pow, omega_def, ← Complex.exp_nat_mul, ← Complex.exp_neg,
    show ((k : ℕ) : ℂ) * (2 * Real.pi * Complex.I / (N : ℂ)) =
      ((2 * Real.pi * (k : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    show -(((2 * Real.pi * (k : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) =
      -((2 * Real.pi * (k : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I by ring,
    neg_add_eq_sub, exp_sub_exp_neg_mul_I, ← Complex.ofReal_sin]
  have h2I : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
  field_simp [h2I]

/-- Action of `cos(p̂ - b)` on a Fourier basis vector `|k⟩_F`:
`cos(p̂ - b) |k⟩_F = cos(2π k / N - b) |k⟩_F`. -/
theorem cosShiftedMomentumOp_toEuclideanLin_fourierBasisVec (N : ℕ) (b : ℝ) (k : Fin N) :
    (cosShiftedMomentumOp N b).toEuclideanLin (fourierBasisVec N k) =
      ((Real.cos (2 * Real.pi * (k : ℝ) / N - b) : ℝ) : ℂ) • fourierBasisVec N k := by
  rw [cosShiftedMomentumOp_def, map_add, map_smul, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.smul_apply, cosMomentumOp_toEuclideanLin_fourierBasisVec,
    sinMomentumOp_toEuclideanLin_fourierBasisVec, smul_smul, smul_smul, ← add_smul]
  congr 1
  rw [Real.cos_sub]
  push_cast
  ring

/-- Action of `sin(p̂ - b)` on a Fourier basis vector `|k⟩_F`:
`sin(p̂ - b) |k⟩_F = sin(2π k / N - b) |k⟩_F`. -/
theorem sinShiftedMomentumOp_toEuclideanLin_fourierBasisVec (N : ℕ) (b : ℝ) (k : Fin N) :
    (sinShiftedMomentumOp N b).toEuclideanLin (fourierBasisVec N k) =
      ((Real.sin (2 * Real.pi * (k : ℝ) / N - b) : ℝ) : ℂ) • fourierBasisVec N k := by
  rw [sinShiftedMomentumOp_def, map_sub, map_smul, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.smul_apply, sinMomentumOp_toEuclideanLin_fourierBasisVec,
    cosMomentumOp_toEuclideanLin_fourierBasisVec, smul_smul, smul_smul, ← sub_smul]
  congr 1
  rw [Real.sin_sub]
  push_cast
  ring

/-- Inverse DFT conjugation relates `cos p̂` to `cos φ̂`: `Q_FT† * cos p̂ * Q_FT = cos φ̂`. -/
theorem conjTranspose_qftMatrix_mul_cosMomentumOp_mul_qftMatrix (N : ℕ) :
    (qftMatrix N)ᴴ * cosMomentumOp N * qftMatrix N = cosAngleOp N := by
  by_cases hN : N = 0
  · subst hN; ext i; exact Fin.elim0 i
  · have : NeZero N := ⟨hN⟩
    have h1 := conjTranspose_qftMatrix_mul_shiftOp_mul_qftMatrix N
    have h2 : (qftMatrix N)ᴴ * (shiftOp N)ᴴ * qftMatrix N = clockOp N := by
      simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc] using congrArg Matrix.conjTranspose h1
    rw [cosMomentumOp_def, cosAngleOp_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add,
      Matrix.add_mul, h1, h2, add_comm]

/-- DFT conjugation relates `cos φ̂` to `cos p̂`: `Q_FT * cos φ̂ * Q_FT† = cos p̂`. -/
theorem qftMatrix_mul_cosAngleOp_mul_conjTranspose (N : ℕ) :
    qftMatrix N * cosAngleOp N * (qftMatrix N)ᴴ = cosMomentumOp N := by
  by_cases hN : N = 0
  · subst hN; ext i; exact Fin.elim0 i
  · have : NeZero N := ⟨hN⟩
    have h1 := qftMatrix_mul_clockOp_mul_conjTranspose N
    have h2 : qftMatrix N * (clockOp N)ᴴ * (qftMatrix N)ᴴ = shiftOp N := by
      simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc] using congrArg Matrix.conjTranspose h1
    rw [cosAngleOp_def, cosMomentumOp_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add,
      Matrix.add_mul, h1, h2, add_comm]

/-- DFT conjugation relates `cos p̂` to `cos φ̂`: `Q_FT * cos p̂ * Q_FT† = cos φ̂`. -/
theorem qftMatrix_mul_cosMomentumOp_mul_conjTranspose (N : ℕ) :
    qftMatrix N * cosMomentumOp N * (qftMatrix N)ᴴ = cosAngleOp N := by
  by_cases hN : N = 0
  · subst hN; ext i; exact Fin.elim0 i
  · have : NeZero N := ⟨hN⟩
    have h1 := qftMatrix_mul_shiftOp_mul_conjTranspose N
    have h2 : qftMatrix N * (shiftOp N)ᴴ * (qftMatrix N)ᴴ = (clockOp N)ᴴ := by
      simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc] using congrArg Matrix.conjTranspose h1
    rw [cosMomentumOp_def, cosAngleOp_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add,
      Matrix.add_mul, h1, h2]

/-- Inverse DFT conjugation relates `sin p̂` to `sin φ̂`: `Q_FT† * sin p̂ * Q_FT = sin φ̂`. -/
theorem conjTranspose_qftMatrix_mul_sinMomentumOp_mul_qftMatrix (N : ℕ) :
    (qftMatrix N)ᴴ * sinMomentumOp N * qftMatrix N = sinAngleOp N := by
  by_cases hN : N = 0
  · subst hN; ext i; exact Fin.elim0 i
  · have : NeZero N := ⟨hN⟩
    have h1 := conjTranspose_qftMatrix_mul_shiftOp_mul_qftMatrix N
    have h2 : (qftMatrix N)ᴴ * (shiftOp N)ᴴ * qftMatrix N = clockOp N := by
      simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc] using congrArg Matrix.conjTranspose h1
    rw [sinMomentumOp_def, sinAngleOp_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add,
      Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul, h1, h2, neg_add_eq_sub]

/-- DFT conjugation relates `sin φ̂` to `sin p̂`: `Q_FT * sin φ̂ * Q_FT† = sin p̂`. -/
theorem qftMatrix_mul_sinAngleOp_mul_conjTranspose (N : ℕ) :
    qftMatrix N * sinAngleOp N * (qftMatrix N)ᴴ = sinMomentumOp N := by
  by_cases hN : N = 0
  · subst hN; ext i; exact Fin.elim0 i
  · have : NeZero N := ⟨hN⟩
    have h1 := qftMatrix_mul_clockOp_mul_conjTranspose N
    have h2 : qftMatrix N * (clockOp N)ᴴ * (qftMatrix N)ᴴ = shiftOp N := by
      simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc] using congrArg Matrix.conjTranspose h1
    rw [sinAngleOp_def, sinMomentumOp_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub,
      Matrix.sub_mul, h1, h2, sub_eq_neg_add, add_comm]

/-! ### Quantum Transition Amplitude Matrix -/

/-- Quantum transition amplitude matrix `A_{i,j} = |⟨w_j | U | v_i⟩|` between initial and final
orthonormal eigenbases `v` and `w` under a propagator matrix `U`. -/
noncomputable def transitionAmplitudeMatrix {N : ℕ}
    (v w : OrthonormalBasis (Fin N) ℂ (EuclideanSpace ℂ (Fin N)))
    (U : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ ‖⟪w j, U.toEuclideanLin (v i)⟫_ℂ‖

/-- Definitional unfolding lemma for `transitionAmplitudeMatrix`. -/
theorem transitionAmplitudeMatrix_def {N : ℕ}
    (v w : OrthonormalBasis (Fin N) ℂ (EuclideanSpace ℂ (Fin N)))
    (U : Matrix (Fin N) (Fin N) ℂ) :
    transitionAmplitudeMatrix v w U =
      Matrix.of fun i j ↦ ‖⟪w j, U.toEuclideanLin (v i)⟫_ℂ‖ := by
  rfl

/-- Entry evaluation lemma for `transitionAmplitudeMatrix`. -/
@[simp, grind =]
theorem transitionAmplitudeMatrix_apply {N : ℕ}
    (v w : OrthonormalBasis (Fin N) ℂ (EuclideanSpace ℂ (Fin N)))
    (U : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) :
    transitionAmplitudeMatrix v w U i j = ‖⟪w j, U.toEuclideanLin (v i)⟫_ℂ‖ := by
  rfl

/-- Every entry of the transition amplitude matrix is nonnegative. -/
theorem transitionAmplitudeMatrix_nonneg {N : ℕ}
    (v w : OrthonormalBasis (Fin N) ℂ (EuclideanSpace ℂ (Fin N)))
    (U : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) :
    0 ≤ transitionAmplitudeMatrix v w U i j := by
  rw [transitionAmplitudeMatrix_apply]
  exact norm_nonneg _

private lemma inner_toEuclideanLin_eq_conjTranspose {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (x y : EuclideanSpace ℂ (Fin N)) :
    ⟪x, A.toEuclideanLin y⟫_ℂ = ⟪Aᴴ.toEuclideanLin x, y⟫_ℂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, toEuclideanLin_apply_entry, Matrix.mulVec,
    dotProduct, Matrix.conjTranspose_apply, map_sum, map_mul, RCLike.star_def,
    starRingEnd_self_apply]
  calc ∑ i : Fin N, (∑ j : Fin N, A i j * y j) * starRingEnd ℂ (x i)
      = ∑ i : Fin N, ∑ j : Fin N, (A i j * y j) * starRingEnd ℂ (x i) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_mul _ _ _
    _ = ∑ j : Fin N, ∑ i : Fin N, (A i j * y j) * starRingEnd ℂ (x i) := Finset.sum_comm
    _ = ∑ j : Fin N, y j * ∑ i : Fin N, A i j * starRingEnd ℂ (x i) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring

private lemma norm_toEuclideanLin_of_unitary {N : ℕ} {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : Uᴴ * U = 1) (x : EuclideanSpace ℂ (Fin N)) :
    ‖U.toEuclideanLin x‖ = ‖x‖ := by
  have hsq : ‖U.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by
    have hinner : ⟪U.toEuclideanLin x, U.toEuclideanLin x⟫_ℂ = ⟪x, x⟫_ℂ := by
      rw [inner_toEuclideanLin_eq_conjTranspose, ← toEuclideanLin_mul, hU, toEuclideanLin_one]
    have hre := congrArg Complex.re hinner
    simpa only [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap, ← Complex.ofReal_pow,
      Complex.ofReal_re] using hre
  nlinarith [norm_nonneg (U.toEuclideanLin x), norm_nonneg x]

/-- Row squared-amplitude conservation for a unitary propagator `U`:
`∑ j, A_{i,j}² = 1`. -/
theorem sum_sq_transitionAmplitudeMatrix_row {N : ℕ}
    (v w : OrthonormalBasis (Fin N) ℂ (EuclideanSpace ℂ (Fin N)))
    {U : Matrix (Fin N) (Fin N) ℂ} (hU : Uᴴ * U = 1) (i : Fin N) :
    ∑ j : Fin N, (transitionAmplitudeMatrix v w U i j) ^ 2 = 1 := by
  simp_rw [transitionAmplitudeMatrix_apply]
  rw [w.sum_sq_norm_inner_right, norm_toEuclideanLin_of_unitary hU, v.orthonormal.1 i, one_pow]

/-- Column squared-amplitude conservation for a unitary propagator `U`:
`∑ i, A_{i,j}² = 1`. -/
theorem sum_sq_transitionAmplitudeMatrix_col {N : ℕ}
    (v w : OrthonormalBasis (Fin N) ℂ (EuclideanSpace ℂ (Fin N)))
    {U : Matrix (Fin N) (Fin N) ℂ} (hU : Uᴴ * U = 1) (j : Fin N) :
    ∑ i : Fin N, (transitionAmplitudeMatrix v w U i j) ^ 2 = 1 := by
  have hUadj : (Uᴴ)ᴴ * Uᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose]
    exact mul_eq_one_comm.mp hU
  have hrewrite : ∀ i : Fin N,
      (transitionAmplitudeMatrix v w U i j) ^ 2 = ‖⟪v i, Uᴴ.toEuclideanLin (w j)⟫_ℂ‖ ^ 2 :=
    fun i ↦ by rw [transitionAmplitudeMatrix_apply, inner_toEuclideanLin_eq_conjTranspose,
      norm_inner_symm]
  simp_rw [hrewrite]
  rw [v.sum_sq_norm_inner_right, norm_toEuclideanLin_of_unitary hUadj, w.orthonormal.1 j, one_pow]

/-- Adiabatic characterization of a row of the transition amplitude matrix: for a unitary
propagator `U`, the `i`-th row has entries in `{0, 1}` if and only if `U |v_i⟩` equals a
unit-modulus phase multiple of a single final basis eigenstate `|w_j⟩`. -/
theorem transitionAmplitudeMatrix_zero_or_one_iff {N : ℕ}
    (v w : OrthonormalBasis (Fin N) ℂ (EuclideanSpace ℂ (Fin N)))
    {U : Matrix (Fin N) (Fin N) ℂ} (hU : Uᴴ * U = 1) (i : Fin N) :
    (∀ j : Fin N,
        transitionAmplitudeMatrix v w U i j = 0 ∨ transitionAmplitudeMatrix v w U i j = 1) ↔
      ∃ j : Fin N, ∃ c : ℂ, ‖c‖ = 1 ∧ U.toEuclideanLin (v i) = c • w j := by
  constructor
  · intro h01
    have hsum := sum_sq_transitionAmplitudeMatrix_row v w hU i
    have hex : ∃ j₀ : Fin N, transitionAmplitudeMatrix v w U i j₀ = 1 := by
      by_contra hnone
      push Not at hnone
      have hzero : ∑ j : Fin N, (transitionAmplitudeMatrix v w U i j) ^ 2 = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          rw [(h01 j).resolve_right (hnone j), zero_pow two_ne_zero]
      linarith
    obtain ⟨j₀, hj₀⟩ := hex
    have hother : ∀ j : Fin N, j ≠ j₀ → ⟪w j, U.toEuclideanLin (v i)⟫_ℂ = 0 := by
      intro j hj
      have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({j₀, j} : Finset _))
        (fun k _ _ ↦ sq_nonneg (transitionAmplitudeMatrix v w U i k))
      rw [Finset.sum_pair hj.symm, hj₀, hsum, one_pow] at hle
      have hsq0 : (transitionAmplitudeMatrix v w U i j) ^ 2 = 0 := by
        nlinarith [sq_nonneg (transitionAmplitudeMatrix v w U i j)]
      have hnorm0 : ‖⟪w j, U.toEuclideanLin (v i)⟫_ℂ‖ = 0 := by
        rw [← transitionAmplitudeMatrix_apply]
        exact sq_eq_zero_iff.mp hsq0
      exact norm_eq_zero.mp hnorm0
    refine ⟨j₀, ⟪w j₀, U.toEuclideanLin (v i)⟫_ℂ, by rwa [← transitionAmplitudeMatrix_apply], ?_⟩
    conv_lhs => rw [← w.sum_repr' (U.toEuclideanLin (v i))]
    rw [Finset.sum_eq_single j₀]
    · intro j _ hj; rw [hother j hj, zero_smul]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · rintro ⟨j₀, c, hc, hvec⟩ j
    rw [transitionAmplitudeMatrix_apply, hvec, inner_smul_right, norm_mul, hc, one_mul]
    by_cases hj : j = j₀
    · subst hj
      right
      simp [inner_self_eq_norm_sq_to_K, w.orthonormal.1 j]
    · left
      rw [w.orthonormal.2 hj, norm_zero]

/-! ### Parameter-`b` Shift Symmetries -/

/-- Clock-power conjugation shifts the momentum offset of `cos(p̂ - b)` by `2π k / N`:
`Ẑ⁻ᵏ * cos(p̂ - (r + 2π k / N)) * Ẑᵏ = cos(p̂ - r)`. -/
theorem clockOp_zpow_neg_mul_cosShiftedMomentumOp_mul_clockOp_zpow
    (N : ℕ) (r : ℝ) (k : ℤ) :
    (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ (-k) *
        cosShiftedMomentumOp N (r + 2 * Real.pi * k / N) *
        (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ k =
      cosShiftedMomentumOp N r := by
  have hexp1 : Complex.exp (Complex.I * ((r + 2 * Real.pi * (k : ℝ) / (N : ℝ) : ℝ) : ℂ)) *
      omega N ^ (-k) = Complex.exp (Complex.I * (r : ℂ)) := by
    rw [omega_zpow_eq_exp, ← Complex.exp_add]; congr 1; push_cast; ring
  have hexp2 : Complex.exp (-Complex.I * ((r + 2 * Real.pi * (k : ℝ) / (N : ℝ) : ℝ) : ℂ)) *
      omega N ^ k = Complex.exp (-Complex.I * (r : ℂ)) := by
    rw [omega_zpow_eq_exp, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [cosShiftedMomentumOp_eq_shiftOp, cosShiftedMomentumOp_eq_shiftOp]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
    clockOp_zpow_neg_mul_shiftOp, clockOp_zpow_neg_mul_shiftOp_conjTranspose, smul_smul,
    hexp1, hexp2]

/-- Clock-power conjugation shifts the momentum offset of `sin(p̂ - b)` by `2π k / N`:
`Ẑ⁻ᵏ * sin(p̂ - (r + 2π k / N)) * Ẑᵏ = sin(p̂ - r)`. -/
theorem clockOp_zpow_neg_mul_sinShiftedMomentumOp_mul_clockOp_zpow
    (N : ℕ) (r : ℝ) (k : ℤ) :
    (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ (-k) *
        sinShiftedMomentumOp N (r + 2 * Real.pi * k / N) *
        (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ k =
      sinShiftedMomentumOp N r := by
  have hexp1 : -Complex.exp (Complex.I * ((r + 2 * Real.pi * (k : ℝ) / (N : ℝ) : ℝ) : ℂ)) *
      omega N ^ (-k) = -Complex.exp (Complex.I * (r : ℂ)) := by
    rw [neg_mul, omega_zpow_eq_exp, ← Complex.exp_add]; congr 2; push_cast; ring
  have hexp2 : Complex.exp (-Complex.I * ((r + 2 * Real.pi * (k : ℝ) / (N : ℝ) : ℝ) : ℂ)) *
      omega N ^ k = Complex.exp (-Complex.I * (r : ℂ)) := by
    rw [omega_zpow_eq_exp, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [sinShiftedMomentumOp_eq_shiftOp, sinShiftedMomentumOp_eq_shiftOp]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
    clockOp_zpow_neg_mul_shiftOp, clockOp_zpow_neg_mul_shiftOp_conjTranspose, smul_smul,
    hexp1, hexp2]

/-- General clock-power conjugation of the quantized Harper operator:
`Ẑ⁻ᵏ * ĥ(a, r + 2π k / N, ε) * Ẑᵏ = ĥ(a, r, ε)`. -/
theorem clockOp_zpow_neg_mul_harperOp_add_two_pi_mul_div
    (N : ℕ) (a r ε : ℝ) (k : ℤ) :
    (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ (-k) *
        harperOp N a (r + 2 * Real.pi * k / N) ε *
        (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ k =
      harperOp N a r ε := by
  have hcosPhi : (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ (-k) * cosAngleOp N *
      (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ k = cosAngleOp N := by
    rw [cosAngleOp_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      clockOp_zpow_neg_conj_clockOp, clockOp_zpow_neg_conj_conjTranspose_clockOp]
  rw [harperOp_def, harperOp_def, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    clockOp_zpow_neg_mul_cosShiftedMomentumOp_mul_clockOp_zpow, hcosPhi]

/-- Clock-power conjugation of `ĥ(a, 2π k / N, ε)` back to `b = 0`:
`Ẑ⁻ᵏ * ĥ(a, 2π k / N, ε) * Ẑᵏ = ĥ(a, 0, ε)`. -/
theorem clockOp_zpow_neg_mul_harperOp_two_pi_mul_div (N : ℕ) (a ε : ℝ) (k : ℤ) :
    (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ (-k) *
        harperOp N a (2 * Real.pi * k / N) ε *
        (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ k =
      harperOp N a 0 ε := by
  simpa only [zero_add] using clockOp_zpow_neg_mul_harperOp_add_two_pi_mul_div N a 0 ε k

/-- Real-spectrum invariance of `ĥ(a, b, ε)` under parameter shifts `b ↦ b + 2π k / N`. -/
theorem spectrum_real_harperOp_add_two_pi_mul_div (N : ℕ) (a r ε : ℝ) (k : ℤ) :
    spectrum ℝ (harperOp N a (r + 2 * Real.pi * k / N) ε) =
      spectrum ℝ (harperOp N a r ε) := by
  rw [← clockOp_zpow_neg_mul_harperOp_add_two_pi_mul_div N a r ε k,
    ← clockOp_zpow_conjTranspose]
  exact (spectrum_real_unitary_conj (clockOp_zpow_unitary N k)).symm

/-- Ascending eigenvalue invariance of `ĥ(a, b, ε)` under parameter shifts `b ↦ b + 2π k / N`. -/
theorem eigenvaluesInc_harperOp_add_two_pi_mul_div (N : ℕ) (a r ε : ℝ) (k : ℤ)
    (j : Fin (Fintype.card (Fin N))) :
    (isHermitian_harperOp N a (r + 2 * Real.pi * k / N) ε).eigenvaluesInc j =
      (isHermitian_harperOp N a r ε).eigenvaluesInc j :=
  eigenvaluesInc_eq_of_unitary_conj (isHermitian_harperOp N a _ ε)
    (isHermitian_harperOp N a r ε) (clockOp_zpow_unitary N k)
    (by
      rw [clockOp_zpow_conjTranspose]
      exact clockOp_zpow_neg_mul_harperOp_add_two_pi_mul_div N a r ε k) j

/-- Real-spectrum invariance of `ĥ(a, 2π k / N, ε)` relative to `ĥ(a, 0, ε)`. -/
theorem spectrum_real_harperOp_two_pi_mul_div (N : ℕ) (a ε : ℝ) (k : ℤ) :
    spectrum ℝ (harperOp N a (2 * Real.pi * k / N) ε) = spectrum ℝ (harperOp N a 0 ε) := by
  simpa only [zero_add] using spectrum_real_harperOp_add_two_pi_mul_div N a 0 ε k

/-- Ascending eigenvalue invariance of `ĥ(a, 2π k / N, ε)` relative to `ĥ(a, 0, ε)`. -/
theorem eigenvaluesInc_harperOp_two_pi_mul_div (N : ℕ) (a ε : ℝ) (k : ℤ)
    (j : Fin (Fintype.card (Fin N))) :
    (isHermitian_harperOp N a (2 * Real.pi * k / N) ε).eigenvaluesInc j =
      (isHermitian_harperOp N a 0 ε).eigenvaluesInc j := by
  simpa only [zero_add] using eigenvaluesInc_harperOp_add_two_pi_mul_div N a 0 ε k j

/-- Eigenvector transport under `b ↦ r + 2π k / N`: if `ψ` is an eigenvector of `ĥ(a, r, ε)`
with eigenvalue `lam`, then `Ẑᵏ ψ` is an eigenvector of `ĥ(a, r + 2π k / N, ε)` with the same
eigenvalue. -/
theorem hasEigenvector_harperOp_add_two_pi_mul_div (N : ℕ) (a r ε : ℝ) (k : ℤ)
    {lam : ℂ} {ψ : EuclideanSpace ℂ (Fin N)}
    (hψ : Module.End.HasEigenvector (harperOp N a r ε).toEuclideanLin lam ψ) :
    Module.End.HasEigenvector (harperOp N a (r + 2 * Real.pi * k / N) ε).toEuclideanLin lam
      (((clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ k).toEuclideanLin ψ) :=
  hasEigenvector_of_unitary_conj (clockOp_zpow_unitary N k)
    (by
      rw [clockOp_zpow_conjTranspose]
      exact clockOp_zpow_neg_mul_harperOp_add_two_pi_mul_div N a r ε k)
    hψ

/-- Matrix-vector eigenstate transport under `b ↦ r + 2π k / N`. -/
theorem mulVec_harperOp_add_two_pi_mul_div (N : ℕ) (a r ε : ℝ) (k : ℤ)
    {lam : ℂ} {ψ : Fin N → ℂ} (hψ : harperOp N a r ε *ᵥ ψ = lam • ψ) :
    harperOp N a (r + 2 * Real.pi * k / N) ε *ᵥ
        (((clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ k) *ᵥ ψ) =
      lam • (((clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ k) *ᵥ ψ) :=
  mulVec_eq_smul_of_unitary_conj (clockOp_zpow_unitary N k)
    (by
      rw [clockOp_zpow_conjTranspose]
      exact clockOp_zpow_neg_mul_harperOp_add_two_pi_mul_div N a r ε k)
    hψ

/-- Eigenvector transport from `b = 0` to `b = 2π k / N`: if `ψ` is an eigenvector of
`ĥ(a, 0, ε)` with eigenvalue `lam`, then `Ẑᵏ ψ` is an eigenvector of `ĥ(a, 2π k / N, ε)` with
the same eigenvalue. -/
theorem hasEigenvector_harperOp_two_pi_mul_div (N : ℕ) (a ε : ℝ) (k : ℤ)
    {lam : ℂ} {ψ : EuclideanSpace ℂ (Fin N)}
    (hψ : Module.End.HasEigenvector (harperOp N a 0 ε).toEuclideanLin lam ψ) :
    Module.End.HasEigenvector (harperOp N a (2 * Real.pi * k / N) ε).toEuclideanLin lam
      (((clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ k).toEuclideanLin ψ) := by
  simpa only [zero_add] using hasEigenvector_harperOp_add_two_pi_mul_div N a 0 ε k hψ

/-- Matrix-vector eigenstate transport from `b = 0` to `b = 2π k / N`. -/
theorem mulVec_harperOp_two_pi_mul_div (N : ℕ) (a ε : ℝ) (k : ℤ)
    {lam : ℂ} {ψ : Fin N → ℂ} (hψ : harperOp N a 0 ε *ᵥ ψ = lam • ψ) :
    harperOp N a (2 * Real.pi * k / N) ε *ᵥ
        (((clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ k) *ᵥ ψ) =
      lam • (((clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ k) *ᵥ ψ) := by
  simpa only [zero_add] using mulVec_harperOp_add_two_pi_mul_div N a 0 ε k hψ

/-! ### Parity Reflection, Half-Step Reflection, Commutators, and QFT Duality -/

/-- Parity conjugation negates the offset of `cos(p̂ - b)`:
`P̂ * cos(p̂ - b) * P̂ = cos(p̂ + b)`. -/
theorem parityOp_mul_cosShiftedMomentumOp_mul_parityOp (N : ℕ) (b : ℝ) :
    parityOp N * cosShiftedMomentumOp N b * parityOp N = cosShiftedMomentumOp N (-b) := by
  rw [cosShiftedMomentumOp_def, cosShiftedMomentumOp_def, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    parityOp_mul_cosMomentumOp_mul_parityOp, parityOp_mul_sinMomentumOp_mul_parityOp,
    Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, neg_smul, smul_neg]

/-- Parity conjugation of `sin(p̂ - b)`:
`P̂ * sin(p̂ - b) * P̂ = -sin(p̂ + b)`. -/
theorem parityOp_mul_sinShiftedMomentumOp_mul_parityOp (N : ℕ) (b : ℝ) :
    parityOp N * sinShiftedMomentumOp N b * parityOp N = -sinShiftedMomentumOp N (-b) := by
  rw [sinShiftedMomentumOp_def, sinShiftedMomentumOp_def, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    parityOp_mul_sinMomentumOp_mul_parityOp, parityOp_mul_cosMomentumOp_mul_parityOp,
    Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, smul_neg, neg_smul, sub_neg_eq_add,
    neg_add_rev, sub_eq_add_neg, add_comm]

/-- Parity conjugation negates the shift parameter `b` of `ĥ(a, b, ε)`:
`P̂ * ĥ(a, b, ε) * P̂ = ĥ(a, -b, ε)`. -/
theorem parityOp_mul_harperOp_mul_parityOp (N : ℕ) (a b ε : ℝ) :
    parityOp N * harperOp N a b ε * parityOp N = harperOp N a (-b) ε := by
  rw [harperOp_def, harperOp_def, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    parityOp_mul_cosShiftedMomentumOp_mul_parityOp, parityOp_mul_cosAngleOp_mul_parityOp]

/-- At `b = 0`, the parity operator commutes with the quantized Harper operator:
`[P̂, ĥ(a, 0, ε)] = 0`. -/
theorem commute_parityOp_harperOp_zero (N : ℕ) (a ε : ℝ) :
    Commute (parityOp N) (harperOp N a 0 ε) :=
  commute_of_mul_self_eq_one (parityOp_mul_self N)
    (by simpa only [neg_zero] using parityOp_mul_harperOp_mul_parityOp N a 0 ε)

/-- Real-spectrum invariance of `ĥ(a, b, ε)` under sign flip `b ↦ -b`. -/
theorem spectrum_real_harperOp_neg_b (N : ℕ) (a b ε : ℝ) :
    spectrum ℝ (harperOp N a b ε) = spectrum ℝ (harperOp N a (-b) ε) := by
  have hconj : (parityOp N)ᴴ * harperOp N a b ε * parityOp N = harperOp N a (-b) ε := by
    rw [parityOp_conjTranspose, parityOp_mul_harperOp_mul_parityOp]
  rw [← hconj]
  exact (spectrum_real_unitary_conj (parityOp_unitary N)).symm

/-- Ascending eigenvalue invariance of `ĥ(a, b, ε)` under sign flip `b ↦ -b`. -/
theorem eigenvaluesInc_harperOp_neg_b (N : ℕ) (a b ε : ℝ)
    (j : Fin (Fintype.card (Fin N))) :
    (isHermitian_harperOp N a b ε).eigenvaluesInc j =
      (isHermitian_harperOp N a (-b) ε).eigenvaluesInc j :=
  eigenvaluesInc_eq_of_unitary_conj (isHermitian_harperOp N a b ε)
    (isHermitian_harperOp N a (-b) ε) (parityOp_unitary N)
    (by rw [parityOp_conjTranspose, parityOp_mul_harperOp_mul_parityOp]) j

/-- Combined shift and sign-flip spectral invariance for any integer shift `2π k / N`. -/
theorem spectrum_real_harperOp_add_two_pi_mul_div_eq_and_neg (N : ℕ) (a r ε : ℝ) (k : ℤ) :
    spectrum ℝ (harperOp N a (r + 2 * Real.pi * k / N) ε) = spectrum ℝ (harperOp N a r ε) ∧
    spectrum ℝ (harperOp N a (r + 2 * Real.pi * k / N) ε) =
      spectrum ℝ (harperOp N a (-r) ε) := by
  have hshift := spectrum_real_harperOp_add_two_pi_mul_div N a r ε k
  exact ⟨hshift, hshift.trans (spectrum_real_harperOp_neg_b N a r ε)⟩

/-- Combined shift and sign-flip spectral invariance for shift `2π / N`. -/
theorem spectrum_real_harperOp_add_two_pi_div_eq_and_neg (N : ℕ) (a r ε : ℝ) :
    spectrum ℝ (harperOp N a (r + 2 * Real.pi / N) ε) = spectrum ℝ (harperOp N a r ε) ∧
    spectrum ℝ (harperOp N a (r + 2 * Real.pi / N) ε) = spectrum ℝ (harperOp N a (-r) ε) := by
  simpa only [Int.cast_one, mul_one] using
    spectrum_real_harperOp_add_two_pi_mul_div_eq_and_neg N a r ε 1

/-- Eigenvector transport under sign flip `b ↦ -b`: if `ψ` is an eigenvector of `ĥ(a, b, ε)`
with eigenvalue `lam`, then `P̂ ψ` is an eigenvector of `ĥ(a, -b, ε)` with the same
eigenvalue. -/
theorem hasEigenvector_harperOp_neg_b (N : ℕ) (a b ε : ℝ)
    {lam : ℂ} {ψ : EuclideanSpace ℂ (Fin N)}
    (hψ : Module.End.HasEigenvector (harperOp N a b ε).toEuclideanLin lam ψ) :
    Module.End.HasEigenvector (harperOp N a (-b) ε).toEuclideanLin lam
      ((parityOp N).toEuclideanLin ψ) :=
  hasEigenvector_of_unitary_conj (parityOp_unitary N)
    (by rw [parityOp_conjTranspose, parityOp_mul_harperOp_mul_parityOp, neg_neg]) hψ

/-- Matrix-vector eigenstate transport under sign flip `b ↦ -b`. -/
theorem mulVec_harperOp_neg_b (N : ℕ) (a b ε : ℝ)
    {lam : ℂ} {ψ : Fin N → ℂ} (hψ : harperOp N a b ε *ᵥ ψ = lam • ψ) :
    harperOp N a (-b) ε *ᵥ (parityOp N *ᵥ ψ) = lam • (parityOp N *ᵥ ψ) :=
  mulVec_eq_smul_of_unitary_conj (parityOp_unitary N)
    (by rw [parityOp_conjTranspose, parityOp_mul_harperOp_mul_parityOp, neg_neg]) hψ

/-- Half-step reflection conjugation around `b = π / N`:
`P̂ * Ẑ† * ĥ(a, π / N + δ, ε) * (Ẑ * P̂) = ĥ(a, π / N - δ, ε)`. -/
theorem parityOp_mul_conjTranspose_clockOp_mul_harperOp_pi_div_add
    (N : ℕ) (a δ ε : ℝ) :
    parityOp N * (clockOp N)ᴴ * harperOp N a (Real.pi / N + δ) ε * (clockOp N * parityOp N) =
      harperOp N a (Real.pi / N - δ) ε := by
  have harg : -Real.pi / (N : ℝ) + δ + 2 * Real.pi * ((1 : ℤ) : ℝ) / (N : ℝ) =
      Real.pi / (N : ℝ) + δ := by push_cast; ring
  have hZ : (clockOp N)ᴴ * harperOp N a (Real.pi / N + δ) ε * clockOp N =
      harperOp N a (-Real.pi / N + δ) ε := by
    have h := clockOp_zpow_neg_mul_harperOp_add_two_pi_mul_div N a (-Real.pi / N + δ) ε 1
    rwa [harg, zpow_neg_one, clockOp_inv_eq_conjTranspose, zpow_one] at h
  calc parityOp N * (clockOp N)ᴴ * harperOp N a (Real.pi / N + δ) ε * (clockOp N * parityOp N)
      = parityOp N * ((clockOp N)ᴴ * harperOp N a (Real.pi / N + δ) ε * clockOp N) *
          parityOp N := by simp only [Matrix.mul_assoc]
    _ = parityOp N * harperOp N a (-Real.pi / N + δ) ε * parityOp N := by rw [hZ]
    _ = harperOp N a (-(-Real.pi / N + δ)) ε := parityOp_mul_harperOp_mul_parityOp _ _ _ _
    _ = harperOp N a (Real.pi / N - δ) ε := by congr 1; ring

/-- Real-spectrum invariance around odd half-steps `b = (2 k + 1) π / N + δ`. -/
theorem spectrum_real_harperOp_odd_pi_div_add (N : ℕ) (a δ ε : ℝ) (k : ℤ) :
    spectrum ℝ (harperOp N a ((2 * k + 1) * Real.pi / N + δ) ε) =
      spectrum ℝ (harperOp N a (Real.pi / N - δ) ε) := by
  have harg : (2 * (k : ℝ) + 1) * Real.pi / (N : ℝ) + δ =
      (Real.pi / (N : ℝ) + δ) + 2 * Real.pi * (k : ℝ) / (N : ℝ) := by ring
  have hconj : (clockOp N * parityOp N)ᴴ * harperOp N a (Real.pi / N + δ) ε *
      (clockOp N * parityOp N) = harperOp N a (Real.pi / N - δ) ε := by
    rw [Matrix.conjTranspose_mul, parityOp_conjTranspose]
    exact parityOp_mul_conjTranspose_clockOp_mul_harperOp_pi_div_add N a δ ε
  rw [harg, spectrum_real_harperOp_add_two_pi_mul_div, ← hconj]
  exact (spectrum_real_unitary_conj (clockOp_mul_parityOp_unitary N)).symm

/-- Ascending eigenvalue invariance around odd half-steps `b = (2 k + 1) π / N + δ`. -/
theorem eigenvaluesInc_harperOp_odd_pi_div_add (N : ℕ) (a δ ε : ℝ) (k : ℤ)
    (j : Fin (Fintype.card (Fin N))) :
    (isHermitian_harperOp N a ((2 * k + 1) * Real.pi / N + δ) ε).eigenvaluesInc j =
      (isHermitian_harperOp N a (Real.pi / N - δ) ε).eigenvaluesInc j := by
  have harg : (2 * (k : ℝ) + 1) * Real.pi / (N : ℝ) + δ =
      (Real.pi / (N : ℝ) + δ) + 2 * Real.pi * (k : ℝ) / (N : ℝ) := by ring
  have hshift := (congrFun (Matrix.IsHermitian.eigenvaluesInc_congr (by rw [harg])
    (isHermitian_harperOp N a ((2 * k + 1) * Real.pi / N + δ) ε)
    (isHermitian_harperOp N a ((Real.pi / N + δ) + 2 * Real.pi * k / N) ε)) j).trans
    (eigenvaluesInc_harperOp_add_two_pi_mul_div N a (Real.pi / N + δ) ε k j)
  have hconj : (clockOp N * parityOp N)ᴴ * harperOp N a (Real.pi / N + δ) ε *
      (clockOp N * parityOp N) = harperOp N a (Real.pi / N - δ) ε := by
    rw [Matrix.conjTranspose_mul, parityOp_conjTranspose]
    exact parityOp_mul_conjTranspose_clockOp_mul_harperOp_pi_div_add N a δ ε
  exact hshift.trans (eigenvaluesInc_eq_of_unitary_conj (isHermitian_harperOp N a _ ε)
    (isHermitian_harperOp N a _ ε) (clockOp_mul_parityOp_unitary N) hconj j)

private lemma clockOp_zpow_mul_parityOp (N : ℕ) (m : ℤ) :
    (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ m * parityOp N =
      parityOp N * (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ (-m) := by
  calc (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ m * parityOp N
      = (parityOp N * (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ (-m) * parityOp N) *
          parityOp N := by rw [parityOp_mul_clockOp_zpow_mul_parityOp, neg_neg]
    _ = parityOp N * (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ (-m) := by
          rw [Matrix.mul_assoc, parityOp_mul_self, Matrix.mul_one]

private lemma parityOp_mul_clockOp_zpow_sq (N : ℕ) (m : ℤ) :
    (parityOp N * (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ m) *
      (parityOp N * (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ m) = 1 := by
  calc (parityOp N * (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ m) *
        (parityOp N * (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ m)
      = (parityOp N * (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ m * parityOp N) *
          (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ m := by simp only [Matrix.mul_assoc]
    _ = (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ (-m) *
          (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ m := by
          rw [parityOp_mul_clockOp_zpow_mul_parityOp]
    _ = 1 := by simpa only [neg_neg] using clockOp_zpow_mul_neg N (-m)

private lemma clockOp_mul_parityOp_eq_parityOp_mul_conjTranspose (N : ℕ) :
    clockOp N * parityOp N = parityOp N * (clockOp N)ᴴ := by
  have h := clockOp_zpow_mul_parityOp N 1
  rwa [zpow_one, zpow_neg_one, clockOp_inv_eq_conjTranspose] at h

/-- At `b = π / N`, `P̂ * Ẑ†` commutes with `ĥ(a, π / N, ε)`. -/
theorem commute_parityOp_mul_conjTranspose_clockOp_harperOp_pi_div (N : ℕ) (a ε : ℝ) :
    Commute (parityOp N * (clockOp N)ᴴ) (harperOp N a (Real.pi / N) ε) := by
  have hsq : (parityOp N * (clockOp N)ᴴ) * (parityOp N * (clockOp N)ᴴ) = 1 := by
    have h := parityOp_mul_clockOp_zpow_sq N (-1)
    rwa [zpow_neg_one, clockOp_inv_eq_conjTranspose] at h
  have hconj := parityOp_mul_conjTranspose_clockOp_mul_harperOp_pi_div_add N a 0 ε
  simp only [add_zero, sub_zero] at hconj
  rw [clockOp_mul_parityOp_eq_parityOp_mul_conjTranspose] at hconj
  exact commute_of_mul_self_eq_one hsq hconj

private lemma conj_harperOp_pi_div_sub (N : ℕ) (a δ ε : ℝ) :
    (parityOp N * (clockOp N)ᴴ)ᴴ * harperOp N a (Real.pi / N - δ) ε *
      (parityOp N * (clockOp N)ᴴ) = harperOp N a (Real.pi / N + δ) ε := by
  have hL : (clockOp N * parityOp N) * (parityOp N * (clockOp N)ᴴ) = 1 := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      parityOp_conjTranspose] using parityOp_mul_conjTranspose_clockOp_unitary N
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, parityOp_conjTranspose,
    ← parityOp_mul_conjTranspose_clockOp_mul_harperOp_pi_div_add N a δ ε]
  calc (clockOp N * parityOp N) *
          (parityOp N * (clockOp N)ᴴ * harperOp N a (Real.pi / N + δ) ε *
            (clockOp N * parityOp N)) *
          (parityOp N * (clockOp N)ᴴ)
      = ((clockOp N * parityOp N) * (parityOp N * (clockOp N)ᴴ)) *
          harperOp N a (Real.pi / N + δ) ε *
          ((clockOp N * parityOp N) * (parityOp N * (clockOp N)ᴴ)) := by
          simp only [Matrix.mul_assoc]
    _ = harperOp N a (Real.pi / N + δ) ε := by rw [hL, Matrix.one_mul, Matrix.mul_one]

/-- Eigenvector transport across `b = π / N`: if `ψ` is an eigenvector of `ĥ(a, π / N + δ, ε)`
with eigenvalue `lam`, then `P̂ Ẑ† ψ` is an eigenvector of `ĥ(a, π / N - δ, ε)` with the same
eigenvalue. -/
theorem hasEigenvector_harperOp_pi_div_sub (N : ℕ) (a δ ε : ℝ)
    {lam : ℂ} {ψ : EuclideanSpace ℂ (Fin N)}
    (hψ : Module.End.HasEigenvector (harperOp N a (Real.pi / N + δ) ε).toEuclideanLin lam ψ) :
    Module.End.HasEigenvector (harperOp N a (Real.pi / N - δ) ε).toEuclideanLin lam
      ((parityOp N * (clockOp N)ᴴ).toEuclideanLin ψ) :=
  hasEigenvector_of_unitary_conj (parityOp_mul_conjTranspose_clockOp_unitary N)
    (conj_harperOp_pi_div_sub N a δ ε) hψ

/-- Matrix-vector eigenstate transport across `b = π / N`. -/
theorem mulVec_harperOp_pi_div_sub (N : ℕ) (a δ ε : ℝ)
    {lam : ℂ} {ψ : Fin N → ℂ} (hψ : harperOp N a (Real.pi / N + δ) ε *ᵥ ψ = lam • ψ) :
    harperOp N a (Real.pi / N - δ) ε *ᵥ ((parityOp N * (clockOp N)ᴴ) *ᵥ ψ) =
      lam • ((parityOp N * (clockOp N)ᴴ) *ᵥ ψ) :=
  mulVec_eq_smul_of_unitary_conj (parityOp_mul_conjTranspose_clockOp_unitary N)
    (conj_harperOp_pi_div_sub N a δ ε) hψ

/-- Symmetry commutator at even multiples of `π / N`:
`[P̂ * Ẑ^(-2k), ĥ(a, 2π k / N, ε)] = 0`. -/
theorem commute_parityOp_mul_clockOp_zpow_even_harperOp (N : ℕ) (a ε : ℝ) (k : ℤ) :
    Commute (parityOp N * (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ (-2 * k))
      (harperOp N a (2 * Real.pi * k / N) ε) := by
  set V : Matrix (Fin N) (Fin N) ℂ :=
    parityOp N * (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ (-2 * k)
  set H : Matrix (Fin N) (Fin N) ℂ := harperOp N a (2 * Real.pi * k / N) ε
  have hV : (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ k * parityOp N *
      (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ (-k) = V := by
    rw [clockOp_zpow_mul_parityOp, Matrix.mul_assoc, ← clockOp_zpow_add,
      show -k + -k = -2 * k by ring]
  have hP0 : parityOp N * harperOp N a 0 ε * parityOp N = harperOp N a 0 ε := by
    simpa only [neg_zero] using parityOp_mul_harperOp_mul_parityOp N a 0 ε
  have hZZ := clockOp_zpow_neg_mul_harperOp_two_pi_mul_div N a ε k
  have hconj : V * H * V = H := by
    calc V * H * V
        = (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ k *
            (parityOp N * ((clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ (-k) * H *
              (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ k) * parityOp N) *
            (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ (-k) := by
              rw [← hV]; simp only [Matrix.mul_assoc]
      _ = (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ k *
            ((clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ (-k) * H *
              (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ k) *
            (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ (-k) := by rw [hZZ, hP0]
      _ = ((clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ k *
            (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ (-k)) * H *
          ((clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ k *
            (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ (-k)) := by simp only [Matrix.mul_assoc]
      _ = H := by rw [clockOp_zpow_mul_neg, Matrix.one_mul, Matrix.mul_one]
  exact commute_of_mul_self_eq_one (parityOp_mul_clockOp_zpow_sq N (-2 * k)) hconj

/-- Symmetry commutator at odd multiples of `π / N`:
`[P̂ * Ẑ^(-(2k+1)), ĥ(a, π (2k + 1) / N, ε)] = 0`. -/
theorem commute_parityOp_mul_clockOp_zpow_odd_harperOp (N : ℕ) (a ε : ℝ) (k : ℤ) :
    Commute (parityOp N * (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ (-(2 * k + 1)))
      (harperOp N a (Real.pi * (2 * k + 1) / N) ε) := by
  set W : Matrix (Fin N) (Fin N) ℂ :=
    parityOp N * (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ (-(2 * k + 1))
  set H : Matrix (Fin N) (Fin N) ℂ := harperOp N a (Real.pi * (2 * k + 1) / N) ε
  have harg : Real.pi * (2 * (k : ℝ) + 1) / (N : ℝ) =
      Real.pi / (N : ℝ) + 2 * Real.pi * (k : ℝ) / (N : ℝ) := by ring
  have hZZ : (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ (-k) * H *
      (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ k = harperOp N a (Real.pi / N) ε := by
    dsimp only [H]; rw [harg]
    exact clockOp_zpow_neg_mul_harperOp_add_two_pi_mul_div N a (Real.pi / N) ε k
  have hPpi : parityOp N * (clockOp N)ᴴ * harperOp N a (Real.pi / N) ε *
      (clockOp N * parityOp N) = harperOp N a (Real.pi / N) ε := by
    simpa only [add_zero, sub_zero] using
      parityOp_mul_conjTranspose_clockOp_mul_harperOp_pi_div_add N a 0 ε
  have hL : (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ k * parityOp N * (clockOp N)ᴴ *
      (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ (-k) = W := by
    rw [clockOp_zpow_mul_parityOp, Matrix.mul_assoc (parityOp N),
      clockOp_zpow_mul_conjTranspose_clockOp, Matrix.mul_assoc, ← clockOp_zpow_add,
      show -k + -1 + -k = -(2 * k + 1) by ring]
  have hR : (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ k * clockOp N * parityOp N *
      (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ (-k) = W := by
    rw [clockOp_zpow_mul_clockOp, clockOp_zpow_mul_parityOp, Matrix.mul_assoc,
      ← clockOp_zpow_add, show -(k + 1) + -k = -(2 * k + 1) by ring]
  have hconj : W * H * W = H := by
    calc W * H * W
        = ((clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ k * parityOp N * (clockOp N)ᴴ *
            (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ (-k)) * H *
          ((clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ k * clockOp N * parityOp N *
            (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ (-k)) := by rw [hL, hR]
      _ = (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ k *
            (parityOp N * (clockOp N)ᴴ *
              ((clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ (-k) * H *
                (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ k) *
              (clockOp N * parityOp N)) *
            (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ (-k) := by simp only [Matrix.mul_assoc]
      _ = (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ k *
            ((clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ (-k) * H *
              (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ k) *
            (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ (-k) := by rw [hZZ, hPpi]
      _ = ((clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ k *
            (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ (-k)) * H *
          ((clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ k *
            (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ (-k)) := by simp only [Matrix.mul_assoc]
      _ = H := by rw [clockOp_zpow_mul_neg, Matrix.one_mul, Matrix.mul_one]
  exact commute_of_mul_self_eq_one (parityOp_mul_clockOp_zpow_sq N (-(2 * k + 1))) hconj

/-- QFT duality swaps the coupling parameters `(a, ε)` of `ĥ(a, 0, ε)`:
`Q_FT * ĥ(a, 0, ε) * Q_FT† = ĥ(ε, 0, a)`. -/
theorem qftMatrix_mul_harperOp_zero_mul_conjTranspose (N : ℕ) (a ε : ℝ) :
    qftMatrix N * harperOp N a 0 ε * (qftMatrix N)ᴴ = harperOp N ε 0 a := by
  rw [harperOp_def, harperOp_def, cosShiftedMomentumOp_zero, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    qftMatrix_mul_cosMomentumOp_mul_conjTranspose, qftMatrix_mul_cosAngleOp_mul_conjTranspose,
    add_comm]

/-- Real-spectrum QFT duality: `spectrum ℝ (ĥ(a, 0, ε)) = spectrum ℝ (ĥ(ε, 0, a))`. -/
theorem spectrum_real_harperOp_zero_swap (N : ℕ) (a ε : ℝ) :
    spectrum ℝ (harperOp N a 0 ε) = spectrum ℝ (harperOp N ε 0 a) := by
  by_cases hN : N = 0
  · subst hN
    have heq : harperOp 0 a 0 ε = harperOp 0 ε 0 a := by ext i; exact Fin.elim0 i
    rw [heq]
  · have : NeZero N := ⟨hN⟩
    have hU : ((qftMatrix N)ᴴ)ᴴ * (qftMatrix N)ᴴ = 1 := by
      rw [Matrix.conjTranspose_conjTranspose, qftMatrix_mul_conjTranspose_self]
    have hconj : ((qftMatrix N)ᴴ)ᴴ * harperOp N a 0 ε * (qftMatrix N)ᴴ = harperOp N ε 0 a := by
      rw [Matrix.conjTranspose_conjTranspose]
      exact qftMatrix_mul_harperOp_zero_mul_conjTranspose N a ε
    rw [← hconj]
    exact (spectrum_real_unitary_conj hU).symm

/-- Ascending eigenvalue QFT duality for `ĥ(a, 0, ε)` and `ĥ(ε, 0, a)`. -/
theorem eigenvaluesInc_harperOp_zero_swap (N : ℕ) (a ε : ℝ)
    (j : Fin (Fintype.card (Fin N))) :
    (isHermitian_harperOp N a 0 ε).eigenvaluesInc j =
      (isHermitian_harperOp N ε 0 a).eigenvaluesInc j := by
  by_cases hN : N = 0
  · subst hN; exact Fin.elim0 j
  · have : NeZero N := ⟨hN⟩
    have hU : ((qftMatrix N)ᴴ)ᴴ * (qftMatrix N)ᴴ = 1 := by
      rw [Matrix.conjTranspose_conjTranspose, qftMatrix_mul_conjTranspose_self]
    have hconj : ((qftMatrix N)ᴴ)ᴴ * harperOp N a 0 ε * (qftMatrix N)ᴴ = harperOp N ε 0 a := by
      rw [Matrix.conjTranspose_conjTranspose]
      exact qftMatrix_mul_harperOp_zero_mul_conjTranspose N a ε
    exact eigenvaluesInc_eq_of_unitary_conj (isHermitian_harperOp N a 0 ε)
      (isHermitian_harperOp N ε 0 a) hU hconj j

/-! ### Even-Dimension Spectral Symmetries -/

/-- For even `N`, conjugating `ĥ(a, b, ε)` by the unitary `X̂^{N/2} Ẑ^{N/2}` negates it:
`(X̂^{N/2} * Ẑ^{N/2}) * ĥ(a, b, ε) * ((Ẑ†)^{N/2} * (X̂†)^{N/2}) = -ĥ(a, b, ε)`. -/
theorem shiftOp_pow_half_mul_clockOp_pow_half_mul_harperOp_of_even
    {N : ℕ} (hN : Even N) (a b ε : ℝ) :
    (shiftOp N ^ (N / 2) * clockOp N ^ (N / 2)) * harperOp N a b ε *
        ((clockOp N)ᴴ ^ (N / 2) * (shiftOp N)ᴴ ^ (N / 2)) =
      -harperOp N a b ε := by
  by_cases hN0 : N = 0
  · subst hN0; ext i; exact Fin.elim0 i
  · have : NeZero N := ⟨hN0⟩
    set m : ℕ := N / 2
    have hωm : omega N ^ (m : ℤ) = -1 := by rw [zpow_natCast]; exact omega_pow_half_of_even hN
    have hωnegm : omega N ^ (-(m : ℤ)) = -1 := by rw [zpow_neg, hωm, inv_neg, inv_one]
    have hZm : (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ (m : ℤ) = clockOp N ^ m :=
      zpow_natCast _ m
    have hZnm : (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ (-(m : ℤ)) = (clockOp N)ᴴ ^ m := by
      rw [← clockOp_zpow_conjTranspose, zpow_natCast, pow_conjTranspose]
    have hXm : (shiftOp N : Matrix (Fin N) (Fin N) ℂ) ^ (m : ℤ) = shiftOp N ^ m :=
      zpow_natCast _ m
    have hXnm : (shiftOp N : Matrix (Fin N) (Fin N) ℂ) ^ (-(m : ℤ)) = (shiftOp N)ᴴ ^ m := by
      rw [← shiftOp_zpow_conjTranspose, zpow_natCast, pow_conjTranspose]
    have hZX : clockOp N ^ m * shiftOp N * (clockOp N)ᴴ ^ m = -shiftOp N := by
      simpa only [hZm, hZnm, hωm, neg_one_smul] using clockOp_zpow_mul_shiftOp N (m : ℤ)
    have hZXadj : clockOp N ^ m * (shiftOp N)ᴴ * (clockOp N)ᴴ ^ m = -(shiftOp N)ᴴ := by
      simpa only [hZm, hZnm, hωnegm, neg_one_smul] using
        clockOp_zpow_mul_shiftOp_conjTranspose N (m : ℤ)
    have hZZ : clockOp N ^ m * clockOp N * (clockOp N)ᴴ ^ m = clockOp N := by
      simpa only [hZm, hZnm] using clockOp_zpow_conj_clockOp N (m : ℤ)
    have hZZadj : clockOp N ^ m * (clockOp N)ᴴ * (clockOp N)ᴴ ^ m = (clockOp N)ᴴ := by
      simpa only [hZm, hZnm] using clockOp_zpow_conj_conjTranspose_clockOp N (m : ℤ)
    have hXX : shiftOp N ^ m * shiftOp N * (shiftOp N)ᴴ ^ m = shiftOp N := by
      simpa only [hXm, hXnm] using shiftOp_zpow_conj_shiftOp N (m : ℤ)
    have hXXadj : shiftOp N ^ m * (shiftOp N)ᴴ * (shiftOp N)ᴴ ^ m = (shiftOp N)ᴴ := by
      simpa only [hXm, hXnm] using shiftOp_zpow_conj_conjTranspose_shiftOp N (m : ℤ)
    have hXZ : shiftOp N ^ m * clockOp N * (shiftOp N)ᴴ ^ m = -clockOp N := by
      simpa only [hXm, hXnm, hωnegm, neg_one_smul] using shiftOp_zpow_mul_clockOp N (m : ℤ)
    have hXZadj : shiftOp N ^ m * (clockOp N)ᴴ * (shiftOp N)ᴴ ^ m = -(clockOp N)ᴴ := by
      have h := congrArg Matrix.conjTranspose hXZ
      simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_neg, pow_conjTranspose,
        Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc] using h
    have hstep1 : clockOp N ^ m * harperOp N a b ε * (clockOp N)ᴴ ^ m =
        -((a / 2 : ℝ) : ℂ) • (Complex.exp (Complex.I * b) • shiftOp N +
          Complex.exp (-Complex.I * b) • (shiftOp N)ᴴ) +
        ((ε / 2 : ℝ) : ℂ) • (clockOp N + (clockOp N)ᴴ) := by
      rw [harperOp_eq_clock_shift]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        hZX, hZXadj, hZZ, hZZadj]
      ext i j
      simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    calc (shiftOp N ^ m * clockOp N ^ m) * harperOp N a b ε *
            ((clockOp N)ᴴ ^ m * (shiftOp N)ᴴ ^ m)
        = shiftOp N ^ m * (clockOp N ^ m * harperOp N a b ε * (clockOp N)ᴴ ^ m) *
            (shiftOp N)ᴴ ^ m := by simp only [Matrix.mul_assoc]
      _ = shiftOp N ^ m *
            (-((a / 2 : ℝ) : ℂ) • (Complex.exp (Complex.I * b) • shiftOp N +
              Complex.exp (-Complex.I * b) • (shiftOp N)ᴴ) +
            ((ε / 2 : ℝ) : ℂ) • (clockOp N + (clockOp N)ᴴ)) *
            (shiftOp N)ᴴ ^ m := by rw [hstep1]
      _ = -harperOp N a b ε := by
            rw [harperOp_eq_clock_shift]
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
              hXX, hXXadj, hXZ, hXZadj]
            ext i j
            simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
            ring

/-- For even `N`, the real spectrum of `ĥ(a, b, ε)` is symmetric about `0`:
if `lam ∈ spectrum ℝ (ĥ(a, b, ε))`, then `-lam ∈ spectrum ℝ (ĥ(a, b, ε))`. -/
theorem neg_mem_spectrum_real_harperOp_of_even {N : ℕ} (hN : Even N) (a b ε : ℝ)
    {lam : ℝ} (hlam : lam ∈ spectrum ℝ (harperOp N a b ε)) :
    -lam ∈ spectrum ℝ (harperOp N a b ε) := by
  set U : Matrix (Fin N) (Fin N) ℂ := (clockOp N)ᴴ ^ (N / 2) * (shiftOp N)ᴴ ^ (N / 2)
  have hUadj : Uᴴ = shiftOp N ^ (N / 2) * clockOp N ^ (N / 2) := by
    simp only [U, Matrix.conjTranspose_mul, pow_conjTranspose, Matrix.conjTranspose_conjTranspose]
  have hspec : spectrum ℝ (-harperOp N a b ε) = spectrum ℝ (harperOp N a b ε) := by
    rw [← shiftOp_pow_half_mul_clockOp_pow_half_mul_harperOp_of_even hN a b ε, ← hUadj]
    exact spectrum_real_unitary_conj (conj_half_unitary N)
  rw [neg_mem_spectrum_real_iff, hspec]
  exact hlam

/-- For even `N`, the ascending eigenvalues of `ĥ(a, b, ε)` satisfy the reflection identity
`λ_{j.rev} = -λ_j`. -/
theorem eigenvaluesInc_harperOp_rev_of_even {N : ℕ} (hN : Even N) (a b ε : ℝ)
    (j : Fin (Fintype.card (Fin N))) :
    (isHermitian_harperOp N a b ε).eigenvaluesInc j.rev =
      -(isHermitian_harperOp N a b ε).eigenvaluesInc j := by
  set U : Matrix (Fin N) (Fin N) ℂ := (clockOp N)ᴴ ^ (N / 2) * (shiftOp N)ᴴ ^ (N / 2)
  have hconj : Uᴴ * harperOp N a b ε * U = -harperOp N a b ε := by
    simp only [U, Matrix.conjTranspose_mul, pow_conjTranspose, Matrix.conjTranspose_conjTranspose]
    exact shiftOp_pow_half_mul_clockOp_pow_half_mul_harperOp_of_even hN a b ε
  have heq := eigenvaluesInc_eq_of_unitary_conj (isHermitian_harperOp N a b ε)
    (isHermitian_harperOp N a b ε).neg (conj_half_unitary N) hconj j
  rw [Matrix.IsHermitian.eigenvaluesInc_neg (isHermitian_harperOp N a b ε)] at heq
  linarith

/-- For even `N`, conjugating `ĥ(a, b, ε)` by `X̂^{N/2}` flips the sign of `ε`:
`(X̂†)^{N/2} * ĥ(a, b, ε) * X̂^{N/2} = ĥ(a, b, -ε)`. -/
theorem conjTranspose_shiftOp_pow_half_mul_harperOp_of_even
    {N : ℕ} (hN : Even N) (a b ε : ℝ) :
    (shiftOp N)ᴴ ^ (N / 2) * harperOp N a b ε * shiftOp N ^ (N / 2) =
      harperOp N a b (-ε) := by
  by_cases hN0 : N = 0
  · subst hN0; ext i; exact Fin.elim0 i
  · have : NeZero N := ⟨hN0⟩
    set m : ℕ := N / 2
    have hωm : omega N ^ (m : ℤ) = -1 := by rw [zpow_natCast]; exact omega_pow_half_of_even hN
    have hXm : (shiftOp N : Matrix (Fin N) (Fin N) ℂ) ^ (m : ℤ) = shiftOp N ^ m :=
      zpow_natCast _ m
    have hXnm : (shiftOp N : Matrix (Fin N) (Fin N) ℂ) ^ (-(m : ℤ)) = (shiftOp N)ᴴ ^ m := by
      rw [← shiftOp_zpow_conjTranspose, zpow_natCast, pow_conjTranspose]
    have hXX : (shiftOp N)ᴴ ^ m * shiftOp N * shiftOp N ^ m = shiftOp N := by
      simpa only [neg_neg, hXm, hXnm] using shiftOp_zpow_conj_shiftOp N (-(m : ℤ))
    have hXXadj : (shiftOp N)ᴴ ^ m * (shiftOp N)ᴴ * shiftOp N ^ m = (shiftOp N)ᴴ := by
      simpa only [neg_neg, hXm, hXnm] using shiftOp_zpow_conj_conjTranspose_shiftOp N (-(m : ℤ))
    have hXZ : (shiftOp N)ᴴ ^ m * clockOp N * shiftOp N ^ m = -clockOp N := by
      simpa only [neg_neg, hXm, hXnm, hωm, neg_one_smul] using
        shiftOp_zpow_mul_clockOp N (-(m : ℤ))
    have hXZadj : (shiftOp N)ᴴ ^ m * (clockOp N)ᴴ * shiftOp N ^ m = -(clockOp N)ᴴ := by
      have h := congrArg Matrix.conjTranspose hXZ
      simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_neg, pow_conjTranspose,
        Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc] using h
    rw [harperOp_eq_clock_shift, harperOp_eq_clock_shift]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      hXX, hXXadj, hXZ, hXZadj]
    ext i j
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, neg_div,
      Complex.ofReal_neg]
    ring

/-- For even `N`, `ĥ(a, b, ε)` and `ĥ(a, b, -ε)` have the same real spectrum. -/
theorem spectrum_real_harperOp_neg_eps_of_even {N : ℕ} (hN : Even N) (a b ε : ℝ) :
    spectrum ℝ (harperOp N a b ε) = spectrum ℝ (harperOp N a b (-ε)) := by
  have hU : (shiftOp N ^ (N / 2))ᴴ * shiftOp N ^ (N / 2) = 1 := by
    rw [pow_conjTranspose]
    exact unitary_pow_conjTranspose_mul_self (shiftOp_conjTranspose_mul_self N) (N / 2)
  rw [← conjTranspose_shiftOp_pow_half_mul_harperOp_of_even hN a b ε, ← pow_conjTranspose]
  exact (spectrum_real_unitary_conj hU).symm

/-- For even `N`, `ĥ(a, b, ε)` and `ĥ(a, b, -ε)` have identical ascending eigenvalues. -/
theorem eigenvaluesInc_harperOp_neg_eps_of_even {N : ℕ} (hN : Even N) (a b ε : ℝ)
    (j : Fin (Fintype.card (Fin N))) :
    (isHermitian_harperOp N a b ε).eigenvaluesInc j =
      (isHermitian_harperOp N a b (-ε)).eigenvaluesInc j := by
  have hU : (shiftOp N ^ (N / 2))ᴴ * shiftOp N ^ (N / 2) = 1 := by
    rw [pow_conjTranspose]
    exact unitary_pow_conjTranspose_mul_self (shiftOp_conjTranspose_mul_self N) (N / 2)
  exact eigenvaluesInc_eq_of_unitary_conj (isHermitian_harperOp N a b ε)
    (isHermitian_harperOp N a b (-ε)) hU
    (by rw [pow_conjTranspose]; exact conjTranspose_shiftOp_pow_half_mul_harperOp_of_even hN ..) j

/-! ### Odd-Dimension Spectral Symmetries -/

private lemma omega_zpow_half_of_odd {N : ℕ} (hN : Odd N) :
    omega N ^ (((N - 1) / 2 : ℕ) : ℤ) =
      -Complex.exp (-Complex.I * ((Real.pi / (N : ℝ) : ℝ) : ℂ)) := by
  obtain ⟨m, rfl⟩ := hN
  have hm : (2 * m + 1 - 1) / 2 = m := by omega
  have hNne : (2 * (m : ℂ) + 1) ≠ 0 := by exact_mod_cast (show 2 * m + 1 ≠ 0 by omega)
  rw [hm, omega_zpow_eq_exp]
  have harg : Complex.I * ((2 * Real.pi * ((m : ℤ) : ℝ) / ((2 * m + 1 : ℕ) : ℝ) : ℝ) : ℂ) =
      Real.pi * Complex.I + -Complex.I * ((Real.pi / ((2 * m + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
    push_cast
    field_simp [hNne]
    ring
  rw [harg, Complex.exp_add, Complex.exp_pi_mul_I, neg_one_mul]

private lemma omega_zpow_neg_half_of_odd {N : ℕ} (hN : Odd N) :
    omega N ^ (-(((N - 1) / 2 : ℕ) : ℤ)) =
      -Complex.exp (Complex.I * ((Real.pi / (N : ℝ) : ℝ) : ℂ)) := by
  rw [zpow_neg, omega_zpow_half_of_odd hN, inv_neg, ← Complex.exp_neg]
  congr 2; ring

/-- For odd `N`, conjugating `ĥ(a, b, ε)` by `Ẑ^k` (`k = (N - 1) / 2`) in the form
`Ẑ⁻ᵏ * ĥ(a, b, ε) * Ẑᵏ` yields `-ĥ(a, b + π / N, -ε)`. -/
theorem clockOp_zpow_neg_half_mul_harperOp_of_odd {N : ℕ} (hN : Odd N) (a b ε : ℝ) :
    (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ (-(((N - 1) / 2 : ℕ) : ℤ)) *
        harperOp N a b ε *
        (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ (((N - 1) / 2 : ℕ) : ℤ) =
      -harperOp N a (b + Real.pi / N) (-ε) := by
  set k : ℤ := (((N - 1) / 2 : ℕ) : ℤ)
  have hexp1 : Complex.exp (Complex.I * (b : ℂ)) * omega N ^ (-k) =
      -Complex.exp (Complex.I * ((b + Real.pi / (N : ℝ) : ℝ) : ℂ)) := by
    rw [omega_zpow_neg_half_of_odd hN, mul_neg, ← Complex.exp_add]; congr 2; push_cast; ring
  have hexp2 : Complex.exp (-Complex.I * (b : ℂ)) * omega N ^ k =
      -Complex.exp (-Complex.I * ((b + Real.pi / (N : ℝ) : ℝ) : ℂ)) := by
    rw [omega_zpow_half_of_odd hN, mul_neg, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [harperOp_eq_clock_shift, harperOp_eq_clock_shift]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    clockOp_zpow_neg_mul_shiftOp, clockOp_zpow_neg_mul_shiftOp_conjTranspose,
    clockOp_zpow_neg_conj_clockOp, clockOp_zpow_neg_conj_conjTranspose_clockOp, smul_smul,
    hexp1, hexp2]
  ext i j
  simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, neg_div,
    Complex.ofReal_neg]
  ring

/-- For odd `N`, conjugating `ĥ(a, b, ε)` by `Ẑ⁻ᵏ` (`k = (N - 1) / 2`) in the form
`Ẑᵏ * ĥ(a, b, ε) * Ẑ⁻ᵏ` yields `-ĥ(a, b - π / N, -ε)`. -/
theorem clockOp_zpow_half_mul_harperOp_of_odd {N : ℕ} (hN : Odd N) (a b ε : ℝ) :
    (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ (((N - 1) / 2 : ℕ) : ℤ) *
        harperOp N a b ε *
        (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ (-(((N - 1) / 2 : ℕ) : ℤ)) =
      -harperOp N a (b - Real.pi / N) (-ε) := by
  set k : ℤ := (((N - 1) / 2 : ℕ) : ℤ)
  have hX := clockOp_zpow_mul_shiftOp N k
  have hXadj := clockOp_zpow_mul_shiftOp_conjTranspose N k
  have hZ := clockOp_zpow_conj_clockOp N k
  have hZadj := clockOp_zpow_conj_conjTranspose_clockOp N k
  have hexp1 : Complex.exp (Complex.I * (b : ℂ)) * omega N ^ k =
      -Complex.exp (Complex.I * ((b - Real.pi / (N : ℝ) : ℝ) : ℂ)) := by
    rw [omega_zpow_half_of_odd hN, mul_neg, ← Complex.exp_add]; congr 2; push_cast; ring
  have hexp2 : Complex.exp (-Complex.I * (b : ℂ)) * omega N ^ (-k) =
      -Complex.exp (-Complex.I * ((b - Real.pi / (N : ℝ) : ℝ) : ℂ)) := by
    rw [omega_zpow_neg_half_of_odd hN, mul_neg, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [harperOp_eq_clock_shift, harperOp_eq_clock_shift]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    hX, hXadj, hZ, hZadj, smul_smul, hexp1, hexp2]
  ext i j
  simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, neg_div,
    Complex.ofReal_neg]
  ring

/-- For odd `N`, if `lam` is in the real spectrum of `ĥ(a, b, ε)`, then `-lam` is in the real
spectrum of `ĥ(a, b + π / N, -ε)`. -/
theorem neg_mem_spectrum_real_harperOp_add_pi_div_neg_eps_of_odd
    {N : ℕ} (hN : Odd N) (a b ε : ℝ) {lam : ℝ}
    (hlam : lam ∈ spectrum ℝ (harperOp N a b ε)) :
    -lam ∈ spectrum ℝ (harperOp N a (b + Real.pi / N) (-ε)) := by
  set k : ℤ := (((N - 1) / 2 : ℕ) : ℤ)
  have hspec : spectrum ℝ (-harperOp N a (b + Real.pi / N) (-ε)) =
      spectrum ℝ (harperOp N a b ε) := by
    rw [← clockOp_zpow_neg_half_mul_harperOp_of_odd hN a b ε, ← clockOp_zpow_conjTranspose]
    exact spectrum_real_unitary_conj (clockOp_zpow_unitary N k)
  rw [neg_mem_spectrum_real_iff, hspec]
  exact hlam

/-- For odd `N`, the ascending eigenvalues of `ĥ(a, b + π / N, -ε)` and `ĥ(a, b, ε)` satisfy
`λ_{j.rev}(b + π / N, -ε) = -λ_j(b, ε)`. -/
theorem eigenvaluesInc_harperOp_add_pi_div_neg_eps_rev_of_odd
    {N : ℕ} (hN : Odd N) (a b ε : ℝ) (j : Fin (Fintype.card (Fin N))) :
    (isHermitian_harperOp N a (b + Real.pi / N) (-ε)).eigenvaluesInc j.rev =
      -(isHermitian_harperOp N a b ε).eigenvaluesInc j := by
  set k : ℤ := (((N - 1) / 2 : ℕ) : ℤ)
  have hconj : ((clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ k)ᴴ *
      harperOp N a b ε * (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ k =
      -harperOp N a (b + Real.pi / N) (-ε) := by
    rw [clockOp_zpow_conjTranspose]
    exact clockOp_zpow_neg_half_mul_harperOp_of_odd hN a b ε
  have heq := eigenvaluesInc_eq_of_unitary_conj (isHermitian_harperOp N a b ε)
    (isHermitian_harperOp N a (b + Real.pi / N) (-ε)).neg (clockOp_zpow_unitary N k) hconj j
  rw [Matrix.IsHermitian.eigenvaluesInc_neg
    (isHermitian_harperOp N a (b + Real.pi / N) (-ε))] at heq
  linarith

end Papers.arxiv_2507_11696
