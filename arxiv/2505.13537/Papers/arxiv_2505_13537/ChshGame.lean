module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Romi Lifshitz, "Noise-Robust Self-Testing:
   Detecting Non-Locality in Noisy Non-Local Inputs", arXiv:2505.13537 (v1),
   https://arxiv.org/abs/2505.13537. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import Papers.arxiv_2505_13537.NonLocalGames

import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder

/-!
# CHSH Non-Local Game, Tsirelson Bound, and Depolarized Score

Formalization of the CHSH non-local game (`chshGame`), binary signed observables, the CHSH Bell
operator `chshBellOperator`, classical and quantum (Tsirelson) bounds on both probability and
shifted scales, the optimal Pauli strategy on `eprState`, and the 2-qubit depolarized score from
`arXiv:2505.13537v1` (Sections II.D.1, IV.A, and V.A), verified under standard Lean axioms.

## Main declarations

1. **Matrix and Kronecker helpers**: subtraction laws for `kron`, self-adjointness and real
   scaling of positive matrices, and trace upper bounds via `c • 1 - A ≥ 0`.
2. **Signed POVM observables and Pauli lift**: `signedObservable`, `observableOfInvolution`,
   projectivity (`isProjectiveObservable_ofInvolution`), sum-of-squares CHSH inequality
   (`chsh_sos_nonneg`, `re_trace_chsh_op_le`), and single-qubit `CStarMatrix` Pauli operators
   `pauliZMat`, `pauliXMat`, `pauliZObs`, `pauliXObs`.
3. **CHSH game (`chshGame`)**: classical bound `3 / 4` (`chsh_classicalBound`), Bell-operator
   bridge `gameScore_chsh_eq_trace_bellOperator`, Tsirelson's bound `1 / 2 + Real.sqrt 2 / 4`
   (`chsh_tsirelson_bound`), shifted-scale bounds (`chshBellOperator_classical_le`,
   `chshBellOperator_tsirelson_le`, `chshBellOperator_opt_epr`), optimal strategy on `eprState`
   and `maximallyMixed` (`chsh_opt_score_epr`, `chsh_opt_score_maximallyMixed`), quantum bound
   (`chsh_quantumBound`), and 2-qubit depolarized score `(Real.sqrt 2 / 4) * η ^ 2 + 1 / 2`
   (`chsh_depolarized_score`).

## Source correspondence

- `main.tex` (`arXiv:2505.13537v1`, Secs. II.D.1, IV.A, V.A):
  - CHSH Game definition (Definition II.26), General CHSH Strategy & Score (Definition II.27),
    CHSH Optimal Scores (Theorem II.2), and CHSH Optimal Quantum Strategy (Theorem II.3,
    lines 366–401).
  - 2-qubit depolarized CHSH score (Sec. V.A, Table 1).
-/

public section

namespace Papers.arxiv_2505_13537

open scoped CStarAlgebra ComplexOrder Kronecker MatrixOrder
open QuantumInformation

/-! ### Matrix and Kronecker helpers -/

section Helpers

/-- Left subtraction distributivity of `kron`. -/
theorem kron_sub_left {m₁ m₂ : Type*} (A₁ A₂ : CStarMatrix m₁ m₁ ℂ)
    (B : CStarMatrix m₂ m₂ ℂ) : kron (A₁ - A₂) B = kron A₁ B - kron A₂ B := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp [sub_mul]

/-- Right subtraction distributivity of `kron`. -/
theorem kron_sub_right {m₁ m₂ : Type*} (A : CStarMatrix m₁ m₁ ℂ)
    (B₁ B₂ : CStarMatrix m₂ m₂ ℂ) : kron A (B₁ - B₂) = kron A B₁ - kron A B₂ := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp [mul_sub]

/-- Every positive `CStarMatrix` is self-adjoint (`star A = A`). -/
theorem star_of_nonneg {m : Type*} [Fintype m] {A : CStarMatrix m m ℂ} (hA : 0 ≤ A) :
    star A = A := by
  obtain ⟨R, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA
  rw [star_mul, star_star]

/-- Scaling a positive `CStarMatrix` by a nonnegative real scalar preserves positivity. -/
theorem ofReal_smul_nonneg {m : Type*} [Fintype m] {c : ℝ} (hc : 0 ≤ c)
    {A : CStarMatrix m m ℂ} (hA : 0 ≤ A) : 0 ≤ (c : ℂ) • A := by
  obtain ⟨R, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA
  let s : ℂ := ((Real.sqrt c : ℝ) : ℂ)
  have hs_star : star s = s := by rw [Complex.star_def, Complex.conj_ofReal]
  have hs_sq : s * s = (c : ℂ) := by
    dsimp only [s]; rw [← Complex.ofReal_mul, Real.mul_self_sqrt hc]
  have hprod : star (s • R) * (s • R) = (c : ℂ) • (star R * R) := by
    rw [star_smul, hs_star, smul_mul_assoc, mul_smul_comm, smul_smul, hs_sq]
  exact hprod ▸ star_mul_self_nonneg (s • R)

/-- Real part of the trace of a real-rescaled matrix `(c : ℂ) • A`. -/
theorem ofReal_trace_mul_re {m : Type*} [Fintype m] (c : ℝ)
    (A : CStarMatrix m m ℂ) :
    (CStarMatrix.trace ((c : ℂ) • A)).re = c * (CStarMatrix.trace A).re := by
  rw [CStarMatrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]

/-- If `0 ≤ (c : ℂ) • 1 - A` in `CStarMatrix`, then `Re Tr(ρ * A) ≤ c` for any density
matrix `ρ`. -/
theorem re_trace_mul_le_ofReal {m : Type*} [Fintype m] [DecidableEq m]
    {ρ A : CStarMatrix m m ℂ} (hρ : CStarMatrix.IsDensityMatrix ρ)
    {c : ℝ} (hle : 0 ≤ (c : ℂ) • (1 : CStarMatrix m m ℂ) - A) :
    (CStarMatrix.trace (ρ * A)).re ≤ c := by
  have hnn := CStarMatrix.trace_mul_nonneg hρ.nonneg hle
  have hre : 0 ≤ (CStarMatrix.trace (ρ * ((c : ℂ) • (1 : CStarMatrix m m ℂ) - A))).re :=
    (Complex.nonneg_iff.mp hnn).1
  rw [mul_sub, CStarMatrix.trace_sub, mul_smul_comm, mul_one, Complex.sub_re,
    ofReal_trace_mul_re, hρ.trace_eq_one, Complex.one_re, mul_one] at hre
  linarith

end Helpers

/-! ### Signed POVM observables, Pauli bridge, and CHSH SOS -/

section SignedObservables

/-- The signed `±1` Hermitian operator `M 0 - M 1` associated with a binary POVM `M`. -/
@[expose] def signedObservable {d : ℕ} (M : QuantumObservable (Fin d) (Fin 2)) :
    CStarMatrix (Fin d) (Fin d) ℂ :=
  M 0 - M 1

/-- Definitional unfolding of `signedObservable`. -/
theorem signedObservable_def {d : ℕ} (M : QuantumObservable (Fin d) (Fin 2)) :
    signedObservable M = M 0 - M 1 := by rfl

/-- `signedObservable M` is self-adjoint (`star (signedObservable M) = signedObservable M`). -/
@[simp] theorem star_signedObservable {d : ℕ} (M : QuantumObservable (Fin d) (Fin 2)) :
    star (signedObservable M) = signedObservable M := by
  rw [signedObservable_def, star_sub, star_of_nonneg (M.nonneg 0), star_of_nonneg (M.nonneg 1)]

/-- For any binary POVM `M`, `(signedObservable M)² ≤ 1`, i.e.,
`0 ≤ 1 - signedObservable M * signedObservable M`. -/
theorem one_sub_signedObservable_sq_nonneg {d : ℕ} (M : QuantumObservable (Fin d) (Fin 2)) :
    0 ≤ 1 - signedObservable M * signedObservable M := by
  let E := M 0
  let F := M 1
  have hsum : E + F = 1 := by
    have h := M.sum_eq_one
    rwa [Fin.sum_univ_two] at h
  have hEstar : star E = E := star_of_nonneg (M.nonneg 0)
  have hFstar : star F = F := star_of_nonneg (M.nonneg 1)
  obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (M.nonneg 0)
  obtain ⟨S, hS⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (M.nonneg 1)
  have hEFE : 0 ≤ E * F * E := by
    have h : E * F * E = star (S * E) * (S * E) := by
      rw [star_mul, hEstar, ← mul_assoc, mul_assoc E (star S) S, ← hS]
    exact h ▸ star_mul_self_nonneg (S * E)
  have hFEF : 0 ≤ F * E * F := by
    have h : F * E * F = star (R * F) * (R * F) := by
      rw [star_mul, hFstar, ← mul_assoc, mul_assoc F (star R) R, ← hR]
    exact h ▸ star_mul_self_nonneg (R * F)
  have hF_eq : F = 1 - E := eq_sub_of_add_eq' hsum
  have hcomm : F * E = E * F := by
    rw [hF_eq, sub_mul, mul_sub, one_mul, mul_one]
  have hEF_eq : E * F * E + F * E * F = E * F := by
    calc E * F * E + F * E * F
        = E * (E * F) + F * (E * F) := by rw [mul_assoc F E F, mul_assoc E F E, hcomm]
      _ = (E + F) * (E * F) := by rw [add_mul]
      _ = E * F := by rw [hsum, one_mul]
  have hEF_nn : 0 ≤ E * F := hEF_eq ▸ add_nonneg hEFE hFEF
  have hsq : 1 - signedObservable M * signedObservable M =
      E * F + E * F + (E * F + E * F) := by
    have h1 : (E + F) * (E + F) = 1 := by rw [hsum, one_mul]
    rw [signedObservable_def]
    calc 1 - (E - F) * (E - F)
        = (E + F) * (E + F) - (E - F) * (E - F) := by rw [h1]
      _ = (E * E + E * F + (F * E + F * F)) - (E * E - E * F - (F * E - F * F)) := by
          simp only [mul_add, add_mul, mul_sub, sub_mul]; abel
      _ = E * F + F * E + (E * F + F * E) := by abel
      _ = E * F + E * F + (E * F + E * F) := by rw [hcomm]
  rw [hsq]
  exact add_nonneg (add_nonneg hEF_nn hEF_nn) (add_nonneg hEF_nn hEF_nn)

/-- Lifting `0 ≤ 1 - A * A` to the left tensor factor `kron A 1`. -/
theorem one_sub_kron_left_sq_nonneg {dA dB : ℕ} {A : CStarMatrix (Fin dA) (Fin dA) ℂ}
    (hA : 0 ≤ 1 - A * A) :
    0 ≤ (1 : CStarMatrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) - kron A 1 * kron A 1 := by
  have h : (1 : CStarMatrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) - kron A 1 * kron A 1 =
      kron (1 - A * A) 1 := by
    rw [kron_mul_kron, mul_one, ← kron_one_one, kron_sub_left]
  exact h ▸ kron_nonneg hA zero_le_one

/-- Lifting `0 ≤ 1 - B * B` to the right tensor factor `kron 1 B`. -/
theorem one_sub_kron_right_sq_nonneg {dA dB : ℕ} {B : CStarMatrix (Fin dB) (Fin dB) ℂ}
    (hB : 0 ≤ 1 - B * B) :
    0 ≤ (1 : CStarMatrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) - kron 1 B * kron 1 B := by
  have h : (1 : CStarMatrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) - kron 1 B * kron 1 B =
      kron 1 (1 - B * B) := by
    rw [kron_mul_kron, mul_one, ← kron_one_one, kron_sub_right]
  exact h ▸ kron_nonneg zero_le_one hB

/-- Sum-of-squares operator inequality for CHSH:
`√2 (X₀ Y₀ + X₀ Y₁ + X₁ Y₀ - X₁ Y₁) ≤ 4 · 1` for commuting self-adjoint contractions. -/
theorem chsh_sos_nonneg {m : Type*} [Fintype m] [DecidableEq m]
    {X₀ X₁ Y₀ Y₁ : CStarMatrix m m ℂ}
    (hX₀ : star X₀ = X₀) (hX₁ : star X₁ = X₁) (hY₀ : star Y₀ = Y₀) (hY₁ : star Y₁ = Y₁)
    (hc₀₀ : X₀ * Y₀ = Y₀ * X₀) (hc₀₁ : X₀ * Y₁ = Y₁ * X₀)
    (hc₁₀ : X₁ * Y₀ = Y₀ * X₁) (hc₁₁ : X₁ * Y₁ = Y₁ * X₁)
    (hbX₀ : 0 ≤ 1 - X₀ * X₀) (hbX₁ : 0 ≤ 1 - X₁ * X₁)
    (hbY₀ : 0 ≤ 1 - Y₀ * Y₀) (hbY₁ : 0 ≤ 1 - Y₁ * Y₁) :
    0 ≤ (4 : ℂ) • (1 : CStarMatrix m m ℂ) -
      (Real.sqrt 2 : ℂ) • (X₀ * Y₀ + X₀ * Y₁ + X₁ * Y₀ - X₁ * Y₁) := by
  let c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  have hc_star : star c = c := by rw [Complex.star_def, Complex.conj_ofReal]
  have hc_val : c = (Real.sqrt 2 : ℂ)⁻¹ := Complex.ofReal_inv (Real.sqrt 2)
  have hc_sq : c * c = (1 / 2 : ℂ) := by
    have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      exact_mod_cast Real.mul_self_sqrt (by norm_num)
    rw [hc_val, ← mul_inv, h2, one_div]
  have h2c : (2 : ℂ) * c = (Real.sqrt 2 : ℂ) := by
    have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num)).ne'
    have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      exact_mod_cast Real.mul_self_sqrt (by norm_num)
    rw [hc_val, ← h2, mul_assoc, mul_inv_cancel₀ hne, mul_one]
  let Z₀ := X₀ - c • (Y₀ + Y₁)
  let Z₁ := X₁ - c • (Y₀ - Y₁)
  have hZ₀_star : star Z₀ = Z₀ := by
    simp only [Z₀, star_sub, star_smul, star_add, hX₀, hY₀, hY₁, hc_star]
  have hZ₁_star : star Z₁ = Z₁ := by
    simp only [Z₁, star_sub, star_smul, hX₁, hY₀, hY₁, hc_star]
  have hZ₀_sq : Z₀ * Z₀ = X₀ * X₀ - (Real.sqrt 2 : ℂ) • (X₀ * Y₀ + X₀ * Y₁) +
      (1 / 2 : ℂ) • (Y₀ * Y₀ + Y₀ * Y₁ + Y₁ * Y₀ + Y₁ * Y₁) := by
    have hXY : X₀ * (Y₀ + Y₁) + (Y₀ + Y₁) * X₀ = (2 : ℂ) • (X₀ * Y₀ + X₀ * Y₁) := by
      rw [mul_add, add_mul, ← hc₀₀, ← hc₀₁, two_smul ℂ]
    have hYY : (Y₀ + Y₁) * (Y₀ + Y₁) = Y₀ * Y₀ + Y₀ * Y₁ + Y₁ * Y₀ + Y₁ * Y₁ := by
      rw [add_mul, mul_add, mul_add]; abel
    dsimp only [Z₀]
    rw [sub_mul, mul_sub, mul_sub, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
      smul_smul, hc_sq, hYY]
    have hsm : c • (X₀ * (Y₀ + Y₁)) + c • ((Y₀ + Y₁) * X₀) =
        (Real.sqrt 2 : ℂ) • (X₀ * Y₀ + X₀ * Y₁) := by
      rw [← smul_add, hXY, smul_smul, mul_comm c 2, h2c]
    rw [← hsm]; abel
  have hZ₁_sq : Z₁ * Z₁ = X₁ * X₁ - (Real.sqrt 2 : ℂ) • (X₁ * Y₀ - X₁ * Y₁) +
      (1 / 2 : ℂ) • (Y₀ * Y₀ - Y₀ * Y₁ - Y₁ * Y₀ + Y₁ * Y₁) := by
    have hXY : X₁ * (Y₀ - Y₁) + (Y₀ - Y₁) * X₁ = (2 : ℂ) • (X₁ * Y₀ - X₁ * Y₁) := by
      rw [mul_sub, sub_mul, ← hc₁₀, ← hc₁₁, two_smul ℂ]
    have hYY : (Y₀ - Y₁) * (Y₀ - Y₁) = Y₀ * Y₀ - Y₀ * Y₁ - Y₁ * Y₀ + Y₁ * Y₁ := by
      rw [sub_mul, mul_sub, mul_sub]; abel
    dsimp only [Z₁]
    rw [sub_mul, mul_sub, mul_sub, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
      smul_smul, hc_sq, hYY]
    have hsm : c • (X₁ * (Y₀ - Y₁)) + c • ((Y₀ - Y₁) * X₁) =
        (Real.sqrt 2 : ℂ) • (X₁ * Y₀ - X₁ * Y₁) := by
      rw [← smul_add, hXY, smul_smul, mul_comm c 2, h2c]
    rw [← hsm]; abel
  have hid : (4 : ℂ) • (1 : CStarMatrix m m ℂ) -
      (Real.sqrt 2 : ℂ) • (X₀ * Y₀ + X₀ * Y₁ + X₁ * Y₀ - X₁ * Y₁) =
      Z₀ * Z₀ + Z₁ * Z₁ + (1 - X₀ * X₀) + (1 - X₁ * X₁) + (1 - Y₀ * Y₀) + (1 - Y₁ * Y₁) := by
    have hY : (1 / 2 : ℂ) • (Y₀ * Y₀ + Y₀ * Y₁ + Y₁ * Y₀ + Y₁ * Y₁) +
        (1 / 2 : ℂ) • (Y₀ * Y₀ - Y₀ * Y₁ - Y₁ * Y₀ + Y₁ * Y₁) = Y₀ * Y₀ + Y₁ * Y₁ := by
      rw [← smul_add, show (Y₀ * Y₀ + Y₀ * Y₁ + Y₁ * Y₀ + Y₁ * Y₁) +
          (Y₀ * Y₀ - Y₀ * Y₁ - Y₁ * Y₀ + Y₁ * Y₁) = (2 : ℂ) • (Y₀ * Y₀ + Y₁ * Y₁) by
        rw [two_smul ℂ]; abel, smul_smul]; norm_num
    have h4 : (4 : ℂ) • (1 : CStarMatrix m m ℂ) = 1 + 1 + 1 + 1 := by
      rw [show (4 : ℂ) = 1 + 1 + 1 + 1 by norm_num, add_smul, add_smul, add_smul, one_smul]
    have hsub : (Real.sqrt 2 : ℂ) • (X₀ * Y₀ + X₀ * Y₁) +
        (Real.sqrt 2 : ℂ) • (X₁ * Y₀ - X₁ * Y₁) =
        (Real.sqrt 2 : ℂ) • (X₀ * Y₀ + X₀ * Y₁ + X₁ * Y₀ - X₁ * Y₁) := by
      rw [← smul_add]; congr 1; abel
    have hfull : Z₀ * Z₀ + Z₁ * Z₁ = X₀ * X₀ + X₁ * X₁ -
        (Real.sqrt 2 : ℂ) • (X₀ * Y₀ + X₀ * Y₁ + X₁ * Y₀ - X₁ * Y₁) + (Y₀ * Y₀ + Y₁ * Y₁) := by
      rw [hZ₀_sq, hZ₁_sq, ← hY, ← hsub]; abel
    rw [h4, hfull]; abel
  rw [hid]
  have hnn₀ : 0 ≤ Z₀ * Z₀ := by nth_rw 1 [← hZ₀_star]; exact star_mul_self_nonneg Z₀
  have hnn₁ : 0 ≤ Z₁ * Z₁ := by nth_rw 1 [← hZ₁_star]; exact star_mul_self_nonneg Z₁
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg hnn₀ hnn₁) hbX₀) hbX₁) hbY₀)
    hbY₁

/-- Trace upper bound `Re Tr(ρ * (X₀ Y₀ + X₀ Y₁ + X₁ Y₀ - X₁ Y₁)) ≤ 2 √2` for commuting
self-adjoint contractions `X₀, X₁, Y₀, Y₁` and any density matrix `ρ`. -/
theorem re_trace_chsh_op_le {m : Type*} [Fintype m] [DecidableEq m]
    {ρ X₀ X₁ Y₀ Y₁ : CStarMatrix m m ℂ} (hρ : CStarMatrix.IsDensityMatrix ρ)
    (hX₀ : star X₀ = X₀) (hX₁ : star X₁ = X₁) (hY₀ : star Y₀ = Y₀) (hY₁ : star Y₁ = Y₁)
    (hc₀₀ : X₀ * Y₀ = Y₀ * X₀) (hc₀₁ : X₀ * Y₁ = Y₁ * X₀)
    (hc₁₀ : X₁ * Y₀ = Y₀ * X₁) (hc₁₁ : X₁ * Y₁ = Y₁ * X₁)
    (hbX₀ : 0 ≤ 1 - X₀ * X₀) (hbX₁ : 0 ≤ 1 - X₁ * X₁)
    (hbY₀ : 0 ≤ 1 - Y₀ * Y₀) (hbY₁ : 0 ≤ 1 - Y₁ * Y₁) :
    (CStarMatrix.trace (ρ * (X₀ * Y₀ + X₀ * Y₁ + X₁ * Y₀ - X₁ * Y₁))).re ≤ 2 * Real.sqrt 2 := by
  have hle := re_trace_mul_le_ofReal hρ
    (chsh_sos_nonneg hX₀ hX₁ hY₀ hY₁ hc₀₀ hc₀₁ hc₁₀ hc₁₁ hbX₀ hbX₁ hbY₀ hbY₁)
  rw [mul_smul_comm, ofReal_trace_mul_re] at hle
  norm_num at hle
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  nlinarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num)]

private lemma half_add_sq {d : ℕ} {U : CStarMatrix (Fin d) (Fin d) ℂ} (hsq : U * U = 1) :
    ((1 / 2 : ℂ) • (1 + U)) * ((1 / 2 : ℂ) • (1 + U)) = (1 / 2 : ℂ) • (1 + U) := by
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, add_mul, mul_add, mul_add,
    one_mul, one_mul, mul_one, hsq]
  have h2 : (1 + U + (U + 1) : CStarMatrix (Fin d) (Fin d) ℂ) = (2 : ℂ) • (1 + U) := by
    rw [two_smul ℂ]; abel
  rw [h2, smul_smul]; norm_num

private lemma half_sub_sq {d : ℕ} {U : CStarMatrix (Fin d) (Fin d) ℂ} (hsq : U * U = 1) :
    ((1 / 2 : ℂ) • (1 - U)) * ((1 / 2 : ℂ) • (1 - U)) = (1 / 2 : ℂ) • (1 - U) := by
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, sub_mul, mul_sub, mul_sub,
    one_mul, one_mul, mul_one, hsq]
  have h2 : (1 - U - (U - 1) : CStarMatrix (Fin d) (Fin d) ℂ) = (2 : ℂ) • (1 - U) := by
    rw [two_smul ℂ]; abel
  rw [h2, smul_smul]; norm_num

/-- Lift any self-adjoint unitary involution `U` (`star U = U`, `U * U = 1`) to a binary
projective `QuantumObservable`. -/
@[expose] noncomputable def observableOfInvolution {d : ℕ} (U : CStarMatrix (Fin d) (Fin d) ℂ)
    (hstar : star U = U) (hsq : U * U = 1) : QuantumObservable (Fin d) (Fin 2) :=
  QuantumObservable.mk
    (fun a ↦ if a = 0 then (1 / 2 : ℂ) • (1 + U) else (1 / 2 : ℂ) • (1 - U))
    (fun a ↦ by
      have hstar2 : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by norm_num
      have hs0 : star ((1 / 2 : ℂ) • (1 + U)) = (1 / 2 : ℂ) • (1 + U) := by
        rw [star_smul, hstar2, star_add, star_one, hstar]
      have hs1 : star ((1 / 2 : ℂ) • (1 - U)) = (1 / 2 : ℂ) • (1 - U) := by
        rw [star_smul, hstar2, star_sub, star_one, hstar]
      fin_cases a
      · have h := star_mul_self_nonneg ((1 / 2 : ℂ) • (1 + U))
        rw [hs0, half_add_sq hsq] at h; simpa using h
      · have h := star_mul_self_nonneg ((1 / 2 : ℂ) • (1 - U))
        rw [hs1, half_sub_sq hsq] at h; simpa using h)
    (by
      rw [Fin.sum_univ_two]
      simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, ← smul_add]
      have h : (1 + U + (1 - U) : CStarMatrix (Fin d) (Fin d) ℂ) = (2 : ℂ) • 1 := by
        rw [two_smul ℂ]; abel
      rw [h, smul_smul]; norm_num)

/-- Pointwise evaluation of `observableOfInvolution`. -/
@[simp] theorem observableOfInvolution_apply {d : ℕ} (U : CStarMatrix (Fin d) (Fin d) ℂ)
    (hstar : star U = U) (hsq : U * U = 1) (a : Fin 2) :
    observableOfInvolution U hstar hsq a =
      if a = 0 then (1 / 2 : ℂ) • (1 + U) else (1 / 2 : ℂ) • (1 - U) := by rfl

/-- The signed observable of `observableOfInvolution U` recovers `U`. -/
@[simp] theorem signedObservable_ofInvolution {d : ℕ} (U : CStarMatrix (Fin d) (Fin d) ℂ)
    (hstar : star U = U) (hsq : U * U = 1) :
    signedObservable (observableOfInvolution U hstar hsq) = U := by
  rw [signedObservable_def, observableOfInvolution_apply, observableOfInvolution_apply]
  simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, ← smul_sub]
  have h : (1 + U - (1 - U) : CStarMatrix (Fin d) (Fin d) ℂ) = (2 : ℂ) • U := by
    rw [two_smul ℂ]; abel
  rw [h, smul_smul]; norm_num

/-- `observableOfInvolution U` is a projective measurement. -/
theorem isProjectiveObservable_ofInvolution {d : ℕ} (U : CStarMatrix (Fin d) (Fin d) ℂ)
    (hstar : star U = U) (hsq : U * U = 1) :
    IsProjectiveObservable (observableOfInvolution U hstar hsq) := by
  have h0 : observableOfInvolution U hstar hsq 0 = (1 / 2 : ℂ) • (1 + U) := rfl
  have h1 : observableOfInvolution U hstar hsq 1 = (1 / 2 : ℂ) • (1 - U) := rfl
  rw [isProjectiveObservable_iff]
  refine ⟨fun x ↦ ?_, fun x y hxy ↦ ?_⟩ <;> fin_cases x
  · change observableOfInvolution U hstar hsq 0 * observableOfInvolution U hstar hsq 0 =
      observableOfInvolution U hstar hsq 0
    rw [h0, half_add_sq hsq]
  · change observableOfInvolution U hstar hsq 1 * observableOfInvolution U hstar hsq 1 =
      observableOfInvolution U hstar hsq 1
    rw [h1, half_sub_sq hsq]
  · fin_cases y
    · exact absurd rfl hxy
    · change observableOfInvolution U hstar hsq 0 * observableOfInvolution U hstar hsq 1 = 0
      rw [h0, h1, smul_mul_assoc, mul_smul_comm, smul_smul, add_mul, mul_sub, mul_sub,
        one_mul, one_mul, mul_one, hsq,
        show (1 - U + (U - 1) : CStarMatrix (Fin d) (Fin d) ℂ) = 0 by abel, smul_zero]
  · fin_cases y
    · change observableOfInvolution U hstar hsq 1 * observableOfInvolution U hstar hsq 0 = 0
      rw [h1, h0, smul_mul_assoc, mul_smul_comm, smul_smul, sub_mul, mul_add, mul_add,
        one_mul, one_mul, mul_one, hsq,
        show (1 + U - (U + 1) : CStarMatrix (Fin d) (Fin d) ℂ) = 0 by abel, smul_zero]
    · exact absurd rfl hxy

/-- Single-qubit Pauli-$Z$ matrix lifted from `QuantumInformation.pauliZMat` to
`CStarMatrix (Fin 2) (Fin 2) ℂ`. -/
def pauliZMat : CStarMatrix (Fin 2) (Fin 2) ℂ :=
  CStarMatrix.ofMatrix (QuantumInformation.pauliZMat.map Complex.ofReal)

/-- Single-qubit Pauli-$X$ matrix lifted from `QuantumInformation.pauliXMat` to
`CStarMatrix (Fin 2) (Fin 2) ℂ`. -/
def pauliXMat : CStarMatrix (Fin 2) (Fin 2) ℂ :=
  CStarMatrix.ofMatrix (QuantumInformation.pauliXMat.map Complex.ofReal)

/-- Entrywise evaluation of `pauliZMat`. -/
@[simp] theorem pauliZMat_apply (i j : Fin 2) :
    pauliZMat i j = (QuantumInformation.pauliZMat i j : ℂ) := by rfl

/-- Entrywise evaluation of `pauliXMat`. -/
@[simp] theorem pauliXMat_apply (i j : Fin 2) :
    pauliXMat i j = (QuantumInformation.pauliXMat i j : ℂ) := by rfl

/-- `pauliZMat` is self-adjoint. -/
@[simp] theorem star_pauliZMat : star pauliZMat = pauliZMat := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [CStarMatrix.star_apply]

/-- `pauliXMat` is self-adjoint. -/
@[simp] theorem star_pauliXMat : star pauliXMat = pauliXMat := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [CStarMatrix.star_apply]

/-- `pauliZMat` squares to the identity `1`. -/
@[simp] theorem pauliZMat_mul_self : pauliZMat * pauliZMat = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [CStarMatrix.mul_apply, Fin.sum_univ_two]

/-- `pauliXMat` squares to the identity `1`. -/
@[simp] theorem pauliXMat_mul_self : pauliXMat * pauliXMat = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [CStarMatrix.mul_apply, Fin.sum_univ_two]

/-- `pauliZMat` and `pauliXMat` anticommute. -/
@[simp] theorem pauliZMat_mul_pauliXMat_add :
    pauliZMat * pauliXMat + pauliXMat * pauliZMat = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [CStarMatrix.mul_apply, Fin.sum_univ_two]

/-- `pauliZMat` is traceless. -/
@[simp] theorem trace_pauliZMat : CStarMatrix.trace pauliZMat = 0 := by
  simp [CStarMatrix.trace_def, Matrix.trace, Fin.sum_univ_two]

/-- `pauliXMat` is traceless. -/
@[simp] theorem trace_pauliXMat : CStarMatrix.trace pauliXMat = 0 := by
  simp [CStarMatrix.trace_def, Matrix.trace, Fin.sum_univ_two]

/-- Projective Pauli-$Z$ `QuantumObservable` lifted from `pauliZMat`. -/
@[expose] noncomputable def pauliZObs : QuantumObservable (Fin 2) (Fin 2) :=
  observableOfInvolution pauliZMat star_pauliZMat pauliZMat_mul_self

/-- Projective Pauli-$X$ `QuantumObservable` lifted from `pauliXMat`. -/
@[expose] noncomputable def pauliXObs : QuantumObservable (Fin 2) (Fin 2) :=
  observableOfInvolution pauliXMat star_pauliXMat pauliXMat_mul_self

/-- `pauliZObs` coincides with `QuantumObservable.pauliZ`. -/
theorem pauliZObs_eq : pauliZObs = QuantumObservable.pauliZ := by
  ext a i j; fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [pauliZObs] <;> norm_num

/-- `pauliXObs` coincides with `QuantumObservable.pauliX`. -/
theorem pauliXObs_eq : pauliXObs = QuantumObservable.pauliX := by
  ext a i j; fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [pauliXObs]

end SignedObservables

/-! ### The CHSH game -/

section CHSH

/-- The CHSH game (`Fin 2` questions and answers, uniform `π = 1 / 4`, win iff
`a + b == x * y`). -/
noncomputable def chshGame : NonLocalGame (Fin 2) (Fin 2) (Fin 2) (Fin 2) where
  pi _ _ := 1 / 4
  pi_nonneg _ _ := by norm_num
  pi_sum := by simp; norm_num
  win x y a b := a + b == x * y

/-- Question probability of `chshGame` is uniform `1 / 4`. -/
@[simp, grind =] theorem chshGame_pi (x y : Fin 2) : chshGame.pi x y = 1 / 4 := by rfl

/-- Winning predicate of `chshGame` is `a + b == x * y`. -/
@[simp, grind =] theorem chshGame_win (x y a b : Fin 2) :
    chshGame.win x y a b = (a + b == x * y) := by rfl

/-- Any four Boolean deterministic responses satisfy at most `3` of the `4` CHSH congruence
equations `a_x + b_y = x * y + c` over `Fin 2`. -/
theorem chsh_det_count_le (a0 a1 b0 b1 c : Fin 2) :
    (if a0 + b0 == c then (1 : ℕ) else 0) + (if a0 + b1 == c then 1 else 0) +
      (if a1 + b0 == c then 1 else 0) + (if a1 + b1 == 1 + c then 1 else 0) ≤ 3 := by
  revert a0 a1 b0 b1 c; decide

/-- The classical (LHV) bound of the CHSH game is `3 / 4`. -/
theorem chsh_classicalBound : classicalBound chshGame = 3 / 4 := by
  refine le_antisymm ?_ ?_
  · rw [classicalBound_le_iff]
    intro f g
    rw [detScore_def]
    simp only [chshGame_pi, chshGame_win, Fin.sum_univ_two, Fin.isValue, mul_zero, mul_one]
    have h : (((if f 0 + g 0 == 0 then (1 : ℕ) else 0) + (if f 0 + g 1 == 0 then 1 else 0) +
        (if f 1 + g 0 == 0 then 1 else 0) + (if f 1 + g 1 == 1 then 1 else 0) : ℕ) : ℝ) ≤ 3 := by
      exact_mod_cast (by simpa only [Fin.isValue, add_zero] using
        chsh_det_count_le (f 0) (f 1) (g 0) (g 1) 0)
    simp only [Nat.cast_add, apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero] at h
    have hsplit : ∀ (p : Bool), (if p then (1 / 4 : ℝ) else 0) =
        (if p then (1 : ℝ) else 0) * (1 / 4) := fun p ↦ by cases p <;> simp
    simp only [hsplit]; linarith
  · have hw : detScore chshGame (fun _ ↦ 0) (fun _ ↦ 0) = 3 / 4 := by
      rw [detScore_def]; simp only [chshGame_pi, chshGame_win, Fin.sum_univ_two]; norm_num
    exact hw ▸ detScore_le_classicalBound chshGame _ _

/-- The CHSH Bell operator `S_chsh = A₀ ⊗ B₀ + A₀ ⊗ B₁ + A₁ ⊗ B₀ - A₁ ⊗ B₁`. -/
def chshBellOperator {dA dB : ℕ}
    (M : Fin 2 → QuantumObservable (Fin dA) (Fin 2))
    (N : Fin 2 → QuantumObservable (Fin dB) (Fin 2)) :
    CStarMatrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ :=
  let A₀ := signedObservable (M 0)
  let A₁ := signedObservable (M 1)
  let B₀ := signedObservable (N 0)
  let B₁ := signedObservable (N 1)
  kron A₀ B₀ + kron A₀ B₁ + kron A₁ B₀ - kron A₁ B₁

/-- Definitional unfolding of `chshBellOperator`. -/
theorem chshBellOperator_def {dA dB : ℕ}
    (M : Fin 2 → QuantumObservable (Fin dA) (Fin 2))
    (N : Fin 2 → QuantumObservable (Fin dB) (Fin 2)) :
    chshBellOperator M N =
      kron (signedObservable (M 0)) (signedObservable (N 0)) +
      kron (signedObservable (M 0)) (signedObservable (N 1)) +
      kron (signedObservable (M 1)) (signedObservable (N 0)) -
      kron (signedObservable (M 1)) (signedObservable (N 1)) := by rfl

/-- `chshBellOperator M N` is self-adjoint (Hermitian). -/
theorem isSelfAdjoint_chshBellOperator {dA dB : ℕ}
    (M : Fin 2 → QuantumObservable (Fin dA) (Fin 2))
    (N : Fin 2 → QuantumObservable (Fin dB) (Fin 2)) :
    IsSelfAdjoint (chshBellOperator M N) := by
  rw [isSelfAdjoint_iff, chshBellOperator_def]
  simp only [star_sub, star_add, star_kron, star_signedObservable]

/-- CHSH score of any quantum strategy in terms of `chshBellOperator`. -/
theorem gameScore_chsh_eq_trace_bellOperator {dA dB : ℕ}
    (ρ : CStarMatrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
    (hρ : CStarMatrix.IsDensityMatrix ρ)
    (M : Fin 2 → QuantumObservable (Fin dA) (Fin 2))
    (N : Fin 2 → QuantumObservable (Fin dB) (Fin 2)) :
    gameScore chshGame (quantumCorrelation ρ hρ M N) =
      1 / 2 + (CStarMatrix.trace (ρ * chshBellOperator M N)).re / 8 := by
  let S := ∑ x : Fin 2, ∑ y : Fin 2, ∑ a : Fin 2, ∑ b : Fin 2,
    if a + b == x * y then kron (M x a) (N y b) else 0
  have h1xy (x y : Fin 2) : (1 : CStarMatrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) =
      kron (M x 0 + M x 1) (N y 0 + N y 1) := by
    have hM : M x 0 + M x 1 = 1 := by have h := (M x).sum_eq_one; rwa [Fin.sum_univ_two] at h
    have hN : N y 0 + N y 1 = 1 := by have h := (N y).sum_eq_one; rwa [Fin.sum_univ_two] at h
    rw [hM, hN, kron_one_one]
  have hxy0 (x y : Fin 2) :
      (2 : ℂ) • (kron (M x 0) (N y 0) + kron (M x 1) (N y 1)) =
        1 + kron (signedObservable (M x)) (signedObservable (N y)) := by
    simp only [signedObservable_def, kron_sub_left, kron_sub_right]
    rw [h1xy x y, kron_add_left, kron_add_right, kron_add_right, two_smul ℂ]; abel
  have hxy1 (x y : Fin 2) :
      (2 : ℂ) • (kron (M x 0) (N y 1) + kron (M x 1) (N y 0)) =
        1 - kron (signedObservable (M x)) (signedObservable (N y)) := by
    simp only [signedObservable_def, kron_sub_left, kron_sub_right]
    rw [h1xy x y, kron_add_left, kron_add_right, kron_add_right, two_smul ℂ]; abel
  have hmat : (2 : ℂ) • S = (4 : ℂ) • 1 + chshBellOperator M N := by
    have h4 : (4 : ℂ) • (1 : CStarMatrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) =
        1 + 1 + 1 + 1 := by
      rw [show (4 : ℂ) = 1 + 1 + 1 + 1 by norm_num, add_smul, add_smul, add_smul, one_smul]
    have hxy (x y : Fin 2) : (2 : ℂ) • (∑ a : Fin 2, ∑ b : Fin 2,
        if a + b == x * y then kron (M x a) (N y b) else 0) =
        if x * y = 0 then 1 + kron (signedObservable (M x)) (signedObservable (N y))
        else 1 - kron (signedObservable (M x)) (signedObservable (N y)) := by
      fin_cases x <;> fin_cases y <;>
        [simpa [Fin.sum_univ_two, add_zero, zero_add] using hxy0 0 0;
         simpa [Fin.sum_univ_two, add_zero, zero_add] using hxy0 0 1;
         simpa [Fin.sum_univ_two, add_zero, zero_add] using hxy0 1 0;
         simpa [Fin.sum_univ_two, add_zero, zero_add] using hxy1 1 1]
    have hsum (x : Fin 2) : (2 : ℂ) • (∑ y : Fin 2, ∑ a : Fin 2, ∑ b : Fin 2,
        if a + b == x * y then kron (M x a) (N y b) else 0) =
        ∑ y : Fin 2, if x * y = 0 then 1 + kron (signedObservable (M x)) (signedObservable (N y))
        else 1 - kron (signedObservable (M x)) (signedObservable (N y)) := by
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun y _ ↦ hxy x y
    dsimp only [S]
    rw [Finset.smul_sum]
    simp_rw [hsum, Fin.sum_univ_two, chshBellOperator_def, h4]
    simp only [Fin.isValue, mul_zero, mul_one, ↓reduceIte, one_ne_zero]; abel
  have htr : (2 : ℝ) * (CStarMatrix.trace (ρ * S)).re =
      4 + (CStarMatrix.trace (ρ * chshBellOperator M N)).re := by
    have hc := congrArg (fun Z ↦ (CStarMatrix.trace (ρ * Z)).re) hmat
    rw [mul_smul_comm, CStarMatrix.trace_smul, smul_eq_mul, mul_add, CStarMatrix.trace_add,
      mul_smul_comm, CStarMatrix.trace_smul, smul_eq_mul, mul_one, hρ.trace_eq_one, mul_one] at hc
    simp only [Complex.mul_re, Complex.add_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
      sub_zero] at hc
    exact hc
  have hscore : gameScore chshGame (quantumCorrelation ρ hρ M N) =
      (1 / 4 : ℝ) * (CStarMatrix.trace (ρ * S)).re := by
    rw [gameScore_def]
    simp only [chshGame_pi, quantumCorrelation_prob, ← Finset.mul_sum]
    congr 1
    dsimp only [S]
    simp_rw [Finset.mul_sum, CStarMatrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦
      Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hw : chshGame.win x y a b
    · have hw' : a + b == x * y := hw; simp [hw']
    · have hw' : ¬(a + b == x * y) := hw; simp [hw']
  linarith

/-- **Classical bound on the shifted CHSH scale for LHV correlations**: any local hidden
variable correlation `P` satisfies `8 * (gameScore chshGame P - 1 / 2) ≤ 2`. -/
theorem chsh_shifted_lhv_le {P : Correlation (Fin 2) (Fin 2) (Fin 2) (Fin 2)}
    (hP : IsLHVCorrelation P) : 8 * (gameScore chshGame P - 1 / 2) ≤ 2 := by
  have hle := gameScore_lhv_le_classicalBound chshGame hP
  rw [chsh_classicalBound] at hle
  linarith

/-- **Classical bound on the shifted CHSH scale**: for every separable bipartite state `ρ` and
local binary POVMs `M, N`, `Re Tr(ρ · S_chsh) ≤ 2`. -/
theorem chshBellOperator_classical_le {dA dB : ℕ}
    {ρ : CStarMatrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ}
    (hsep : IsSeparable ρ)
    (M : Fin 2 → QuantumObservable (Fin dA) (Fin 2))
    (N : Fin 2 → QuantumObservable (Fin dB) (Fin 2)) :
    (CStarMatrix.trace (ρ * chshBellOperator M N)).re ≤ 2 := by
  have hρ : CStarMatrix.IsDensityMatrix ρ := hsep.isDensityMatrix
  have hlhv := quantumCorrelation_isSeparable_isLHVCorrelation hsep hρ M N
  have hle := chsh_shifted_lhv_le hlhv
  rw [gameScore_chsh_eq_trace_bellOperator] at hle
  linarith

/-- **Tsirelson's bound on the shifted CHSH scale**: for every bipartite density matrix `ρ` and
local binary POVMs `M, N`, `Re Tr(ρ · S_chsh) ≤ 2 √2`. -/
theorem chshBellOperator_tsirelson_le {dA dB : ℕ}
    {ρ : CStarMatrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ}
    (hρ : CStarMatrix.IsDensityMatrix ρ)
    (M : Fin 2 → QuantumObservable (Fin dA) (Fin 2))
    (N : Fin 2 → QuantumObservable (Fin dB) (Fin 2)) :
    (CStarMatrix.trace (ρ * chshBellOperator M N)).re ≤ 2 * Real.sqrt 2 := by
  let X₀ := kron (signedObservable (M 0)) (1 : CStarMatrix (Fin dB) (Fin dB) ℂ)
  let X₁ := kron (signedObservable (M 1)) (1 : CStarMatrix (Fin dB) (Fin dB) ℂ)
  let Y₀ := kron (1 : CStarMatrix (Fin dA) (Fin dA) ℂ) (signedObservable (N 0))
  let Y₁ := kron (1 : CStarMatrix (Fin dA) (Fin dA) ℂ) (signedObservable (N 1))
  have hS : chshBellOperator M N = X₀ * Y₀ + X₀ * Y₁ + X₁ * Y₀ - X₁ * Y₁ := by
    simp only [chshBellOperator_def, X₀, X₁, Y₀, Y₁, kron_mul_kron, one_mul, mul_one]
  rw [hS]
  exact re_trace_chsh_op_le hρ
    (by simp [X₀]) (by simp [X₁]) (by simp [Y₀]) (by simp [Y₁])
    (by simp [X₀, Y₀]) (by simp [X₀, Y₁]) (by simp [X₁, Y₀]) (by simp [X₁, Y₁])
    (one_sub_kron_left_sq_nonneg (one_sub_signedObservable_sq_nonneg (M 0)))
    (one_sub_kron_left_sq_nonneg (one_sub_signedObservable_sq_nonneg (M 1)))
    (one_sub_kron_right_sq_nonneg (one_sub_signedObservable_sq_nonneg (N 0)))
    (one_sub_kron_right_sq_nonneg (one_sub_signedObservable_sq_nonneg (N 1)))

/-- **Tsirelson's bound for CHSH**: every quantum correlation scores at most `1 / 2 + √2 / 4`. -/
theorem chsh_tsirelson_bound {P : Correlation (Fin 2) (Fin 2) (Fin 2) (Fin 2)}
    (hP : IsQuantumCorrelation P) :
    gameScore chshGame P ≤ 1 / 2 + Real.sqrt 2 / 4 := by
  rcases hP with ⟨dA, dB, ρ, hρ, M, N, rfl⟩
  rw [gameScore_chsh_eq_trace_bellOperator]
  have hle := chshBellOperator_tsirelson_le hρ M N
  linarith

/-- Self-adjointness of `(√2)⁻¹ • (pauliZMat + s • pauliXMat)` for real-star scalars `s`. -/
theorem star_inv_sqrt2_smul_add (s : ℂ) (hs : star s = s) :
    star (((Real.sqrt 2 : ℂ)⁻¹) • (pauliZMat + s • pauliXMat)) =
      ((Real.sqrt 2 : ℂ)⁻¹) • (pauliZMat + s • pauliXMat) := by
  have hsc : star (Real.sqrt 2 : ℂ)⁻¹ = (Real.sqrt 2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal]
  rw [star_smul, hsc, star_add, star_smul, hs, star_pauliZMat, star_pauliXMat]

/-- Involution property `U * U = 1` for `(√2)⁻¹ • (pauliZMat + s • pauliXMat)` when
`s * s = 1`. -/
theorem inv_sqrt2_smul_pm_sq (s : ℂ) (hs : s * s = 1) :
    (((Real.sqrt 2 : ℂ)⁻¹) • (pauliZMat + s • pauliXMat)) *
      (((Real.sqrt 2 : ℂ)⁻¹) • (pauliZMat + s • pauliXMat)) = 1 := by
  have hsq : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
    have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      exact_mod_cast Real.mul_self_sqrt (by norm_num)
    rw [← mul_inv, h2, one_div]
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, hsq, add_mul, mul_add, mul_add,
    pauliZMat_mul_self, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
    smul_smul, hs, one_smul, pauliXMat_mul_self]
  have hsum : (1 + s • (pauliZMat * pauliXMat) + (s • (pauliXMat * pauliZMat) + 1) :
      CStarMatrix (Fin 2) (Fin 2) ℂ) = (2 : ℂ) • 1 := by
    rw [show (1 + s • (pauliZMat * pauliXMat) + (s • (pauliXMat * pauliZMat) + 1) :
        CStarMatrix (Fin 2) (Fin 2) ℂ) = (2 : ℂ) • 1 +
        s • (pauliZMat * pauliXMat + pauliXMat * pauliZMat) by
      rw [smul_add, two_smul ℂ]; abel, pauliZMat_mul_pauliXMat_add, smul_zero, add_zero]
  rw [hsum, smul_smul]; norm_num

/-- Alice's optimal CHSH strategy (`A₀ = Z`, `A₁ = X`). -/
@[expose] noncomputable def chshOptAlice : Fin 2 → QuantumObservable (Fin 2) (Fin 2)
  | 0 => pauliZObs
  | 1 => pauliXObs

/-- Bob's optimal CHSH strategy (`B₀ = (Z + X)/√2`, `B₁ = (Z - X)/√2`). -/
@[expose] noncomputable def chshOptBob : Fin 2 → QuantumObservable (Fin 2) (Fin 2)
  | 0 => observableOfInvolution ((Real.sqrt 2 : ℂ)⁻¹ • (pauliZMat + (1 : ℂ) • pauliXMat))
      (star_inv_sqrt2_smul_add 1 (by simp)) (inv_sqrt2_smul_pm_sq 1 (by simp))
  | 1 => observableOfInvolution ((Real.sqrt 2 : ℂ)⁻¹ • (pauliZMat + (-1 : ℂ) • pauliXMat))
      (star_inv_sqrt2_smul_add (-1) (by simp)) (inv_sqrt2_smul_pm_sq (-1) (by simp))

/-- Expectation value `Tr(eprState * (Z ⊗ Z)) = 1`. -/
theorem trace_eprState_kron_pauliZ_pauliZ :
    CStarMatrix.trace (eprState * kron pauliZMat pauliZMat) = 1 := by
  rw [CStarMatrix.trace_def, Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_two,
    Fin.sum_univ_two]
  simp only [Matrix.diag_apply, CStarMatrix.ofMatrix_symm_apply, CStarMatrix.mul_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two, eprState_apply, kron_apply, pauliZMat_apply]
  norm_num

/-- Expectation value `Tr(eprState * (X ⊗ X)) = 1`. -/
theorem trace_eprState_kron_pauliX_pauliX :
    CStarMatrix.trace (eprState * kron pauliXMat pauliXMat) = 1 := by
  rw [CStarMatrix.trace_def, Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_two,
    Fin.sum_univ_two]
  simp only [Matrix.diag_apply, CStarMatrix.ofMatrix_symm_apply, CStarMatrix.mul_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two, eprState_apply, kron_apply, pauliXMat_apply]
  norm_num

/-- Explicit Pauli decomposition of the optimal CHSH Bell operator
`chshBellOperator chshOptAlice chshOptBob = √2 • (Z ⊗ Z + X ⊗ X)`. -/
theorem chshBellOperator_opt_eq :
    chshBellOperator chshOptAlice chshOptBob =
      (Real.sqrt 2 : ℂ) • (kron pauliZMat pauliZMat + kron pauliXMat pauliXMat) := by
  have hA0 : signedObservable (chshOptAlice 0) = pauliZMat := by
    rw [chshOptAlice, pauliZObs, signedObservable_ofInvolution]
  have hA1 : signedObservable (chshOptAlice 1) = pauliXMat := by
    rw [chshOptAlice, pauliXObs, signedObservable_ofInvolution]
  have hB0 : signedObservable (chshOptBob 0) =
      (Real.sqrt 2 : ℂ)⁻¹ • (pauliZMat + pauliXMat) := by
    rw [chshOptBob, signedObservable_ofInvolution, one_smul]
  have hB1 : signedObservable (chshOptBob 1) =
      (Real.sqrt 2 : ℂ)⁻¹ • (pauliZMat - pauliXMat) := by
    rw [chshOptBob, signedObservable_ofInvolution, neg_one_smul, sub_eq_add_neg]
  have h2inv : (2 : ℂ) * (Real.sqrt 2 : ℂ)⁻¹ = (Real.sqrt 2 : ℂ) := by
    have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num)).ne'
    have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      exact_mod_cast Real.mul_self_sqrt (by norm_num)
    rw [← h2, mul_assoc, mul_inv_cancel₀ hne, mul_one]
  rw [chshBellOperator_def, hA0, hA1, hB0, hB1]
  simp only [kron_smul_right, kron_add_right, kron_sub_right]
  have hc : (Real.sqrt 2 : ℂ)⁻¹ • (kron pauliZMat pauliZMat + kron pauliZMat pauliXMat) +
      (Real.sqrt 2 : ℂ)⁻¹ • (kron pauliZMat pauliZMat - kron pauliZMat pauliXMat) +
      ((Real.sqrt 2 : ℂ)⁻¹ • (kron pauliXMat pauliZMat + kron pauliXMat pauliXMat) -
      (Real.sqrt 2 : ℂ)⁻¹ • (kron pauliXMat pauliZMat - kron pauliXMat pauliXMat)) =
      (Real.sqrt 2 : ℂ) • (kron pauliZMat pauliZMat + kron pauliXMat pauliXMat) := by
    rw [← smul_add, ← smul_sub, ← smul_add, show (kron pauliZMat pauliZMat +
        kron pauliZMat pauliXMat + (kron pauliZMat pauliZMat - kron pauliZMat pauliXMat)) +
        (kron pauliXMat pauliZMat + kron pauliXMat pauliXMat -
        (kron pauliXMat pauliZMat - kron pauliXMat pauliXMat)) =
        (2 : ℂ) • (kron pauliZMat pauliZMat + kron pauliXMat pauliXMat) by
      rw [two_smul ℂ]; abel, smul_smul, mul_comm _ (2 : ℂ), h2inv]
  simpa only [add_sub_assoc] using hc

/-- On `eprState`, the optimal Pauli strategy attains `2 √2` on the shifted CHSH scale. -/
theorem chshBellOperator_opt_epr :
    (CStarMatrix.trace (eprState * chshBellOperator chshOptAlice chshOptBob)).re =
      2 * Real.sqrt 2 := by
  rw [chshBellOperator_opt_eq, mul_smul_comm, mul_add, ofReal_trace_mul_re,
    CStarMatrix.trace_add, Complex.add_re, trace_eprState_kron_pauliZ_pauliZ,
    trace_eprState_kron_pauliX_pauliX]
  norm_num; ring

/-- The optimal CHSH strategy on `eprState` achieves `1 / 2 + Real.sqrt 2 / 4`. -/
theorem chsh_opt_score_epr :
    gameScore chshGame
      (quantumCorrelation eprState isDensityMatrix_eprState chshOptAlice chshOptBob) =
      1 / 2 + Real.sqrt 2 / 4 := by
  rw [gameScore_chsh_eq_trace_bellOperator, chshBellOperator_opt_epr]
  ring

/-- The optimal CHSH strategy on `maximallyMixed (Fin 2 × Fin 2)` scores `1 / 2`. -/
theorem chsh_opt_score_maximallyMixed :
    gameScore chshGame
      (quantumCorrelation (maximallyMixed (Fin 2 × Fin 2))
        (isDensityMatrix_maximallyMixed _) chshOptAlice chshOptBob) = 1 / 2 := by
  rw [gameScore_chsh_eq_trace_bellOperator, chshBellOperator_opt_eq]
  have hmix : CStarMatrix.trace (maximallyMixed (Fin 2 × Fin 2) *
      ((Real.sqrt 2 : ℂ) • (kron pauliZMat pauliZMat + kron pauliXMat pauliXMat))) = 0 := by
    rw [maximallyMixed_def, CStarMatrix.smul_mul, one_mul, CStarMatrix.trace_smul,
      CStarMatrix.trace_smul, CStarMatrix.trace_add, trace_kron, trace_kron,
      trace_pauliZMat, trace_pauliXMat]
    simp
  rw [hmix]; norm_num

/-- The quantum bound of the CHSH game is `1 / 2 + Real.sqrt 2 / 4`. -/
theorem chsh_quantumBound : quantumBound chshGame = 1 / 2 + Real.sqrt 2 / 4 := by
  refine le_antisymm ?_ ?_
  · exact (quantumBound_le_iff chshGame).mpr fun _ hP ↦ chsh_tsirelson_bound hP
  · rw [← chsh_opt_score_epr]
    exact gameScore_le_quantumBound chshGame
      ⟨2, 2, eprState, isDensityMatrix_eprState, chshOptAlice, chshOptBob, rfl⟩

/-- CHSH score under the 2-qubit depolarizing channel with visibility `η ∈ [0, 1]` equals
`(Real.sqrt 2 / 4) * η ^ 2 + 1 / 2`. -/
theorem chsh_depolarized_score {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    let ρ := depolarizing2Qubit η hη0 hη1 eprState
    gameScore chshGame
      (quantumCorrelation ρ
        ((depolarizing2Qubit η hη0 hη1).map_isDensityMatrix isDensityMatrix_eprState)
        chshOptAlice chshOptBob) =
      (Real.sqrt 2 / 4) * η ^ 2 + 1 / 2 := by
  intro ρ
  rw [gameScore_chsh_eq_trace_bellOperator, chshBellOperator_opt_eq]
  have hmix : CStarMatrix.trace (maximallyMixed (Fin 2 × Fin 2) *
      (kron pauliZMat pauliZMat + kron pauliXMat pauliXMat)) = 0 := by
    rw [maximallyMixed_def, CStarMatrix.smul_mul, one_mul, CStarMatrix.trace_smul,
      CStarMatrix.trace_add, trace_kron, trace_kron, trace_pauliZMat, trace_pauliXMat]
    simp
  have hρ_eq : ρ = (η ^ 2 : ℂ) • eprState +
      ((1 - η ^ 2 : ℝ) : ℂ) • maximallyMixed (Fin 2 × Fin 2) :=
    depolarizing2Qubit_apply hη0 hη1 isDensityMatrix_eprState.trace_eq_one
  rw [hρ_eq, CStarMatrix.add_mul, CStarMatrix.smul_mul, CStarMatrix.smul_mul,
    CStarMatrix.trace_add, CStarMatrix.trace_smul, CStarMatrix.trace_smul,
    CStarMatrix.mul_smul (maximallyMixed _), CStarMatrix.trace_smul, hmix, smul_zero, smul_zero,
    add_zero, CStarMatrix.mul_smul eprState, CStarMatrix.trace_smul, mul_add,
    CStarMatrix.trace_add, trace_eprState_kron_pauliZ_pauliZ, trace_eprState_kron_pauliX_pauliX]
  have hre : ((η ^ 2 : ℂ) * ((Real.sqrt 2 : ℂ) * (1 + 1))).re = η ^ 2 * (2 * Real.sqrt 2) := by
    have h : (η ^ 2 : ℂ) * ((Real.sqrt 2 : ℂ) * (1 + 1)) =
        ((η ^ 2 * (2 * Real.sqrt 2) : ℝ) : ℂ) := by push_cast; ring
    rw [h, Complex.ofReal_re]
  simp only [smul_eq_mul]; rw [hre]; ring

end CHSH

end Papers.arxiv_2505_13537
