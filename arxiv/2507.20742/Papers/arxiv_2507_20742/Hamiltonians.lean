module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Yildiz, D. Kayki, E. Gudekli,
   "Continuity Norm Framework for the Evolution of Nonsingular Matrices", arXiv:2507.20742,
   https://arxiv.org/abs/2507.20742v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: L. Yıldız, D. Kaykı, and E. Güdekli,
"Continuity Norm Framework for the Evolution of Nonsingular Matrices", arXiv:2507.20742 (v1),
https://arxiv.org/abs/2507.20742v1.
Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical definitions, theorems, and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_20742.Defs

/-!
# Continuity Norm Framework: Two-Level Quantum Hamiltonians and Pauli Matrices

This module formalizes the Pauli matrices and driven/level-crossing two-level Hamiltonians from
Section 1.6 and Section 4.3 of `arXiv:2507.20742v1`
(*Continuity Norm Framework for the Evolution of Nonsingular Matrices*,
L. Yıldız, D. Kaykı, and E. Güdekli):

1. **Pauli matrices (`Papers.arxiv_2507_20742.pauliX`, `Papers.arxiv_2507_20742.pauliZ`)**:
   Hermiticity, involution, anticommutation, traces, and determinants.
2. **Driven two-level Hamiltonians (`Papers.arxiv_2507_20742.drivenTwoLevelHam`,
   `Papers.arxiv_2507_20742.drivenTwoLevelReal`, Section 1.6 & Section 4.1)**:
   $\hat{H}(t) = \Delta(t)\sigma_x + \epsilon(t)\sigma_z$, Hermiticity, tracelessness, and
   determinant $-\epsilon^2 - \Delta^2$.
3. **Level-crossing Hamiltonians (`Papers.arxiv_2507_20742.levelCrossingHam`,
   `Papers.arxiv_2507_20742.levelCrossingReal`, Section 4.3, Eqs. (22)–(23))**:
   Pauli decomposition, Hermiticity, traces, determinants $E_1(t) E_2(t) - \Delta^2$, and strict
   positivity of `continuityFunctional` at transverse level crossings.

## Main declarations

* `Papers.arxiv_2507_20742.pauliX`, `Papers.arxiv_2507_20742.pauliZ`
* `Papers.arxiv_2507_20742.drivenTwoLevelHam`, `Papers.arxiv_2507_20742.drivenTwoLevelReal`
* `Papers.arxiv_2507_20742.levelCrossingHam`, `Papers.arxiv_2507_20742.levelCrossingReal`
* `Papers.arxiv_2507_20742.continuityFunctional_levelCrossingReal_pos`
-/

@[expose] public section

namespace Papers.arxiv_2507_20742

section TwoLevelHamiltonians

/-- Pauli-X matrix `σ_x = [[0, 1], [1, 0]]` built via `Matrix.of`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

/-- Defining formula for `Papers.arxiv_2507_20742.pauliX`. -/
theorem pauliX_def : pauliX = Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else 1 := rfl

/-- Entrywise evaluation of `Papers.arxiv_2507_20742.pauliX`. -/
@[simp, grind =]
theorem pauliX_apply (i j : Fin 2) :
    pauliX i j = if i = j then 0 else 1 := rfl

/-- Pauli-Z matrix `σ_z = [[1, 0], [0, -1]]` built via `Matrix.of`. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = j then if i = 0 then 1 else -1 else 0

/-- Defining formula for `Papers.arxiv_2507_20742.pauliZ`. -/
theorem pauliZ_def :
    pauliZ = Matrix.of fun i j : Fin 2 ↦ if i = j then if i = 0 then 1 else -1 else 0 := rfl

/-- Entrywise evaluation of `Papers.arxiv_2507_20742.pauliZ`. -/
@[simp, grind =]
theorem pauliZ_apply (i j : Fin 2) :
    pauliZ i j = if i = j then if i = 0 then 1 else -1 else 0 := rfl

/-- `pauliX` is Hermitian. -/
theorem isHermitian_pauliX : pauliX.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- `pauliZ` is Hermitian. -/
theorem isHermitian_pauliZ : pauliZ.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- `σ_x * σ_x = 1`. -/
@[simp]
theorem pauliX_mul_pauliX : pauliX * pauliX = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- `σ_z * σ_z = 1`. -/
@[simp]
theorem pauliZ_mul_pauliZ : pauliZ * pauliZ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- Anticommutation `σ_x * σ_z + σ_z * σ_x = 0`. -/
@[simp]
theorem pauliX_mul_pauliZ_add : pauliX * pauliZ + pauliZ * pauliX = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- `Tr(σ_x) = 0`. -/
@[simp]
theorem trace_pauliX : pauliX.trace = 0 := by
  simp [Matrix.trace]

/-- `Tr(σ_z) = 0`. -/
@[simp]
theorem trace_pauliZ : pauliZ.trace = 0 := by
  simp [Matrix.trace]

/-- `det(σ_x) = -1`. -/
@[simp]
theorem det_pauliX : pauliX.det = -1 := by
  rw [Matrix.det_fin_two]
  simp

/-- `det(σ_z) = -1`. -/
@[simp]
theorem det_pauliZ : pauliZ.det = -1 := by
  rw [Matrix.det_fin_two]
  simp

/-- Driven two-level quantum Hamiltonian `H(t) = Δ(t) σ_x + ε(t) σ_z`. -/
def drivenTwoLevelHam (Δ ε : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Δ : ℂ) • pauliX + (ε : ℂ) • pauliZ

/-- Defining formula for `Papers.arxiv_2507_20742.drivenTwoLevelHam`. -/
theorem drivenTwoLevelHam_def (Δ ε : ℝ) :
    drivenTwoLevelHam Δ ε = (Δ : ℂ) • pauliX + (ε : ℂ) • pauliZ := rfl

/-- Entrywise evaluation of `Papers.arxiv_2507_20742.drivenTwoLevelHam`. -/
@[simp, grind =]
theorem drivenTwoLevelHam_apply (Δ ε : ℝ) (i j : Fin 2) :
    drivenTwoLevelHam Δ ε i j =
      (Δ : ℂ) * pauliX i j + (ε : ℂ) * pauliZ i j := rfl

/-- `drivenTwoLevelHam Δ ε` is Hermitian for all real parameters `Δ, ε : ℝ`. -/
theorem isHermitian_drivenTwoLevelHam (Δ ε : ℝ) : (drivenTwoLevelHam Δ ε).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- `Tr(Δ σ_x + ε σ_z) = 0`. -/
@[simp]
theorem trace_drivenTwoLevelHam (Δ ε : ℝ) : (drivenTwoLevelHam Δ ε).trace = 0 := by
  rw [drivenTwoLevelHam_def, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
    trace_pauliX, trace_pauliZ, smul_zero, smul_zero, add_zero]

/-- `det(Δ σ_x + ε σ_z) = -ε^2 - Δ^2`. -/
theorem det_drivenTwoLevelHam (Δ ε : ℝ) :
    (drivenTwoLevelHam Δ ε).det = -((ε : ℂ) ^ 2 + (Δ : ℂ) ^ 2) := by
  rw [Matrix.det_fin_two]
  simp [Fin.isValue]
  ring

/-- Real matrix counterpart `[[ε, Δ], [Δ, -ε]]` of the driven two-level Hamiltonian. -/
def drivenTwoLevelReal (ε Δ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then if i = 0 then ε else -ε else Δ

/-- Defining formula for `Papers.arxiv_2507_20742.drivenTwoLevelReal`. -/
theorem drivenTwoLevelReal_def (ε Δ : ℝ) :
    drivenTwoLevelReal ε Δ =
      Matrix.of fun i j : Fin 2 ↦ if i = j then if i = 0 then ε else -ε else Δ := rfl

/-- Entrywise evaluation of `Papers.arxiv_2507_20742.drivenTwoLevelReal`. -/
@[simp, grind =]
theorem drivenTwoLevelReal_apply (ε Δ : ℝ) (i j : Fin 2) :
    drivenTwoLevelReal ε Δ i j = if i = j then if i = 0 then ε else -ε else Δ := rfl

/-- `Tr(drivenTwoLevelReal ε Δ) = 0`. -/
@[simp]
theorem trace_drivenTwoLevelReal (ε Δ : ℝ) : (drivenTwoLevelReal ε Δ).trace = 0 := by
  simp [Matrix.trace]

/-- `drivenTwoLevelReal ε Δ` is symmetric. -/
theorem isSymm_drivenTwoLevelReal (ε Δ : ℝ) : (drivenTwoLevelReal ε Δ).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- `det(drivenTwoLevelReal ε Δ) = -ε^2 - Δ^2`. -/
theorem det_drivenTwoLevelReal (ε Δ : ℝ) :
    (drivenTwoLevelReal ε Δ).det = -ε ^ 2 - Δ ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [drivenTwoLevelReal_apply, Fin.isValue, ite_true, one_ne_zero, ite_false,
    zero_ne_one]
  ring

/-- Minimal two-level quantum level-crossing Hamiltonian `H(t) = [[E₁(t), Δ], [Δ, E₂(t)]]`. -/
def levelCrossingHam (E₁ E₂ : ℝ → ℝ) (Δ : ℝ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = j then if i = 0 then (E₁ t : ℂ) else (E₂ t : ℂ) else (Δ : ℂ)

/-- Defining formula for `Papers.arxiv_2507_20742.levelCrossingHam`. -/
theorem levelCrossingHam_def (E₁ E₂ : ℝ → ℝ) (Δ : ℝ) (t : ℝ) :
    levelCrossingHam E₁ E₂ Δ t =
      Matrix.of fun i j : Fin 2 ↦
        if i = j then if i = 0 then (E₁ t : ℂ) else (E₂ t : ℂ) else (Δ : ℂ) := rfl

/-- Entrywise evaluation of `Papers.arxiv_2507_20742.levelCrossingHam`. -/
@[simp, grind =]
theorem levelCrossingHam_apply (E₁ E₂ : ℝ → ℝ) (Δ : ℝ) (t : ℝ) (i j : Fin 2) :
    levelCrossingHam E₁ E₂ Δ t i j =
      if i = j then if i = 0 then (E₁ t : ℂ) else (E₂ t : ℂ) else (Δ : ℂ) := rfl

/-- Pauli decomposition of the level-crossing Hamiltonian:
`levelCrossingHam E₁ E₂ Δ t = ((E₁ t + E₂ t) / 2) • 1 + drivenTwoLevelHam Δ ((E₁ t - E₂ t) / 2)`.
-/
theorem levelCrossingHam_eq_smul_one_add_drivenTwoLevelHam (E₁ E₂ : ℝ → ℝ) (Δ t : ℝ) :
    levelCrossingHam E₁ E₂ Δ t =
      (((E₁ t + E₂ t) / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        drivenTwoLevelHam Δ ((E₁ t - E₂ t) / 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- `levelCrossingHam E₁ E₂ Δ t` is Hermitian for all real `E₁, E₂, Δ, t`. -/
theorem isHermitian_levelCrossingHam (E₁ E₂ : ℝ → ℝ) (Δ t : ℝ) :
    (levelCrossingHam E₁ E₂ Δ t).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- `Tr(levelCrossingHam E₁ E₂ Δ t) = E₁(t) + E₂(t)`. -/
@[simp]
theorem trace_levelCrossingHam (E₁ E₂ : ℝ → ℝ) (Δ t : ℝ) :
    (levelCrossingHam E₁ E₂ Δ t).trace = (E₁ t : ℂ) + (E₂ t : ℂ) := by
  simp [Matrix.trace]

/-- `det(levelCrossingHam E₁ E₂ Δ t) = E₁(t) E₂(t) - Δ^2`. -/
theorem det_levelCrossingHam (E₁ E₂ : ℝ → ℝ) (Δ t : ℝ) :
    (levelCrossingHam E₁ E₂ Δ t).det = (E₁ t : ℂ) * (E₂ t : ℂ) - (Δ : ℂ) ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [levelCrossingHam_apply, Fin.isValue, ite_true, one_ne_zero, ite_false,
    zero_ne_one]
  ring

/-- Real matrix counterpart `[[E₁(t), Δ], [Δ, E₂(t)]]` of the level-crossing Hamiltonian. -/
def levelCrossingReal (E₁ E₂ : ℝ → ℝ) (Δ : ℝ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then if i = 0 then E₁ t else E₂ t else Δ

/-- Defining formula for `Papers.arxiv_2507_20742.levelCrossingReal`. -/
theorem levelCrossingReal_def (E₁ E₂ : ℝ → ℝ) (Δ : ℝ) (t : ℝ) :
    levelCrossingReal E₁ E₂ Δ t =
      Matrix.of fun i j : Fin 2 ↦ if i = j then if i = 0 then E₁ t else E₂ t else Δ := rfl

/-- Entrywise evaluation of `Papers.arxiv_2507_20742.levelCrossingReal`. -/
@[simp, grind =]
theorem levelCrossingReal_apply (E₁ E₂ : ℝ → ℝ) (Δ : ℝ) (t : ℝ) (i j : Fin 2) :
    levelCrossingReal E₁ E₂ Δ t i j =
      if i = j then if i = 0 then E₁ t else E₂ t else Δ := rfl

/-- `Tr(levelCrossingReal E₁ E₂ Δ t) = E₁(t) + E₂(t)`. -/
@[simp]
theorem trace_levelCrossingReal (E₁ E₂ : ℝ → ℝ) (Δ t : ℝ) :
    (levelCrossingReal E₁ E₂ Δ t).trace = E₁ t + E₂ t := by
  simp [Matrix.trace]

/-- `levelCrossingReal E₁ E₂ Δ t` is symmetric. -/
theorem isSymm_levelCrossingReal (E₁ E₂ : ℝ → ℝ) (Δ t : ℝ) :
    (levelCrossingReal E₁ E₂ Δ t).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- `det(levelCrossingReal E₁ E₂ Δ t) = E₁(t) E₂(t) - Δ^2`. -/
theorem det_levelCrossingReal (E₁ E₂ : ℝ → ℝ) (Δ t : ℝ) :
    (levelCrossingReal E₁ E₂ Δ t).det = E₁ t * E₂ t - Δ ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [levelCrossingReal_apply, Fin.isValue, ite_true, one_ne_zero, ite_false,
    zero_ne_one]
  ring

/-- At a simple level crossing `E₁(t) E₂(t) = Δ^2` with `(E₁ E₂)'(t) ≠ 0`, the determinant
vanishes while the continuity functional equals `α * ((E₁ E₂)'(t))^2 > 0`. -/
theorem continuityFunctional_levelCrossingReal_pos (E₁ E₂ : ℝ → ℝ) (Δ : ℝ) {α t : ℝ}
    (hα : 0 < α) (hcross : E₁ t * E₂ t = Δ ^ 2)
    (hd : deriv (fun s ↦ E₁ s * E₂ s) t ≠ 0) :
    0 < continuityFunctional (levelCrossingReal E₁ E₂ Δ) α t := by
  have hfun : (fun s ↦ (levelCrossingReal E₁ E₂ Δ s).det) =
      fun s ↦ E₁ s * E₂ s - Δ ^ 2 :=
    funext (det_levelCrossingReal E₁ E₂ Δ)
  have hderiv : deriv (fun s ↦ (levelCrossingReal E₁ E₂ Δ s).det) t =
      deriv (fun s ↦ E₁ s * E₂ s) t := by
    rw [hfun, deriv_sub_const]
  rw [continuityFunctional_real_eq, det_levelCrossingReal, hcross, sub_self, abs_zero, zero_add,
    hderiv]
  exact mul_pos hα (sq_pos_iff.mpr hd)

end TwoLevelHamiltonians

end Papers.arxiv_2507_20742

end
