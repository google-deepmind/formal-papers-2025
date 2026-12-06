module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hussein Nassar and Andrew Weber, "How periodic surfaces bend without stretching",
arXiv:2511.00223 (v1), https://arxiv.org/abs/2511.00223v1 (DOI: 10.3929/ethz-b-000728788;
Proceedings of the IASS 2024 Symposium). Copyright (c) 2024 by Hussein NASSAR and Andrew WEBER;
published in the Proceedings of the IASS Annual Symposium 2024 with permission; licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Principal-Axis Rotation and Generalized Poisson's Ratio Duality

Symmetric $2 \times 2$ tensor algebra for the strain-curvature duality constraint
$E_{11}\chi_{22} - 2E_{12}\chi_{12} + E_{22}\chi_{11} = 0$, its invariance under orthogonal
basis changes in $O(2)$, explicit diagonalization by an $SO(2)$ rotation into principal strain
axes, generalized Poisson's ratio identities, and the anticlastic/synclastic bending signs for
auxetic and anauxetic effective membrane modes.

## Main declarations

- **Symmetric $2 \times 2$ tensors and duality form**:
  `Papers.arxiv_2511_00223.symm2x2`, `Papers.arxiv_2511_00223.strainCurvatureForm`,
  `Papers.arxiv_2511_00223.strainCurvatureForm_eq_trace_sub`,
  `Papers.arxiv_2511_00223.strainCurvatureForm_eq_trace_mul_adjugate`,
  `Papers.arxiv_2511_00223.strainCurvatureForm_symm`.
- **Orthogonal invariance and $SO(2)$ principal-axis rotation**:
  `Papers.arxiv_2511_00223.rotMat`, `Papers.arxiv_2511_00223.isSymm_conj_transpose`,
  `Papers.arxiv_2511_00223.det_conj_of_orth`,
  `Papers.arxiv_2511_00223.strainCurvatureForm_conj_of_orth`,
  `Papers.arxiv_2511_00223.exists_rotMat_diag`.
- **Poisson's ratios and auxetic/anauxetic bending**:
  `Papers.arxiv_2511_00223.inPlanePoissonRatio`,
  `Papers.arxiv_2511_00223.outOfPlanePoissonRatio`,
  `Papers.arxiv_2511_00223.poissonRatio_duality_of_shearless`,
  `Papers.arxiv_2511_00223.principal_strain_duality`,
  `Papers.arxiv_2511_00223.auxetic_principal_curvatures_nonpos`,
  `Papers.arxiv_2511_00223.auxetic_principal_curvatures_neg`,
  `Papers.arxiv_2511_00223.auxetic_det_curvature_neg`,
  `Papers.arxiv_2511_00223.anauxetic_principal_curvatures_nonneg`,
  `Papers.arxiv_2511_00223.anauxetic_principal_curvatures_pos`,
  `Papers.arxiv_2511_00223.anauxetic_det_curvature_pos_of_aligned`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2511.00223v1`, Section 2 and
Section 3):
- Section 2 (`main.tex` lines 152–164): `Papers.arxiv_2511_00223.inPlanePoissonRatio`,
  `Papers.arxiv_2511_00223.outOfPlanePoissonRatio`,
  `Papers.arxiv_2511_00223.poissonRatio_duality_of_shearless`.
- Section 3, generalized Poisson's ratio identity and auxetic/anauxetic bending
  (`main.tex` lines 206–212): `Papers.arxiv_2511_00223.rotMat`,
  `Papers.arxiv_2511_00223.exists_rotMat_diag`,
  `Papers.arxiv_2511_00223.strainCurvatureForm_conj_of_orth`,
  `Papers.arxiv_2511_00223.principal_strain_duality`,
  `Papers.arxiv_2511_00223.auxetic_principal_curvatures_nonpos`,
  `Papers.arxiv_2511_00223.auxetic_principal_curvatures_neg`,
  `Papers.arxiv_2511_00223.auxetic_det_curvature_neg`,
  `Papers.arxiv_2511_00223.anauxetic_principal_curvatures_nonneg`,
  `Papers.arxiv_2511_00223.anauxetic_principal_curvatures_pos`,
  `Papers.arxiv_2511_00223.anauxetic_det_curvature_pos_of_aligned`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_00223

open Matrix

noncomputable section

/-! ### Symmetric $2 \times 2$ matrices and the strain-curvature duality form -/

/-- Construct a real symmetric $2 \times 2$ matrix with diagonal entries `a11`, `a22` and
off-diagonal entry `a12`. -/
@[nolint defsWithUnderscore]
def symm2x2 (a11 a22 a12 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => a11
    | 0, 1 => a12
    | 1, 0 => a12
    | 1, 1 => a22

theorem symm2x2_def (a11 a22 a12 : ℝ) :
    symm2x2 a11 a22 a12 =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => a11
        | 0, 1 => a12
        | 1, 0 => a12
        | 1, 1 => a22 := by
  rfl

@[simp]
theorem symm2x2_zero_zero (a11 a22 a12 : ℝ) : symm2x2 a11 a22 a12 0 0 = a11 := by rfl

@[simp]
theorem symm2x2_zero_one (a11 a22 a12 : ℝ) : symm2x2 a11 a22 a12 0 1 = a12 := by rfl

@[simp]
theorem symm2x2_one_zero (a11 a22 a12 : ℝ) : symm2x2 a11 a22 a12 1 0 = a12 := by rfl

@[simp]
theorem symm2x2_one_one (a11 a22 a12 : ℝ) : symm2x2 a11 a22 a12 1 1 = a22 := by rfl

/-- Any matrix built with `symm2x2` is symmetric. -/
theorem symm2x2_isSymm (a11 a22 a12 : ℝ) : (symm2x2 a11 a22 a12).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The determinant of `symm2x2 a11 a22 a12` is `a11 * a22 - a12 ^ 2`. -/
theorem symm2x2_det (a11 a22 a12 : ℝ) :
    (symm2x2 a11 a22 a12).det = a11 * a22 - a12 ^ 2 := by
  rw [Matrix.det_fin_two]
  simp [sq]

/-- The trace of `symm2x2 a11 a22 a12` is `a11 + a22`. -/
theorem symm2x2_trace (a11 a22 a12 : ℝ) :
    (symm2x2 a11 a22 a12).trace = a11 + a22 := by
  rw [Matrix.trace_fin_two]
  simp

/-- The bilinear strain-curvature duality form
$E_{11}\chi_{22} - 2E_{12}\chi_{12} + E_{22}\chi_{11}$ on $2 \times 2$ real matrices. -/
@[nolint defsWithUnderscore]
def strainCurvatureForm (E χ : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  E 0 0 * χ 1 1 - 2 * E 0 1 * χ 0 1 + E 1 1 * χ 0 0

theorem strainCurvatureForm_def (E χ : Matrix (Fin 2) (Fin 2) ℝ) :
    strainCurvatureForm E χ = E 0 0 * χ 1 1 - 2 * E 0 1 * χ 0 1 + E 1 1 * χ 0 0 := by
  rfl

@[simp]
theorem strainCurvatureForm_symm2x2 (e11 e22 e12 c11 c22 c12 : ℝ) :
    strainCurvatureForm (symm2x2 e11 e22 e12) (symm2x2 c11 c22 c12) =
      e11 * c22 - 2 * e12 * c12 + e22 * c11 := by
  rfl

private lemma isSymm_one_zero_eq {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsSymm) :
    A 1 0 = A 0 1 := by
  simpa using congrArg (fun M ↦ M 0 1) hA.eq

/-- For symmetric $2 \times 2$ matrices `E` and `χ`, `strainCurvatureForm E χ` equals the
coordinate-free trace expression `E.trace * χ.trace - (E * χ).trace`. -/
theorem strainCurvatureForm_eq_trace_sub {E χ : Matrix (Fin 2) (Fin 2) ℝ}
    (hE : E.IsSymm) (hχ : χ.IsSymm) :
    strainCurvatureForm E χ = E.trace * χ.trace - (E * χ).trace := by
  have hE10 : E 1 0 = E 0 1 := isSymm_one_zero_eq hE
  have hχ10 : χ 1 0 = χ 0 1 := isSymm_one_zero_eq hχ
  rw [strainCurvatureForm_def, Matrix.trace_fin_two, Matrix.trace_fin_two, Matrix.trace_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, hE10, hχ10]
  ring

/-- For symmetric $2 \times 2$ matrices `E` and `χ`, `strainCurvatureForm E χ` equals the trace
`(E * χ.adjugate).trace`. -/
theorem strainCurvatureForm_eq_trace_mul_adjugate {E χ : Matrix (Fin 2) (Fin 2) ℝ}
    (hE : E.IsSymm) (hχ : χ.IsSymm) :
    strainCurvatureForm E χ = (E * χ.adjugate).trace := by
  have hE10 : E 1 0 = E 0 1 := isSymm_one_zero_eq hE
  have hχ10 : χ 1 0 = χ 0 1 := isSymm_one_zero_eq hχ
  rw [strainCurvatureForm_def, Matrix.trace_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, hE10, hχ10]
  ring

/-- `strainCurvatureForm` is symmetric in its two matrix arguments. -/
theorem strainCurvatureForm_symm (E χ : Matrix (Fin 2) (Fin 2) ℝ) :
    strainCurvatureForm E χ = strainCurvatureForm χ E := by
  rw [strainCurvatureForm_def, strainCurvatureForm_def]
  ring

/-! ### Orthogonal invariance and explicit $SO(2)$ principal-axis rotation -/

/-- Counterclockwise planar rotation matrix in $SO(2)$ by angle `θ`. -/
@[nolint defsWithUnderscore]
def rotMat (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => Real.cos θ
    | 0, 1 => -Real.sin θ
    | 1, 0 => Real.sin θ
    | 1, 1 => Real.cos θ

theorem rotMat_def (θ : ℝ) :
    rotMat θ =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => Real.cos θ
        | 0, 1 => -Real.sin θ
        | 1, 0 => Real.sin θ
        | 1, 1 => Real.cos θ := by
  rfl

@[simp]
theorem rotMat_zero_zero (θ : ℝ) : rotMat θ 0 0 = Real.cos θ := by rfl

@[simp]
theorem rotMat_zero_one (θ : ℝ) : rotMat θ 0 1 = -Real.sin θ := by rfl

@[simp]
theorem rotMat_one_zero (θ : ℝ) : rotMat θ 1 0 = Real.sin θ := by rfl

@[simp]
theorem rotMat_one_one (θ : ℝ) : rotMat θ 1 1 = Real.cos θ := by rfl

/-- Every rotation matrix `rotMat θ` satisfies `(rotMat θ)ᵀ * rotMat θ = 1`. -/
theorem rotMat_transpose_mul_self (θ : ℝ) : (rotMat θ)ᵀ * rotMat θ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.one_apply,
      Fin.zero_eta, Fin.mk_one, rotMat_zero_zero, rotMat_zero_one, rotMat_one_zero, rotMat_one_one,
      Fin.reduceEq, ↓reduceIte]
  · nlinarith [Real.sin_sq_add_cos_sq θ]
  · ring
  · ring
  · nlinarith [Real.sin_sq_add_cos_sq θ]

/-- Every rotation matrix `rotMat θ` satisfies `rotMat θ * (rotMat θ)ᵀ = 1`. -/
theorem rotMat_mul_transpose_self (θ : ℝ) : rotMat θ * (rotMat θ)ᵀ = 1 :=
  mul_eq_one_comm.mp (rotMat_transpose_mul_self θ)

/-- Every rotation matrix `rotMat θ` has determinant `1`. -/
theorem rotMat_det (θ : ℝ) : (rotMat θ).det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [rotMat_zero_zero, rotMat_zero_one, rotMat_one_zero, rotMat_one_one]
  nlinarith [Real.sin_sq_add_cos_sq θ]

/-- Congruence by any $2 \times 2$ matrix preserves symmetry. -/
theorem isSymm_conj_transpose {E Q : Matrix (Fin 2) (Fin 2) ℝ} (hE : E.IsSymm) :
    (Qᵀ * E * Q).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hE.eq, Matrix.mul_assoc]

/-- Orthogonal congruence by `Q` with `Qᵀ * Q = 1` preserves the determinant. -/
theorem det_conj_of_orth {E Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Qᵀ * Q = 1) :
    (Qᵀ * E * Q).det = E.det := by
  have hdet : Q.det * Q.det = 1 := by
    have h := congrArg Matrix.det hQ
    simpa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] using h
  calc
    (Qᵀ * E * Q).det = Qᵀ.det * E.det * Q.det := by rw [Matrix.det_mul, Matrix.det_mul]
    _ = E.det * (Q.det * Q.det) := by rw [Matrix.det_transpose]; ring
    _ = E.det := by rw [hdet, mul_one]

/-- Full $O(2)$ invariance of `strainCurvatureForm`: orthogonal congruence by any `Q` with
`Qᵀ * Q = 1` preserves `strainCurvatureForm E χ` for symmetric $2 \times 2$ matrices `E` and `χ`. -/
theorem strainCurvatureForm_conj_of_orth {E χ Q : Matrix (Fin 2) (Fin 2) ℝ}
    (hE : E.IsSymm) (hχ : χ.IsSymm) (hQ : Qᵀ * Q = 1) :
    strainCurvatureForm (Qᵀ * E * Q) (Qᵀ * χ * Q) = strainCurvatureForm E χ := by
  have hQ' : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
  have hE' : (Qᵀ * E * Q).IsSymm := isSymm_conj_transpose hE
  have hχ' : (Qᵀ * χ * Q).IsSymm := isSymm_conj_transpose hχ
  have htrE : (Qᵀ * E * Q).trace = E.trace := by
    calc
      (Qᵀ * E * Q).trace = (Q * (Qᵀ * E)).trace := Matrix.trace_mul_comm (Qᵀ * E) Q
      _ = ((Q * Qᵀ) * E).trace := by rw [Matrix.mul_assoc]
      _ = E.trace := by rw [hQ', Matrix.one_mul]
  have htrχ : (Qᵀ * χ * Q).trace = χ.trace := by
    calc
      (Qᵀ * χ * Q).trace = (Q * (Qᵀ * χ)).trace := Matrix.trace_mul_comm (Qᵀ * χ) Q
      _ = ((Q * Qᵀ) * χ).trace := by rw [Matrix.mul_assoc]
      _ = χ.trace := by rw [hQ', Matrix.one_mul]
  have htrProd : (Qᵀ * E * Q * (Qᵀ * χ * Q)).trace = (E * χ).trace := by
    have hmul : Qᵀ * E * Q * (Qᵀ * χ * Q) = Qᵀ * (E * χ) * Q := by
      calc
        Qᵀ * E * Q * (Qᵀ * χ * Q) = Qᵀ * E * (Q * Qᵀ) * χ * Q := by
          simp only [Matrix.mul_assoc]
        _ = Qᵀ * E * 1 * χ * Q := by rw [hQ']
        _ = Qᵀ * (E * χ) * Q := by simp only [Matrix.mul_one, Matrix.mul_assoc]
    rw [hmul]
    calc
      (Qᵀ * (E * χ) * Q).trace = (Q * (Qᵀ * (E * χ))).trace :=
        Matrix.trace_mul_comm (Qᵀ * (E * χ)) Q
      _ = ((Q * Qᵀ) * (E * χ)).trace := by rw [Matrix.mul_assoc]
      _ = (E * χ).trace := by rw [hQ', Matrix.one_mul]
  rw [strainCurvatureForm_eq_trace_sub hE' hχ', strainCurvatureForm_eq_trace_sub hE hχ,
    htrE, htrχ, htrProd]

private lemma conj_rotMat_zero_one {E : Matrix (Fin 2) (Fin 2) ℝ} (hE : E.IsSymm) (θ : ℝ) :
    ((rotMat θ)ᵀ * E * rotMat θ) 0 1 =
      (E 1 1 - E 0 0) / 2 * Real.sin (2 * θ) + E 0 1 * Real.cos (2 * θ) := by
  have hE10 : E 1 0 = E 0 1 := isSymm_one_zero_eq hE
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
    rotMat_zero_zero, rotMat_zero_one, rotMat_one_zero, rotMat_one_one, hE10]
  rw [Real.sin_two_mul, Real.cos_two_mul']
  ring

/-- Every real symmetric $2 \times 2$ matrix `E` can be diagonalized by an explicit $SO(2)$
rotation `rotMat θ`. -/
theorem exists_rotMat_diag {E : Matrix (Fin 2) (Fin 2) ℝ} (hE : E.IsSymm) :
    ∃ θ : ℝ, ((rotMat θ)ᵀ * E * rotMat θ) 0 1 = 0 ∧
      ((rotMat θ)ᵀ * E * rotMat θ) 1 0 = 0 := by
  suffices ∃ θ : ℝ, ((rotMat θ)ᵀ * E * rotMat θ) 0 1 = 0 by
    obtain ⟨θ, h01⟩ := this
    refine ⟨θ, h01, ?_⟩
    rw [isSymm_one_zero_eq (isSymm_conj_transpose hE), h01]
  by_cases hdiff : E 0 0 - E 1 1 = 0
  · refine ⟨Real.pi / 4, ?_⟩
    rw [conj_rotMat_zero_one hE]
    have h11 : E 1 1 - E 0 0 = 0 := by linarith
    have h2 : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
    rw [h11, h2, Real.cos_pi_div_two]
    ring
  · set x : ℝ := 2 * E 0 1 / (E 0 0 - E 1 1)
    refine ⟨Real.arctan x / 2, ?_⟩
    rw [conj_rotMat_zero_one hE]
    have h2 : 2 * (Real.arctan x / 2) = Real.arctan x := by ring
    rw [h2, Real.sin_arctan, Real.cos_arctan]
    have hden : Real.sqrt (1 + x ^ 2) ≠ 0 := by positivity
    dsimp only [x]
    field_simp [hdiff, hden]
    ring

/-! ### Poisson's ratios and generalized duality in principal strain axes -/

/-- In-plane Poisson's ratio $\nu_{\mathrm{in}} = -E_{22} / E_{11}$. -/
@[nolint defsWithUnderscore]
def inPlanePoissonRatio (E11 E22 : ℝ) : ℝ :=
  -(E22 / E11)

theorem inPlanePoissonRatio_def (E11 E22 : ℝ) :
    inPlanePoissonRatio E11 E22 = -(E22 / E11) := by
  rfl

/-- Out-of-plane Poisson's ratio $\nu_{\mathrm{out}} = -\chi_{22} / \chi_{11}$. -/
@[nolint defsWithUnderscore]
def outOfPlanePoissonRatio (χ11 χ22 : ℝ) : ℝ :=
  -(χ22 / χ11)

theorem outOfPlanePoissonRatio_def (χ11 χ22 : ℝ) :
    outOfPlanePoissonRatio χ11 χ22 = -(χ22 / χ11) := by
  rfl

/-- Under the strain-curvature duality constraint with zero effective shear `E12 = 0` and nonzero
axial strain and curvature components `E11 ≠ 0`, `χ11 ≠ 0`, the ratio of effective extensions is
equal and opposite to the ratio of effective normal curvatures, equivalently
`inPlanePoissonRatio E11 E22 = -outOfPlanePoissonRatio χ11 χ22`. -/
theorem poissonRatio_duality_of_shearless {E11 E22 E12 χ11 χ22 χ12 : ℝ}
    (hdual : E11 * χ22 - 2 * E12 * χ12 + E22 * χ11 = 0)
    (hE12 : E12 = 0) (hE11 : E11 ≠ 0) (hχ11 : χ11 ≠ 0) :
    E22 / E11 = -(χ22 / χ11) ∧
      inPlanePoissonRatio E11 E22 = -outOfPlanePoissonRatio χ11 χ22 := by
  have h1 : E22 / E11 = -(χ22 / χ11) := by
    rw [hE12] at hdual
    field_simp [hE11, hχ11]
    linarith
  refine ⟨h1, ?_⟩
  rw [inPlanePoissonRatio_def, outOfPlanePoissonRatio_def, h1]

/-- Generalized Poisson's ratio duality in principal strain axes: for any symmetric $2 \times 2$
strain and curvature matrices `E` and `χ` satisfying `strainCurvatureForm E χ = 0`, there is a
rotation angle `θ` such that the rotated tensors `E' = (rotMat θ)ᵀ * E * rotMat θ` and
`χ' = (rotMat θ)ᵀ * χ * rotMat θ` have vanishing shear strain `E' 0 1 = 0` and `E' 1 0 = 0`,
satisfy `E' 0 0 * χ' 1 1 + E' 1 1 * χ' 0 0 = 0`, and obey the opposite-ratio identity whenever
`E' 0 0 ≠ 0` and `χ' 0 0 ≠ 0`. -/
theorem principal_strain_duality {E χ : Matrix (Fin 2) (Fin 2) ℝ}
    (hE : E.IsSymm) (hχ : χ.IsSymm) (hdual : strainCurvatureForm E χ = 0) :
    ∃ θ : ℝ,
      let E' := (rotMat θ)ᵀ * E * rotMat θ
      let χ' := (rotMat θ)ᵀ * χ * rotMat θ
      (E' 0 1 = 0 ∧ E' 1 0 = 0) ∧
      E' 0 0 * χ' 1 1 + E' 1 1 * χ' 0 0 = 0 ∧
      (E' 0 0 ≠ 0 → χ' 0 0 ≠ 0 → E' 1 1 / E' 0 0 = -(χ' 1 1 / χ' 0 0)) := by
  obtain ⟨θ, h01, h10⟩ := exists_rotMat_diag hE
  refine ⟨θ, ?_⟩
  dsimp only
  have hdual' :
      strainCurvatureForm ((rotMat θ)ᵀ * E * rotMat θ) ((rotMat θ)ᵀ * χ * rotMat θ) = 0 := by
    rw [strainCurvatureForm_conj_of_orth hE hχ (rotMat_transpose_mul_self θ), hdual]
  rw [strainCurvatureForm_def] at hdual'
  have hsum :
      ((rotMat θ)ᵀ * E * rotMat θ) 0 0 * ((rotMat θ)ᵀ * χ * rotMat θ) 1 1 +
        ((rotMat θ)ᵀ * E * rotMat θ) 1 1 * ((rotMat θ)ᵀ * χ * rotMat θ) 0 0 = 0 := by
    rw [h01] at hdual'
    linarith
  refine ⟨⟨h01, h10⟩, hsum, fun hE00 hχ00 ↦ ?_⟩
  exact (poissonRatio_duality_of_shearless hdual' h01 hE00 hχ00).1

/-! ### Auxetic (anticlastic) and anauxetic (synclastic) bending -/

/-- If principal strains have the same sign (`0 < E11 * E22`, i.e., auxetic effective response) and
satisfy `E11 * χ22 + E22 * χ11 = 0`, then the normal curvatures along the principal strain axes
satisfy `χ11 * χ22 ≤ 0` (anticlastic bending). -/
theorem auxetic_principal_curvatures_nonpos {E11 E22 χ11 χ22 : ℝ}
    (haux : 0 < E11 * E22) (hdual : E11 * χ22 + E22 * χ11 = 0) :
    χ11 * χ22 ≤ 0 := by
  have hE11_ne : E11 ≠ 0 := by
    intro h
    rw [h, zero_mul] at haux
    exact lt_irrefl 0 haux
  have hprod : E11 ^ 2 * (χ11 * χ22) = -(E11 * E22) * χ11 ^ 2 := by
    have h1 : E11 * χ22 = -(E22 * χ11) := by linarith
    calc
      E11 ^ 2 * (χ11 * χ22) = E11 * χ11 * (E11 * χ22) := by ring
      _ = E11 * χ11 * (-(E22 * χ11)) := by rw [h1]
      _ = -(E11 * E22) * χ11 ^ 2 := by ring
  have hpos : 0 < E11 ^ 2 := sq_pos_of_ne_zero hE11_ne
  have hnonpos : E11 ^ 2 * (χ11 * χ22) ≤ 0 := by
    rw [hprod]
    nlinarith [sq_nonneg χ11]
  nlinarith

/-- If principal strains have the same sign (`0 < E11 * E22`, auxetic response), satisfy
`E11 * χ22 + E22 * χ11 = 0`, and at least one normal curvature along the principal strain axes is
nonzero, then `χ11 * χ22 < 0` (strictly anticlastic bending). -/
theorem auxetic_principal_curvatures_neg {E11 E22 χ11 χ22 : ℝ}
    (haux : 0 < E11 * E22) (hdual : E11 * χ22 + E22 * χ11 = 0)
    (hχ : χ11 ≠ 0 ∨ χ22 ≠ 0) :
    χ11 * χ22 < 0 := by
  have hle : χ11 * χ22 ≤ 0 := auxetic_principal_curvatures_nonpos haux hdual
  have hne : χ11 * χ22 ≠ 0 := by
    intro hzero
    rcases mul_eq_zero.mp hzero with h1 | h2
    · have hE11_ne : E11 ≠ 0 := by
        intro h
        rw [h, zero_mul] at haux
        exact lt_irrefl 0 haux
      rw [h1, mul_zero, add_zero] at hdual
      have hχ22 : χ22 = 0 := (mul_eq_zero.mp hdual).resolve_left hE11_ne
      exact hχ.elim (fun h ↦ h h1) (fun h ↦ h hχ22)
    · have hE22_ne : E22 ≠ 0 := by
        intro h
        rw [h, mul_zero] at haux
        exact lt_irrefl 0 haux
      rw [h2, mul_zero, zero_add] at hdual
      have hχ11 : χ11 = 0 := (mul_eq_zero.mp hdual).resolve_left hE22_ne
      exact hχ.elim (fun h ↦ h hχ11) (fun h ↦ h h2)
  exact lt_of_le_of_ne hle hne

/-- Coordinate-free anticlastic curvature theorem for auxetic effective strains: for any symmetric
$2 \times 2$ matrices `E` and `χ` satisfying `strainCurvatureForm E χ = 0` with `0 < E.det` and
`χ ≠ 0`, the curvature determinant is strictly negative (`χ.det < 0`). -/
theorem auxetic_det_curvature_neg {E χ : Matrix (Fin 2) (Fin 2) ℝ}
    (hE : E.IsSymm) (hχ : χ.IsSymm) (hdual : strainCurvatureForm E χ = 0)
    (haux : 0 < E.det) (hχ_ne : χ ≠ 0) :
    χ.det < 0 := by
  obtain ⟨θ, h01, h10⟩ := exists_rotMat_diag hE
  set Q := rotMat θ
  set E' := Qᵀ * E * Q with hE'_def
  set χ' := Qᵀ * χ * Q with hχ'_def
  have hQ : Qᵀ * Q = 1 := rotMat_transpose_mul_self θ
  have hQ' : Q * Qᵀ = 1 := rotMat_mul_transpose_self θ
  have hE'_det : E'.det = E.det := det_conj_of_orth hQ
  have hχ'_det : χ'.det = χ.det := det_conj_of_orth hQ
  have hχ'_symm : χ'.IsSymm := isSymm_conj_transpose hχ
  have hχ'_10 : χ' 1 0 = χ' 0 1 := isSymm_one_zero_eq hχ'_symm
  have hE'_prod : 0 < E' 0 0 * E' 1 1 := by
    have hdet : E'.det = E' 0 0 * E' 1 1 := by
      rw [Matrix.det_fin_two, h01]
      ring
    linarith
  have hdual' : E' 0 0 * χ' 1 1 + E' 1 1 * χ' 0 0 = 0 := by
    have h : strainCurvatureForm E' χ' = 0 := by
      rw [hE'_def, hχ'_def, strainCurvatureForm_conj_of_orth hE hχ hQ, hdual]
    rw [strainCurvatureForm_def, h01] at h
    linarith
  have hχ'_ne : χ' ≠ 0 := by
    intro hzero
    apply hχ_ne
    calc
      χ = 1 * χ * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
      _ = (Q * Qᵀ) * χ * (Q * Qᵀ) := by rw [hQ']
      _ = Q * χ' * Qᵀ := by simp only [hχ'_def, Matrix.mul_assoc]
      _ = Q * 0 * Qᵀ := by rw [hzero]
      _ = 0 := by simp
  have hdiag_le : χ' 0 0 * χ' 1 1 ≤ 0 :=
    auxetic_principal_curvatures_nonpos hE'_prod hdual'
  have hdet_eq : χ'.det = χ' 0 0 * χ' 1 1 - (χ' 0 1) ^ 2 := by
    rw [Matrix.det_fin_two, hχ'_10]
    ring
  rw [← hχ'_det, hdet_eq]
  by_cases h01_zero : χ' 0 1 = 0
  · have hdiag_ne : χ' 0 0 ≠ 0 ∨ χ' 1 1 ≠ 0 := by
      by_contra hboth
      push Not at hboth
      apply hχ'_ne
      ext i j
      fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.zero_apply]
      · exact hboth.1
      · exact h01_zero
      · rw [hχ'_10]; exact h01_zero
      · exact hboth.2
    have hlt : χ' 0 0 * χ' 1 1 < 0 :=
      auxetic_principal_curvatures_neg hE'_prod hdual' hdiag_ne
    rw [h01_zero]
    linarith
  · have hsq : 0 < (χ' 0 1) ^ 2 := sq_pos_of_ne_zero h01_zero
    linarith

/-- If principal strains have opposite signs (`E11 * E22 < 0`, i.e., anauxetic effective response)
and satisfy `E11 * χ22 + E22 * χ11 = 0`, then the normal curvatures along the principal strain axes
satisfy `0 ≤ χ11 * χ22` (synclastic bending). -/
theorem anauxetic_principal_curvatures_nonneg {E11 E22 χ11 χ22 : ℝ}
    (hanaux : E11 * E22 < 0) (hdual : E11 * χ22 + E22 * χ11 = 0) :
    0 ≤ χ11 * χ22 := by
  have hE11_ne : E11 ≠ 0 := by
    intro h
    rw [h, zero_mul] at hanaux
    exact lt_irrefl 0 hanaux
  have hprod : E11 ^ 2 * (χ11 * χ22) = -(E11 * E22) * χ11 ^ 2 := by
    have h1 : E11 * χ22 = -(E22 * χ11) := by linarith
    calc
      E11 ^ 2 * (χ11 * χ22) = E11 * χ11 * (E11 * χ22) := by ring
      _ = E11 * χ11 * (-(E22 * χ11)) := by rw [h1]
      _ = -(E11 * E22) * χ11 ^ 2 := by ring
  have hpos : 0 < E11 ^ 2 := sq_pos_of_ne_zero hE11_ne
  have hnonneg : 0 ≤ E11 ^ 2 * (χ11 * χ22) := by
    rw [hprod]
    nlinarith [sq_nonneg χ11]
  nlinarith

/-- If principal strains have opposite signs (`E11 * E22 < 0`, anauxetic response), satisfy
`E11 * χ22 + E22 * χ11 = 0`, and at least one normal curvature along the principal strain axes is
nonzero, then `0 < χ11 * χ22` (strictly synclastic bending). -/
theorem anauxetic_principal_curvatures_pos {E11 E22 χ11 χ22 : ℝ}
    (hanaux : E11 * E22 < 0) (hdual : E11 * χ22 + E22 * χ11 = 0)
    (hχ : χ11 ≠ 0 ∨ χ22 ≠ 0) :
    0 < χ11 * χ22 := by
  have hge : 0 ≤ χ11 * χ22 := anauxetic_principal_curvatures_nonneg hanaux hdual
  have hne : χ11 * χ22 ≠ 0 := by
    intro hzero
    rcases mul_eq_zero.mp hzero with h1 | h2
    · have hE11_ne : E11 ≠ 0 := by
        intro h
        rw [h, zero_mul] at hanaux
        exact lt_irrefl 0 hanaux
      rw [h1, mul_zero, add_zero] at hdual
      have hχ22 : χ22 = 0 := (mul_eq_zero.mp hdual).resolve_left hE11_ne
      exact hχ.elim (fun h ↦ h h1) (fun h ↦ h hχ22)
    · have hE22_ne : E22 ≠ 0 := by
        intro h
        rw [h, mul_zero] at hanaux
        exact lt_irrefl 0 hanaux
      rw [h2, mul_zero, zero_add] at hdual
      have hχ11 : χ11 = 0 := (mul_eq_zero.mp hdual).resolve_left hE22_ne
      exact hχ.elim (fun h ↦ h hχ11) (fun h ↦ h h2)
  exact lt_of_le_of_ne hge (Ne.symm hne)

/-- If the curvature tensor `χ'` is aligned with the principal strain axes (`χ' 0 1 = 0`,
symmetric) and satisfies `E' 0 0 * χ' 1 1 + E' 1 1 * χ' 0 0 = 0` for an anauxetic principal strain
(`E' 0 0 * E' 1 1 < 0`) with a nonzero normal curvature (`χ' 0 0 ≠ 0 ∨ χ' 1 1 ≠ 0`), then its
determinant is strictly positive (`0 < χ'.det`). -/
theorem anauxetic_det_curvature_pos_of_aligned {E' χ' : Matrix (Fin 2) (Fin 2) ℝ}
    (hχ' : χ'.IsSymm) (hanaux : E' 0 0 * E' 1 1 < 0)
    (hdual : E' 0 0 * χ' 1 1 + E' 1 1 * χ' 0 0 = 0)
    (haligned : χ' 0 1 = 0) (hχ'_ne : χ' 0 0 ≠ 0 ∨ χ' 1 1 ≠ 0) :
    0 < χ'.det := by
  have h10 : χ' 1 0 = 0 := by
    rw [isSymm_one_zero_eq hχ', haligned]
  rw [Matrix.det_fin_two, haligned, h10, mul_zero, sub_zero]
  exact anauxetic_principal_curvatures_pos hanaux hdual hχ'_ne

end

end Papers.arxiv_2511_00223
