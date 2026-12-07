module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanjay Chandrasekaran, Catalin Arghir,
   Pieder Joerg, Florian Doerfler, Silvia Mastellone, "Reactive power flow optimization in AC
   drive systems", arXiv:2504.10360 (v2), https://arxiv.org/abs/2504.10360. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Basic
public import PaperLib.Optimization.GameTheory.VariationalInequality

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Drive System Model, Power-Invariant Transformations, and Energy Balance

This module formalizes Section II.A–B of Chandrasekaran et al.,
*Reactive power flow optimization in AC drive systems* (`arXiv:2504.10360v2`), using
`EuclideanSpace ℝ (Fin 2)`, `EuclideanSpace ℝ (Fin 3)`, `Matrix.toEuclideanLin`,
`Matrix.toEuclideanCLM`, and `GameTheory.planarSkew`.

## Main declarations

* `clarkeMatrix`, `parkMatrix`, `dq0Matrix`, `dq0Transform`: power-invariant Clarke, Park, and
  combined `$dq0$` orthogonal transformations on `EuclideanSpace ℝ (Fin 3)`
  (`dq0Matrix_mem_orthogonalGroup`, `inner_dq0Transform`, `norm_dq0Transform`).
* `jMatrix`, `jLin`: `$90^\circ$` planar rotation on `EuclideanSpace ℝ (Fin 2)` agreeing with
  `GameTheory.planarSkew` (`jMatrix_sq`, `inner_jLin_self`, `norm_jLin`).
* `impedanceMatrix`, `impedanceLin`, `impedanceCLM`: grid impedance `$Z_g = R_g I + \omega_0 L_g J$`
  with exact norm and operator-norm identities (`norm_sq_impedanceLin`, `norm_impedanceCLM`).
* `activePower`, `reactivePower`, `activePower_sq_add_reactivePower_sq`: active/reactive power
  definitions and the apparent-power identity `$P_g^2 + Q_g^2 = \|v_g\|^2 \|i_g\|^2$`.
* `driveEnergy`, `IsDriveSolution`, `drive_energy_balance`: energy-preserving average-switch
  drive ODEs (`\eqref{system_eq}`) and exact instantaneous power-balance theorem.

## Source correspondence

* `control.tex` (`\label{prbState}`, lines 42–87):
  `\eqref{system_eq}` (`\eqref{omegadynamics}`, `\eqref{vdcdynamics}`, `\eqref{igdynamics}`),
  `\eqref{trackingobjective_Qg}`, `\eqref{maxpower}`.

## Formalization Notes

None in this section; see `README.md#formalization-notes` for global notes. All proofs use
only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2504_10360

open scoped InnerProductSpace Matrix RealInnerProductSpace

/-! ### Power-invariant Clarke and Park transformations -/

/-- Power-invariant three-phase Clarke transformation matrix `T_{\alpha\beta\gamma}`. -/
noncomputable def clarkeMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  let c := Real.sqrt (2 / 3)
  Matrix.of ![
    ![c, -c / 2, -c / 2],
    ![0, c * (Real.sqrt 3 / 2), -c * (Real.sqrt 3 / 2)],
    ![c / Real.sqrt 2, c / Real.sqrt 2, c / Real.sqrt 2]
  ]

/-- Definitional unfolding of `clarkeMatrix`. -/
theorem clarkeMatrix_def :
    clarkeMatrix =
      let c := Real.sqrt (2 / 3)
      Matrix.of ![
        ![c, -c / 2, -c / 2],
        ![0, c * (Real.sqrt 3 / 2), -c * (Real.sqrt 3 / 2)],
        ![c / Real.sqrt 2, c / Real.sqrt 2, c / Real.sqrt 2]
      ] := by
  rw [clarkeMatrix]

/-- Power-invariant Park rotation matrix `T_{\theta_g}` in the `dq0`-frame. -/
noncomputable def parkMatrix (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![
    ![Real.cos θ, Real.sin θ, 0],
    ![-Real.sin θ, Real.cos θ, 0],
    ![0, 0, 1]
  ]

/-- Definitional unfolding of `parkMatrix`. -/
theorem parkMatrix_def (θ : ℝ) :
    parkMatrix θ =
      Matrix.of ![
        ![Real.cos θ, Real.sin θ, 0],
        ![-Real.sin θ, Real.cos θ, 0],
        ![0, 0, 1]
      ] := by
  rw [parkMatrix]

/-- Combined power-invariant `abc`-to-`dq0` transformation matrix
`T_{\theta_g} T_{\alpha\beta\gamma}`. -/
noncomputable def dq0Matrix (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  parkMatrix θ * clarkeMatrix

/-- Definitional unfolding of `dq0Matrix`. -/
theorem dq0Matrix_def (θ : ℝ) : dq0Matrix θ = parkMatrix θ * clarkeMatrix := by
  rw [dq0Matrix]

/-- Linear `abc`-to-`dq0` transformation on `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def dq0Transform (θ : ℝ) :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (dq0Matrix θ).toEuclideanLin

/-- Definitional unfolding of `dq0Transform`. -/
theorem dq0Transform_def (θ : ℝ) : dq0Transform θ = (dq0Matrix θ).toEuclideanLin := by
  rw [dq0Transform]

@[simp]
theorem dq0Transform_apply (θ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    dq0Transform θ x = (dq0Matrix θ).toEuclideanLin x := by
  rw [dq0Transform_def]

/-- Orthogonality of the power-invariant Clarke matrix:
`T_{\alpha\beta\gamma} T_{\alpha\beta\gamma}^T = I`. -/
theorem clarkeMatrix_mul_transpose : clarkeMatrix * clarkeMatrixᵀ = 1 := by
  ext i j
  rw [clarkeMatrix_def]
  have h23 : Real.sqrt (2 / 3) ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2ne : Real.sqrt 2 ≠ 0 := by positivity
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three] <;>
    field_simp [h2ne] <;> nlinarith [h23, h3, h2]

/-- Orthogonality of the power-invariant Clarke matrix:
`T_{\alpha\beta\gamma}^T T_{\alpha\beta\gamma} = I`. -/
theorem clarkeMatrix_transpose_mul : clarkeMatrixᵀ * clarkeMatrix = 1 :=
  mul_eq_one_comm.mpr clarkeMatrix_mul_transpose

/-- Orthogonality of the Park rotation matrix: `T_\theta T_\theta^T = I`. -/
theorem parkMatrix_mul_transpose (θ : ℝ) : parkMatrix θ * (parkMatrix θ)ᵀ = 1 := by
  ext i j
  rw [parkMatrix_def]
  have hcs := Real.cos_sq_add_sin_sq θ
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three] <;>
    linarith

/-- Orthogonality of the Park rotation matrix: `T_\theta^T T_\theta = I`. -/
theorem parkMatrix_transpose_mul (θ : ℝ) : (parkMatrix θ)ᵀ * parkMatrix θ = 1 :=
  mul_eq_one_comm.mpr (parkMatrix_mul_transpose θ)

/-- Orthogonality of the combined `dq0` matrix: `T_{dq0}(\theta)^T T_{dq0}(\theta) = I`. -/
theorem dq0Matrix_transpose_mul (θ : ℝ) : (dq0Matrix θ)ᵀ * dq0Matrix θ = 1 := by
  rw [dq0Matrix_def, Matrix.transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (parkMatrix θ)ᵀ (parkMatrix θ) clarkeMatrix,
    parkMatrix_transpose_mul, Matrix.one_mul, clarkeMatrix_transpose_mul]

/-- Orthogonality of the combined `dq0` matrix: `T_{dq0}(\theta) T_{dq0}(\theta)^T = I`. -/
theorem dq0Matrix_mul_transpose (θ : ℝ) : dq0Matrix θ * (dq0Matrix θ)ᵀ = 1 :=
  mul_eq_one_comm.mpr (dq0Matrix_transpose_mul θ)

/-- `dq0Matrix θ` belongs to the orthogonal group `Matrix.orthogonalGroup (Fin 3) ℝ`. -/
theorem dq0Matrix_mem_orthogonalGroup (θ : ℝ) :
    dq0Matrix θ ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
  ⟨dq0Matrix_transpose_mul θ, dq0Matrix_mul_transpose θ⟩

/-- Power invariance of `dq0Transform θ`: inner products are preserved (`abc` to `dq0`). -/
theorem inner_dq0Transform (θ : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) :
    ⟪dq0Transform θ x, dq0Transform θ y⟫_ℝ = ⟪x, y⟫_ℝ := by
  have hmem : dq0Matrix θ ∈ Matrix.unitaryGroup (Fin 3) ℝ := by
    simpa [Matrix.orthogonalGroup] using dq0Matrix_mem_orthogonalGroup θ
  have h := (Matrix.mem_unitaryGroup_iff_inner_toEuclideanCLM).mp hmem x y
  simpa only [dq0Transform_apply, Matrix.toEuclideanCLM_apply] using h

/-- Power invariance of `dq0Transform θ`: Euclidean norms are preserved. -/
theorem norm_dq0Transform (θ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    ‖dq0Transform θ x‖ = ‖x‖ := by
  have hsq : ‖dq0Transform θ x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_dq0Transform]
  nlinarith [norm_nonneg (dq0Transform θ x), norm_nonneg x]

/-! ### Planar rotation `J` and grid impedance `Z_g` -/

/-- Ninety-degree planar rotation matrix `J = [[0, -1], [1, 0]]` in `dq`-coordinates. -/
def jMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, -1], ![1, 0]]

/-- Definitional unfolding of `jMatrix`. -/
theorem jMatrix_def : jMatrix = Matrix.of ![![0, -1], ![1, 0]] := by
  rw [jMatrix]

/-- Linear action of `J` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def jLin : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  jMatrix.toEuclideanLin

/-- Definitional unfolding of `jLin`. -/
theorem jLin_def : jLin = jMatrix.toEuclideanLin := by
  rw [jLin]

/-- `jLin` agrees pointwise with `GameTheory.planarSkew`. -/
theorem jLin_eq_planarSkew (x : EuclideanSpace ℝ (Fin 2)) :
    jLin x = GameTheory.planarSkew x := by
  ext i
  rw [jLin_def, jMatrix_def, GameTheory.planarSkew_def, Matrix.toLpLin_apply]
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

@[simp]
theorem jLin_apply_zero (x : EuclideanSpace ℝ (Fin 2)) : jLin x 0 = -x 1 := by
  rw [jLin_eq_planarSkew, GameTheory.planarSkew_apply_zero]

@[simp]
theorem jLin_apply_one (x : EuclideanSpace ℝ (Fin 2)) : jLin x 1 = x 0 := by
  rw [jLin_eq_planarSkew, GameTheory.planarSkew_apply_one]

/-- Skew-symmetry of `jMatrix`: `J^T = -J`. -/
theorem jMatrix_transpose : jMatrixᵀ = -jMatrix := by
  ext i j
  rw [jMatrix_def]
  fin_cases i <;> fin_cases j <;> simp

/-- `J^2 = -I`. -/
theorem jMatrix_sq : jMatrix * jMatrix = -1 := by
  ext i j
  rw [jMatrix_def]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- `jLin (jLin x) = -x`. -/
@[simp]
theorem jLin_jLin (x : EuclideanSpace ℝ (Fin 2)) : jLin (jLin x) = -x := by
  ext i; fin_cases i <;> simp

/-- Orthogonality of `x` and `J x`: `⟪x, J x⟫ = 0`. -/
@[simp]
theorem inner_jLin_self (x : EuclideanSpace ℝ (Fin 2)) : ⟪x, jLin x⟫_ℝ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [RCLike.inner_apply]; ring

/-- Orthogonality of `J x` and `x`: `⟪J x, x⟫ = 0`. -/
@[simp]
theorem inner_self_jLin (x : EuclideanSpace ℝ (Fin 2)) : ⟪jLin x, x⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_jLin_self]

/-- Norm preservation of `J`: `‖J x‖ = ‖x‖`. -/
@[simp]
theorem norm_jLin (x : EuclideanSpace ℝ (Fin 2)) : ‖jLin x‖ = ‖x‖ := by
  rw [jLin_eq_planarSkew, GameTheory.norm_planarSkew]

/-- Skew-adjointness of `jLin` under the Euclidean inner product. -/
theorem inner_jLin_left (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪jLin x, y⟫_ℝ = -⟪x, jLin y⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [jLin_apply_zero, jLin_apply_one, RCLike.inner_apply, conj_trivial]; ring

/-- Grid impedance matrix `Z_g = [[R_g, -ω₀ L_g], [ω₀ L_g, R_g]]` in `dq`-coordinates. -/
def impedanceMatrix (R_g L_g ω₀ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![R_g, -(ω₀ * L_g)], ![ω₀ * L_g, R_g]]

/-- Definitional unfolding of `impedanceMatrix`. -/
theorem impedanceMatrix_def (R_g L_g ω₀ : ℝ) :
    impedanceMatrix R_g L_g ω₀ = Matrix.of ![![R_g, -(ω₀ * L_g)], ![ω₀ * L_g, R_g]] := by
  rw [impedanceMatrix]

/-- Decomposition `Z_g = R_g I + (ω₀ L_g) J`. -/
theorem impedanceMatrix_eq (R_g L_g ω₀ : ℝ) :
    impedanceMatrix R_g L_g ω₀ =
      R_g • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (ω₀ * L_g) • jMatrix := by
  ext i j
  rw [impedanceMatrix_def, jMatrix_def]
  fin_cases i <;> fin_cases j <;> simp

/-- Linear action of `Z_g` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def impedanceLin (R_g L_g ω₀ : ℝ) :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (impedanceMatrix R_g L_g ω₀).toEuclideanLin

/-- Continuous linear map induced by `Z_g` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def impedanceCLM (R_g L_g ω₀ : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (impedanceMatrix R_g L_g ω₀)

/-- Definitional unfolding of `impedanceLin`. -/
theorem impedanceLin_def (R_g L_g ω₀ : ℝ) :
    impedanceLin R_g L_g ω₀ = (impedanceMatrix R_g L_g ω₀).toEuclideanLin := by
  rw [impedanceLin]

/-- Definitional unfolding of `impedanceCLM`. -/
theorem impedanceCLM_def (R_g L_g ω₀ : ℝ) :
    impedanceCLM R_g L_g ω₀ =
      Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (impedanceMatrix R_g L_g ω₀) := by
  rw [impedanceCLM]

@[simp]
theorem impedanceCLM_apply (R_g L_g ω₀ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    impedanceCLM R_g L_g ω₀ x = impedanceLin R_g L_g ω₀ x := by
  rw [impedanceCLM_def, impedanceLin_def, Matrix.toEuclideanCLM_apply]

/-- Explicit expansion `Z_g x = R_g • x + (ω₀ * L_g) • J x`. -/
theorem impedanceLin_apply (R_g L_g ω₀ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    impedanceLin R_g L_g ω₀ x = R_g • x + (ω₀ * L_g) • jLin x := by
  rw [impedanceLin_def, impedanceMatrix_eq, map_add, map_smul, map_smul,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, ← jLin_def]
  have hone : (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin x = x := by
    ext i
    rw [Matrix.toLpLin_apply, Matrix.one_mulVec]
  rw [hone]

/-- Quadratic norm identity `‖Z_g x‖^2 = (R_g^2 + (ω₀ L_g)^2) ‖x‖^2`. -/
theorem norm_sq_impedanceLin (R_g L_g ω₀ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖impedanceLin R_g L_g ω₀ x‖ ^ 2 = (R_g ^ 2 + (ω₀ * L_g) ^ 2) * ‖x‖ ^ 2 := by
  rw [impedanceLin_apply, norm_add_sq_real, norm_smul, norm_smul, norm_jLin,
    real_inner_smul_left, real_inner_smul_right, inner_jLin_self, Real.norm_eq_abs,
    Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
  ring

/-- Norm scaling `‖Z_g x‖ = √(R_g^2 + (ω₀ L_g)^2) ‖x‖`. -/
theorem norm_impedanceLin (R_g L_g ω₀ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖impedanceLin R_g L_g ω₀ x‖ = Real.sqrt (R_g ^ 2 + (ω₀ * L_g) ^ 2) * ‖x‖ := by
  have hsq : ‖impedanceLin R_g L_g ω₀ x‖ ^ 2 =
      (Real.sqrt (R_g ^ 2 + (ω₀ * L_g) ^ 2) * ‖x‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), norm_sq_impedanceLin]
  nlinarith [norm_nonneg (impedanceLin R_g L_g ω₀ x),
    mul_nonneg (Real.sqrt_nonneg (R_g ^ 2 + (ω₀ * L_g) ^ 2)) (norm_nonneg x)]

/-- Operator norm of `impedanceCLM`: `‖Z_g‖ = √(R_g^2 + (ω₀ L_g)^2)`. -/
theorem norm_impedanceCLM (R_g L_g ω₀ : ℝ) :
    ‖impedanceCLM R_g L_g ω₀‖ = Real.sqrt (R_g ^ 2 + (ω₀ * L_g) ^ 2) := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
    rw [impedanceCLM_apply, norm_impedanceLin]
  · let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    have hle := (impedanceCLM R_g L_g ω₀).le_opNorm e₀
    rw [impedanceCLM_apply, norm_impedanceLin] at hle
    simp only [he₀, mul_one] at hle
    exact hle

/-- Squared operator norm of `impedanceCLM`: `‖Z_g‖^2 = R_g^2 + (ω₀ L_g)^2`. -/
theorem norm_sq_impedanceCLM (R_g L_g ω₀ : ℝ) :
    ‖impedanceCLM R_g L_g ω₀‖ ^ 2 = R_g ^ 2 + (ω₀ * L_g) ^ 2 := by
  rw [norm_impedanceCLM, Real.sq_sqrt (by positivity)]

/-- Resistive quadratic form `⟪x, Z_g x⟫ = R_g ‖x‖^2`
(reactive term cancels by skew-symmetry). -/
@[simp]
theorem inner_self_impedanceLin (R_g L_g ω₀ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, impedanceLin R_g L_g ω₀ x⟫_ℝ = R_g * ‖x‖ ^ 2 := by
  rw [impedanceLin_apply, inner_add_right, inner_smul_right, inner_smul_right,
    inner_jLin_self, real_inner_self_eq_norm_sq, mul_zero, add_zero]

/-! ### Active power, reactive power, and nominal converter ratings -/

/-- Instantaneous active power `P_g = v_g^T i_g` absorbed by the grid-side converter. -/
noncomputable def activePower (v_g i_g : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ⟪v_g, i_g⟫_ℝ

/-- Definitional unfolding of `activePower`. -/
theorem activePower_def (v_g i_g : EuclideanSpace ℝ (Fin 2)) :
    activePower v_g i_g = ⟪v_g, i_g⟫_ℝ := by
  rw [activePower]

/-- Instantaneous reactive power `Q_g = v_g^T J i_g` in `dq`-coordinates. -/
noncomputable def reactivePower (v_g i_g : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ⟪v_g, jLin i_g⟫_ℝ

/-- Definitional unfolding of `reactivePower`. -/
theorem reactivePower_def (v_g i_g : EuclideanSpace ℝ (Fin 2)) :
    reactivePower v_g i_g = ⟪v_g, jLin i_g⟫_ℝ := by
  rw [reactivePower]

/-- Apparent-power identity `P_g^2 + Q_g^2 = ‖v_g‖^2 ‖i_g‖^2` in `dq`-coordinates. -/
theorem activePower_sq_add_reactivePower_sq (v_g i_g : EuclideanSpace ℝ (Fin 2)) :
    activePower v_g i_g ^ 2 + reactivePower v_g i_g ^ 2 = ‖v_g‖ ^ 2 * ‖i_g‖ ^ 2 := by
  rw [activePower_def, reactivePower_def, PiLp.inner_apply, PiLp.inner_apply,
    PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [jLin_apply_zero, jLin_apply_one, RCLike.inner_apply, conj_trivial,
    Real.norm_eq_abs, sq_abs]
  ring

/-- Converter power and current rating relation (`P_{g,max}`, `Q_{g,max}`, `i_{g,max}`,
`v_{g,max}`): establishes `v_{g,max} * i_{g,max} = \alpha_v * \alpha_q * P_{g,max}` and
`\sqrt{P_{g,max}^2 + Q_{g,max}^2} = \alpha_q * P_{g,max}`. -/
theorem rating_product_eq (τ_max w_max P_g_max Q_g_max α_q α_v v_g_nom i_g_max v_g_max : ℝ)
    (hαq : α_q ≠ 0) (hvnom : v_g_nom ≠ 0)
    (hP : P_g_max = τ_max * w_max)
    (hPQ : P_g_max = Real.sqrt (P_g_max ^ 2 + Q_g_max ^ 2) / α_q)
    (hi : i_g_max = α_q * P_g_max / v_g_nom)
    (hv : v_g_max = α_v * v_g_nom) :
    v_g_max * i_g_max = α_v * α_q * τ_max * w_max ∧
      Real.sqrt (P_g_max ^ 2 + Q_g_max ^ 2) = α_q * P_g_max := by
  refine ⟨?_, ?_⟩
  · rw [hv, hi, hP]
    field_simp [hvnom]
  · have hmul : α_q * P_g_max = Real.sqrt (P_g_max ^ 2 + Q_g_max ^ 2) := by
      conv_lhs => rw [hPQ]
      field_simp [hαq]
    exact hmul.symm

/-! ### Average-switch drive system ODEs and energy balance -/

/-- Total stored energy `E(t) = (1/2)(M w(t)^2 + C_{dc} v_{dc}(t)^2 + L_g ‖i_g(t)‖^2)`
of the average-switch back-to-back AC drive system. -/
noncomputable def driveEnergy (M C_dc L_g : ℝ) (w v_dc : ℝ)
    (i_g : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * (M * w ^ 2 + C_dc * v_dc ^ 2 + L_g * ‖i_g‖ ^ 2)

/-- Definitional unfolding of `driveEnergy`. -/
theorem driveEnergy_def (M C_dc L_g : ℝ) (w v_dc : ℝ) (i_g : EuclideanSpace ℝ (Fin 2)) :
    driveEnergy M C_dc L_g w v_dc i_g =
      (1 / 2 : ℝ) * (M * w ^ 2 + C_dc * v_dc ^ 2 + L_g * ‖i_g‖ ^ 2) := by
  rw [driveEnergy]

/-- Predicate expressing that trajectories `(w, v_dc, i_g)` satisfy the energy-preserving
average-switch AC drive system ODEs (`\eqref{system_eq}`) on time domain `s : Set ℝ`, with
non-vanishing DC-link voltage (`v_dc t ≠ 0` on `s`). -/
def IsDriveSolution (M D C_dc G_dc L_g R_g ω₀ : ℝ)
    (τ_m τ_l : ℝ → ℝ) (m_g v_g : ℝ → EuclideanSpace ℝ (Fin 2))
    (w v_dc : ℝ → ℝ) (i_g : ℝ → EuclideanSpace ℝ (Fin 2)) (s : Set ℝ) : Prop :=
  ∀ t ∈ s,
    v_dc t ≠ 0 ∧
    ∃ (w' v_dc' : ℝ) (i_g' : EuclideanSpace ℝ (Fin 2)),
      HasDerivAt w w' t ∧
      HasDerivAt v_dc v_dc' t ∧
      HasDerivAt i_g i_g' t ∧
      M * w' = -D * w t + τ_m t - τ_l t ∧
      C_dc * v_dc' = -G_dc * v_dc t - (w t / v_dc t) * τ_m t + ⟪m_g t, i_g t⟫_ℝ ∧
      L_g • i_g' = -(impedanceLin R_g L_g ω₀ (i_g t)) + v_g t - v_dc t • m_g t

/-- Unfolding equivalence for `IsDriveSolution`. -/
@[simp]
theorem isDriveSolution_iff (M D C_dc G_dc L_g R_g ω₀ : ℝ)
    (τ_m τ_l : ℝ → ℝ) (m_g v_g : ℝ → EuclideanSpace ℝ (Fin 2))
    (w v_dc : ℝ → ℝ) (i_g : ℝ → EuclideanSpace ℝ (Fin 2)) (s : Set ℝ) :
    IsDriveSolution M D C_dc G_dc L_g R_g ω₀ τ_m τ_l m_g v_g w v_dc i_g s ↔
      ∀ t ∈ s,
        v_dc t ≠ 0 ∧
        ∃ (w' v_dc' : ℝ) (i_g' : EuclideanSpace ℝ (Fin 2)),
          HasDerivAt w w' t ∧
          HasDerivAt v_dc v_dc' t ∧
          HasDerivAt i_g i_g' t ∧
          M * w' = -D * w t + τ_m t - τ_l t ∧
          C_dc * v_dc' = -G_dc * v_dc t - (w t / v_dc t) * τ_m t + ⟪m_g t, i_g t⟫_ℝ ∧
          L_g • i_g' = -(impedanceLin R_g L_g ω₀ (i_g t)) + v_g t - v_dc t • m_g t := by
  rw [IsDriveSolution]

/-- **Instantaneous power balance for the average-switch drive model**: along any solution of the
drive ODEs, internal coupling terms `w \tau_m` and `v_{dc} m_g^T i_g` cancel identically, yielding
`d/dt E(t) = -D w^2 - G_{dc} v_{dc}^2 - R_g ‖i_g‖^2 + P_g - w \tau_l`. -/
theorem drive_energy_balance {M D C_dc G_dc L_g R_g ω₀ : ℝ}
    {τ_m τ_l : ℝ → ℝ} {m_g v_g : ℝ → EuclideanSpace ℝ (Fin 2)}
    {w v_dc : ℝ → ℝ} {i_g : ℝ → EuclideanSpace ℝ (Fin 2)} {s : Set ℝ}
    (hsol : IsDriveSolution M D C_dc G_dc L_g R_g ω₀ τ_m τ_l m_g v_g w v_dc i_g s)
    {t : ℝ} (ht : t ∈ s) :
    HasDerivAt (fun τ ↦ driveEnergy M C_dc L_g (w τ) (v_dc τ) (i_g τ))
      (-D * w t ^ 2 - G_dc * v_dc t ^ 2 - R_g * ‖i_g t‖ ^ 2 +
        activePower (v_g t) (i_g t) - w t * τ_l t) t := by
  obtain ⟨hvne, w', v_dc', i_g', hw, hv, hi, hMw, hCv, hLi⟩ := hsol t ht
  have hw2 : HasDerivAt (fun τ ↦ M * w τ ^ 2) (M * (2 * w t ^ (2 - 1) * w')) t :=
    (hw.pow 2).const_mul M
  have hv2 : HasDerivAt (fun τ ↦ C_dc * v_dc τ ^ 2)
      (C_dc * (2 * v_dc t ^ (2 - 1) * v_dc')) t :=
    (hv.pow 2).const_mul C_dc
  have hi2 : HasDerivAt (fun τ ↦ L_g * ‖i_g τ‖ ^ 2) (L_g * (2 * ⟪i_g t, i_g'⟫_ℝ)) t :=
    (hi.norm_sq).const_mul L_g
  have hsum := ((hw2.fun_add hv2).fun_add hi2).const_mul (1 / 2 : ℝ)
  have hMi : L_g * ⟪i_g t, i_g'⟫_ℝ = ⟪i_g t, L_g • i_g'⟫_ℝ := by
    rw [inner_smul_right]
  have hinner_Li : ⟪i_g t, L_g • i_g'⟫_ℝ =
      -R_g * ‖i_g t‖ ^ 2 + ⟪v_g t, i_g t⟫_ℝ - v_dc t * ⟪m_g t, i_g t⟫_ℝ := by
    rw [hLi, inner_sub_right, inner_add_right, inner_neg_right, inner_self_impedanceLin,
      inner_smul_right, real_inner_comm (i_g t) (v_g t), real_inner_comm (i_g t) (m_g t)]
    ring
  have hderiv_eq : (1 / 2 : ℝ) * (M * (2 * w t ^ (2 - 1) * w') +
      C_dc * (2 * v_dc t ^ (2 - 1) * v_dc') + L_g * (2 * ⟪i_g t, i_g'⟫_ℝ)) =
      -D * w t ^ 2 - G_dc * v_dc t ^ 2 - R_g * ‖i_g t‖ ^ 2 +
        activePower (v_g t) (i_g t) - w t * τ_l t := by
    have h1 : M * (2 * w t ^ (2 - 1) * w') = 2 * w t * (M * w') := by
      simp only [Nat.add_one_sub_one, pow_one]; ring
    have h2 : C_dc * (2 * v_dc t ^ (2 - 1) * v_dc') = 2 * v_dc t * (C_dc * v_dc') := by
      simp only [Nat.add_one_sub_one, pow_one]; ring
    have h3 : L_g * (2 * ⟪i_g t, i_g'⟫_ℝ) = 2 * ⟪i_g t, L_g • i_g'⟫_ℝ := by
      rw [← hMi]; ring
    rw [h1, h2, h3, hMw, hCv, hinner_Li, activePower_def]
    have hcancel : v_dc t * (w t / v_dc t * τ_m t) = w t * τ_m t := by
      field_simp [hvne]
    linear_combination -hcancel
  have hfn : (fun τ ↦ (1 / 2 : ℝ) * ((M * w τ ^ 2 + C_dc * v_dc τ ^ 2) + L_g * ‖i_g τ‖ ^ 2)) =
      (fun τ ↦ driveEnergy M C_dc L_g (w τ) (v_dc τ) (i_g τ)) := by
    ext τ
    rw [driveEnergy_def, add_assoc]
  rw [hfn, hderiv_eq] at hsum
  exact hsum

end Papers.arxiv_2504_10360
