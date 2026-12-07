module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Wang, Victor Solo, "Tangent Space
   Parametrization for Stochastic Differential Equations on SO(n)", arXiv:2504.12650 (v1),
   https://arxiv.org/abs/2504.12650v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_12650.Correction

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Papers.arxiv_2504_12650.Geometry

/-!
# Formalization Notes Counterexamples on $\mathrm{SO}(2)$

This module constructs explicit compiling counterexamples on $\mathrm{SO}(2)$ documenting the
typographical errors identified in Xi Wang and Victor Solo, *Tangent Space Parametrization for
Stochastic Differential Equations on SO(n)* (`arXiv:2504.12650v1`):

1. **Section II-A (`main_new.tex`, line 130) tangent projection formula**:
   The source writes $\Pi_R(X) = \frac{1}{2}(A - R^T A^T R)$ instead of
   $\Pi_R(A) = \frac{1}{2}(A - R A^T R)$. For the quarter-turn rotation
   $R_{\pi/2} = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix} \in \mathrm{SO}(2)$ and
   $A = E_{00} = \begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix}$, the source formula yields
   $\frac{1}{2} \begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix} \notin T_{R_{\pi/2}}\mathrm{SO}(2)$
   (it lies in $N_{R_{\pi/2}}\mathrm{SO}(2)$), whereas `tangentProjSO R A` lies in
   $T_{R_{\pi/2}}\mathrm{SO}(2)$.
2. **Theorem 1 (`main_new.tex`, line 165) normal space membership phrasing**:
   The source states "the normal correction term $\mathbf{C}_0 \in N_{R_0}\mathrm{SO}(n)$" for
   $\mathbf{C} = \sqrt{I - Z^T Z} - I$. While $\mathbf{C} \in \mathrm{Sym}(n)$ and
   $R_0 \mathbf{C} \in N_{R_0}\mathrm{SO}(n)$, $\mathbf{C}$ itself does not lie in
   $N_{R_0}\mathrm{SO}(n)$ when $R_0 = R_{\pi/2}$ and
   $Z = \begin{pmatrix} 0 & 1/2 \\ -1/2 & 0 \end{pmatrix} \in \mathfrak{so}(2)$.
3. **Section V-B (`main_new.tex`, line 358) Stratonovich-to-Itô drift factor**:
   For $B_{rs}(R) = \tau(R) D_{rs}$ ($r < s$) with
   $\tau(R) = \frac{1}{2} - \frac{1}{2n}\mathrm{tr}(R)$, the source writes
   $\frac{\tau(R)}{2n}(R - R^T)$ in $B_{o,I}$, whereas the exact Stratonovich-to-Itô correction
   $\frac{1}{2} \sum_{r < s} K_{rs}(R)$ equals $\frac{\tau(R)}{4n}(R - R^T)$. On $\mathrm{SO}(2)$
   at $R = R_{\pi/2}$, these two expressions are distinct.

## Main declarations

- `Papers.arxiv_2504_12650.quarterTurnSO2`: quarter-turn rotation matrix in $\mathrm{SO}(2)$.
- `Papers.arxiv_2504_12650.sourceTangentProjTypo_not_mem_tangentSpaceSO`:
  refutation of $\frac{1}{2}(A - R^T A^T R) \in T_R \mathrm{SO}(2)$.
- `Papers.arxiv_2504_12650.taspCorrection_not_mem_normalSpaceSO`:
  refutation of $\mathbf{C} \in N_{R_0}\mathrm{SO}(2)$ (contrasted with
  $R_0 \mathbf{C} \in N_{R_0}\mathrm{SO}(2)$).
- `Papers.arxiv_2504_12650.stateDepItoCorrection_ne_sourceTypo`:
  refutation of the $\frac{\tau(R)}{2n}(R - R^T)$ coefficient on $\mathrm{SO}(2)$.
-/

public section

noncomputable section

open Matrix
open scoped MatrixOrder

namespace Papers.arxiv_2504_12650

/-- The $2 \times 2$ quarter-turn matrix $\begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$. -/
def quarterTurnMat : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(0 : ℝ), -1; 1, 0]

/-- `quarterTurnMat` belongs to $\mathrm{SO}(2)$. -/
theorem quarterTurnMat_mem_specialOrthogonalGroup :
    quarterTurnMat ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff']
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [quarterTurnMat, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [quarterTurnMat, Matrix.det_fin_two]

/-- Quarter-turn element $R_{\pi/2} \in \mathrm{SO}(2)$. -/
def quarterTurnSO2 : Matrix.specialOrthogonalGroup (Fin 2) ℝ :=
  ⟨quarterTurnMat, quarterTurnMat_mem_specialOrthogonalGroup⟩

/-- **Discrepancy 1 counterexample (`main_new.tex`, line 130)**:
For $R = R_{\pi/2} \in \mathrm{SO}(2)$ and $A = E_{00}$, the source formula
$\frac{1}{2}(A - R^T A^T R)$ does not lie in $T_R \mathrm{SO}(2)$ (whereas `tangentProjSO R A`
does). -/
theorem sourceTangentProjTypo_not_mem_tangentSpaceSO :
    let R := quarterTurnSO2
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single 0 0 1
    ((1 / 2 : ℝ) • (A - (R : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * Aᵀ * (R : Matrix (Fin 2) (Fin 2) ℝ))) ∉
      tangentSpaceSO R ∧
    tangentProjSO R A ∈ tangentSpaceSO R := by
  intro R A
  refine ⟨?_, tangentProjSO_mem_tangentSpaceSO R A⟩
  rintro ⟨Z, hZ, hEq⟩
  have hZ10 : Z 1 0 = -Z 0 1 := by
    have := congrFun (congrFun (mem_skewSymmSubmodule_iff.mp hZ) 0) 1
    simpa [Matrix.transpose_apply, Matrix.neg_apply] using this
  have h00 := congrFun (congrFun hEq 0) 0
  have h11 := congrFun (congrFun hEq 1) 1
  simp only [LinearMap.mulLeft_apply, R, quarterTurnSO2, A,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.single_apply, Fin.sum_univ_two, smul_eq_mul] at h00 h11
  norm_num [quarterTurnMat] at h00 h11
  linarith

/-- **Discrepancy 2 counterexample (`main_new.tex`, line 165)**:
For $R_0 = R_{\pi/2} \in \mathrm{SO}(2)$ and $Z = \frac{1}{2} D_{01} \in \mathfrak{so}(2)$,
$\mathbf{C} = \sqrt{I - Z^T Z} - I$ does not belong to $N_{R_0}\mathrm{SO}(2)$, whereas
$R_0 \mathbf{C} \in N_{R_0}\mathrm{SO}(2)$. -/
theorem taspCorrection_not_mem_normalSpaceSO :
    let R₀ := quarterTurnSO2
    let Z : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • skewBasisElem 0 1
    taspCorrection Z ∉ normalSpaceSO R₀ ∧
    (R₀ : Matrix (Fin 2) (Fin 2) ℝ) * taspCorrection Z ∈ normalSpaceSO R₀ := by
  intro R₀ Z
  refine ⟨?_, mul_taspCorrection_mem_normalSpaceSO R₀ Z⟩
  rintro ⟨C, hC, hEq⟩
  have h1sub : 1 - Zᵀ * Z = (3 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Z, skewBasisElem_def, Matrix.mul_apply, Matrix.single_apply] <;>
      norm_num
  have hcand_nonneg :
      (0 : Matrix (Fin 2) (Fin 2) ℝ) ≤ Real.sqrt (3 / 4) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [Matrix.nonneg_iff_posSemidef]
    exact Matrix.PosSemidef.one.smul (Real.sqrt_nonneg _)
  have hcand_sq :
      (Real.sqrt (3 / 4) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
        (Real.sqrt (3 / 4) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 1 - Zᵀ * Z := by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      Real.mul_self_sqrt (by norm_num), h1sub]
  have hsqrt : CFC.sqrt (1 - Zᵀ * Z) = Real.sqrt (3 / 4) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [← hcand_sq]
    exact CFC.sqrt_mul_self _ hcand_nonneg
  have hC01 : C 0 1 = C 1 0 := by
    have := congrFun (congrFun (mem_symmSubmodule_iff.mp hC) 1) 0
    simpa [Matrix.transpose_apply] using this
  have h00 := congrFun (congrFun hEq 0) 0
  have h11 := congrFun (congrFun hEq 1) 1
  simp [LinearMap.mulLeft_apply, R₀, quarterTurnSO2, quarterTurnMat, taspCorrection_def, hsqrt,
    vecMul, dotProduct] at h00 h11
  have hsqrt_ne : Real.sqrt (3 / 4) ≠ 1 := by
    intro h
    have hsq := congrArg (fun x : ℝ ↦ x ^ 2) h
    rw [Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq
  rw [Real.sqrt_div (by norm_num)] at hsqrt_ne
  exact hsqrt_ne (by linarith)

/-- **Discrepancy 3 counterexample (`main_new.tex`, line 358)**:
On $\mathrm{SO}(2)$ at $R = R_{\pi/2}$, the true Stratonovich-to-Itô drift correction
$\frac{1}{2} \sum_{r < s} K_{rs}(R) = \frac{\tau(R)}{4n}(R - R^T)$ differs from the source's
$\frac{\tau(R)}{2n}(R - R^T)$. -/
theorem stateDepItoCorrection_ne_sourceTypo :
    let R := quarterTurnMat
    (stateDepNoiseScale R / (4 * (2 : ℝ))) • (R - Rᵀ) ≠
      (stateDepNoiseScale R / (2 * (2 : ℝ))) • (R - Rᵀ) := by
  intro R hEq
  have h01 := congrFun (congrFun hEq 0) 1
  simp only [R, quarterTurnMat, stateDepNoiseScale_def, Matrix.trace, Matrix.diag_apply,
    Matrix.smul_apply, Matrix.sub_apply, Matrix.transpose_apply, Fin.sum_univ_two,
    smul_eq_mul] at h01
  norm_num at h01

end Papers.arxiv_2504_12650
