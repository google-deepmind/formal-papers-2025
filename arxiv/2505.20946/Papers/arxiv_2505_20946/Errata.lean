module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caner Tanış, Yasin Asar, "Almost Unbiased
   Liu Type Estimator in Bell Regression Model: Theory, Simulation and Application",
   arXiv:2505.20946, https://arxiv.org/abs/2505.20946v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_20946.Comparisons

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Formalization Notes Counterexamples and Joint Non-Vacuity Witnesses

Constructs concrete, non-degenerate Bell regression spectral models (`BellSpectralSetup`) and
proves:

1. **Joint intended-domain non-vacuity** (`exists_joint_nonvacuous_aulte_lt_lte`,
   `exists_joint_nonvacuous_maulte_lt_lte`, `exists_joint_nonvacuous_maulte_lt_aulte`): on a
   non-diagonal $2 \times 2$ Bell regression model ($Q$ an orthogonal Givens rotation with
   $Q_{01} \ne 0$, distinct eigenvalues $\lambda = (4, 1)$, and $\beta = (2, 1) \ne 0$), the
   repaired theorem hypotheses are simultaneously satisfied and yield strict superiority.
2. **Compiling counterexamples for `arXiv:2505.20946` Section 3 statement discrepancies**:
   - `counterexample_sb_LTE_AULTE` (`Theorem \ref{sb:LTE:AULTE}`, Eq. (30)): missing
     $k + d \ne 0$ and $\beta \ne 0$; at $d = -k$, $(\lambda_j - d)(\lambda_j + d + 2k) > 0$ holds
     yet the squared-bias difference vanishes.
   - `counterexample_sb_LTE_MAULTE` (`Theorem \ref{sb:LTE:MAULTE}`, Eqs. (31)–(32)): sign
     inversion in root analysis; on the stated interval $(-k, \lambda_j)$, MAULTE has strictly
     *larger* squared bias than LTE.
   - `counterexample_sb_AULTE_MAULTE` (`Theorem \ref{sb:AULTE:MAULTE}`, Eqs. (33)–(34)): missing
     square inside $\sqrt{2(\lambda_j + k)}$ and sign inversion in root analysis; at $d = 9/10$
     with $k = 1$, $d$ lies in the stated interval yet MAULTE has strictly *larger* squared bias
     than AULTE.
   - `counterexample_MMSE_LTE_MAULTE` (`Theorem \ref{MMSE:LTE:MAULTE}`): sign error in roots
     ($k \pm \sqrt{2}(\lambda_j + k)$ instead of $-k \pm \sqrt{2}(\lambda_j + k)$) and omission of
     $d \ne \lambda_j$; at $k = 10, d = 10, \lambda_0 = 1/10$, $d$ lies in the stated interval yet
     $S_2$ fails to be positive definite, and at $d = \lambda_0$ the spectral entry vanishes.
   - `counterexample_mmse_AULTE_MAULTE` (`Theorem \ref{mmse:AULTE:MAULTE}`): omission of
     $d \ne \lambda_j$; at $d = \lambda_1$, $(k + d)(2\lambda_j + k - d) > 0$ holds for all $j$
     yet $S_3$ is singular and fails to be positive definite.
-/

@[expose] public section

open scoped Matrix BigOperators

namespace Papers.arxiv_2505_20946

/-! ### Non-Degenerate Bell Spectral Models -/

/-- Orthogonal Givens rotation matrix
$Q = \frac{1}{5}\begin{pmatrix} 3 & -4 \\ 4 & 3 \end{pmatrix}$. -/
noncomputable def rotMatrix2 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(3 : ℝ) / 5, -(4 : ℝ) / 5; (4 : ℝ) / 5, (3 : ℝ) / 5]

/-- Positive eigenvalue vector $\lambda = (4, 1)$ for `nonDegenerateBellSetup2`. -/
noncomputable def eigVals2 : Fin 2 → ℝ := ![4, 1]

/-- Nonzero regression parameter vector $\beta = (2, 1)$ for `nonDegenerateBellSetup2`. -/
noncomputable def betaVec2 : Fin 2 → ℝ := ![2, 1]

/-- Non-diagonal positive definite Fisher information matrix
$V = Q \mathrm{diag}(4, 1) Q^\top$. -/
noncomputable def fisherMat2 : Matrix (Fin 2) (Fin 2) ℝ :=
  rotMatrix2 * Matrix.diagonal eigVals2 * rotMatrix2ᵀ

/-- A concrete non-diagonal $2 \times 2$ Bell regression spectral model with orthogonal rotation
$Q = \frac{1}{5}\begin{pmatrix} 3 & -4 \\ 4 & 3 \end{pmatrix}$, eigenvalues $\lambda = (4, 1)$,
and true parameter $\beta = (2, 1) \ne 0$. -/
noncomputable def nonDegenerateBellSetup2 : BellSpectralSetup 2 where
  V := fisherMat2
  Q := rotMatrix2
  lam := eigVals2
  beta := betaVec2
  orthogonal_left := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotMatrix2, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  orthogonal_right := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotMatrix2, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  spectral_diag := by
    have horth : rotMatrix2ᵀ * rotMatrix2 = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [rotMatrix2, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    calc
      rotMatrix2ᵀ * fisherMat2 * rotMatrix2
        = (rotMatrix2ᵀ * rotMatrix2) * Matrix.diagonal eigVals2 * (rotMatrix2ᵀ * rotMatrix2) := by
            simp [fisherMat2, Matrix.mul_assoc]
      _ = Matrix.diagonal eigVals2 := by simp [horth]
  lam_pos := by
    intro j
    fin_cases j <;> simp [eigVals2]

lemma nonDegenerateBellSetup2_beta_ne_zero : nonDegenerateBellSetup2.beta ≠ 0 := by
  intro h0
  have h := congrFun h0 0
  simp [nonDegenerateBellSetup2, betaVec2] at h

lemma nonDegenerateBellSetup2_V_non_diagonal : nonDegenerateBellSetup2.V 0 1 ≠ 0 := by
  simp [nonDegenerateBellSetup2, fisherMat2, rotMatrix2, eigVals2, Matrix.mul_apply,
    Matrix.vecMul, Matrix.vecHead, Matrix.vecTail, Fin.sum_univ_two]
  norm_num

/-- A $1 \times 1$ Bell regression spectral model with eigenvalue $\lambda_0 > 0$ and true
parameter $\beta_0$. -/
noncomputable def singletonBellSetup (lam₀ beta₀ : ℝ) (hlam : 0 < lam₀) :
    BellSpectralSetup 1 where
  V := Matrix.diagonal fun _ ↦ lam₀
  Q := 1
  lam := fun _ ↦ lam₀
  beta := fun _ ↦ beta₀
  orthogonal_left := by simp
  orthogonal_right := by simp
  spectral_diag := by simp
  lam_pos := fun _ ↦ hlam

/-! ### Joint Intended-Domain Non-Vacuity Witnesses -/

/-- Joint intended-domain non-vacuity for `squaredBias_aulte_lt_lte` and `variance_aulte_lt_lte`:
on the non-diagonal $2 \times 2$ model `nonDegenerateBellSetup2` with $k = 1$ and $d = -2$, all
hypotheses hold simultaneously and both squared bias and scalar variance strictly improve. -/
theorem exists_joint_nonvacuous_aulte_lt_lte :
    ∃ (S : BellSpectralSetup 2) (k d : ℝ),
      S.beta ≠ 0 ∧ S.V 0 1 ≠ 0 ∧ 0 < k ∧ k + d ≠ 0 ∧
      (∀ j : Fin 2, 0 < (S.lam j - d) * (S.lam j + d + 2 * k)) ∧
      (∀ j : Fin 2, 0 < -(k + d) * (2 * S.lam j + 3 * k + d)) ∧
      0 < lteSquaredBias S.V k d S.beta - aulteSquaredBias S.V k d S.beta ∧
      0 < lteVariance S.V k d - aulteVariance S.V k d := by
  refine ⟨nonDegenerateBellSetup2, 1, -2,
    nonDegenerateBellSetup2_beta_ne_zero, nonDegenerateBellSetup2_V_non_diagonal,
    by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · intro j
    fin_cases j
    · simp only [nonDegenerateBellSetup2, eigVals2, Fin.zero_eta, Matrix.cons_val_zero, Fin.isValue]
      norm_num
    · simp only [nonDegenerateBellSetup2, eigVals2, Fin.mk_one, Matrix.cons_val_one, Fin.isValue]
      norm_num
  · intro j
    fin_cases j
    · simp only [nonDegenerateBellSetup2, eigVals2, Fin.zero_eta, Matrix.cons_val_zero, Fin.isValue]
      norm_num
    · simp only [nonDegenerateBellSetup2, eigVals2, Fin.mk_one, Matrix.cons_val_one, Fin.isValue]
      norm_num
  · refine squaredBias_aulte_lt_lte nonDegenerateBellSetup2 (by norm_num) (-2) (by norm_num)
      nonDegenerateBellSetup2_beta_ne_zero fun j ↦ ?_
    fin_cases j
    · simp only [nonDegenerateBellSetup2, eigVals2, Fin.zero_eta, Matrix.cons_val_zero, Fin.isValue]
      norm_num
    · simp only [nonDegenerateBellSetup2, eigVals2, Fin.mk_one, Matrix.cons_val_one, Fin.isValue]
      norm_num
  · refine variance_aulte_lt_lte nonDegenerateBellSetup2 (by norm_num) (-2) fun j ↦ ?_
    fin_cases j
    · simp only [nonDegenerateBellSetup2, eigVals2, Fin.zero_eta, Matrix.cons_val_zero, Fin.isValue]
      norm_num
    · simp only [nonDegenerateBellSetup2, eigVals2, Fin.mk_one, Matrix.cons_val_one, Fin.isValue]
      norm_num

/-- Joint intended-domain non-vacuity for `squaredBias_maulte_lt_lte`: on `nonDegenerateBellSetup2`
with $k = 1$ and $d = -3/2$, all hypotheses hold and MAULTE strictly improves squared bias over
LTE. -/
theorem exists_joint_nonvacuous_maulte_lt_lte :
    ∃ (p : ℕ) (S : BellSpectralSetup p) (k d : ℝ),
      S.beta ≠ 0 ∧ 0 < k ∧
      (∀ j : Fin p,
        (-S.lam j - 2 * k < d ∧ d < -k) ∨ (S.lam j < d ∧ d < 2 * S.lam j + k)) ∧
      0 < lteSquaredBias S.V k d S.beta - maulteSquaredBias S.V k d S.beta := by
  refine ⟨2, nonDegenerateBellSetup2, 1, -(3 : ℝ) / 2,
    nonDegenerateBellSetup2_beta_ne_zero, by norm_num, ?_, ?_⟩
  · intro j
    fin_cases j
    · left
      simp only [nonDegenerateBellSetup2, eigVals2, Fin.zero_eta, Matrix.cons_val_zero, Fin.isValue]
      norm_num
    · left
      simp only [nonDegenerateBellSetup2, eigVals2, Fin.mk_one, Matrix.cons_val_one, Fin.isValue]
      norm_num
  · refine squaredBias_maulte_lt_lte nonDegenerateBellSetup2 (by norm_num) (-(3 : ℝ) / 2)
      nonDegenerateBellSetup2_beta_ne_zero fun j ↦ ?_
    fin_cases j
    · left
      simp only [nonDegenerateBellSetup2, eigVals2, Fin.zero_eta, Matrix.cons_val_zero, Fin.isValue]
      norm_num
    · left
      simp only [nonDegenerateBellSetup2, eigVals2, Fin.mk_one, Matrix.cons_val_one, Fin.isValue]
      norm_num

/-- Joint intended-domain non-vacuity for `squaredBias_maulte_lt_aulte`: on
`nonDegenerateBellSetup2` with $k = 4$ and $d = 5$, all hypotheses hold and MAULTE strictly
improves squared bias over AULTE. -/
theorem exists_joint_nonvacuous_maulte_lt_aulte :
    ∃ (p : ℕ) (S : BellSpectralSetup p) (k d : ℝ),
      S.beta ≠ 0 ∧ 0 < k ∧
      (∀ j : Fin p,
        (-S.lam j - 2 * k < d ∧ d < S.lam j - Real.sqrt 2 * (S.lam j + k)) ∨
        (S.lam j < d ∧ d < S.lam j + Real.sqrt 2 * (S.lam j + k))) ∧
      0 < aulteSquaredBias S.V k d S.beta - maulteSquaredBias S.V k d S.beta := by
  have hrt : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hcond : ∀ j : Fin 2,
      (-nonDegenerateBellSetup2.lam j - 2 * 4 < (5 : ℝ) ∧
        (5 : ℝ) <
          nonDegenerateBellSetup2.lam j - Real.sqrt 2 * (nonDegenerateBellSetup2.lam j + 4)) ∨
      (nonDegenerateBellSetup2.lam j < (5 : ℝ) ∧
        (5 : ℝ) <
          nonDegenerateBellSetup2.lam j + Real.sqrt 2 * (nonDegenerateBellSetup2.lam j + 4)) := by
    intro j
    right
    fin_cases j
    · simp only [nonDegenerateBellSetup2, eigVals2, Fin.zero_eta, Matrix.cons_val_zero, Fin.isValue]
      exact ⟨by norm_num, by nlinarith⟩
    · simp only [nonDegenerateBellSetup2, eigVals2, Fin.mk_one, Matrix.cons_val_one,
        Matrix.cons_val_zero, Fin.isValue]
      exact ⟨by norm_num, by nlinarith⟩
  exact ⟨2, nonDegenerateBellSetup2, 4, 5,
    nonDegenerateBellSetup2_beta_ne_zero, by norm_num, hcond,
    squaredBias_maulte_lt_aulte nonDegenerateBellSetup2 (by norm_num) 5
      nonDegenerateBellSetup2_beta_ne_zero hcond⟩

/-! ### Compiling Counterexamples for Section 3 Source Discrepancies -/

/-- **Counterexample 1 (`Theorem \ref{sb:LTE:AULTE}`, `arXiv:2505.20946` Section 3)**:
on `nonDegenerateBellSetup2` (`S.beta ≠ 0`, `k = 1 > 0`), taking $d = -k = -1$ satisfies
$(\lambda_j - d)(\lambda_j + d + 2k) > 0$ for all $j$, yet the squared-bias difference is $0$
(not strictly positive). -/
theorem counterexample_sb_LTE_AULTE :
    let S := nonDegenerateBellSetup2
    let k : ℝ := 1
    let d : ℝ := -1
    S.beta ≠ 0 ∧ 0 < k ∧
      (∀ j : Fin 2, 0 < (S.lam j - d) * (S.lam j + d + 2 * k)) ∧
      lteSquaredBias S.V k d S.beta - aulteSquaredBias S.V k d S.beta = 0 := by
  refine ⟨nonDegenerateBellSetup2_beta_ne_zero, by norm_num, ?_, ?_⟩
  · intro j
    fin_cases j
    · simp only [nonDegenerateBellSetup2, eigVals2, Fin.zero_eta, Matrix.cons_val_zero, Fin.isValue]
      norm_num
    · simp only [nonDegenerateBellSetup2, eigVals2, Fin.mk_one, Matrix.cons_val_one, Fin.isValue]
      norm_num
  · rw [squaredBias_lte_sub_aulte_eq nonDegenerateBellSetup2 (by norm_num) (-1)]
    norm_num

/-- **Counterexample 2 (`Theorem \ref{sb:LTE:MAULTE}`, `arXiv:2505.20946` Section 3)**:
on `nonDegenerateBellSetup2` (`S.beta ≠ 0`, `k = 1 > 0`), taking $d = 0$ lies in the paper's
stated interval $(-k, \lambda_j)$ for every $j$, yet MAULTE has strictly *larger* squared bias
than LTE. -/
theorem counterexample_sb_LTE_MAULTE :
    let S := nonDegenerateBellSetup2
    let k : ℝ := 1
    let d : ℝ := 0
    S.beta ≠ 0 ∧ 0 < k ∧
      (∀ j : Fin 2, -k < d ∧ d < S.lam j) ∧
      lteSquaredBias S.V k d S.beta - maulteSquaredBias S.V k d S.beta < 0 := by
  refine ⟨nonDegenerateBellSetup2_beta_ne_zero, by norm_num, ?_, ?_⟩
  · intro j
    fin_cases j <;> simp [nonDegenerateBellSetup2, eigVals2]
  · rw [squaredBias_lte_sub_maulte_eq nonDegenerateBellSetup2 (by norm_num) 0, Fin.sum_univ_two]
    simp [nonDegenerateBellSetup2, BellSpectralSetup.alpha_def, rotMatrix2, eigVals2, betaVec2,
      lteMaulteBiasPoly_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    norm_num

/-- **Counterexample 3 (`Theorem \ref{sb:AULTE:MAULTE}`, `arXiv:2505.20946` Section 3)**:
on `nonDegenerateBellSetup2` (`S.beta ≠ 0`, `k = 1 > 0`), taking $d = 9/10$ lies in the paper's
stated interval $(\lambda_j - \sqrt{2(\lambda_j + k)}, \lambda_j)$ (and also
$(\lambda_j - \sqrt{2}(\lambda_j + k), \lambda_j)$) for every $j$, yet MAULTE has strictly
*larger* squared bias than AULTE. -/
theorem counterexample_sb_AULTE_MAULTE :
    let S := nonDegenerateBellSetup2
    let k : ℝ := 1
    let d : ℝ := (9 : ℝ) / 10
    S.beta ≠ 0 ∧ 0 < k ∧
      (∀ j : Fin 2,
        S.lam j - Real.sqrt (2 * (S.lam j + k)) < d ∧ d < S.lam j) ∧
      aulteSquaredBias S.V k d S.beta - maulteSquaredBias S.V k d S.beta < 0 := by
  refine ⟨nonDegenerateBellSetup2_beta_ne_zero, by norm_num, ?_, ?_⟩
  · intro j
    fin_cases j
    · simp only [nonDegenerateBellSetup2, eigVals2, Fin.zero_eta, Matrix.cons_val_zero, Fin.isValue]
      refine ⟨?_, by norm_num⟩
      have hsq : Real.sqrt (2 * (4 + 1)) = Real.sqrt 10 := by norm_num
      have hlt : (31 : ℝ) / 10 < Real.sqrt 10 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 31 / 10)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith
    · simp only [nonDegenerateBellSetup2, eigVals2, Fin.mk_one, Matrix.cons_val_one,
        Matrix.cons_val_zero, Fin.isValue]
      refine ⟨?_, by norm_num⟩
      have hsq : Real.sqrt (2 * (1 + 1)) = Real.sqrt 4 := by norm_num
      have hlt : (1 : ℝ) / 10 < Real.sqrt 4 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 10)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith
  · rw [squaredBias_aulte_sub_maulte_eq nonDegenerateBellSetup2 (by norm_num) ((9 : ℝ) / 10),
      Fin.sum_univ_two]
    simp [nonDegenerateBellSetup2, BellSpectralSetup.alpha_def, rotMatrix2, eigVals2, betaVec2,
      aulteMaulteBiasPoly_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    norm_num

/-- **Counterexample 4a (`Theorem \ref{MMSE:LTE:MAULTE}`, sign error in roots)**:
on a genuine $1 \times 1$ Bell regression model with $\lambda_0 = 1/10 > 0$, $k = 10 > 0$, and
$d = 10$, $d$ lies in the paper's stated interval
$(k - \sqrt{2}(\lambda_0 + k), k + \sqrt{2}(\lambda_0 + k))$, yet $S_2$ fails to be positive
definite. -/
theorem counterexample_MMSE_LTE_MAULTE_root_sign :
    let S := singletonBellSetup ((1 : ℝ) / 10) 1 (by norm_num)
    let k : ℝ := 10
    let d : ℝ := 10
    0 < k ∧
      (∀ j : Fin 1,
        k - Real.sqrt 2 * (S.lam j + k) < d ∧ d < k + Real.sqrt 2 * (S.lam j + k)) ∧
      ¬ (covDiffLteMaulte S.V k d).PosDef := by
  have hrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨by norm_num, ?_, ?_⟩
  · intro j
    fin_cases j
    simp [singletonBellSetup]
    nlinarith
  · intro hpd
    rw [covDiffLteMaulte_eq_spectralDiag _ (by norm_num) 10,
      BellSpectralSetup.spectralDiag_posDef_iff] at hpd
    have h0 := hpd 0
    simp [singletonBellSetup] at h0
    norm_num at h0

/-- **Counterexample 4b (`Theorem \ref{MMSE:LTE:MAULTE}`, omitted $d \ne \lambda_j$)**:
on `nonDegenerateBellSetup2` with $k = 1 > 0$, taking $d = \lambda_1 = 1$ lies inside the
repaired root interval $(-k - \sqrt{2}(\lambda_j + k), -k + \sqrt{2}(\lambda_j + k))$ for all
$j$, yet $S_2$ has a zero eigenvalue and is not positive definite. -/
theorem counterexample_MMSE_LTE_MAULTE_singular :
    let S := nonDegenerateBellSetup2
    let k : ℝ := 1
    let d : ℝ := 1
    0 < k ∧
      (∀ j : Fin 2,
        -k - Real.sqrt 2 * (S.lam j + k) < d ∧ d < -k + Real.sqrt 2 * (S.lam j + k)) ∧
      ¬ (covDiffLteMaulte S.V k d).PosDef := by
  have hrt : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨by norm_num, ?_, ?_⟩
  · intro j
    fin_cases j
    · simp only [nonDegenerateBellSetup2, eigVals2, Fin.zero_eta, Matrix.cons_val_zero, Fin.isValue]
      exact ⟨by nlinarith, by nlinarith⟩
    · simp only [nonDegenerateBellSetup2, eigVals2, Fin.mk_one, Matrix.cons_val_one,
        Matrix.cons_val_zero, Fin.isValue]
      exact ⟨by nlinarith, by nlinarith⟩
  · intro hpd
    rw [covDiffLteMaulte_eq_spectralDiag _ (by norm_num) 1,
      BellSpectralSetup.spectralDiag_posDef_iff] at hpd
    have h1 := hpd 1
    simp [nonDegenerateBellSetup2, eigVals2] at h1

/-- **Counterexample 4c (`Theorem \ref{MMSE:LTE:MAULTE}`, omitted $k + d \ne 0$)**:
on `nonDegenerateBellSetup2` with $k = 1 > 0$, taking $d = -k = -1$ lies at the center of the
repaired root interval $(-k - \sqrt{2}(\lambda_j + k), -k + \sqrt{2}(\lambda_j + k))$ with
$d \ne \lambda_j$ for all $j$, yet $S_2 = 0$ is not positive definite. -/
theorem counterexample_MMSE_LTE_MAULTE_mid_zero :
    let S := nonDegenerateBellSetup2
    let k : ℝ := 1
    let d : ℝ := -1
    0 < k ∧
      (∀ j : Fin 2,
        -k - Real.sqrt 2 * (S.lam j + k) < d ∧ d < -k + Real.sqrt 2 * (S.lam j + k) ∧
        d ≠ S.lam j) ∧
      ¬ (covDiffLteMaulte S.V k d).PosDef := by
  have hrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨by norm_num, ?_, ?_⟩
  · intro j
    fin_cases j
    · simp only [nonDegenerateBellSetup2, eigVals2, Fin.zero_eta, Matrix.cons_val_zero, Fin.isValue]
      exact ⟨by nlinarith, by nlinarith, by norm_num⟩
    · simp only [nonDegenerateBellSetup2, eigVals2, Fin.mk_one, Matrix.cons_val_one,
        Matrix.cons_val_zero, Fin.isValue]
      exact ⟨by nlinarith, by nlinarith, by norm_num⟩
  · intro hpd
    rw [covDiffLteMaulte_eq_spectralDiag _ (by norm_num) (-1),
      BellSpectralSetup.spectralDiag_posDef_iff] at hpd
    have h0 := hpd 0
    simp [nonDegenerateBellSetup2, eigVals2] at h0

/-- **Counterexample 5 (`Theorem \ref{mmse:AULTE:MAULTE}`, omitted $d \ne \lambda_j$)**:
on `nonDegenerateBellSetup2` with $k = 1 > 0$, taking $d = \lambda_1 = 1$ satisfies
$(k + d)(2\lambda_j + k - d) > 0$ for all $j$, yet $S_3$ has a zero eigenvalue and is not
positive definite. -/
theorem counterexample_mmse_AULTE_MAULTE :
    let S := nonDegenerateBellSetup2
    let k : ℝ := 1
    let d : ℝ := 1
    0 < k ∧
      (∀ j : Fin 2, 0 < (k + d) * (2 * S.lam j + k - d)) ∧
      ¬ (covDiffAulteMaulte S.V k d).PosDef := by
  refine ⟨by norm_num, ?_, ?_⟩
  · intro j
    fin_cases j
    · simp only [nonDegenerateBellSetup2, eigVals2, Fin.zero_eta, Matrix.cons_val_zero, Fin.isValue]
      norm_num
    · simp only [nonDegenerateBellSetup2, eigVals2, Fin.mk_one, Matrix.cons_val_one, Fin.isValue]
      norm_num
  · intro hpd
    rw [covDiffAulteMaulte_eq_spectralDiag _ (by norm_num) 1,
      BellSpectralSetup.spectralDiag_posDef_iff] at hpd
    have h1 := hpd 1
    simp [nonDegenerateBellSetup2, eigVals2] at h1

end Papers.arxiv_2505_20946
