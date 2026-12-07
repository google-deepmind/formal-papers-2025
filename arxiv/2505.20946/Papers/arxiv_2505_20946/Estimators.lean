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

public import Papers.arxiv_2505_20946.BellModel

import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Liu-Type, Almost Unbiased Liu-Type, and Modified AULTE Estimators in Bell Regression

Formalizes Subsections 2.1 (`\ref{sec:lte}`), 2.2 (`\ref{sec:new}`), and 2.3 (`\ref{sec:maulte}`)
of Tanış and Asar (`arXiv:2505.20946`):

- **Spectral functional calculus (`spectralDiag`)**: Simultaneous diagonalization
  $Q \mathrm{diag}(f_1, \dots, f_p) Q^\top$ for matrices commuting with $V = X^\top \widehat{W} X$,
  together with product, transpose, trace, quadratic-norm, and positive-definiteness rules.
- **Bell Liu-Type Estimator (LTE)** (`\ref{sec:lte}`, Eqs. (`\ref{LTE}`)–(`\ref{mse:LTE}`)):
  $\hat{\beta}_{\mathrm{LTE}} = V_{k^+}^{-1} V_{d^-} \hat{\beta}_{\mathrm{MLE}}$, its covariance
  matrix, bias vector, matrix mean squared error (MMSE), and scalar MSE.
- **Bell Almost Unbiased Liu-Type Estimator (AULTE)** (`\ref{sec:new}`,
  `Definition \ref{def:almost}`, Eqs. (16)–(`\ref{mse:AULTE}`)): general almost-unbiased
  transformation $\tilde{\beta} = (I - R)\hat{\beta}$, derivation of
  $\hat{\beta}_{\mathrm{AULTE}} = (I - (k+d)^2 V_{k^+}^{-2}) \hat{\beta}_{\mathrm{MLE}}$,
  covariance, bias, MMSE, and scalar MSE.
- **Bell Modified Almost Unbiased Liu-Type Estimator (MAULTE)** (`\ref{sec:maulte}`,
  Eqs. (23)–(`\ref{mse:MAULTE}`)):
  $\hat{\beta}_{\mathrm{MAULTE}} = (I - (k+d)^2 V_{k^+}^{-2})(I - (k+d) V_{k^+}^{-1})
  \hat{\beta}_{\mathrm{MLE}}$, cubic expansion, covariance, bias, MMSE, and scalar MSE.

## Main declarations

- `Papers.arxiv_2505_20946.BellSpectralSetup.spectralDiag`,
  `Papers.arxiv_2505_20946.BellSpectralSetup.spectralDiag_posDef_iff`: simultaneous orthogonal
  spectral calculus and positive-definiteness criterion.
- `Papers.arxiv_2505_20946.vDMinus`, `Papers.arxiv_2505_20946.vKPlus`: shifted Fisher matrices
  $V_{d^-} = V - d I$ and $V_{k^+} = V + k I$.
- `Papers.arxiv_2505_20946.lteMatrix`, `Papers.arxiv_2505_20946.lteEstimate`,
  `Papers.arxiv_2505_20946.lteBias`, `Papers.arxiv_2505_20946.lteCov`,
  `Papers.arxiv_2505_20946.lteMmse`, `Papers.arxiv_2505_20946.lteMse`,
  `Papers.arxiv_2505_20946.lteMse_eq_sum`: Bell LTE definitions and spectral MSE/bias/variance
  decompositions.
- `Papers.arxiv_2505_20946.almostUnbiasedEstimator`,
  `Papers.arxiv_2505_20946.aulteMatrix`, `Papers.arxiv_2505_20946.aulteEstimate`,
  `Papers.arxiv_2505_20946.aulteEstimate_eq_almostUnbiased`,
  `Papers.arxiv_2505_20946.aulteBias`, `Papers.arxiv_2505_20946.aulteCov`,
  `Papers.arxiv_2505_20946.aulteMmse`, `Papers.arxiv_2505_20946.aulteMse`,
  `Papers.arxiv_2505_20946.aulteMse_eq_sum`: almost unbiased estimator definition, Bell AULTE,
  and spectral MSE/bias/variance decompositions.
- `Papers.arxiv_2505_20946.maulteMatrix`, `Papers.arxiv_2505_20946.maulteEstimate`,
  `Papers.arxiv_2505_20946.maulteBias`, `Papers.arxiv_2505_20946.maulteCov`,
  `Papers.arxiv_2505_20946.maulteMmse`, `Papers.arxiv_2505_20946.maulteMse`,
  `Papers.arxiv_2505_20946.maulteMse_eq_sum`: Bell MAULTE definitions and spectral
  MSE/bias/variance decompositions.

## Source correspondence

From `main.tex` (`arXiv:2505.20946`):

- Subsection 2.1 (`\label{sec:lte}`, Eqs. (`\ref{LTE}`)–(`\ref{mse:LTE}`)): `vDMinus`, `vKPlus`,
  `lteMatrix`, `lteEstimate`, `lteCov`, `lteBias`, `lteMmse`, `lteMse`, `lteSquaredBias`,
  `lteVariance`, `lteMse_eq_sum`.
- Subsection 2.2 (`\label{sec:new}`, `Definition \ref{def:almost}`, Eqs. (16)–(`\ref{mse:AULTE}`)):
  `almostUnbiasedEstimator`, `aulteMatrix`, `aulteEstimate`, `aulteEstimate_eq_almostUnbiased`,
  `aulteCov`, `aulteBias`, `aulteMmse`, `aulteMse`, `aulteSquaredBias`, `aulteVariance`,
  `aulteMse_eq_sum`.
- Subsection 2.3 (`\label{sec:maulte}`, Eqs. (23)–(`\ref{mse:MAULTE}`)): `maulteMatrix`,
  `maulteMatrix_eq_poly`, `maulteEstimate`, `maulteCov`, `maulteBiasAuxMatrix`, `maulteBias`,
  `maulteMmse`, `maulteMse`, `maulteSquaredBias`, `maulteVariance`, `maulteMse_eq_sum`.

## Formalization Notes

None in this module (in Eq. (22) of the source, intermediate line 451 omits a `+` sign and an
outer square in typesetting before simplifying immediately to the exact Eq. (`\ref{mse:AULTE}`),
which is proved directly in `aulteMse_eq_sum`).
-/

@[expose] public section

open scoped Matrix BigOperators

namespace Papers.arxiv_2505_20946

/-! ### Simultaneous Orthogonal Spectral Calculus -/

namespace BellSpectralSetup

/-- Matrix $Q \mathrm{diag}(f_1, \dots, f_p) Q^\top$ diagonalized in the eigenbasis $Q$ of $V$. -/
def spectralDiag {p : ℕ} (S : BellSpectralSetup p) (f : Fin p → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  S.Q * Matrix.diagonal f * S.Qᵀ

lemma spectralDiag_def {p : ℕ} (S : BellSpectralSetup p) (f : Fin p → ℝ) :
    S.spectralDiag f = S.Q * Matrix.diagonal f * S.Qᵀ := rfl

@[simp]
theorem spectralDiag_one {p : ℕ} (S : BellSpectralSetup p) :
    S.spectralDiag (fun _ ↦ 1) = 1 := by
  rw [spectralDiag_def, Matrix.diagonal_one, Matrix.mul_one, S.orthogonal_right]

@[simp]
theorem spectralDiag_zero {p : ℕ} (S : BellSpectralSetup p) :
    S.spectralDiag (fun _ ↦ 0) = 0 := by
  simp [spectralDiag_def]

theorem spectralDiag_add {p : ℕ} (S : BellSpectralSetup p) (f g : Fin p → ℝ) :
    S.spectralDiag f + S.spectralDiag g = S.spectralDiag (fun j ↦ f j + g j) := by
  simp only [spectralDiag_def, ← Matrix.mul_add, ← Matrix.add_mul, Matrix.diagonal_add]

theorem spectralDiag_sub {p : ℕ} (S : BellSpectralSetup p) (f g : Fin p → ℝ) :
    S.spectralDiag f - S.spectralDiag g = S.spectralDiag (fun j ↦ f j - g j) := by
  simp only [spectralDiag_def, ← Matrix.mul_sub, ← Matrix.sub_mul, Matrix.diagonal_sub]

theorem spectralDiag_smul {p : ℕ} (S : BellSpectralSetup p) (c : ℝ) (f : Fin p → ℝ) :
    c • S.spectralDiag f = S.spectralDiag (fun j ↦ c * f j) := by
  rw [spectralDiag_def, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
  rfl

@[simp]
theorem spectralDiag_mul {p : ℕ} (S : BellSpectralSetup p) (f g : Fin p → ℝ) :
    S.spectralDiag f * S.spectralDiag g = S.spectralDiag (fun j ↦ f j * g j) := by
  simp only [spectralDiag_def]
  calc
    (S.Q * Matrix.diagonal f * S.Qᵀ) * (S.Q * Matrix.diagonal g * S.Qᵀ)
      = S.Q * (Matrix.diagonal f * (S.Qᵀ * S.Q) * Matrix.diagonal g) * S.Qᵀ := by
        simp only [Matrix.mul_assoc]
    _ = S.Q * (Matrix.diagonal f * Matrix.diagonal g) * S.Qᵀ := by
        rw [S.orthogonal_left, Matrix.mul_one]
    _ = S.Q * Matrix.diagonal (fun j ↦ f j * g j) * S.Qᵀ := by
        rw [Matrix.diagonal_mul_diagonal]

@[simp]
theorem spectralDiag_sq {p : ℕ} (S : BellSpectralSetup p) (f : Fin p → ℝ) :
    S.spectralDiag f ^ 2 = S.spectralDiag (fun j ↦ f j ^ 2) := by
  rw [sq, S.spectralDiag_mul]
  congr 1; ext j; exact (sq (f j)).symm

@[simp]
theorem spectralDiag_pow_three {p : ℕ} (S : BellSpectralSetup p) (f : Fin p → ℝ) :
    S.spectralDiag f ^ 3 = S.spectralDiag (fun j ↦ f j ^ 3) := by
  rw [pow_succ, S.spectralDiag_sq, S.spectralDiag_mul]
  congr 1

@[simp]
theorem spectralDiag_transpose {p : ℕ} (S : BellSpectralSetup p) (f : Fin p → ℝ) :
    (S.spectralDiag f)ᵀ = S.spectralDiag f := by
  simp [spectralDiag_def, Matrix.mul_assoc]

@[simp]
theorem spectralDiag_trace {p : ℕ} (S : BellSpectralSetup p) (f : Fin p → ℝ) :
    (S.spectralDiag f).trace = ∑ j : Fin p, f j := by
  rw [spectralDiag_def, Matrix.trace_mul_cycle, S.orthogonal_left, Matrix.one_mul,
    Matrix.trace_diagonal]

/-- Matrix-vector product of `spectralDiag S f` with `S.beta` in canonical coordinates. -/
theorem spectralDiag_mulVec_beta {p : ℕ} (S : BellSpectralSetup p) (f : Fin p → ℝ) :
    S.spectralDiag f *ᵥ S.beta = S.Q *ᵥ (fun j ↦ f j * S.alpha j) := by
  rw [spectralDiag_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← S.alpha_def]
  congr 1
  ext j
  simp [Matrix.mulVec_diagonal]

/-- Euclidean norm squared of `spectralDiag S f *ᵥ S.beta`. -/
theorem dotProduct_self_spectralDiag_mulVec_beta {p : ℕ} (S : BellSpectralSetup p)
    (f : Fin p → ℝ) :
    (S.spectralDiag f *ᵥ S.beta) ⬝ᵥ (S.spectralDiag f *ᵥ S.beta) =
      ∑ j : Fin p, f j ^ 2 * S.alpha j ^ 2 := by
  rw [S.spectralDiag_mulVec_beta, Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose,
    Matrix.vecMul_vecMul, S.orthogonal_left, Matrix.vecMul_one, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Positive definiteness of `spectralDiag S f` is equivalent to strict positivity of every
diagonal entry `f j`. -/
theorem spectralDiag_posDef_iff {p : ℕ} (S : BellSpectralSetup p) (f : Fin p → ℝ) :
    (S.spectralDiag f).PosDef ↔ ∀ j : Fin p, 0 < f j := by
  rw [spectralDiag_def]
  have hunit : IsUnit S.Q := ⟨⟨S.Q, S.Qᵀ, S.orthogonal_right, S.orthogonal_left⟩, rfl⟩
  have hconj := Matrix.IsUnit.posDef_star_right_conjugate_iff hunit (x := Matrix.diagonal f)
  have hstar : S.Q * Matrix.diagonal f * star S.Q = S.Q * Matrix.diagonal f * S.Qᵀ := by
    simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [← hstar, hconj, Matrix.posDef_diagonal_iff]

end BellSpectralSetup

/-! ### Shifted Fisher Matrices and Bell Liu-Type Estimator (LTE) -/

/-- Shifted matrix $V_{d^-} = V - d I_p$ (Subsection 2.1, line 369). -/
def vDMinus {p : ℕ} (V : Matrix (Fin p) (Fin p) ℝ) (d : ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  V - d • 1

lemma vDMinus_def {p : ℕ} (V : Matrix (Fin p) (Fin p) ℝ) (d : ℝ) :
    vDMinus V d = V - d • 1 := rfl

/-- Shifted matrix $V_{k^+} = V + k I_p$ (Subsection 2.1, line 369). -/
def vKPlus {p : ℕ} (V : Matrix (Fin p) (Fin p) ℝ) (k : ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  V + k • 1

lemma vKPlus_def {p : ℕ} (V : Matrix (Fin p) (Fin p) ℝ) (k : ℝ) :
    vKPlus V k = V + k • 1 := rfl

theorem vDMinus_eq_spectralDiag {p : ℕ} (S : BellSpectralSetup p) (d : ℝ) :
    vDMinus S.V d = S.spectralDiag (fun j ↦ S.lam j - d) := by
  rw [vDMinus_def, S.V_eq_Q_diagonal_QT, ← S.spectralDiag_def, ← S.spectralDiag_one,
    S.spectralDiag_smul, S.spectralDiag_sub]
  simp only [mul_one]

theorem vKPlus_eq_spectralDiag {p : ℕ} (S : BellSpectralSetup p) (k : ℝ) :
    vKPlus S.V k = S.spectralDiag (fun j ↦ S.lam j + k) := by
  rw [vKPlus_def, S.V_eq_Q_diagonal_QT, ← S.spectralDiag_def, ← S.spectralDiag_one,
    S.spectralDiag_smul, S.spectralDiag_add]
  simp only [mul_one]

theorem vKPlus_inv_eq_spectralDiag {p : ℕ} (S : BellSpectralSetup p) {k : ℝ} (hk : 0 < k) :
    (vKPlus S.V k)⁻¹ = S.spectralDiag (fun j ↦ (S.lam j + k)⁻¹) := by
  have hne : ∀ j : Fin p, S.lam j + k ≠ 0 := fun j ↦ by linarith [S.lam_pos j]
  refine Matrix.inv_eq_right_inv ?_
  rw [vKPlus_eq_spectralDiag, S.spectralDiag_mul]
  have h1 : (fun j : Fin p ↦ (S.lam j + k) * (S.lam j + k)⁻¹) = fun _ ↦ (1 : ℝ) := by
    ext j; exact mul_inv_cancel₀ (hne j)
  rw [h1, S.spectralDiag_one]

/-- Linear shrinkage operator $V_{k^+}^{-1} V_{d^-}$ of the Bell Liu-type estimator (LTE)
(Subsection 2.1, Eq. (`\ref{LTE}`)). -/
noncomputable def lteMatrix {p : ℕ} (V : Matrix (Fin p) (Fin p) ℝ) (k d : ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  (vKPlus V k)⁻¹ * vDMinus V d

lemma lteMatrix_def {p : ℕ} (V : Matrix (Fin p) (Fin p) ℝ) (k d : ℝ) :
    lteMatrix V k d = (vKPlus V k)⁻¹ * vDMinus V d := rfl

/-- Bell Liu-type estimator $\hat{\beta}_{\mathrm{LTE}} = V_{k^+}^{-1} V_{d^-}
\hat{\beta}_{\mathrm{MLE}}$ (Subsection 2.1, Eq. (`\ref{LTE}`)). -/
noncomputable def lteEstimate {p : ℕ} (V : Matrix (Fin p) (Fin p) ℝ) (k d : ℝ)
    (betaMle : Fin p → ℝ) : Fin p → ℝ :=
  lteMatrix V k d *ᵥ betaMle

lemma lteEstimate_def {p : ℕ} (V : Matrix (Fin p) (Fin p) ℝ) (k d : ℝ) (betaMle : Fin p → ℝ) :
    lteEstimate V k d betaMle = lteMatrix V k d *ᵥ betaMle := rfl

/-- Covariance matrix of $\hat{\beta}_{\mathrm{LTE}}$ (Subsection 2.1, Eq. (`\ref{cov:LTE}`)):
$$\mathrm{Cov}(\hat{\beta}_{\mathrm{LTE}}) = V_{k^+}^{-1} V_{d^-} V^{-1} V_{d^-} V_{k^+}^{-1}.$$ -/
noncomputable def lteCov {p : ℕ} (V : Matrix (Fin p) (Fin p) ℝ) (k d : ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  lteMatrix V k d * V⁻¹ * (lteMatrix V k d)ᵀ

lemma lteCov_def {p : ℕ} (V : Matrix (Fin p) (Fin p) ℝ) (k d : ℝ) :
    lteCov V k d = lteMatrix V k d * V⁻¹ * (lteMatrix V k d)ᵀ := rfl

/-- Bias vector of $\hat{\beta}_{\mathrm{LTE}}$ (Subsection 2.1, Eq. (`\ref{bias:LTE}`)):
$$\mathrm{bias}(\hat{\beta}_{\mathrm{LTE}}) = -(d + k) V_{k^+}^{-1} \beta.$$ -/
noncomputable def lteBias {p : ℕ} (V : Matrix (Fin p) (Fin p) ℝ) (k d : ℝ)
    (beta : Fin p → ℝ) : Fin p → ℝ :=
  -((d + k) • ((vKPlus V k)⁻¹ *ᵥ beta))

lemma lteBias_def {p : ℕ} (V : Matrix (Fin p) (Fin p) ℝ) (k d : ℝ) (beta : Fin p → ℝ) :
    lteBias V k d beta = -((d + k) • ((vKPlus V k)⁻¹ *ᵥ beta)) := rfl

/-- Matrix mean squared error (MMSE) of $\hat{\beta}_{\mathrm{LTE}}$
(Subsection 2.1, Eq. (`\ref{mmse:LTE}`)):
$$\mathrm{MMSE}(\hat{\beta}_{\mathrm{LTE}}) = \mathrm{Cov}(\hat{\beta}_{\mathrm{LTE}}) +
\mathrm{bias}(\hat{\beta}_{\mathrm{LTE}}) \mathrm{bias}(\hat{\beta}_{\mathrm{LTE}})^\top.$$ -/
noncomputable def lteMmse {p : ℕ} (V : Matrix (Fin p) (Fin p) ℝ) (k d : ℝ)
    (beta : Fin p → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  lteCov V k d + Matrix.vecMulVec (lteBias V k d beta) (lteBias V k d beta)

lemma lteMmse_def {p : ℕ} (V : Matrix (Fin p) (Fin p) ℝ) (k d : ℝ) (beta : Fin p → ℝ) :
    lteMmse V k d beta =
      lteCov V k d + Matrix.vecMulVec (lteBias V k d beta) (lteBias V k d beta) := rfl

/-- Scalar variance $\mathrm{tr}(\mathrm{Cov}(\hat{\beta}_{\mathrm{LTE}}))$. -/
noncomputable def lteVariance {p : ℕ} (V : Matrix (Fin p) (Fin p) ℝ) (k d : ℝ) : ℝ :=
  (lteCov V k d).trace

/-- Squared bias $\|\mathrm{bias}(\hat{\beta}_{\mathrm{LTE}})\|_2^2$. -/
noncomputable def lteSquaredBias {p : ℕ} (V : Matrix (Fin p) (Fin p) ℝ) (k d : ℝ)
    (beta : Fin p → ℝ) : ℝ :=
  lteBias V k d beta ⬝ᵥ lteBias V k d beta

/-- Scalar mean squared error $\mathrm{MSE}(\hat{\beta}_{\mathrm{LTE}}) =
\mathrm{tr}(\mathrm{MMSE}(\hat{\beta}_{\mathrm{LTE}}))$ (Subsection 2.1, Eq. (`\ref{mse:LTE}`)). -/
noncomputable def lteMse {p : ℕ} (V : Matrix (Fin p) (Fin p) ℝ) (k d : ℝ)
    (beta : Fin p → ℝ) : ℝ :=
  (lteMmse V k d beta).trace

lemma lteMse_eq_variance_add_squaredBias {p : ℕ} (V : Matrix (Fin p) (Fin p) ℝ) (k d : ℝ)
    (beta : Fin p → ℝ) :
    lteMse V k d beta = lteVariance V k d + lteSquaredBias V k d beta := by
  simp [lteMse, lteMmse, lteVariance, lteSquaredBias, Matrix.trace_add, Matrix.trace_vecMulVec]

theorem lteMatrix_eq_spectralDiag {p : ℕ} (S : BellSpectralSetup p) {k : ℝ} (hk : 0 < k)
    (d : ℝ) :
    lteMatrix S.V k d = S.spectralDiag (fun j ↦ (S.lam j - d) / (S.lam j + k)) := by
  rw [lteMatrix_def, vKPlus_inv_eq_spectralDiag S hk, vDMinus_eq_spectralDiag, S.spectralDiag_mul]
  congr 1; ext j; ring

theorem lteCov_eq_spectralDiag {p : ℕ} (S : BellSpectralSetup p) {k : ℝ} (hk : 0 < k) (d : ℝ) :
    lteCov S.V k d =
      S.spectralDiag (fun j ↦ (S.lam j - d) ^ 2 / (S.lam j * (S.lam j + k) ^ 2)) := by
  rw [lteCov_def, lteMatrix_eq_spectralDiag S hk d, S.spectralDiag_transpose,
    S.V_inv_eq_Q_diagonal_inv_QT, ← S.spectralDiag_def, S.spectralDiag_mul, S.spectralDiag_mul]
  congr 1; ext j; simp only [div_eq_mul_inv, mul_inv, ← inv_pow]; ring

theorem lteVariance_eq_sum {p : ℕ} (S : BellSpectralSetup p) {k : ℝ} (hk : 0 < k) (d : ℝ) :
    lteVariance S.V k d = ∑ j : Fin p, (S.lam j - d) ^ 2 / (S.lam j * (S.lam j + k) ^ 2) := by
  rw [lteVariance, lteCov_eq_spectralDiag S hk d, S.spectralDiag_trace]

theorem lteBias_eq_spectralDiag_mulVec {p : ℕ} (S : BellSpectralSetup p) {k : ℝ} (hk : 0 < k)
    (d : ℝ) :
    lteBias S.V k d S.beta =
      S.spectralDiag (fun j ↦ -((d + k) / (S.lam j + k))) *ᵥ S.beta := by
  rw [lteBias_def, vKPlus_inv_eq_spectralDiag S hk, ← Matrix.smul_mulVec, ← Matrix.neg_mulVec,
    ← neg_smul, S.spectralDiag_smul]
  congr 2; ext j; ring

theorem lteBias_eq_sub_one_mulVec {p : ℕ} (S : BellSpectralSetup p) {k : ℝ} (hk : 0 < k)
    (d : ℝ) :
    lteBias S.V k d S.beta = (lteMatrix S.V k d - 1) *ᵥ S.beta := by
  have hne : ∀ j : Fin p, S.lam j + k ≠ 0 := fun j ↦ by linarith [S.lam_pos j]
  rw [lteBias_eq_spectralDiag_mulVec S hk d, lteMatrix_eq_spectralDiag S hk d,
    ← S.spectralDiag_one, S.spectralDiag_sub]
  congr 2; ext j
  field_simp [hne j]
  ring

theorem lteSquaredBias_eq_sum {p : ℕ} (S : BellSpectralSetup p) {k : ℝ} (hk : 0 < k) (d : ℝ) :
    lteSquaredBias S.V k d S.beta =
      (d + k) ^ 2 * ∑ j : Fin p, S.alpha j ^ 2 / (S.lam j + k) ^ 2 := by
  rw [lteSquaredBias, lteBias_eq_spectralDiag_mulVec S hk d,
    S.dotProduct_self_spectralDiag_mulVec_beta, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [div_eq_mul_inv, ← inv_pow]; ring

/-- Spectral formula for the scalar MSE of $\hat{\beta}_{\mathrm{LTE}}$
(Subsection 2.1, Eq. (`\ref{mse:LTE}`)):
$$\mathrm{MSE}(\hat{\beta}_{\mathrm{LTE}}) = \sum_{j=1}^p \frac{(\lambda_j - d)^2}
{\lambda_j(\lambda_j + k)^2} + (d + k)^2 \sum_{j=1}^p \frac{\alpha_j^2}{(\lambda_j + k)^2}.$$ -/
theorem lteMse_eq_sum {p : ℕ} (S : BellSpectralSetup p) {k : ℝ} (hk : 0 < k) (d : ℝ) :
    lteMse S.V k d S.beta =
      ∑ j : Fin p, (S.lam j - d) ^ 2 / (S.lam j * (S.lam j + k) ^ 2) +
        (d + k) ^ 2 * ∑ j : Fin p, S.alpha j ^ 2 / (S.lam j + k) ^ 2 := by
  rw [lteMse_eq_variance_add_squaredBias, lteVariance_eq_sum S hk d, lteSquaredBias_eq_sum S hk d]

/-! ### Almost Unbiased Estimator and Bell AULTE -/

/-- Almost unbiased estimator $\tilde{\beta} = \hat{\beta} - R \hat{\beta} = (I - R) \hat{\beta}$
constructed from a biased estimator $\hat{\beta}$ with bias $b(\hat{\beta}) = R \beta$
(Subsection 2.2, `Definition \ref{def:almost}`). -/
def almostUnbiasedEstimator {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ)
    (betaHat : Fin p → ℝ) : Fin p → ℝ :=
  (1 - R) *ᵥ betaHat

lemma almostUnbiasedEstimator_def {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ)
    (betaHat : Fin p → ℝ) :
    almostUnbiasedEstimator R betaHat = (1 - R) *ᵥ betaHat := rfl

/-- Linear transformation $K = I - (k + d)^2 V_{k^+}^{-2}$ of the Bell Almost Unbiased
Liu-Type Estimator (AULTE) (Subsection 2.2, Eq. (16)). -/
noncomputable def aulteMatrix {p : ℕ} (V : Matrix (Fin p) (Fin p) ℝ) (k d : ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  1 - (k + d) ^ 2 • ((vKPlus V k)⁻¹ ^ 2)

lemma aulteMatrix_def {p : ℕ} (V : Matrix (Fin p) (Fin p) ℝ) (k d : ℝ) :
    aulteMatrix V k d = 1 - (k + d) ^ 2 • ((vKPlus V k)⁻¹ ^ 2) := rfl

/-- Bell Almost Unbiased Liu-Type Estimator (AULTE)
$\hat{\beta}_{\mathrm{AULTE}} = (I - (k + d)^2 V_{k^+}^{-2}) \hat{\beta}_{\mathrm{MLE}}$
(Subsection 2.2, Eq. (16)). -/
noncomputable def aulteEstimate {p : ℕ} (V : Matrix (Fin p) (Fin p) ℝ) (k d : ℝ)
    (betaMle : Fin p → ℝ) : Fin p → ℝ :=
  aulteMatrix V k d *ᵥ betaMle

lemma aulteEstimate_def {p : ℕ} (V : Matrix (Fin p) (Fin p) ℝ) (k d : ℝ) (betaMle : Fin p → ℝ) :
    aulteEstimate V k d betaMle = aulteMatrix V k d *ᵥ betaMle := rfl

/-- Derivation of $\hat{\beta}_{\mathrm{AULTE}}$ from `Definition \ref{def:almost}` applied to
$\hat{\beta}_{\mathrm{LTE}}$ with bias operator $R = -(d + k) V_{k^+}^{-1}$
(Subsection 2.2, Eq. (16)). -/
theorem aulteEstimate_eq_almostUnbiased {p : ℕ} (S : BellSpectralSetup p) {k : ℝ} (hk : 0 < k)
    (d : ℝ) (betaMle : Fin p → ℝ) :
    almostUnbiasedEstimator (-((d + k) • (vKPlus S.V k)⁻¹)) (lteEstimate S.V k d betaMle) =
      aulteEstimate S.V k d betaMle := by
  have hne : ∀ j : Fin p, S.lam j + k ≠ 0 := fun j ↦ by linarith [S.lam_pos j]
  rw [almostUnbiasedEstimator_def, lteEstimate_def, Matrix.mulVec_mulVec, aulteEstimate_def]
  congr 1
  rw [sub_neg_eq_add, aulteMatrix_def, vKPlus_inv_eq_spectralDiag S hk,
    lteMatrix_eq_spectralDiag S hk d, ← S.spectralDiag_one, S.spectralDiag_smul,
    S.spectralDiag_add, S.spectralDiag_mul, S.spectralDiag_sq, S.spectralDiag_smul,
    S.spectralDiag_sub]
  congr 1; ext j
  field_simp [hne j]
  ring

/-- Covariance matrix of $\hat{\beta}_{\mathrm{AULTE}}$ (Subsection 2.2, Eq. (`\ref{cov:AULTE}`)):
$$\mathrm{Cov}(\hat{\beta}_{\mathrm{AULTE}}) = K V^{-1} K^\top.$$ -/
noncomputable def aulteCov {p : ℕ} (V : Matrix (Fin p) (Fin p) ℝ) (k d : ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  aulteMatrix V k d * V⁻¹ * (aulteMatrix V k d)ᵀ

lemma aulteCov_def {p : ℕ} (V : Matrix (Fin p) (Fin p) ℝ) (k d : ℝ) :
    aulteCov V k d = aulteMatrix V k d * V⁻¹ * (aulteMatrix V k d)ᵀ := rfl

/-- Bias vector of $\hat{\beta}_{\mathrm{AULTE}}$ (Subsection 2.2, Eq. (`\ref{bias: aulte}`)):
$$\mathrm{Bias}(\hat{\beta}_{\mathrm{AULTE}}) = -(d + k)^2 V_{k^+}^{-2} \beta.$$ -/
noncomputable def aulteBias {p : ℕ} (V : Matrix (Fin p) (Fin p) ℝ) (k d : ℝ)
    (beta : Fin p → ℝ) : Fin p → ℝ :=
  -((d + k) ^ 2 • (((vKPlus V k)⁻¹ ^ 2) *ᵥ beta))

lemma aulteBias_def {p : ℕ} (V : Matrix (Fin p) (Fin p) ℝ) (k d : ℝ) (beta : Fin p → ℝ) :
    aulteBias V k d beta = -((d + k) ^ 2 • (((vKPlus V k)⁻¹ ^ 2) *ᵥ beta)) := rfl

lemma aulteBias_eq_sub_one_mulVec {p : ℕ} (V : Matrix (Fin p) (Fin p) ℝ) (k d : ℝ)
    (beta : Fin p → ℝ) :
    aulteBias V k d beta = (aulteMatrix V k d - 1) *ᵥ beta := by
  rw [aulteBias_def, aulteMatrix_def, sub_sub_cancel_left, Matrix.neg_mulVec, Matrix.smul_mulVec,
    add_comm d k]

/-- Matrix mean squared error of $\hat{\beta}_{\mathrm{AULTE}}$ (Subsection 2.2, Eq. (21)):
$$\mathrm{MMSE}(\hat{\beta}_{\mathrm{AULTE}}) = \mathrm{Cov}(\hat{\beta}_{\mathrm{AULTE}}) +
\mathrm{Bias}(\hat{\beta}_{\mathrm{AULTE}}) \mathrm{Bias}(\hat{\beta}_{\mathrm{AULTE}})^\top.$$ -/
noncomputable def aulteMmse {p : ℕ} (V : Matrix (Fin p) (Fin p) ℝ) (k d : ℝ)
    (beta : Fin p → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  aulteCov V k d + Matrix.vecMulVec (aulteBias V k d beta) (aulteBias V k d beta)

lemma aulteMmse_def {p : ℕ} (V : Matrix (Fin p) (Fin p) ℝ) (k d : ℝ) (beta : Fin p → ℝ) :
    aulteMmse V k d beta =
      aulteCov V k d + Matrix.vecMulVec (aulteBias V k d beta) (aulteBias V k d beta) := rfl

/-- Scalar variance $\mathrm{tr}(\mathrm{Cov}(\hat{\beta}_{\mathrm{AULTE}}))$. -/
noncomputable def aulteVariance {p : ℕ} (V : Matrix (Fin p) (Fin p) ℝ) (k d : ℝ) : ℝ :=
  (aulteCov V k d).trace

/-- Squared bias $\|\mathrm{Bias}(\hat{\beta}_{\mathrm{AULTE}})\|_2^2$. -/
noncomputable def aulteSquaredBias {p : ℕ} (V : Matrix (Fin p) (Fin p) ℝ) (k d : ℝ)
    (beta : Fin p → ℝ) : ℝ :=
  aulteBias V k d beta ⬝ᵥ aulteBias V k d beta

/-- Scalar mean squared error $\mathrm{MSE}(\hat{\beta}_{\mathrm{AULTE}}) =
\mathrm{tr}(\mathrm{MMSE}(\hat{\beta}_{\mathrm{AULTE}}))$
(Subsection 2.2, Eq. (`\ref{mse:AULTE}`)). -/
noncomputable def aulteMse {p : ℕ} (V : Matrix (Fin p) (Fin p) ℝ) (k d : ℝ)
    (beta : Fin p → ℝ) : ℝ :=
  (aulteMmse V k d beta).trace

lemma aulteMse_eq_variance_add_squaredBias {p : ℕ} (V : Matrix (Fin p) (Fin p) ℝ) (k d : ℝ)
    (beta : Fin p → ℝ) :
    aulteMse V k d beta = aulteVariance V k d + aulteSquaredBias V k d beta := by
  simp [aulteMse, aulteMmse, aulteVariance, aulteSquaredBias, Matrix.trace_add,
    Matrix.trace_vecMulVec]

theorem aulteMatrix_eq_spectralDiag {p : ℕ} (S : BellSpectralSetup p) {k : ℝ} (hk : 0 < k)
    (d : ℝ) :
    aulteMatrix S.V k d =
      S.spectralDiag (fun j ↦ ((S.lam j - d) * (S.lam j + d + 2 * k)) / (S.lam j + k) ^ 2) := by
  have hne : ∀ j : Fin p, S.lam j + k ≠ 0 := fun j ↦ by linarith [S.lam_pos j]
  rw [aulteMatrix_def, vKPlus_inv_eq_spectralDiag S hk, S.spectralDiag_sq, S.spectralDiag_smul,
    ← S.spectralDiag_one, S.spectralDiag_sub]
  congr 1; ext j
  field_simp [hne j]
  ring

theorem aulteCov_eq_spectralDiag {p : ℕ} (S : BellSpectralSetup p) {k : ℝ} (hk : 0 < k) (d : ℝ) :
    aulteCov S.V k d =
      S.spectralDiag (fun j ↦
        ((S.lam j - d) ^ 2 * (S.lam j + d + 2 * k) ^ 2) / (S.lam j * (S.lam j + k) ^ 4)) := by
  rw [aulteCov_def, aulteMatrix_eq_spectralDiag S hk d, S.spectralDiag_transpose,
    S.V_inv_eq_Q_diagonal_inv_QT, ← S.spectralDiag_def, S.spectralDiag_mul, S.spectralDiag_mul]
  congr 1; ext j; simp only [div_eq_mul_inv, mul_inv, ← inv_pow]; ring

theorem aulteVariance_eq_sum {p : ℕ} (S : BellSpectralSetup p) {k : ℝ} (hk : 0 < k) (d : ℝ) :
    aulteVariance S.V k d =
      ∑ j : Fin p,
        ((S.lam j - d) ^ 2 * (S.lam j + d + 2 * k) ^ 2) / (S.lam j * (S.lam j + k) ^ 4) := by
  rw [aulteVariance, aulteCov_eq_spectralDiag S hk d, S.spectralDiag_trace]

theorem aulteBias_eq_spectralDiag_mulVec {p : ℕ} (S : BellSpectralSetup p) {k : ℝ} (hk : 0 < k)
    (d : ℝ) :
    aulteBias S.V k d S.beta =
      S.spectralDiag (fun j ↦ -((k + d) ^ 2 / (S.lam j + k) ^ 2)) *ᵥ S.beta := by
  rw [aulteBias_def, vKPlus_inv_eq_spectralDiag S hk, S.spectralDiag_sq, ← Matrix.smul_mulVec,
    ← Matrix.neg_mulVec, ← neg_smul, S.spectralDiag_smul]
  congr 2; ext j
  simp only [div_eq_mul_inv, ← inv_pow]; ring

theorem aulteSquaredBias_eq_sum {p : ℕ} (S : BellSpectralSetup p) {k : ℝ} (hk : 0 < k) (d : ℝ) :
    aulteSquaredBias S.V k d S.beta =
      (k + d) ^ 4 * ∑ j : Fin p, S.alpha j ^ 2 / (S.lam j + k) ^ 4 := by
  rw [aulteSquaredBias, aulteBias_eq_spectralDiag_mulVec S hk d,
    S.dotProduct_self_spectralDiag_mulVec_beta, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [div_eq_mul_inv, ← inv_pow]; ring

/-- Spectral formula for the scalar MSE of $\hat{\beta}_{\mathrm{AULTE}}$
(Subsection 2.2, Eq. (`\ref{mse:AULTE}`)):
$$\mathrm{MSE}(\hat{\beta}_{\mathrm{AULTE}}) = \sum_{j=1}^p \frac{(\lambda_j - d)^2
(\lambda_j + d + 2k)^2}{\lambda_j(\lambda_j + k)^4} + (k + d)^4 \sum_{j=1}^p
\frac{\alpha_j^2}{(\lambda_j + k)^4}.$$ -/
theorem aulteMse_eq_sum {p : ℕ} (S : BellSpectralSetup p) {k : ℝ} (hk : 0 < k) (d : ℝ) :
    aulteMse S.V k d S.beta =
      ∑ j : Fin p,
          ((S.lam j - d) ^ 2 * (S.lam j + d + 2 * k) ^ 2) / (S.lam j * (S.lam j + k) ^ 4) +
        (k + d) ^ 4 * ∑ j : Fin p, S.alpha j ^ 2 / (S.lam j + k) ^ 4 := by
  rw [aulteMse_eq_variance_add_squaredBias, aulteVariance_eq_sum S hk d,
    aulteSquaredBias_eq_sum S hk d]

/-! ### Bell Modified Almost Unbiased Liu-Type Estimator (MAULTE) -/

/-- Linear operator $M = (I - (k+d)^2 V_{k^+}^{-2})(I - (k+d) V_{k^+}^{-1})$ of the Bell Modified
Almost Unbiased Liu-Type Estimator (MAULTE) (Subsection 2.3, Eqs. (23), (26)). -/
noncomputable def maulteMatrix {p : ℕ} (V : Matrix (Fin p) (Fin p) ℝ) (k d : ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  (1 - (k + d) ^ 2 • ((vKPlus V k)⁻¹ ^ 2)) * (1 - (k + d) • (vKPlus V k)⁻¹)

lemma maulteMatrix_def {p : ℕ} (V : Matrix (Fin p) (Fin p) ℝ) (k d : ℝ) :
    maulteMatrix V k d =
      (1 - (k + d) ^ 2 • ((vKPlus V k)⁻¹ ^ 2)) * (1 - (k + d) • (vKPlus V k)⁻¹) := rfl

/-- Cubic polynomial expansion of $M$ (Subsection 2.3, Eq. (26)):
$$M = I - (k+d)V_{k^+}^{-1} - (k+d)^2 V_{k^+}^{-2} + (k+d)^3 V_{k^+}^{-3}.$$ -/
theorem maulteMatrix_eq_poly {p : ℕ} (V : Matrix (Fin p) (Fin p) ℝ) (k d : ℝ) :
    maulteMatrix V k d =
      1 - (k + d) • (vKPlus V k)⁻¹ - (k + d) ^ 2 • ((vKPlus V k)⁻¹ ^ 2) +
        (k + d) ^ 3 • ((vKPlus V k)⁻¹ ^ 3) := by
  have hpow : (k + d) * (k + d) ^ 2 = (k + d) ^ 3 := by ring
  simp only [maulteMatrix_def, mul_sub, sub_mul, one_mul, mul_one, Matrix.mul_smul,
    Matrix.smul_mul, smul_smul, ← pow_succ, hpow]
  abel

/-- Bell Modified Almost Unbiased Liu-Type Estimator (MAULTE)
$\hat{\beta}_{\mathrm{MAULTE}} = M \hat{\beta}_{\mathrm{MLE}}$ (Subsection 2.3, Eq. (23)). -/
noncomputable def maulteEstimate {p : ℕ} (V : Matrix (Fin p) (Fin p) ℝ) (k d : ℝ)
    (betaMle : Fin p → ℝ) : Fin p → ℝ :=
  maulteMatrix V k d *ᵥ betaMle

lemma maulteEstimate_def {p : ℕ} (V : Matrix (Fin p) (Fin p) ℝ) (k d : ℝ) (betaMle : Fin p → ℝ) :
    maulteEstimate V k d betaMle = maulteMatrix V k d *ᵥ betaMle := rfl

/-- Auxiliary matrix $U = I + (d+k)V_{k^+}^{-1} - (d+k)^2 V_{k^+}^{-2}$ in the MAULTE bias
expression (Subsection 2.3, Eq. (28)). -/
noncomputable def maulteBiasAuxMatrix {p : ℕ} (V : Matrix (Fin p) (Fin p) ℝ) (k d : ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  1 + (d + k) • (vKPlus V k)⁻¹ - (d + k) ^ 2 • ((vKPlus V k)⁻¹ ^ 2)

lemma maulteBiasAuxMatrix_def {p : ℕ} (V : Matrix (Fin p) (Fin p) ℝ) (k d : ℝ) :
    maulteBiasAuxMatrix V k d =
      1 + (d + k) • (vKPlus V k)⁻¹ - (d + k) ^ 2 • ((vKPlus V k)⁻¹ ^ 2) := rfl

/-- Bias vector of $\hat{\beta}_{\mathrm{MAULTE}}$ (Subsection 2.3, Eq. (`\ref{bias:maulte}`)):
$$\mathrm{Bias}(\hat{\beta}_{\mathrm{MAULTE}}) = -(d + k) U V_{k^+}^{-1} \beta.$$ -/
noncomputable def maulteBias {p : ℕ} (V : Matrix (Fin p) (Fin p) ℝ) (k d : ℝ)
    (beta : Fin p → ℝ) : Fin p → ℝ :=
  -((d + k) • (maulteBiasAuxMatrix V k d *ᵥ ((vKPlus V k)⁻¹ *ᵥ beta)))

lemma maulteBias_def {p : ℕ} (V : Matrix (Fin p) (Fin p) ℝ) (k d : ℝ) (beta : Fin p → ℝ) :
    maulteBias V k d beta =
      -((d + k) • (maulteBiasAuxMatrix V k d *ᵥ ((vKPlus V k)⁻¹ *ᵥ beta))) := rfl

lemma maulteBias_eq_sub_one_mulVec {p : ℕ} (V : Matrix (Fin p) (Fin p) ℝ) (k d : ℝ)
    (beta : Fin p → ℝ) :
    maulteBias V k d beta = (maulteMatrix V k d - 1) *ᵥ beta := by
  rw [maulteBias_def, maulteBiasAuxMatrix_def, maulteMatrix_eq_poly, Matrix.mulVec_mulVec,
    ← Matrix.smul_mulVec, ← Matrix.neg_mulVec, ← neg_smul]
  congr 1
  simp only [add_mul, sub_mul, one_mul, Matrix.smul_mul, ← sq, smul_add, smul_sub, smul_smul,
    ← pow_succ]
  module

/-- Covariance matrix of $\hat{\beta}_{\mathrm{MAULTE}}$ (Subsection 2.3, Eq. (24)):
$$\mathrm{Cov}(\hat{\beta}_{\mathrm{MAULTE}}) = M V^{-1} M^\top.$$ -/
noncomputable def maulteCov {p : ℕ} (V : Matrix (Fin p) (Fin p) ℝ) (k d : ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  maulteMatrix V k d * V⁻¹ * (maulteMatrix V k d)ᵀ

lemma maulteCov_def {p : ℕ} (V : Matrix (Fin p) (Fin p) ℝ) (k d : ℝ) :
    maulteCov V k d = maulteMatrix V k d * V⁻¹ * (maulteMatrix V k d)ᵀ := rfl

/-- Matrix mean squared error of $\hat{\beta}_{\mathrm{MAULTE}}$ (Subsection 2.3, Eq. (27)):
$$\mathrm{MMSE}(\hat{\beta}_{\mathrm{MAULTE}}) = \mathrm{Cov}(\hat{\beta}_{\mathrm{MAULTE}}) +
\mathrm{Bias}(\hat{\beta}_{\mathrm{MAULTE}}) \mathrm{Bias}(\hat{\beta}_{\mathrm{MAULTE}})^\top.$$ -/
noncomputable def maulteMmse {p : ℕ} (V : Matrix (Fin p) (Fin p) ℝ) (k d : ℝ)
    (beta : Fin p → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  maulteCov V k d + Matrix.vecMulVec (maulteBias V k d beta) (maulteBias V k d beta)

lemma maulteMmse_def {p : ℕ} (V : Matrix (Fin p) (Fin p) ℝ) (k d : ℝ) (beta : Fin p → ℝ) :
    maulteMmse V k d beta =
      maulteCov V k d + Matrix.vecMulVec (maulteBias V k d beta) (maulteBias V k d beta) := rfl

/-- Scalar variance $\mathrm{tr}(\mathrm{Cov}(\hat{\beta}_{\mathrm{MAULTE}}))$. -/
noncomputable def maulteVariance {p : ℕ} (V : Matrix (Fin p) (Fin p) ℝ) (k d : ℝ) : ℝ :=
  (maulteCov V k d).trace

/-- Squared bias $\|\mathrm{Bias}(\hat{\beta}_{\mathrm{MAULTE}})\|_2^2$. -/
noncomputable def maulteSquaredBias {p : ℕ} (V : Matrix (Fin p) (Fin p) ℝ) (k d : ℝ)
    (beta : Fin p → ℝ) : ℝ :=
  maulteBias V k d beta ⬝ᵥ maulteBias V k d beta

/-- Scalar mean squared error $\mathrm{MSE}(\hat{\beta}_{\mathrm{MAULTE}}) =
\mathrm{tr}(\mathrm{MMSE}(\hat{\beta}_{\mathrm{MAULTE}}))$
(Subsection 2.3, Eq. (`\ref{mse:MAULTE}`)). -/
noncomputable def maulteMse {p : ℕ} (V : Matrix (Fin p) (Fin p) ℝ) (k d : ℝ)
    (beta : Fin p → ℝ) : ℝ :=
  (maulteMmse V k d beta).trace

lemma maulteMse_eq_variance_add_squaredBias {p : ℕ} (V : Matrix (Fin p) (Fin p) ℝ) (k d : ℝ)
    (beta : Fin p → ℝ) :
    maulteMse V k d beta = maulteVariance V k d + maulteSquaredBias V k d beta := by
  simp [maulteMse, maulteMmse, maulteVariance, maulteSquaredBias, Matrix.trace_add,
    Matrix.trace_vecMulVec]

theorem maulteMatrix_eq_spectralDiag {p : ℕ} (S : BellSpectralSetup p) {k : ℝ} (hk : 0 < k)
    (d : ℝ) :
    maulteMatrix S.V k d =
      S.spectralDiag (fun j ↦
        ((S.lam j - d) ^ 2 * (S.lam j + d + 2 * k)) / (S.lam j + k) ^ 3) := by
  have hne : ∀ j : Fin p, S.lam j + k ≠ 0 := fun j ↦ by linarith [S.lam_pos j]
  rw [maulteMatrix_def, vKPlus_inv_eq_spectralDiag S hk, S.spectralDiag_sq, S.spectralDiag_smul,
    S.spectralDiag_smul, ← S.spectralDiag_one, S.spectralDiag_sub, S.spectralDiag_sub,
    S.spectralDiag_mul]
  congr 1; ext j
  field_simp [hne j]
  ring

theorem maulteCov_eq_spectralDiag {p : ℕ} (S : BellSpectralSetup p) {k : ℝ} (hk : 0 < k) (d : ℝ) :
    maulteCov S.V k d =
      S.spectralDiag (fun j ↦
        ((S.lam j - d) ^ 4 * (S.lam j + d + 2 * k) ^ 2) / (S.lam j * (S.lam j + k) ^ 6)) := by
  rw [maulteCov_def, maulteMatrix_eq_spectralDiag S hk d, S.spectralDiag_transpose,
    S.V_inv_eq_Q_diagonal_inv_QT, ← S.spectralDiag_def, S.spectralDiag_mul, S.spectralDiag_mul]
  congr 1; ext j; simp only [div_eq_mul_inv, mul_inv, ← inv_pow]; ring

theorem maulteVariance_eq_sum {p : ℕ} (S : BellSpectralSetup p) {k : ℝ} (hk : 0 < k) (d : ℝ) :
    maulteVariance S.V k d =
      ∑ j : Fin p,
        ((S.lam j - d) ^ 4 * (S.lam j + d + 2 * k) ^ 2) / (S.lam j * (S.lam j + k) ^ 6) := by
  rw [maulteVariance, maulteCov_eq_spectralDiag S hk d, S.spectralDiag_trace]

theorem maulteBias_eq_spectralDiag_mulVec {p : ℕ} (S : BellSpectralSetup p) {k : ℝ} (hk : 0 < k)
    (d : ℝ) :
    maulteBias S.V k d S.beta =
      S.spectralDiag (fun j ↦
        -((k + d) * ((S.lam j + k) ^ 2 + (k + d) * (S.lam j - d)) / (S.lam j + k) ^ 3)) *ᵥ
        S.beta := by
  have hne : ∀ j : Fin p, S.lam j + k ≠ 0 := fun j ↦ by linarith [S.lam_pos j]
  rw [maulteBias_def, maulteBiasAuxMatrix_def, vKPlus_inv_eq_spectralDiag S hk,
    Matrix.mulVec_mulVec, ← Matrix.smul_mulVec, ← Matrix.neg_mulVec, ← neg_smul, S.spectralDiag_sq,
    S.spectralDiag_smul, S.spectralDiag_smul, ← S.spectralDiag_one, S.spectralDiag_add,
    S.spectralDiag_sub, S.spectralDiag_mul, S.spectralDiag_smul]
  congr 2; ext j
  field_simp [hne j]
  ring

theorem maulteSquaredBias_eq_sum {p : ℕ} (S : BellSpectralSetup p) {k : ℝ} (hk : 0 < k) (d : ℝ) :
    maulteSquaredBias S.V k d S.beta =
      (k + d) ^ 2 *
        ∑ j : Fin p,
          (S.alpha j ^ 2 * ((S.lam j + k) ^ 2 + (k + d) * (S.lam j - d)) ^ 2) /
            (S.lam j + k) ^ 6 := by
  rw [maulteSquaredBias, maulteBias_eq_spectralDiag_mulVec S hk d,
    S.dotProduct_self_spectralDiag_mulVec_beta, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [div_eq_mul_inv, ← inv_pow]; ring

/-- Spectral formula for the scalar MSE of $\hat{\beta}_{\mathrm{MAULTE}}$
(Subsection 2.3, Eq. (`\ref{mse:MAULTE}`)):
$$\mathrm{MSE}(\hat{\beta}_{\mathrm{MAULTE}}) = \sum_{j=1}^p \frac{(\lambda_j - d)^4
(\lambda_j + d + 2k)^2}{\lambda_j(\lambda_j + k)^6} + (k + d)^2 \sum_{j=1}^p
\frac{\alpha_j^2((\lambda_j + k)^2 + (k + d)(\lambda_j - d))^2}{(\lambda_j + k)^6}.$$ -/
theorem maulteMse_eq_sum {p : ℕ} (S : BellSpectralSetup p) {k : ℝ} (hk : 0 < k) (d : ℝ) :
    maulteMse S.V k d S.beta =
      ∑ j : Fin p,
          ((S.lam j - d) ^ 4 * (S.lam j + d + 2 * k) ^ 2) / (S.lam j * (S.lam j + k) ^ 6) +
        (k + d) ^ 2 *
          ∑ j : Fin p,
            (S.alpha j ^ 2 * ((S.lam j + k) ^ 2 + (k + d) * (S.lam j - d)) ^ 2) /
              (S.lam j + k) ^ 6 := by
  rw [maulteMse_eq_variance_add_squaredBias, maulteVariance_eq_sum S hk d,
    maulteSquaredBias_eq_sum S hk d]

end Papers.arxiv_2505_20946
