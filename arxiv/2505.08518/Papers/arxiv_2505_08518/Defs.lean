module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanhao Zhang, Zhihan Zhu, Yong Xia,
   "SPP-SBL: Space-Power Prior Sparse Bayesian Learning for Block Sparse Recovery",
   arXiv:2505.08518 (v2), https://arxiv.org/abs/2505.08518, DOI:
   https://doi.org/10.1109/TSP.2026.3671631. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.CubicDiscriminant
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Gaussian.Density
public import PaperLib.LinearAlgebra.Determinant.Condensation

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Space-Power Prior Sparse Bayesian Learning (SPP-SBL): Core Definitions

Foundational definitions and structural API lemmas for the variance transformation framework,
the symmetric diversified coupling matrix, the Space-Power Prior hierarchical Bayesian model,
the conjugate Gaussian posterior parameters, and the EM M-step objective functions.

## Main declarations
* `Papers.arxiv_2505_08518.vecInv`: coordinatewise vector reciprocal operator.
* `Papers.arxiv_2505_08518.couplingMatrixPC`, `couplingMatrixNUBS`, `couplingMatrixRCS`,
  `couplingMatrixSPP`: pattern-coupled tridiagonal coupling matrices.
* `Papers.arxiv_2505_08518.precisionTransformedPrior`, `varianceTransformedPrior`,
  `sppPriorMeasure`, `sppPriorPDFReal`: Gaussian priors under the variance transformation
  framework on `ProbabilityTheory.multivariateGaussian` and
  `TauCeti.Probability.multivariateGaussianPDFReal`.
* `Papers.arxiv_2505_08518.alphaPriorPDFReal`, `betaPriorPDFReal`, `gammaPriorPDFReal`,
  `obsLikelihoodPDFReal`: hierarchical Gamma hyperpriors and Gaussian observation likelihood.
* `Papers.arxiv_2505_08518.posteriorPrecision`, `posteriorCov`, `posteriorMean`: Gaussian
  posterior precision, covariance, and MAP mean.
* `Papers.arxiv_2505_08518.qAlphaBeta`, `xi`, `eta`, `alphaUpdate`, `qGammaTrue`,
  `qGammaPaper`, `gammaUpdateTrue`, `gammaUpdatePaper`: EM surrogate objectives and updates.
* `Papers.arxiv_2505_08518.betaA`, `betaE`, `betaB`, `betaStationaryFun`, `betaCubic`:
  coupling-parameter stationarity function and its equivalent cubic polynomial on `Cubic ℝ`.

## Source correspondence
* `SPP_SBL.tex` (`arXiv:2505.08518v2`):
  Definition 1 (L294–299), eqs. `\eqref{T}` (L215–242), `\eqref{vt1}`–`\eqref{vt2}` (L310–317),
  coupling matrix `T_SPP` (L371–380), `\eqref{spp1}`–`\eqref{prior_gamma}` (L398–452),
  `\eqref{posterior}`–`\eqref{MAP}` (L460–471), `\eqref{Q1 final}`–`\eqref{Q2}` (L529–540),
  `\eqref{update_eta}`–`\eqref{update_alpha}` (L554–583), `\eqref{cubic}`–`\eqref{simplify}`
  (L592–610), `\eqref{update gamma}` (L689).

## Formalization notes
See `Papers/arxiv_2505_08518/README.md` (`## Formalization Notes`) for statement discrepancies in
`\eqref{spp3}`, `\eqref{Q1}`, and `\eqref{Q2}`/`\eqref{update gamma}`, formalized with
counterexamples and exact repairs in companion modules.
-/

public section

namespace Papers.arxiv_2505_08518

open Matrix MeasureTheory ProbabilityTheory TauCeti.Probability

/-! ### Coordinatewise Vector Inverse (Section II.B, Definition 1) -/

/-- Coordinatewise reciprocal operator `inv(w) = (w₁⁻¹, ..., wₙ⁻¹)` on real-valued vectors. -/
noncomputable def vecInv {ι : Type*} (w : ι → ℝ) : ι → ℝ :=
  fun i ↦ (w i)⁻¹

theorem vecInv_def {ι : Type*} (w : ι → ℝ) : vecInv w = fun i ↦ (w i)⁻¹ := by rfl

@[simp]
theorem vecInv_apply {ι : Type*} (w : ι → ℝ) (i : ι) : vecInv w i = (w i)⁻¹ := by rfl

theorem vecInv_pos {ι : Type*} {w : ι → ℝ} (hw : ∀ i, 0 < w i) (i : ι) : 0 < vecInv w i :=
  inv_pos.mpr (hw i)

theorem vecInv_nonneg {ι : Type*} {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (i : ι) : 0 ≤ vecInv w i :=
  inv_nonneg.mpr (hw i)

@[simp]
theorem vecInv_vecInv {ι : Type*} (w : ι → ℝ) : vecInv (vecInv w) = w := by
  ext i
  simp [vecInv_apply]

theorem diagonal_vecInv_mul_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {w : ι → ℝ} (hw : ∀ i, w i ≠ 0) :
    Matrix.diagonal (vecInv w) * Matrix.diagonal w = 1 := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [vecInv_apply, inv_mul_cancel₀ (hw i)]
  · simp [h]

theorem diagonal_mul_diagonal_vecInv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {w : ι → ℝ} (hw : ∀ i, w i ≠ 0) :
    Matrix.diagonal w * Matrix.diagonal (vecInv w) = 1 := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [vecInv_apply, mul_inv_cancel₀ (hw i)]
  · simp [h]

theorem inv_diagonal_eq_diagonal_vecInv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {w : ι → ℝ} (hw : ∀ i, w i ≠ 0) :
    (Matrix.diagonal w)⁻¹ = Matrix.diagonal (vecInv w) := by
  apply Matrix.inv_eq_right_inv
  exact diagonal_mul_diagonal_vecInv hw

/-! ### Boundary-Padded Neighbor Accessors -/

/-- Left-neighbor coupling weight `β_{i-1}` with boundary convention `β₀ = 0`. -/
def leftCoupling {n : ℕ} (β : Fin (n - 1) → ℝ) (i : Fin n) : ℝ :=
  if h : 0 < i.val then β ⟨i.val - 1, by omega⟩ else 0

theorem leftCoupling_def {n : ℕ} (β : Fin (n - 1) → ℝ) (i : Fin n) :
    leftCoupling β i = if h : 0 < i.val then β ⟨i.val - 1, by omega⟩ else 0 := by rfl

@[simp]
theorem leftCoupling_zero {n : ℕ} (β : Fin (n - 1) → ℝ) (h0 : 0 < n) :
    leftCoupling β ⟨0, h0⟩ = 0 := by
  simp [leftCoupling_def]

theorem leftCoupling_of_pos {n : ℕ} (β : Fin (n - 1) → ℝ) (i : Fin n) (hi : 0 < i.val) :
    leftCoupling β i = β ⟨i.val - 1, by omega⟩ := by
  simp [leftCoupling_def, hi]

theorem leftCoupling_nonneg {n : ℕ} {β : Fin (n - 1) → ℝ} (hβ : ∀ j, 0 ≤ β j) (i : Fin n) :
    0 ≤ leftCoupling β i := by
  unfold leftCoupling
  split_ifs with h
  · exact hβ _
  · exact le_rfl

/-- Right-neighbor coupling weight `β_i` with boundary convention `β_N = 0`. -/
def rightCoupling {n : ℕ} (β : Fin (n - 1) → ℝ) (i : Fin n) : ℝ :=
  if h : i.val + 1 < n then β ⟨i.val, by omega⟩ else 0

theorem rightCoupling_def {n : ℕ} (β : Fin (n - 1) → ℝ) (i : Fin n) :
    rightCoupling β i = if h : i.val + 1 < n then β ⟨i.val, by omega⟩ else 0 := by rfl

theorem rightCoupling_of_lt {n : ℕ} (β : Fin (n - 1) → ℝ) (i : Fin n) (hi : i.val + 1 < n) :
    rightCoupling β i = β ⟨i.val, by omega⟩ := by
  simp [rightCoupling_def, hi]

theorem rightCoupling_last {n : ℕ} (β : Fin (n - 1) → ℝ) (i : Fin n) (hi : i.val + 1 = n) :
    rightCoupling β i = 0 := by
  simp [rightCoupling_def, hi]

theorem rightCoupling_nonneg {n : ℕ} {β : Fin (n - 1) → ℝ} (hβ : ∀ j, 0 ≤ β j) (i : Fin n) :
    0 ≤ rightCoupling β i := by
  unfold rightCoupling
  split_ifs with h
  · exact hβ _
  · exact le_rfl

/-- Left-neighbor vector entry `v_{i-1}` with zero-padding boundary convention `v₀ = 0`. -/
def leftNeighbor {n : ℕ} (v : Fin n → ℝ) (i : Fin n) : ℝ :=
  if h : 0 < i.val then v ⟨i.val - 1, by omega⟩ else 0

theorem leftNeighbor_def {n : ℕ} (v : Fin n → ℝ) (i : Fin n) :
    leftNeighbor v i = if h : 0 < i.val then v ⟨i.val - 1, by omega⟩ else 0 := by rfl

@[simp]
theorem leftNeighbor_zero {n : ℕ} (v : Fin n → ℝ) (h0 : 0 < n) :
    leftNeighbor v ⟨0, h0⟩ = 0 := by
  simp [leftNeighbor_def]

theorem leftNeighbor_of_pos {n : ℕ} (v : Fin n → ℝ) (i : Fin n) (hi : 0 < i.val) :
    leftNeighbor v i = v ⟨i.val - 1, by omega⟩ := by
  simp [leftNeighbor_def, hi]

theorem leftNeighbor_nonneg {n : ℕ} {v : Fin n → ℝ} (hv : ∀ j, 0 ≤ v j) (i : Fin n) :
    0 ≤ leftNeighbor v i := by
  unfold leftNeighbor
  split_ifs with h
  · exact hv _
  · exact le_rfl

/-- Right-neighbor vector entry `v_{i+1}` with zero-padding boundary convention `v_{N+1} = 0`. -/
def rightNeighbor {n : ℕ} (v : Fin n → ℝ) (i : Fin n) : ℝ :=
  if h : i.val + 1 < n then v ⟨i.val + 1, h⟩ else 0

theorem rightNeighbor_def {n : ℕ} (v : Fin n → ℝ) (i : Fin n) :
    rightNeighbor v i = if h : i.val + 1 < n then v ⟨i.val + 1, h⟩ else 0 := by rfl

theorem rightNeighbor_of_lt {n : ℕ} (v : Fin n → ℝ) (i : Fin n) (hi : i.val + 1 < n) :
    rightNeighbor v i = v ⟨i.val + 1, hi⟩ := by
  simp [rightNeighbor_def, hi]

theorem rightNeighbor_last {n : ℕ} (v : Fin n → ℝ) (i : Fin n) (hi : i.val + 1 = n) :
    rightNeighbor v i = 0 := by
  simp [rightNeighbor_def, hi]

theorem rightNeighbor_nonneg {n : ℕ} {v : Fin n → ℝ} (hv : ∀ j, 0 ≤ v j) (i : Fin n) :
    0 ≤ rightNeighbor v i := by
  unfold rightNeighbor
  split_ifs with h
  · exact hv _
  · exact le_rfl

/-! ### Classical and SPP Coupling Matrices (Section II.A, II.C) -/

/-- Uniform symmetric tridiagonal coupling matrix `T₁` of PC-SBL and A-EBSBL. -/
def couplingMatrixPC (n : ℕ) (β : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 1
    else if i.val + 1 = j.val ∨ j.val + 1 = i.val then β
    else 0

theorem couplingMatrixPC_apply (n : ℕ) (β : ℝ) (i j : Fin n) :
    couplingMatrixPC n β i j =
      if i = j then 1
      else if i.val + 1 = j.val ∨ j.val + 1 = i.val then β
      else 0 := by rfl

theorem couplingMatrixPC_isSymm (n : ℕ) (β : ℝ) : (couplingMatrixPC n β).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, couplingMatrixPC_apply]
  by_cases h : i = j
  · simp [h]
  · have h' : j ≠ i := Ne.symm h
    simp only [h, h', ↓reduceIte, or_comm]

theorem couplingMatrixPC_isTridiagonal (n : ℕ) (β : ℝ) : (couplingMatrixPC n β).IsTridiagonal := by
  intro i j hij
  simp only [couplingMatrixPC_apply]
  have hne : i ≠ j := by intro heq; subst heq; omega
  have hna : ¬ (i.val + 1 = j.val ∨ j.val + 1 = i.val) := by omega
  simp [hne, hna]

/-- Binary directed tridiagonal coupling matrix `T₂` of Non-Uniform Burst-Sparsity. -/
def couplingMatrixNUBS (n : ℕ) (z : Fin n → Fin 3 → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i = j then z i 1
    else if j.val + 1 = i.val then z i 0
    else if i.val + 1 = j.val then z i 2
    else 0

theorem couplingMatrixNUBS_apply (n : ℕ) (z : Fin n → Fin 3 → ℝ) (i j : Fin n) :
    couplingMatrixNUBS n z i j =
      if i = j then z i 1
      else if j.val + 1 = i.val then z i 0
      else if i.val + 1 = j.val then z i 2
      else 0 := by rfl

theorem couplingMatrixNUBS_isTridiagonal (n : ℕ) (z : Fin n → Fin 3 → ℝ) :
    (couplingMatrixNUBS n z).IsTridiagonal := by
  intro i j hij
  simp only [couplingMatrixNUBS_apply]
  have h1 : i ≠ j := by intro h; subst h; omega
  have h2 : j.val + 1 ≠ i.val := by omega
  have h3 : i.val + 1 ≠ j.val := by omega
  simp [h1, h2, h3]

/-- Indicator directed tridiagonal coupling matrix `T₃` of RCS-SBL. -/
def couplingMatrixRCS (n : ℕ) (I : Fin n → Bool) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 1
    else if i.val + 1 = j.val ∨ j.val + 1 = i.val then (if I i then 1 else 0)
    else 0

theorem couplingMatrixRCS_apply (n : ℕ) (I : Fin n → Bool) (i j : Fin n) :
    couplingMatrixRCS n I i j =
      if i = j then 1
      else if i.val + 1 = j.val ∨ j.val + 1 = i.val then (if I i then 1 else 0)
      else 0 := by rfl

theorem couplingMatrixRCS_isTridiagonal (n : ℕ) (I : Fin n → Bool) :
    (couplingMatrixRCS n I).IsTridiagonal := by
  intro i j hij
  simp only [couplingMatrixRCS_apply]
  have h1 : i ≠ j := by intro h; subst h; omega
  have h2 : ¬ (i.val + 1 = j.val ∨ j.val + 1 = i.val) := by omega
  simp [h1, h2]

/-- Symmetric diversified coupling matrix `T_SPP(β)` with unit diagonal and edge-specific
off-diagonal entries `β_i` on `(i, i + 1)` and `(i + 1, i)`. -/
def couplingMatrixSPP {n : ℕ} (β : Fin (n - 1) → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 1
    else if h : i.val + 1 = j.val then β ⟨i.val, by omega⟩
    else if h' : j.val + 1 = i.val then β ⟨j.val, by omega⟩
    else 0

theorem couplingMatrixSPP_apply {n : ℕ} (β : Fin (n - 1) → ℝ) (i j : Fin n) :
    couplingMatrixSPP β i j =
      if i = j then 1
      else if h : i.val + 1 = j.val then β ⟨i.val, by omega⟩
      else if h' : j.val + 1 = i.val then β ⟨j.val, by omega⟩
      else 0 := by rfl

theorem couplingMatrixSPP_isSymm {n : ℕ} (β : Fin (n - 1) → ℝ) :
    (couplingMatrixSPP β).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, couplingMatrixSPP_apply]
  by_cases h : i = j
  · simp [h]
  · have h' : j ≠ i := Ne.symm h
    by_cases h1 : i.val + 1 = j.val
    · have h2 : ¬ (j.val + 1 = i.val) := by omega
      simp [h, h', h1, h2]
    · by_cases h2 : j.val + 1 = i.val
      · simp [h, h', h1, h2]
      · simp [h, h', h1, h2]

theorem couplingMatrixSPP_isTridiagonal {n : ℕ} (β : Fin (n - 1) → ℝ) :
    (couplingMatrixSPP β).IsTridiagonal := by
  intro i j hij
  simp only [couplingMatrixSPP_apply]
  have h1 : i ≠ j := by intro h; subst h; omega
  have h2 : ¬ (i.val + 1 = j.val) := by omega
  have h3 : ¬ (j.val + 1 = i.val) := by omega
  simp [h1, h2, h3]

theorem couplingMatrixSPP_zero (n : ℕ) :
    couplingMatrixSPP (0 : Fin (n - 1) → ℝ) = (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext i j
  simp only [couplingMatrixSPP_apply, Matrix.one_apply, Pi.zero_apply]
  split_ifs <;> rfl

theorem couplingMatrixSPP_const (n : ℕ) (β₀ : ℝ) :
    couplingMatrixSPP (fun _ : Fin (n - 1) ↦ β₀) = couplingMatrixPC n β₀ := by
  ext i j
  simp only [couplingMatrixSPP_apply, couplingMatrixPC_apply]
  by_cases h : i = j
  · simp [h]
  · by_cases h1 : i.val + 1 = j.val
    · simp [h, h1]
    · by_cases h2 : j.val + 1 = i.val
      · simp [h, h1, h2]
      · simp [h, h1, h2]

/-- Coordinatewise effective precision `(T_SPP α)_i = α_i + β_{i-1} α_{i-1} + β_i α_{i+1}`. -/
def sppPrecision {n : ℕ} (α : Fin n → ℝ) (β : Fin (n - 1) → ℝ) (i : Fin n) : ℝ :=
  α i + leftCoupling β i * leftNeighbor α i + rightCoupling β i * rightNeighbor α i

theorem sppPrecision_def {n : ℕ} (α : Fin n → ℝ) (β : Fin (n - 1) → ℝ) (i : Fin n) :
    sppPrecision α β i =
      α i + leftCoupling β i * leftNeighbor α i + rightCoupling β i * rightNeighbor α i := by rfl

theorem couplingMatrixSPP_mulVec {n : ℕ} (β : Fin (n - 1) → ℝ) (α : Fin n → ℝ) (i : Fin n) :
    (couplingMatrixSPP β *ᵥ α) i = sppPrecision α β i := by
  rw [Matrix.mulVec, dotProduct, sppPrecision_def]
  have hterm : ∀ j : Fin n, couplingMatrixSPP β i j * α j =
      (if j = i then α i else 0) +
      (if h : 0 < i.val then if j = ⟨i.val - 1, by omega⟩ then β ⟨i.val - 1, by omega⟩ *
          α ⟨i.val - 1, by omega⟩ else 0 else 0) +
      (if h : i.val + 1 < n then if j = ⟨i.val + 1, h⟩ then β ⟨i.val, by omega⟩ *
          α ⟨i.val + 1, h⟩ else 0 else 0) := by
    intro j
    rw [couplingMatrixSPP_apply]
    have hdiag : (if j = i then α i else 0) = if i = j then 1 * α j else 0 := by
      by_cases h : i = j <;> simp [h, eq_comm]
    have hleft_eq : (if h : 0 < i.val then if j = ⟨i.val - 1, by omega⟩ then
          β ⟨i.val - 1, by omega⟩ * α ⟨i.val - 1, by omega⟩ else 0 else 0) =
        if h' : j.val + 1 = i.val then β ⟨j.val, by omega⟩ * α j else 0 := by
      split_ifs with h1 h2 h3 h3
      · subst h2; rfl
      · subst h2; dsimp at h3; omega
      · exact absurd (Fin.ext (show j.val = i.val - 1 by omega)) h2
      · rfl
      · omega
      · rfl
    have hright_eq : (if h : i.val + 1 < n then if j = ⟨i.val + 1, h⟩ then
          β ⟨i.val, by omega⟩ * α ⟨i.val + 1, h⟩ else 0 else 0) =
        if h' : i.val + 1 = j.val then β ⟨i.val, by omega⟩ * α j else 0 := by
      split_ifs with h1 h2 h3 h3
      · subst h2; rfl
      · subst h2; dsimp at h3; omega
      · exact absurd (Fin.ext (show j.val = i.val + 1 by omega)) h2
      · rfl
      · omega
      · rfl
    rw [hdiag, hleft_eq, hright_eq]
    by_cases h1 : i = j
    · subst h1
      simp
    · by_cases h2 : i.val + 1 = j.val
      · have h3 : ¬ (j.val + 1 = i.val) := by omega
        simp [h1, h2, h3]
      · by_cases h3 : j.val + 1 = i.val
        · simp [h1, h2, h3]
        · simp [h1, h2, h3]
  simp_rw [hterm, Finset.sum_add_distrib]
  have s1 : ∑ j : Fin n, (if j = i then α i else 0) = α i := by simp
  have s2 : ∑ j : Fin n, (if h : 0 < i.val then
      if j = ⟨i.val - 1, by omega⟩ then β ⟨i.val - 1, by omega⟩ * α ⟨i.val - 1, by omega⟩
      else 0 else 0) = leftCoupling β i * leftNeighbor α i := by
    by_cases h : 0 < i.val <;> simp [h, leftCoupling_def, leftNeighbor_def]
  have s3 : ∑ j : Fin n, (if h : i.val + 1 < n then
      if j = ⟨i.val + 1, h⟩ then β ⟨i.val, by omega⟩ * α ⟨i.val + 1, h⟩
      else 0 else 0) = rightCoupling β i * rightNeighbor α i := by
    by_cases h : i.val + 1 < n <;> simp [h, rightCoupling_def, rightNeighbor_def]
  rw [s1, s2, s3]

theorem sppPrecision_pos {n : ℕ} {α : Fin n → ℝ} {β : Fin (n - 1) → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 ≤ β j) (i : Fin n) :
    0 < sppPrecision α β i := by
  rw [sppPrecision_def]
  have h1 : 0 < α i := hα i
  have h2 : 0 ≤ leftCoupling β i * leftNeighbor α i :=
    mul_nonneg (leftCoupling_nonneg hβ i) (leftNeighbor_nonneg (fun j ↦ (hα j).le) i)
  have h3 : 0 ≤ rightCoupling β i * rightNeighbor α i :=
    mul_nonneg (rightCoupling_nonneg hβ i) (rightNeighbor_nonneg (fun j ↦ (hα j).le) i)
  linarith

/-- Diagonal prior precision matrix `Λ = diag(T_SPP α)`. -/
def sppLambda {n : ℕ} (α : Fin n → ℝ) (β : Fin (n - 1) → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (couplingMatrixSPP β *ᵥ α)

theorem sppLambda_def {n : ℕ} (α : Fin n → ℝ) (β : Fin (n - 1) → ℝ) :
    sppLambda α β = Matrix.diagonal (couplingMatrixSPP β *ᵥ α) := by rfl

theorem sppLambda_eq_diagonal_sppPrecision {n : ℕ} (α : Fin n → ℝ) (β : Fin (n - 1) → ℝ) :
    sppLambda α β = Matrix.diagonal (sppPrecision α β) := by
  rw [sppLambda_def]
  congr 1
  ext i
  exact couplingMatrixSPP_mulVec β α i

theorem sppLambda_posDef {n : ℕ} {α : Fin n → ℝ} {β : Fin (n - 1) → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 ≤ β j) :
    (sppLambda α β).PosDef := by
  rw [sppLambda_eq_diagonal_sppPrecision]
  exact Matrix.PosDef.diagonal (sppPrecision_pos hα hβ)

theorem inv_sppLambda_eq_diagonal_vecInv {n : ℕ} {α : Fin n → ℝ} {β : Fin (n - 1) → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 ≤ β j) :
    (sppLambda α β)⁻¹ = Matrix.diagonal (vecInv (couplingMatrixSPP β *ᵥ α)) := by
  rw [sppLambda_def]
  apply inv_diagonal_eq_diagonal_vecInv
  intro i
  rw [couplingMatrixSPP_mulVec]
  exact (sppPrecision_pos hα hβ i).ne'

/-! ### Variance Transformation Priors, Hyperpriors, Likelihood & Posterior (Sections II.B, III) -/

/-- Precision-transformed multivariate Gaussian prior `N(0, diag(inv(T α)))`. -/
noncomputable def precisionTransformedPrior {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ)
    (α : Fin n → ℝ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  multivariateGaussian 0 (Matrix.diagonal (vecInv (T *ᵥ α)))

theorem precisionTransformedPrior_def {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) (α : Fin n → ℝ) :
    precisionTransformedPrior T α =
      multivariateGaussian 0 (Matrix.diagonal (vecInv (T *ᵥ α))) := by rfl

/-- Variance-transformed multivariate Gaussian prior `N(0, diag(T inv(α)))`. -/
noncomputable def varianceTransformedPrior {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ)
    (α : Fin n → ℝ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  multivariateGaussian 0 (Matrix.diagonal (T *ᵥ vecInv α))

theorem varianceTransformedPrior_def {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) (α : Fin n → ℝ) :
    varianceTransformedPrior T α =
      multivariateGaussian 0 (Matrix.diagonal (T *ᵥ vecInv α)) := by rfl

/-- Space-Power Prior Gaussian measure `p(x | α, β) = N(0, diag(inv(T_SPP α)))`. -/
noncomputable def sppPriorMeasure {n : ℕ} (α : Fin n → ℝ) (β : Fin (n - 1) → ℝ) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  precisionTransformedPrior (couplingMatrixSPP β) α

theorem sppPriorMeasure_def {n : ℕ} (α : Fin n → ℝ) (β : Fin (n - 1) → ℝ) :
    sppPriorMeasure α β =
      multivariateGaussian 0 (Matrix.diagonal (vecInv (couplingMatrixSPP β *ᵥ α))) := by rfl

/-- Space-Power Prior Lebesgue density `p(x | α, β)`. -/
noncomputable def sppPriorPDFReal {n : ℕ} (α : Fin n → ℝ) (β : Fin (n - 1) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  multivariateGaussianPDFReal 0 (Matrix.diagonal (vecInv (couplingMatrixSPP β *ᵥ α))) x

theorem sppPriorPDFReal_def {n : ℕ} (α : Fin n → ℝ) (β : Fin (n - 1) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    sppPriorPDFReal α β x =
      multivariateGaussianPDFReal 0 (Matrix.diagonal (vecInv (couplingMatrixSPP β *ᵥ α))) x := by
  rfl

/-- Product Gamma hyperprior density `p(α) = ∏_i Gamma(α_i | a, b)`. -/
noncomputable def alphaPriorPDFReal {n : ℕ} (a b : ℝ) (α : Fin n → ℝ) : ℝ :=
  ∏ i : Fin n, gammaPDFReal a b (α i)

theorem alphaPriorPDFReal_def {n : ℕ} (a b : ℝ) (α : Fin n → ℝ) :
    alphaPriorPDFReal a b α = ∏ i : Fin n, gammaPDFReal a b (α i) := by rfl

/-- Product Gamma hyperprior density `p(β) = ∏_{i=1}^{N-1} Gamma(β_i | c, d)`. -/
noncomputable def betaPriorPDFReal {n : ℕ} (c d : ℝ) (β : Fin (n - 1) → ℝ) : ℝ :=
  ∏ i : Fin (n - 1), gammaPDFReal c d (β i)

theorem betaPriorPDFReal_def {n : ℕ} (c d : ℝ) (β : Fin (n - 1) → ℝ) :
    betaPriorPDFReal c d β = ∏ i : Fin (n - 1), gammaPDFReal c d (β i) := by rfl

/-- Gamma hyperprior density `p(γ) = Gamma(γ | g, h)` for the noise precision. -/
noncomputable def gammaPriorPDFReal (g h γ : ℝ) : ℝ :=
  gammaPDFReal g h γ

theorem gammaPriorPDFReal_def (g h γ : ℝ) :
    gammaPriorPDFReal g h γ = gammaPDFReal g h γ := by rfl

/-- Gaussian observation likelihood density `p(y | x, γ) = N(Φ x, γ⁻¹ I_M)`. -/
noncomputable def obsLikelihoodPDFReal {m n : ℕ} (Φ : Matrix (Fin m) (Fin n) ℝ) (γ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  multivariateGaussianPDFReal (Φ.toEuclideanLin x) (γ⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ)) y

theorem obsLikelihoodPDFReal_def {m n : ℕ} (Φ : Matrix (Fin m) (Fin n) ℝ) (γ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    obsLikelihoodPDFReal Φ γ x y =
      multivariateGaussianPDFReal (Φ.toEuclideanLin x)
        (γ⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ)) y := by rfl

/-- Posterior precision matrix `Σ⁻¹ = γ Φᵀ Φ + Λ`. -/
def posteriorPrecision {m n : ℕ} (Φ : Matrix (Fin m) (Fin n) ℝ)
    (α : Fin n → ℝ) (β : Fin (n - 1) → ℝ) (γ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  γ • (Φᵀ * Φ) + sppLambda α β

theorem posteriorPrecision_def {m n : ℕ} (Φ : Matrix (Fin m) (Fin n) ℝ)
    (α : Fin n → ℝ) (β : Fin (n - 1) → ℝ) (γ : ℝ) :
    posteriorPrecision Φ α β γ = γ • (Φᵀ * Φ) + sppLambda α β := by rfl

/-- Posterior covariance matrix `Σ = (γ Φᵀ Φ + Λ)⁻¹`. -/
noncomputable def posteriorCov {m n : ℕ} (Φ : Matrix (Fin m) (Fin n) ℝ)
    (α : Fin n → ℝ) (β : Fin (n - 1) → ℝ) (γ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (posteriorPrecision Φ α β γ)⁻¹

theorem posteriorCov_def {m n : ℕ} (Φ : Matrix (Fin m) (Fin n) ℝ)
    (α : Fin n → ℝ) (β : Fin (n - 1) → ℝ) (γ : ℝ) :
    posteriorCov Φ α β γ = (posteriorPrecision Φ α β γ)⁻¹ := by rfl

/-- Posterior mean and MAP estimate `μ = γ Σ Φᵀ y`. -/
noncomputable def posteriorMean {m n : ℕ} (Φ : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (α : Fin n → ℝ) (β : Fin (n - 1) → ℝ) (γ : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  γ • (posteriorCov Φ α β γ * Φᵀ).toEuclideanLin y

theorem posteriorMean_def {m n : ℕ} (Φ : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (α : Fin n → ℝ) (β : Fin (n - 1) → ℝ) (γ : ℝ) :
    posteriorMean Φ y α β γ = γ • (posteriorCov Φ α β γ * Φᵀ).toEuclideanLin y := by rfl

/-! ### EM Surrogate Objectives and Update Rules (Section IV) -/

/-- Reciprocal effective precision `ξ_i = (α_i + β_{i-1} α_{i-1} + β_i α_{i+1})⁻¹`. -/
noncomputable def xi {n : ℕ} (α : Fin n → ℝ) (β : Fin (n - 1) → ℝ) (i : Fin n) : ℝ :=
  (sppPrecision α β i)⁻¹

theorem xi_def {n : ℕ} (α : Fin n → ℝ) (β : Fin (n - 1) → ℝ) (i : Fin n) :
    xi α β i = (sppPrecision α β i)⁻¹ := by rfl

theorem xi_pos {n : ℕ} {α : Fin n → ℝ} {β : Fin (n - 1) → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 ≤ β j) (i : Fin n) : 0 < xi α β i :=
  inv_pos.mpr (sppPrecision_pos hα hβ i)

/-- Neighbor-weighted second-moment sum `η_i = s_i + β_i s_{i+1} + β_{i-1} s_{i-1}`
where `s_k = μ_k² + Σ_{kk}`. -/
def eta {n : ℕ} (s : Fin n → ℝ) (β : Fin (n - 1) → ℝ) (i : Fin n) : ℝ :=
  s i + rightCoupling β i * rightNeighbor s i + leftCoupling β i * leftNeighbor s i

theorem eta_def {n : ℕ} (s : Fin n → ℝ) (β : Fin (n - 1) → ℝ) (i : Fin n) :
    eta s β i =
      s i + rightCoupling β i * rightNeighbor s i + leftCoupling β i * leftNeighbor s i := by rfl

theorem eta_nonneg {n : ℕ} {s : Fin n → ℝ} {β : Fin (n - 1) → ℝ}
    (hs : ∀ i, 0 ≤ s i) (hβ : ∀ j, 0 ≤ β j) (i : Fin n) : 0 ≤ eta s β i := by
  rw [eta_def]
  have h1 : 0 ≤ s i := hs i
  have h2 : 0 ≤ rightCoupling β i * rightNeighbor s i :=
    mul_nonneg (rightCoupling_nonneg hβ i) (rightNeighbor_nonneg hs i)
  have h3 : 0 ≤ leftCoupling β i * leftNeighbor s i :=
    mul_nonneg (leftCoupling_nonneg hβ i) (leftNeighbor_nonneg hs i)
  linarith

/-- EM surrogate objective `Q(α, β)` (up to `(α, β)`-independent constants) for second moments
`s_i = μ_i² + Σ_{ii}`, summing the Gamma prior on `β` over `Fin (n - 1)`. -/
noncomputable def qAlphaBeta {n : ℕ} (a b c d : ℝ) (s : Fin n → ℝ)
    (α : Fin n → ℝ) (β : Fin (n - 1) → ℝ) : ℝ :=
  (∑ i : Fin n, ((a - 1) * Real.log (α i) - b * α i -
      (1 / 2 : ℝ) * sppPrecision α β i * s i +
      (1 / 2 : ℝ) * Real.log (sppPrecision α β i))) +
    ∑ j : Fin (n - 1), ((c - 1) * Real.log (β j) - d * β j)

theorem qAlphaBeta_def {n : ℕ} (a b c d : ℝ) (s : Fin n → ℝ)
    (α : Fin n → ℝ) (β : Fin (n - 1) → ℝ) :
    qAlphaBeta a b c d s α β =
      (∑ i : Fin n, ((a - 1) * Real.log (α i) - b * α i -
          (1 / 2 : ℝ) * sppPrecision α β i * s i +
          (1 / 2 : ℝ) * Real.log (sppPrecision α β i))) +
        ∑ j : Fin (n - 1), ((c - 1) * Real.log (β j) - d * β j) := by rfl

/-- Closed-form analytical update `α_i = (a + 1/2) / (b + (1/2) η_i)`. -/
noncomputable def alphaUpdate {n : ℕ} (a b : ℝ) (s : Fin n → ℝ)
    (β : Fin (n - 1) → ℝ) (i : Fin n) : ℝ :=
  (a + 1 / 2) / (b + (1 / 2) * eta s β i)

theorem alphaUpdate_def {n : ℕ} (a b : ℝ) (s : Fin n → ℝ)
    (β : Fin (n - 1) → ℝ) (i : Fin n) :
    alphaUpdate a b s β i = (a + 1 / 2) / (b + (1 / 2) * eta s β i) := by rfl

/-- Exact noise-precision EM surrogate from `p(γ) = Gamma(γ | g, h)` and Gaussian likelihood
(up to a `γ`-independent constant), with coefficient `(g - 1)` on `log γ`. -/
noncomputable def qGammaTrue (m : ℕ) (g h residSq : ℝ) (γ : ℝ) : ℝ :=
  -(γ / 2) * residSq + ((m : ℝ) / 2 + (g - 1)) * Real.log γ - h * γ

theorem qGammaTrue_def (m : ℕ) (g h residSq γ : ℝ) :
    qGammaTrue m g h residSq γ =
      -(γ / 2) * residSq + ((m : ℝ) / 2 + (g - 1)) * Real.log γ - h * γ := by rfl

/-- Written noise-precision EM surrogate from `\eqref{Q2}`, with coefficient `g`
on `log γ` (corresponding to `Gamma(γ | g + 1, h)`). -/
noncomputable def qGammaPaper (m : ℕ) (g h residSq : ℝ) (γ : ℝ) : ℝ :=
  -(γ / 2) * residSq + ((m : ℝ) / 2 + g) * Real.log γ - h * γ

theorem qGammaPaper_def (m : ℕ) (g h residSq γ : ℝ) :
    qGammaPaper m g h residSq γ =
      -(γ / 2) * residSq + ((m : ℝ) / 2 + g) * Real.log γ - h * γ := by rfl

/-- Exact M-step update maximizing `qGammaTrue`: `(M + 2(g - 1)) / (residSq + 2h)`. -/
noncomputable def gammaUpdateTrue (m : ℕ) (g h residSq : ℝ) : ℝ :=
  ((m : ℝ) + 2 * (g - 1)) / (residSq + 2 * h)

theorem gammaUpdateTrue_def (m : ℕ) (g h residSq : ℝ) :
    gammaUpdateTrue m g h residSq = ((m : ℝ) + 2 * (g - 1)) / (residSq + 2 * h) := by rfl

/-- Written M-step update maximizing `qGammaPaper`: `(M + 2g) / (residSq + 2h)`. -/
noncomputable def gammaUpdatePaper (m : ℕ) (g h residSq : ℝ) : ℝ :=
  ((m : ℝ) + 2 * g) / (residSq + 2 * h)

theorem gammaUpdatePaper_def (m : ℕ) (g h residSq : ℝ) :
    gammaUpdatePaper m g h residSq = ((m : ℝ) + 2 * g) / (residSq + 2 * h) := by rfl

/-! ### Coupling-Parameter Stationarity Function and Cubic Polynomial (Section IV, Thms 1–2) -/

/-- Auxiliary coefficient `A = α_i + β_{i-1} α_{i-1}` in the `β_i` stationarity equation. -/
def betaA {n : ℕ} (α : Fin n → ℝ) (β : Fin (n - 1) → ℝ) (i : Fin (n - 1)) : ℝ :=
  let i0 : Fin n := ⟨i.val, by omega⟩
  α i0 + leftCoupling β i0 * leftNeighbor α i0

theorem betaA_def {n : ℕ} (α : Fin n → ℝ) (β : Fin (n - 1) → ℝ) (i : Fin (n - 1)) :
    betaA α β i =
      α ⟨i.val, by omega⟩ + leftCoupling β ⟨i.val, by omega⟩ *
        leftNeighbor α ⟨i.val, by omega⟩ := by rfl

theorem betaA_pos {n : ℕ} {α : Fin n → ℝ} {β : Fin (n - 1) → ℝ}
    (hα : ∀ k, 0 < α k) (hβ : ∀ j, 0 ≤ β j) (i : Fin (n - 1)) :
    0 < betaA α β i := by
  rw [betaA_def]
  have h1 : 0 < α ⟨i.val, by omega⟩ := hα _
  have h2 : 0 ≤ leftCoupling β ⟨i.val, by omega⟩ * leftNeighbor α ⟨i.val, by omega⟩ :=
    mul_nonneg (leftCoupling_nonneg hβ _) (leftNeighbor_nonneg (fun k ↦ (hα k).le) _)
  linarith

/-- Auxiliary coefficient `E = α_{i+1} + β_{i+1} α_{i+2}` in the `β_i` stationarity equation. -/
def betaE {n : ℕ} (α : Fin n → ℝ) (β : Fin (n - 1) → ℝ) (i : Fin (n - 1)) : ℝ :=
  let i1 : Fin n := ⟨i.val + 1, by omega⟩
  α i1 + rightCoupling β i1 * rightNeighbor α i1

theorem betaE_def {n : ℕ} (α : Fin n → ℝ) (β : Fin (n - 1) → ℝ) (i : Fin (n - 1)) :
    betaE α β i =
      α ⟨i.val + 1, by omega⟩ + rightCoupling β ⟨i.val + 1, by omega⟩ *
        rightNeighbor α ⟨i.val + 1, by omega⟩ := by rfl

theorem betaE_pos {n : ℕ} {α : Fin n → ℝ} {β : Fin (n - 1) → ℝ}
    (hα : ∀ k, 0 < α k) (hβ : ∀ j, 0 ≤ β j) (i : Fin (n - 1)) :
    0 < betaE α β i := by
  rw [betaE_def]
  have h1 : 0 < α ⟨i.val + 1, by omega⟩ := hα _
  have h2 : 0 ≤ rightCoupling β ⟨i.val + 1, by omega⟩ * rightNeighbor α ⟨i.val + 1, by omega⟩ :=
    mul_nonneg (rightCoupling_nonneg hβ _) (rightNeighbor_nonneg (fun k ↦ (hα k).le) _)
  linarith

/-- Auxiliary coefficient `B = (1/2) (α_{i+1} s_i + α_i s_{i+1})` in the `β_i` equation. -/
noncomputable def betaB {n : ℕ} (α s : Fin n → ℝ) (i : Fin (n - 1)) : ℝ :=
  (1 / 2 : ℝ) * (α ⟨i.val + 1, by omega⟩ * s ⟨i.val, by omega⟩ +
    α ⟨i.val, by omega⟩ * s ⟨i.val + 1, by omega⟩)

theorem betaB_def {n : ℕ} (α s : Fin n → ℝ) (i : Fin (n - 1)) :
    betaB α s i =
      (1 / 2 : ℝ) * (α ⟨i.val + 1, by omega⟩ * s ⟨i.val, by omega⟩ +
        α ⟨i.val, by omega⟩ * s ⟨i.val + 1, by omega⟩) := by rfl

theorem betaB_nonneg {n : ℕ} {α s : Fin n → ℝ}
    (hα : ∀ k, 0 ≤ α k) (hs : ∀ k, 0 ≤ s k) (i : Fin (n - 1)) :
    0 ≤ betaB α s i := by
  rw [betaB_def]
  have h1 := mul_nonneg (hα ⟨i.val + 1, by omega⟩) (hs ⟨i.val, by omega⟩)
  have h2 := mul_nonneg (hα ⟨i.val, by omega⟩) (hs ⟨i.val + 1, by omega⟩)
  linarith

/-- Rational stationarity function `f(β) = (c - 1)/β - d + (1/2)(α₁/(A + β α₁) + α₀/(E + β α₀)) - B`
for updating coupling parameter `β_i`. -/
noncomputable def betaStationaryFun (c d A E B α₀ α₁ t : ℝ) : ℝ :=
  (c - 1) / t - d + (1 / 2 : ℝ) * (α₁ / (A + t * α₁) + α₀ / (E + t * α₀)) - B

theorem betaStationaryFun_def (c d A E B α₀ α₁ t : ℝ) :
    betaStationaryFun c d A E B α₀ α₁ t =
      (c - 1) / t - d + (1 / 2 : ℝ) * (α₁ / (A + t * α₁) + α₀ / (E + t * α₀)) - B := by rfl

/-- Equivalent cubic polynomial `ã t³ + b̃ t² + c̃ t + d̃` obtained by clearing denominators
in `betaStationaryFun c d A E B α₀ α₁ t = 0`. -/
def betaCubic (c d A E B α₀ α₁ : ℝ) : Cubic ℝ where
  a := 2 * (B + d) * α₀ * α₁
  b := 2 * (B + d) * (A * α₀ + E * α₁) - 2 * c * α₀ * α₁
  c := (1 - 2 * c) * (A * α₀ + E * α₁) + 2 * (B + d) * A * E
  d := 2 * (1 - c) * A * E

@[simp]
theorem betaCubic_a (c d A E B α₀ α₁ : ℝ) :
    (betaCubic c d A E B α₀ α₁).a = 2 * (B + d) * α₀ * α₁ := by rfl

@[simp]
theorem betaCubic_b (c d A E B α₀ α₁ : ℝ) :
    (betaCubic c d A E B α₀ α₁).b =
      2 * (B + d) * (A * α₀ + E * α₁) - 2 * c * α₀ * α₁ := by rfl

@[simp]
theorem betaCubic_c (c d A E B α₀ α₁ : ℝ) :
    (betaCubic c d A E B α₀ α₁).c =
      (1 - 2 * c) * (A * α₀ + E * α₁) + 2 * (B + d) * A * E := by rfl

@[simp]
theorem betaCubic_d (c d A E B α₀ α₁ : ℝ) :
    (betaCubic c d A E B α₀ α₁).d = 2 * (1 - c) * A * E := by rfl

theorem betaCubic_a_pos {c d A E B α₀ α₁ : ℝ}
    (hBd : 0 < B + d) (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) :
    0 < (betaCubic c d A E B α₀ α₁).a := by
  rw [betaCubic_a]
  positivity

theorem betaCubic_d_neg {c d A E B α₀ α₁ : ℝ}
    (hc : 1 < c) (hA : 0 < A) (hE : 0 < E) :
    (betaCubic c d A E B α₀ α₁).d < 0 := by
  rw [betaCubic_d]
  have h1c : 1 - c < 0 := by linarith
  have hAE : 0 < A * E := mul_pos hA hE
  nlinarith

end Papers.arxiv_2505_08518
