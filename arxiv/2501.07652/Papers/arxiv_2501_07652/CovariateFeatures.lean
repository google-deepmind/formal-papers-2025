module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yahya Sattar, Yassir Jedra, Maryam Fazel,
   Sarah Dean, "Finite Sample Identification of Partially Observed Bilinear Dynamical Systems",
   arXiv:2501.07652 (v2), https://arxiv.org/abs/2501.07652. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Kronecker Covariate Features and Design Matrix

This module formalizes the augmented input vectors, iterated Kronecker covariate features,
partition blocks, finite-window representation, design matrix, and empirical covariate Gram
matrix for partially observed bilinear dynamical systems from `arXiv:2501.07652v2`
(`eqn:util_wtil_vec`, `eqn:util_vec`, `main.tex:1405-1435`,
`main.tex:1751-1760`, `main.tex:2092-2095`), proved under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2501_07652.augmentedInput`: augmented input vector
  `\bar{u}_t = [1, u_t^\top]^\top` in `\mathbb{R}^{p + 1}`.
* `Papers.arxiv_2501_07652.CovariateLagIdx`, `Papers.arxiv_2501_07652.CovariateIdx`,
  `Papers.arxiv_2501_07652.covariateDim`: structured index types and dimension
  `d_{\tilde{u}} = (p + 1)^L + p - 1` of the covariate vector `\tilde{u}_t`.
* `Papers.arxiv_2501_07652.AuxCovariateIdx`, `Papers.arxiv_2501_07652.auxCovariateDim`:
  structured index type and dimension `d_{\tilde{\tilde{u}}}` of the auxiliary Kronecker feature
  vector `\tilde{\tilde{u}}_t`.
* `Papers.arxiv_2501_07652.auxCovariateBlock`, `Papers.arxiv_2501_07652.covariateLagBlock`,
  `Papers.arxiv_2501_07652.covariateVec`, `Papers.arxiv_2501_07652.auxCovariateVec`:
  Kronecker feature blocks and full covariate vectors `\tilde{u}_t` and `\tilde{\tilde{u}}_t`.
* `Papers.arxiv_2501_07652.covariateWindowMap`: continuous and measurable representation of
  `\tilde{u}_t` as a function of the finite input window `(u_t, u_{t-1}, \dots, u_{t-L})`.
* `Papers.arxiv_2501_07652.designMatrix`, `Papers.arxiv_2501_07652.covariateGramMatrix`:
  design matrix `\tilde{U}` over `[L, T]` and empirical Gram matrix
  `\tilde{U}^\top \tilde{U} = \sum_{t=L}^T \tilde{u}_t \tilde{u}_t^\top`.
-/

public section
noncomputable section

namespace Papers.arxiv_2501_07652

open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator MatrixOrder RealInnerProductSpace

/-! ### Augmented input `\bar{u}_t = [1, u_t^\top]^\top` (`main.tex:1406-1408, 1755`) -/

/-- The augmented input vector `\bar{u} = [1, u^\top]^\top \in \mathbb{R}^{p + 1}` obtained by
prepending `1` to an input vector `u \in \mathbb{R}^p`. -/
def augmentedInput {p : ℕ} (u : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin (p + 1)) :=
  WithLp.toLp 2 (Fin.cons 1 u.ofLp)

/-- Explicit formula for `augmentedInput`. -/
theorem augmentedInput_def {p : ℕ} (u : EuclideanSpace ℝ (Fin p)) :
    augmentedInput u = WithLp.toLp 2 (Fin.cons 1 u.ofLp) := by rfl

/-- The zeroth coordinate of `augmentedInput u` is `1`. -/
@[simp] theorem augmentedInput_zero {p : ℕ} (u : EuclideanSpace ℝ (Fin p)) :
    augmentedInput u 0 = 1 := by rfl

/-- Compatibility of `augmentedInput` at successor coordinates. -/
@[simp] theorem augmentedInput_succ {p : ℕ} (u : EuclideanSpace ℝ (Fin p)) (i : Fin p) :
    augmentedInput u i.succ = u i := by rfl

/-- Squared Euclidean norm identity `‖\bar{u}‖_2^2 = 1 + ‖u‖_2^2`. -/
@[simp] theorem norm_augmentedInput_sq {p : ℕ} (u : EuclideanSpace ℝ (Fin p)) :
    ‖augmentedInput u‖ ^ 2 = 1 + ‖u‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, augmentedInput_zero,
    augmentedInput_succ, one_pow]

/-- Euclidean norm of `augmentedInput u`. -/
theorem norm_augmentedInput {p : ℕ} (u : EuclideanSpace ℝ (Fin p)) :
    ‖augmentedInput u‖ = Real.sqrt (1 + ‖u‖ ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg (augmentedInput u)), norm_augmentedInput_sq]

/-- Decomposition of `⟪q, augmentedInput u⟫` into head and tail components. -/
theorem inner_augmentedInput {p : ℕ} (q : EuclideanSpace ℝ (Fin (p + 1)))
    (u : EuclideanSpace ℝ (Fin p)) :
    ⟪q, augmentedInput u⟫_ℝ = q 0 + ⟪WithLp.toLp 2 (Fin.tail q.ofLp), u⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_succ,
    augmentedInput_zero, augmentedInput_succ, one_mul, Fin.tail]

/-- Continuity of `augmentedInput`. -/
theorem continuous_augmentedInput {p : ℕ} : Continuous (@augmentedInput p) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  exact Fin.cases continuous_const (fun j ↦ PiLp.continuous_apply 2 _ j) i

/-- Measurability of `augmentedInput`. -/
theorem measurable_augmentedInput {p : ℕ} : Measurable (@augmentedInput p) :=
  continuous_augmentedInput.measurable

/-! ### Covariate and auxiliary feature index types and dimensions (`main.tex:1433, 1756-1759`) -/

/-- Index type for lag block `ℓ + 1` of `\tilde{u}_t`, of dimension `(p + 1)^ℓ p`. -/
abbrev CovariateLagIdx (p ℓ : ℕ) : Type := (Fin ℓ → Fin (p + 1)) × Fin p

/-- Structured index type for `\tilde{u}_t`, decomposing into `u_t` and `L` lag blocks. -/
abbrev CovariateIdx (p L : ℕ) : Type := Fin p ⊕ Σ ℓ : Fin L, CovariateLagIdx p ℓ.1

/-- Dimension `d_{\tilde{u}} = (p + 1)^L + p - 1` of the covariate vector `\tilde{u}_t`. -/
def covariateDim (p L : ℕ) : ℕ := (p + 1) ^ L + p - 1

/-- Explicit formula for `covariateDim`. -/
theorem covariateDim_def (p L : ℕ) : covariateDim p L = (p + 1) ^ L + p - 1 := by rfl

/-- Cardinality of a single Kronecker lag block index `CovariateLagIdx p ℓ`. -/
theorem card_covariateLagIdx (p ℓ : ℕ) :
    Fintype.card (CovariateLagIdx p ℓ) = (p + 1) ^ ℓ * p := by simp [CovariateLagIdx]

/-- Geometric sum identity `p + \sum_{\ell=0}^{L-1} p (p + 1)^\ell = (p + 1)^L + p - 1`. -/
theorem sum_covariateLag_dim (p L : ℕ) :
    p + ∑ ℓ ∈ Finset.range L, p * (p + 1) ^ ℓ = covariateDim p L := by
  induction L with
  | zero => simp [covariateDim]
  | succ L ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih]
    have hpow : 1 ≤ (p + 1) ^ L := Nat.one_le_pow L (p + 1) (Nat.succ_pos p)
    have hstep : (p + 1) ^ (L + 1) = (p + 1) ^ L + p * (p + 1) ^ L := by rw [pow_succ]; ring
    rw [covariateDim, covariateDim, hstep]; omega

/-- Cardinality of `CovariateIdx p L` equals `covariateDim p L`. -/
theorem card_covariateIdx (p L : ℕ) : Fintype.card (CovariateIdx p L) = covariateDim p L := by
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma, ← sum_covariateLag_dim]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range (fun ℓ ↦ p * (p + 1) ^ ℓ) L]
  exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [card_covariateLagIdx, mul_comm]

/-- When `1 ≤ p`, the covariate dimension `covariateDim p L` is strictly positive. -/
theorem covariateDim_pos {p L : ℕ} (hp : 1 ≤ p) : 0 < covariateDim p L := by
  have hpow : 1 ≤ (p + 1) ^ L := Nat.one_le_pow L (p + 1) (Nat.succ_pos p)
  simp only [covariateDim]; omega

/-- When `1 ≤ p`, the covariate index type `CovariateIdx p L` is nonempty. -/
theorem nonempty_covariateIdx {p L : ℕ} (hp : 1 ≤ p) : Nonempty (CovariateIdx p L) :=
  Fintype.card_pos_iff.mp (by rw [card_covariateIdx]; exact covariateDim_pos hp)

/-- Upper bound `(p + 1)^L + p - 1 ≤ (p + 1)^{L + 1}` on the covariate dimension. -/
theorem covariateDim_le_pow {p L : ℕ} : covariateDim p L ≤ (p + 1) ^ (L + 1) := by
  have hpow : 1 ≤ (p + 1) ^ L := Nat.one_le_pow L (p + 1) (Nat.succ_pos p)
  have hmul : p ≤ p * (p + 1) ^ L := Nat.le_mul_of_pos_right p hpow
  have hstep : (p + 1) ^ (L + 1) = (p + 1) ^ L + p * (p + 1) ^ L := by rw [pow_succ]; ring
  rw [covariateDim, hstep]; omega

/-- Canonical equivalence between `CovariateIdx p L` and `Fin (covariateDim p L)`. -/
def covariateIdxEquiv (p L : ℕ) : CovariateIdx p L ≃ Fin (covariateDim p L) :=
  Fintype.equivOfCardEq (by rw [card_covariateIdx, Fintype.card_fin])

/-- Structured index type for the auxiliary Kronecker feature vector `\tilde{\tilde{u}}_t`. -/
abbrev AuxCovariateIdx (p L : ℕ) : Type := Σ ℓ : Fin L, (Fin (ℓ.1 + 1) → Fin (p + 1))

/-- Dimension `d_{\tilde{\tilde{u}}} = \sum_{\ell=0}^{L-1} (p + 1)^{\ell + 1}` of
`\tilde{\tilde{u}}_t`. -/
def auxCovariateDim (p L : ℕ) : ℕ := ∑ ℓ ∈ Finset.range L, (p + 1) ^ (ℓ + 1)

/-- Explicit formula for `auxCovariateDim`. -/
theorem auxCovariateDim_def (p L : ℕ) :
    auxCovariateDim p L = ∑ ℓ ∈ Finset.range L, (p + 1) ^ (ℓ + 1) := by rfl

/-- Cardinality of `AuxCovariateIdx p L` equals `auxCovariateDim p L`. -/
theorem card_auxCovariateIdx (p L : ℕ) :
    Fintype.card (AuxCovariateIdx p L) = auxCovariateDim p L := by
  simp only [AuxCovariateIdx, auxCovariateDim, Fintype.card_sigma, Fintype.card_pi,
    Fintype.card_fin, Finset.prod_const, Finset.card_univ]
  exact Fin.sum_univ_eq_sum_range (fun ℓ ↦ (p + 1) ^ (ℓ + 1)) L

/-- Geometric series identity `p \cdot d_{\tilde{\tilde{u}}} = (p + 1)^{L + 1} - (p + 1)`. -/
theorem mul_auxCovariateDim (p L : ℕ) :
    p * auxCovariateDim p L = (p + 1) ^ (L + 1) - (p + 1) := by
  induction L with
  | zero => simp [auxCovariateDim]
  | succ L ih =>
    rw [auxCovariateDim, Finset.sum_range_succ, mul_add, ← auxCovariateDim, ih]
    have hpow : p + 1 ≤ (p + 1) ^ (L + 1) := by
      simpa using Nat.pow_le_pow_right (Nat.succ_pos p) (Nat.succ_pos L)
    have hstep : (p + 1) ^ (L + 1 + 1) = (p + 1) ^ (L + 1) + p * (p + 1) ^ (L + 1) := by
      rw [pow_succ]; ring
    rw [hstep]; omega

/-- Closed-form quotient `d_{\tilde{\tilde{u}}} = ((p + 1)^{L + 1} - (p + 1)) / p` for `1 ≤ p`. -/
theorem auxCovariateDim_eq_div {p L : ℕ} (hp : 1 ≤ p) :
    auxCovariateDim p L = ((p + 1) ^ (L + 1) - (p + 1)) / p := by
  rw [← mul_auxCovariateDim p L, Nat.mul_div_cancel_left _ hp]

/-! ### Partition blocks, full covariate vector, and Kronecker identities
(`main.tex:1409-1413, 1751-1755, 1788-1795, 2094`) -/

/-- The `k`-fold Kronecker block `[\tilde{\tilde{u}}_t]_k = \bar{u}_{t-1} \otimes \cdots \otimes
\bar{u}_{t-k}` indexed by `Fin k → Fin (p + 1)`. -/
def auxCovariateBlock {p : ℕ} (u : ℕ → EuclideanSpace ℝ (Fin p)) (t k : ℕ) :
    EuclideanSpace ℝ (Fin k → Fin (p + 1)) :=
  WithLp.toLp 2 (fun idx ↦ ∏ r : Fin k, augmentedInput (u (t - 1 - r.1)) (idx r))

/-- Explicit formula for `auxCovariateBlock`. -/
theorem auxCovariateBlock_def {p : ℕ} (u : ℕ → EuclideanSpace ℝ (Fin p)) (t k : ℕ) :
    auxCovariateBlock u t k =
      WithLp.toLp 2 (fun idx ↦ ∏ r : Fin k, augmentedInput (u (t - 1 - r.1)) (idx r)) := by rfl

/-- Coordinate evaluation of `auxCovariateBlock`. -/
@[simp] theorem auxCovariateBlock_apply {p : ℕ} (u : ℕ → EuclideanSpace ℝ (Fin p)) (t k : ℕ)
    (idx : Fin k → Fin (p + 1)) :
    auxCovariateBlock u t k idx = ∏ r : Fin k, augmentedInput (u (t - 1 - r.1)) (idx r) := by rfl

/-- Squared norm of `auxCovariateBlock` factors as the product of the factor squared norms. -/
theorem norm_auxCovariateBlock_sq {p : ℕ} (u : ℕ → EuclideanSpace ℝ (Fin p)) (t k : ℕ) :
    ‖auxCovariateBlock u t k‖ ^ 2 = ∏ r : Fin k, ‖augmentedInput (u (t - 1 - r.1))‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, auxCovariateBlock_apply, ← Finset.prod_pow]
  exact (Fintype.prod_sum fun (r : Fin k) (j : Fin (p + 1)) ↦
    (augmentedInput (u (t - 1 - r.1)) j) ^ 2).symm

/-- Equivalence splitting `Fin (k + 1) → Fin n` into `Fin.init` and `Fin.last k`. -/
def finSuccFunEquiv (k n : ℕ) : (Fin (k + 1) → Fin n) ≃ (Fin k → Fin n) × Fin n where
  toFun idx := (Fin.init idx, idx (Fin.last k))
  invFun pair := Fin.snoc pair.1 pair.2
  left_inv idx := Fin.snoc_init_self idx
  right_inv _ := by ext <;> simp

/-- Forward evaluation of `finSuccFunEquiv`. -/
@[simp] theorem finSuccFunEquiv_apply (k n : ℕ) (idx : Fin (k + 1) → Fin n) :
    finSuccFunEquiv k n idx = (Fin.init idx, idx (Fin.last k)) := by rfl

/-- Inverse evaluation of `finSuccFunEquiv`. -/
@[simp] theorem finSuccFunEquiv_symm_apply (k n : ℕ) (pair : (Fin k → Fin n) × Fin n) :
    (finSuccFunEquiv k n).symm pair = Fin.snoc pair.1 pair.2 := by rfl

/-- Recursive Kronecker factorization `[\tilde{\tilde{u}}_t]_{k + 1} =
[\tilde{\tilde{u}}_t]_k \otimes \bar{u}_{t - 1 - k}` separating `Fin.last k`. -/
theorem auxCovariateBlock_succ_apply {p : ℕ} (u : ℕ → EuclideanSpace ℝ (Fin p)) (t k : ℕ)
    (idx : Fin (k + 1) → Fin (p + 1)) :
    auxCovariateBlock u t (k + 1) idx =
      auxCovariateBlock u t k (Fin.init idx) *
        augmentedInput (u (t - 1 - k)) (idx (Fin.last k)) := by
  simp only [auxCovariateBlock_apply, Fin.prod_univ_castSucc, Fin.val_castSucc, Fin.val_last,
    Fin.init_def]

/-- Recursive Kronecker factorization evaluated along `(finSuccFunEquiv k (p + 1)).symm`. -/
theorem auxCovariateBlock_succ_symm_apply {p : ℕ} (u : ℕ → EuclideanSpace ℝ (Fin p)) (t k : ℕ)
    (idx₀ : Fin k → Fin (p + 1)) (j : Fin (p + 1)) :
    auxCovariateBlock u t (k + 1) ((finSuccFunEquiv k (p + 1)).symm (idx₀, j)) =
      auxCovariateBlock u t k idx₀ * augmentedInput (u (t - 1 - k)) j := by
  rw [auxCovariateBlock_succ_apply, finSuccFunEquiv_symm_apply, Fin.init_snoc, Fin.snoc_last]

/-- Lag block `\bar{u}_{t-1} \otimes \cdots \otimes \bar{u}_{t-\ell} \otimes u_{t-1-\ell}` of
`\tilde{u}_t` (`\ell = 0` gives `u_{t-1}`). -/
def covariateLagBlock {p : ℕ} (u : ℕ → EuclideanSpace ℝ (Fin p)) (t ℓ : ℕ) :
    EuclideanSpace ℝ (CovariateLagIdx p ℓ) :=
  WithLp.toLp 2 (fun ij ↦ auxCovariateBlock u t ℓ ij.1 * u (t - 1 - ℓ) ij.2)

/-- Explicit formula for `covariateLagBlock`. -/
theorem covariateLagBlock_def {p : ℕ} (u : ℕ → EuclideanSpace ℝ (Fin p)) (t ℓ : ℕ) :
    covariateLagBlock u t ℓ =
      WithLp.toLp 2 (fun ij ↦ auxCovariateBlock u t ℓ ij.1 * u (t - 1 - ℓ) ij.2) := by rfl

/-- Coordinate evaluation of `covariateLagBlock`. -/
@[simp] theorem covariateLagBlock_apply {p : ℕ} (u : ℕ → EuclideanSpace ℝ (Fin p)) (t ℓ : ℕ)
    (ij : CovariateLagIdx p ℓ) :
    covariateLagBlock u t ℓ ij = auxCovariateBlock u t ℓ ij.1 * u (t - 1 - ℓ) ij.2 := by rfl

/-- Multiplicative norm identity `‖[\tilde{u}_t]_{\ell + 1}‖_2^2 =
‖[\tilde{\tilde{u}}_t]_\ell‖_2^2 ‖u_{t - 1 - \ell}‖_2^2`. -/
theorem norm_covariateLagBlock_sq {p : ℕ} (u : ℕ → EuclideanSpace ℝ (Fin p)) (t ℓ : ℕ) :
    ‖covariateLagBlock u t ℓ‖ ^ 2 = ‖auxCovariateBlock u t ℓ‖ ^ 2 * ‖u (t - 1 - ℓ)‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, covariateLagBlock_apply]
  rw [Fintype.sum_prod_type]
  simp only [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]

/-- The full covariate vector `\tilde{u}_t` stacking `u_t` and the `L` Kronecker lag blocks. -/
def covariateVec {p : ℕ} (u : ℕ → EuclideanSpace ℝ (Fin p)) (L t : ℕ) :
    EuclideanSpace ℝ (CovariateIdx p L) :=
  WithLp.toLp 2 (Sum.elim (u t).ofLp (fun ⟨ℓ, ij⟩ ↦ covariateLagBlock u t ℓ.1 ij))

/-- Explicit formula for `covariateVec`. -/
theorem covariateVec_def {p : ℕ} (u : ℕ → EuclideanSpace ℝ (Fin p)) (L t : ℕ) :
    covariateVec u L t =
      WithLp.toLp 2 (Sum.elim (u t).ofLp (fun ⟨ℓ, ij⟩ ↦ covariateLagBlock u t ℓ.1 ij)) := by rfl

/-- Evaluation of `covariateVec` on the lag-`0` block `Sum.inl i`. -/
@[simp] theorem covariateVec_inl {p : ℕ} (u : ℕ → EuclideanSpace ℝ (Fin p)) (L t : ℕ)
    (i : Fin p) : covariateVec u L t (Sum.inl i) = u t i := by rfl

/-- Evaluation of `covariateVec` on lag block `Sum.inr ⟨ℓ, ij⟩`. -/
@[simp] theorem covariateVec_inr {p : ℕ} (u : ℕ → EuclideanSpace ℝ (Fin p)) (L t : ℕ) (ℓ : Fin L)
    (ij : CovariateLagIdx p ℓ.1) :
    covariateVec u L t (Sum.inr ⟨ℓ, ij⟩) = covariateLagBlock u t ℓ.1 ij := by rfl

/-- Projection of `v \in \mathbb{R}^{d_{\tilde{u}}}` onto its lag-`0` block in `\mathbb{R}^p`. -/
def covariateProjZero {p L : ℕ} (v : EuclideanSpace ℝ (CovariateIdx p L)) :
    EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 (fun i ↦ v (Sum.inl i))

/-- Explicit formula for `covariateProjZero`. -/
theorem covariateProjZero_def {p L : ℕ} (v : EuclideanSpace ℝ (CovariateIdx p L)) :
    covariateProjZero v = WithLp.toLp 2 (fun i ↦ v (Sum.inl i)) := by rfl

/-- Coordinate evaluation of `covariateProjZero`. -/
@[simp] theorem covariateProjZero_apply {p L : ℕ} (v : EuclideanSpace ℝ (CovariateIdx p L))
    (i : Fin p) : covariateProjZero v i = v (Sum.inl i) := by rfl

/-- Projection of `v \in \mathbb{R}^{d_{\tilde{u}}}` onto its `(ℓ + 1)`-th Kronecker lag block. -/
def covariateProjLag {p L : ℕ} (v : EuclideanSpace ℝ (CovariateIdx p L)) (ℓ : Fin L) :
    EuclideanSpace ℝ (CovariateLagIdx p ℓ.1) :=
  WithLp.toLp 2 (fun ij ↦ v (Sum.inr ⟨ℓ, ij⟩))

/-- Explicit formula for `covariateProjLag`. -/
theorem covariateProjLag_def {p L : ℕ} (v : EuclideanSpace ℝ (CovariateIdx p L)) (ℓ : Fin L) :
    covariateProjLag v ℓ = WithLp.toLp 2 (fun ij ↦ v (Sum.inr ⟨ℓ, ij⟩)) := by rfl

/-- Coordinate evaluation of `covariateProjLag`. -/
@[simp] theorem covariateProjLag_apply {p L : ℕ} (v : EuclideanSpace ℝ (CovariateIdx p L))
    (ℓ : Fin L) (ij : CovariateLagIdx p ℓ.1) :
    covariateProjLag v ℓ ij = v (Sum.inr ⟨ℓ, ij⟩) := by rfl

/-- Orthogonal norm decomposition of `v \in \mathbb{R}^{d_{\tilde{u}}}` across its `L + 1`
partition blocks. -/
theorem norm_covariateProj_sq_sum {p L : ℕ} (v : EuclideanSpace ℝ (CovariateIdx p L)) :
    ‖covariateProjZero v‖ ^ 2 + ∑ ℓ : Fin L, ‖covariateProjLag v ℓ‖ ^ 2 = ‖v‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, covariateProjZero_apply, covariateProjLag_apply]
  rw [Fintype.sum_sum_type, Fintype.sum_sigma]

/-- Block decomposition of `⟪v, \tilde{u}_t⟫` across the `L + 1` partition blocks. -/
theorem inner_covariateVec_eq_sum {p L : ℕ} (v : EuclideanSpace ℝ (CovariateIdx p L))
    (u : ℕ → EuclideanSpace ℝ (Fin p)) (t : ℕ) :
    ⟪v, covariateVec u L t⟫_ℝ =
      ⟪covariateProjZero v, u t⟫_ℝ +
        ∑ ℓ : Fin L, ⟪covariateProjLag v ℓ, covariateLagBlock u t ℓ.1⟫_ℝ := by
  simp only [PiLp.inner_apply, covariateProjZero_apply, covariateProjLag_apply]
  rw [Fintype.sum_sum_type, Fintype.sum_sigma]
  simp only [covariateVec_inl, covariateVec_inr]

/-- Block decomposition of the squared Euclidean norm `‖\tilde{u}_t‖_2^2`. -/
theorem norm_covariateVec_sq {p : ℕ} (u : ℕ → EuclideanSpace ℝ (Fin p)) (L t : ℕ) :
    ‖covariateVec u L t‖ ^ 2 = ‖u t‖ ^ 2 + ∑ ℓ : Fin L, ‖covariateLagBlock u t ℓ.1‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq]
  rw [Fintype.sum_sum_type, Fintype.sum_sigma]
  simp only [covariateVec_inl, covariateVec_inr]

/-- Continuous map constructing `\tilde{u}_t` from the finite input window `r ↦ u_{t - r}`. -/
def covariateWindowMap (p L : ℕ) (w : Fin (L + 1) → EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (CovariateIdx p L) :=
  WithLp.toLp 2 <| Sum.elim (w 0).ofLp fun ⟨ℓ, ij⟩ ↦
    (∏ r : Fin ℓ.1, augmentedInput (w (Fin.castLE ℓ.isLt.le r).succ) (ij.1 r)) * w ℓ.succ ij.2

/-- Explicit formula for `covariateWindowMap`. -/
theorem covariateWindowMap_def (p L : ℕ) (w : Fin (L + 1) → EuclideanSpace ℝ (Fin p)) :
    covariateWindowMap p L w =
      WithLp.toLp 2 (Sum.elim (w 0).ofLp fun ⟨ℓ, ij⟩ ↦
        (∏ r : Fin ℓ.1, augmentedInput (w (Fin.castLE ℓ.isLt.le r).succ) (ij.1 r)) *
          w ℓ.succ ij.2) := by rfl

private lemma continuous_finset_prod_real {X α : Type*} [TopologicalSpace X] (s : Finset α)
    (f : α → X → ℝ) (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous (fun x ↦ ∏ a ∈ s, f a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- Continuity of `covariateWindowMap p L`. -/
theorem continuous_covariateWindowMap (p L : ℕ) : Continuous (covariateWindowMap p L) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun idx ↦ ?_)
  cases idx with
  | inl i => exact (PiLp.continuous_apply 2 _ i).comp (continuous_apply 0)
  | inr s =>
    obtain ⟨ℓ, ij⟩ := s
    refine Continuous.mul (continuous_finset_prod_real Finset.univ _ fun r _ ↦ ?_)
      ((PiLp.continuous_apply 2 _ ij.2).comp (continuous_apply ℓ.succ))
    exact (PiLp.continuous_apply 2 _ (ij.1 r)).comp
      (continuous_augmentedInput.comp (continuous_apply (Fin.castLE ℓ.isLt.le r).succ))

/-- Measurability of `covariateWindowMap p L`. -/
theorem measurable_covariateWindowMap (p L : ℕ) : Measurable (covariateWindowMap p L) :=
  (continuous_covariateWindowMap p L).measurable

/-- Applying `covariateWindowMap p L` to `r ↦ u (t - r.1)` recovers `covariateVec u L t`. -/
@[simp] theorem covariateWindowMap_eq {p : ℕ} (u : ℕ → EuclideanSpace ℝ (Fin p)) (L t : ℕ) :
    covariateWindowMap p L (fun r ↦ u (t - r.1)) = covariateVec u L t := by
  ext idx
  cases idx with
  | inl i => simp [covariateWindowMap]
  | inr s =>
    obtain ⟨ℓ, ij⟩ := s
    simp only [covariateWindowMap, PiLp.toLp_apply, Sum.elim_inr, covariateVec_inr,
      covariateLagBlock_apply, auxCovariateBlock_apply, Fin.val_succ, Fin.val_castLE]
    congr 1
    · refine Finset.prod_congr rfl fun r _ ↦ ?_
      have hr : t - (r.1 + 1) = t - 1 - r.1 := by omega
      rw [hr]
    · have hℓ : t - (ℓ.1 + 1) = t - 1 - ℓ.1 := by omega
      rw [hℓ]

/-- Measurability of `ω ↦ covariateVec (fun s ↦ u s ω) L t` for measurable random inputs `u`. -/
theorem measurable_covariateVec {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    (u : ℕ → Ω → EuclideanSpace ℝ (Fin p)) (hu : ∀ s, Measurable (u s)) (L t : ℕ) :
    Measurable (fun ω ↦ covariateVec (fun s ↦ u s ω) L t) := by
  have heq : (fun ω ↦ covariateVec (fun s ↦ u s ω) L t) =
      (covariateWindowMap p L) ∘ (fun ω (r : Fin (L + 1)) ↦ u (t - r.1) ω) :=
    funext fun ω ↦ (covariateWindowMap_eq (fun s ↦ u s ω) L t).symm
  rw [heq]
  exact (measurable_covariateWindowMap p L).comp (measurable_pi_iff.mpr fun r ↦ hu (t - r.1))

/-- `covariateVec u L t` depends only on the input values `u s` for `t - L ≤ s ≤ t`. -/
theorem covariateVec_congr_window {p : ℕ} {u u' : ℕ → EuclideanSpace ℝ (Fin p)} {L t : ℕ}
    (h : ∀ s, t - L ≤ s → s ≤ t → u s = u' s) :
    covariateVec u L t = covariateVec u' L t := by
  rw [← covariateWindowMap_eq u L t, ← covariateWindowMap_eq u' L t]
  exact congrArg (covariateWindowMap p L) (funext fun r ↦ h (t - r.1) (by omega) (Nat.sub_le _ _))

/-- If every input in `[t - L, t]` has squared norm `p`, then
`‖covariateVec u L t‖ ^ 2 = covariateDim p L`. -/
theorem norm_covariateVec_sq_of_norm_sq_eq {p : ℕ} {u : ℕ → EuclideanSpace ℝ (Fin p)} {L t : ℕ}
    (hu : ∀ s, t - L ≤ s → s ≤ t → ‖u s‖ ^ 2 = (p : ℝ)) :
    ‖covariateVec u L t‖ ^ 2 = (covariateDim p L : ℝ) := by
  rw [norm_covariateVec_sq, hu t (Nat.sub_le t L) le_rfl]
  have hlag (ℓ : Fin L) : ‖covariateLagBlock u t ℓ.1‖ ^ 2 = (p : ℝ) * (p + 1 : ℝ) ^ ℓ.1 := by
    rw [norm_covariateLagBlock_sq, norm_auxCovariateBlock_sq,
      hu (t - 1 - ℓ.1) (by omega) (by omega)]
    have haug (r : Fin ℓ.1) : ‖augmentedInput (u (t - 1 - r.1))‖ ^ 2 = (p + 1 : ℝ) := by
      rw [norm_augmentedInput_sq, hu (t - 1 - r.1) (by omega) (by omega)]; ring
    simp only [haug, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm]
  simp only [hlag, Fin.sum_univ_eq_sum_range (fun k ↦ (p : ℝ) * (p + 1 : ℝ) ^ k) L]
  exact_mod_cast sum_covariateLag_dim p L

/-- Spherical norm-squared identity: if `‖u s‖ = √p` across `[t - L, t]`, then
`‖covariateVec u L t‖ ^ 2 = covariateDim p L`. -/
theorem norm_covariateVec_sq_of_norm_eq {p : ℕ} {u : ℕ → EuclideanSpace ℝ (Fin p)} {L t : ℕ}
    (hu : ∀ s, t - L ≤ s → s ≤ t → ‖u s‖ = Real.sqrt p) :
    ‖covariateVec u L t‖ ^ 2 = (covariateDim p L : ℝ) :=
  norm_covariateVec_sq_of_norm_sq_eq fun s hs₁ hs₂ ↦ by
    rw [hu s hs₁ hs₂, Real.sq_sqrt (Nat.cast_nonneg p)]

/-- Spherical norm identity: if `‖u s‖ = √p` across `[t - L, t]`, then
`‖covariateVec u L t‖ = √(covariateDim p L)`. -/
theorem norm_covariateVec_of_norm_eq {p : ℕ} {u : ℕ → EuclideanSpace ℝ (Fin p)} {L t : ℕ}
    (hu : ∀ s, t - L ≤ s → s ≤ t → ‖u s‖ = Real.sqrt p) :
    ‖covariateVec u L t‖ = Real.sqrt (covariateDim p L) := by
  rw [← Real.sqrt_sq (norm_nonneg (covariateVec u L t)), norm_covariateVec_sq_of_norm_eq hu]

/-- Spherical norm upper bound `‖covariateVec u L t‖ ≤ √((p + 1)^{L + 1})` when `‖u s‖ = √p`
across `[t - L, t]`. -/
theorem norm_covariateVec_le_sqrt_pow {p : ℕ} {u : ℕ → EuclideanSpace ℝ (Fin p)} {L t : ℕ}
    (hu : ∀ s, t - L ≤ s → s ≤ t → ‖u s‖ = Real.sqrt p) :
    ‖covariateVec u L t‖ ≤ Real.sqrt ((p + 1 : ℝ) ^ (L + 1)) := by
  rw [norm_covariateVec_of_norm_eq hu]
  exact Real.sqrt_le_sqrt (by exact_mod_cast covariateDim_le_pow)

/-- If every input in `[t - L, t]` has squared norm at most `p`, then
`‖covariateVec u L t‖ ^ 2 ≤ covariateDim p L`. -/
theorem norm_covariateVec_sq_le_of_norm_sq_le {p : ℕ} {u : ℕ → EuclideanSpace ℝ (Fin p)} {L t : ℕ}
    (hu : ∀ s, t - L ≤ s → s ≤ t → ‖u s‖ ^ 2 ≤ (p : ℝ)) :
    ‖covariateVec u L t‖ ^ 2 ≤ (covariateDim p L : ℝ) := by
  rw [norm_covariateVec_sq]
  have hlag (ℓ : Fin L) : ‖covariateLagBlock u t ℓ.1‖ ^ 2 ≤ (p : ℝ) * (p + 1 : ℝ) ^ ℓ.1 := by
    rw [norm_covariateLagBlock_sq, norm_auxCovariateBlock_sq]
    have hprod : ∏ r : Fin ℓ.1, ‖augmentedInput (u (t - 1 - r.1))‖ ^ 2 ≤ (p + 1 : ℝ) ^ ℓ.1 := by
      calc ∏ r : Fin ℓ.1, ‖augmentedInput (u (t - 1 - r.1))‖ ^ 2
          ≤ ∏ _r : Fin ℓ.1, (p + 1 : ℝ) := by
            gcongr with r _
            linarith [norm_augmentedInput_sq (u (t - 1 - r.1)),
              hu (t - 1 - r.1) (by omega) (by omega)]
        _ = (p + 1 : ℝ) ^ ℓ.1 := by simp
    linarith [mul_le_mul hprod (hu (t - 1 - ℓ.1) (by omega) (by omega)) (sq_nonneg _)
      (by positivity)]
  refine (add_le_add (hu t (Nat.sub_le t L) le_rfl) (Finset.sum_le_sum fun ℓ _ ↦ hlag ℓ)).trans_eq
    ?_
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ (p : ℝ) * (p + 1 : ℝ) ^ k) L]
  exact_mod_cast sum_covariateLag_dim p L

/-- The auxiliary Kronecker feature vector `\tilde{\tilde{u}}_t` stacking
`[\tilde{\tilde{u}}_t]_1, \dots, [\tilde{\tilde{u}}_t]_L`. -/
def auxCovariateVec {p : ℕ} (u : ℕ → EuclideanSpace ℝ (Fin p)) (L t : ℕ) :
    EuclideanSpace ℝ (AuxCovariateIdx p L) :=
  WithLp.toLp 2 (fun ⟨ℓ, idx⟩ ↦ auxCovariateBlock u t (ℓ.1 + 1) idx)

/-- Explicit formula for `auxCovariateVec`. -/
theorem auxCovariateVec_def {p : ℕ} (u : ℕ → EuclideanSpace ℝ (Fin p)) (L t : ℕ) :
    auxCovariateVec u L t =
      WithLp.toLp 2 (fun ⟨ℓ, idx⟩ ↦ auxCovariateBlock u t (ℓ.1 + 1) idx) := by rfl

/-- Coordinate evaluation of `auxCovariateVec`. -/
@[simp] theorem auxCovariateVec_apply {p : ℕ} (u : ℕ → EuclideanSpace ℝ (Fin p)) (L t : ℕ)
    (ℓ : Fin L) (idx : Fin (ℓ.1 + 1) → Fin (p + 1)) :
    auxCovariateVec u L t ⟨ℓ, idx⟩ = auxCovariateBlock u t (ℓ.1 + 1) idx := by rfl

/-- Block decomposition of `‖auxCovariateVec u L t‖ ^ 2`. -/
theorem norm_auxCovariateVec_sq {p : ℕ} (u : ℕ → EuclideanSpace ℝ (Fin p)) (L t : ℕ) :
    ‖auxCovariateVec u L t‖ ^ 2 = ∑ ℓ : Fin L, ‖auxCovariateBlock u t (ℓ.1 + 1)‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq]; rw [Fintype.sum_sigma]; simp

/-! ### Design matrix `\tilde{U}` and empirical covariate Gram matrix
(`main.tex:1442, 1491, 1509, 2001, 2041-2042, 2093-2094`) -/

/-- The covariate design matrix `\tilde{U}` over `[L, T]` with rows `\tilde{u}_t^\top`. -/
def designMatrix {p : ℕ} (u : ℕ → EuclideanSpace ℝ (Fin p)) (L T : ℕ) :
    Matrix (Finset.Icc L T) (CovariateIdx p L) ℝ :=
  Matrix.of fun t j ↦ covariateVec u L t.1 j

/-- Explicit formula for `designMatrix`. -/
theorem designMatrix_def {p : ℕ} (u : ℕ → EuclideanSpace ℝ (Fin p)) (L T : ℕ) :
    designMatrix u L T = Matrix.of fun t j ↦ covariateVec u L t.1 j := by rfl

/-- Entry evaluation of `designMatrix`. -/
@[simp] theorem designMatrix_apply {p : ℕ} (u : ℕ → EuclideanSpace ℝ (Fin p)) (L T : ℕ)
    (t : Finset.Icc L T) (j : CovariateIdx p L) :
    designMatrix u L T t j = covariateVec u L t.1 j := by rfl

/-- The empirical covariate Gram matrix `\sum_{t=L}^T \tilde{u}_t \tilde{u}_t^\top`. -/
def covariateGramMatrix {p : ℕ} (u : ℕ → EuclideanSpace ℝ (Fin p)) (L T : ℕ) :
    Matrix (CovariateIdx p L) (CovariateIdx p L) ℝ :=
  ∑ t ∈ Finset.Icc L T, Matrix.vecMulVec (covariateVec u L t).ofLp (covariateVec u L t).ofLp

/-- Explicit formula for `covariateGramMatrix`. -/
theorem covariateGramMatrix_def {p : ℕ} (u : ℕ → EuclideanSpace ℝ (Fin p)) (L T : ℕ) :
    covariateGramMatrix u L T =
      ∑ t ∈ Finset.Icc L T,
        Matrix.vecMulVec (covariateVec u L t).ofLp (covariateVec u L t).ofLp := by rfl

/-- Entrywise expansion of `covariateGramMatrix`. -/
@[simp] theorem covariateGramMatrix_apply {p : ℕ} (u : ℕ → EuclideanSpace ℝ (Fin p)) (L T : ℕ)
    (i j : CovariateIdx p L) :
    covariateGramMatrix u L T i j =
      ∑ t ∈ Finset.Icc L T, covariateVec u L t i * covariateVec u L t j := by
  simp [covariateGramMatrix, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- Gram identity `\tilde{U}^\top \tilde{U} = \sum_{t=L}^T \tilde{u}_t \tilde{u}_t^\top`. -/
theorem designMatrix_transpose_mul_self {p : ℕ} (u : ℕ → EuclideanSpace ℝ (Fin p)) (L T : ℕ) :
    (designMatrix u L T)ᵀ * designMatrix u L T = covariateGramMatrix u L T := by
  ext i j
  rw [Matrix.mul_apply, covariateGramMatrix_apply, ← Finset.sum_coe_sort (Finset.Icc L T)]
  rfl

/-- Conjugate-transpose Gram identity `\tilde{U}^H \tilde{U} = covariateGramMatrix u L T`. -/
theorem designMatrix_conjTranspose_mul_self {p : ℕ} (u : ℕ → EuclideanSpace ℝ (Fin p))
    (L T : ℕ) : (designMatrix u L T)ᴴ * designMatrix u L T = covariateGramMatrix u L T := by
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, designMatrix_transpose_mul_self]

private lemma posSemidef_vecMulVec_self {ι : Type*} [Finite ι] (w : ι → ℝ) :
    (Matrix.vecMulVec w w).PosSemidef := by
  let row : Matrix Unit ι ℝ := Matrix.of fun _ j ↦ w j
  have hrow : rowᴴ * row = Matrix.vecMulVec w w := by
    ext i j; simp [row, Matrix.mul_apply, Matrix.vecMulVec_apply]
  exact hrow ▸ Matrix.posSemidef_conjTranspose_mul_self row

/-- Positive semidefiniteness of `covariateGramMatrix u L T`. -/
theorem posSemidef_covariateGramMatrix {p : ℕ} (u : ℕ → EuclideanSpace ℝ (Fin p)) (L T : ℕ) :
    (covariateGramMatrix u L T).PosSemidef := by
  rw [← designMatrix_conjTranspose_mul_self]
  exact Matrix.posSemidef_conjTranspose_mul_self (designMatrix u L T)

/-- Hermitian property of `covariateGramMatrix u L T`. -/
theorem isHermitian_covariateGramMatrix {p : ℕ} (u : ℕ → EuclideanSpace ℝ (Fin p)) (L T : ℕ) :
    (covariateGramMatrix u L T).IsHermitian :=
  (posSemidef_covariateGramMatrix u L T).isHermitian

/-- Symmetry `(covariateGramMatrix u L T)ᵀ = covariateGramMatrix u L T`. -/
theorem isSymm_covariateGramMatrix {p : ℕ} (u : ℕ → EuclideanSpace ℝ (Fin p)) (L T : ℕ) :
    (covariateGramMatrix u L T).IsSymm := by
  rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isHermitian_covariateGramMatrix u L T

/-- Action of `covariateGramMatrix u L T` on `EuclideanSpace ℝ (CovariateIdx p L)`. -/
theorem covariateGramMatrix_toEuclideanLin_apply {p : ℕ} (u : ℕ → EuclideanSpace ℝ (Fin p))
    (L T : ℕ) (v : EuclideanSpace ℝ (CovariateIdx p L)) :
    (covariateGramMatrix u L T).toEuclideanLin v =
      ∑ t ∈ Finset.Icc L T, ⟪covariateVec u L t, v⟫_ℝ • covariateVec u L t := by
  have hlhs : ((covariateGramMatrix u L T).toEuclideanLin v).ofLp =
      covariateGramMatrix u L T *ᵥ v.ofLp := rfl
  ext i
  rw [hlhs, WithLp.ofLp_sum]
  simp only [Matrix.mulVec, dotProduct, covariateGramMatrix_apply, Finset.sum_mul,
    Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Quadratic form identity
`⟪v, (covariateGramMatrix u L T) v⟫ = \sum_{t=L}^T ⟪v, \tilde{u}_t⟫^2`. -/
theorem inner_covariateGramMatrix_toEuclideanLin {p : ℕ} (u : ℕ → EuclideanSpace ℝ (Fin p))
    (L T : ℕ) (v : EuclideanSpace ℝ (CovariateIdx p L)) :
    ⟪v, (covariateGramMatrix u L T).toEuclideanLin v⟫_ℝ =
      ∑ t ∈ Finset.Icc L T, ⟪v, covariateVec u L t⟫_ℝ ^ 2 := by
  rw [covariateGramMatrix_toEuclideanLin_apply, inner_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [inner_smul_right, real_inner_comm (covariateVec u L t) v, sq]

/-- Quadratic form identity in `dotProduct` / `mulVec` form. -/
theorem dotProduct_covariateGramMatrix_mulVec {p : ℕ} (u : ℕ → EuclideanSpace ℝ (Fin p))
    (L T : ℕ) (v : EuclideanSpace ℝ (CovariateIdx p L)) :
    v.ofLp ⬝ᵥ (covariateGramMatrix u L T *ᵥ v.ofLp) =
      ∑ t ∈ Finset.Icc L T, ⟪v, covariateVec u L t⟫_ℝ ^ 2 := by
  rw [← inner_covariateGramMatrix_toEuclideanLin]
  have hrhs : ((covariateGramMatrix u L T).toEuclideanLin v).ofLp =
      covariateGramMatrix u L T *ᵥ v.ofLp := rfl
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hrhs, mul_comm]

/-- Trace identity `\mathrm{tr}(\sum_{t=L}^T \tilde{u}_t \tilde{u}_t^\top) =
\sum_{t=L}^T ‖\tilde{u}_t‖_2^2`. -/
theorem trace_covariateGramMatrix {p : ℕ} (u : ℕ → EuclideanSpace ℝ (Fin p)) (L T : ℕ) :
    (covariateGramMatrix u L T).trace = ∑ t ∈ Finset.Icc L T, ‖covariateVec u L t‖ ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, covariateGramMatrix_apply,
    EuclideanSpace.real_norm_sq_eq, ← sq]
  exact Finset.sum_comm

/-- The `ℓ²` operator norm of `vecMulVec w.ofLp w.ofLp` is bounded by `‖w‖ ^ 2`. -/
theorem norm_vecMulVec_self_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : EuclideanSpace ℝ ι) :
    ‖Matrix.vecMulVec w.ofLp w.ofLp‖ ≤ ‖w‖ ^ 2 := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg ‖w‖) fun v ↦ ?_
  have hv : Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (Matrix.vecMulVec w.ofLp w.ofLp) v =
      ⟪w, v⟫_ℝ • w := by
    ext i
    simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hv, norm_smul, Real.norm_eq_abs]
  calc |⟪w, v⟫_ℝ| * ‖w‖ ≤ (‖w‖ * ‖v‖) * ‖w‖ :=
        mul_le_mul_of_nonneg_right (abs_real_inner_le_norm w v) (norm_nonneg w)
    _ = ‖w‖ ^ 2 * ‖v‖ := by ring

/-- The `ℓ²` operator norm of `covariateGramMatrix u L T` is at most its trace. -/
theorem norm_covariateGramMatrix_le_trace {p : ℕ} (u : ℕ → EuclideanSpace ℝ (Fin p)) (L T : ℕ) :
    ‖covariateGramMatrix u L T‖ ≤ (covariateGramMatrix u L T).trace := by
  rw [trace_covariateGramMatrix, covariateGramMatrix_def]
  exact (norm_sum_le (Finset.Icc L T) _).trans
    (Finset.sum_le_sum fun t _ ↦ norm_vecMulVec_self_le (covariateVec u L t))

/-- Operator norm bound on `covariateGramMatrix u L T` when all covariate vectors in `[L, T]`
have squared norm at most `d`. -/
theorem norm_covariateGramMatrix_le {p : ℕ} (u : ℕ → EuclideanSpace ℝ (Fin p)) {L T : ℕ} {d : ℝ}
    (hLT : L ≤ T) (hd : ∀ t ∈ Finset.Icc L T, ‖covariateVec u L t‖ ^ 2 ≤ d) :
    ‖covariateGramMatrix u L T‖ ≤ (T - L + 1 : ℝ) * d := by
  refine (norm_covariateGramMatrix_le_trace u L T).trans ?_
  rw [trace_covariateGramMatrix]
  calc ∑ t ∈ Finset.Icc L T, ‖covariateVec u L t‖ ^ 2
      ≤ ∑ _t ∈ Finset.Icc L T, d := Finset.sum_le_sum hd
    _ = ((Finset.Icc L T).card : ℝ) * d := by simp
    _ = (T - L + 1 : ℝ) * d := by
      congr 1; rw [Nat.card_Icc]
      have h1 : L ≤ T + 1 := by omega
      rw [Nat.cast_sub h1, Nat.cast_add, Nat.cast_one]; ring

/-- Spherical operator norm bound `‖\tilde{U}^\top \tilde{U}‖_{op} ≤ (T - L + 1) d_{\tilde{u}}`
when `L ≤ T` and `‖u s‖ = √p` across the trajectory. -/
theorem norm_covariateGramMatrix_le_covariateDim {p : ℕ} (u : ℕ → EuclideanSpace ℝ (Fin p))
    {L T : ℕ} (hLT : L ≤ T)
    (hu : ∀ t ∈ Finset.Icc L T, ∀ s, t - L ≤ s → s ≤ t → ‖u s‖ = Real.sqrt p) :
    ‖covariateGramMatrix u L T‖ ≤ (T - L + 1 : ℝ) * (covariateDim p L : ℝ) :=
  norm_covariateGramMatrix_le u hLT fun t ht ↦ (norm_covariateVec_sq_of_norm_eq (hu t ht)).le

/-- Loewner monotonicity of `covariateGramMatrix` with respect to the horizon `T`. -/
theorem covariateGramMatrix_mono {p : ℕ} (u : ℕ → EuclideanSpace ℝ (Fin p)) {L T₀ T : ℕ}
    (hT : T₀ ≤ T) :
    covariateGramMatrix u L T₀ ≤ covariateGramMatrix u L T := by
  rw [Matrix.le_iff, covariateGramMatrix_def, covariateGramMatrix_def]
  have hsub : Finset.Icc L T₀ ⊆ Finset.Icc L T := Finset.Icc_subset_Icc_right hT
  rw [sub_eq_of_eq_add (Finset.sum_sdiff hsub).symm]
  exact Matrix.posSemidef_sum _ fun t _ ↦ posSemidef_vecMulVec_self (covariateVec u L t).ofLp

end Papers.arxiv_2501_07652
