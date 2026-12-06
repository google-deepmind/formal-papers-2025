module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filippo Zanetti, Jacek Gondzio, "A
   factorisation-based regularised interior point method using the augmented system",
   arXiv:2508.04370 (v1), https://arxiv.org/abs/2508.04370. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_04370.Formulation
public import Papers.arxiv_2508_04370.SlackConversion
public import Papers.arxiv_2508_04370.Factorisation
public import Papers.arxiv_2508_04370.InteriorPoint
public import PaperLib.Optimization.LinearProgramming.NormalEquations

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Curtis–Reid Diagonal Scaling, Unscaling Invariance, and IPM Termination Criteria

This module formalizes under standard Lean axioms the positive diagonal scaling transformations,
primal–dual unscaling equivalences, residual transformation laws, and interior-point termination
criteria of Filippo Zanetti and Jacek Gondzio, *"A factorisation-based regularised interior point
method using the augmented system"*, `arXiv:2508.04370v1`:

1. **Curtis–Reid diagonal scaling and primal–dual unscaling maps**: matrix equilibration
   `scaleMatrix r d A = Matrix.diagonal r * A * Matrix.diagonal d`, scaled data (`scaleRhs`,
   `scaleCost`, `scaleBound`, `scaleBoundBot`, `scaleBoundTop`), unscaling maps (`unscalePrimal`,
   `unscaleDualY`, `unscaleDualZ`), inverse cancellation and bijectivity, and sparsity invariance
   (`colSupport_scaleMatrix`, `rowSupport_scaleMatrix`, `colNnz_scaleMatrix`, `rowNnz_scaleMatrix`,
   `nnz_scaleMatrix`).
2. **User LP scaling equivalence and slack-augmentation compatibility**: objective invariance
   (`primalObj_scaleCost_scaleBound`), `IsUserPrimalFeasible` equivalence under extended `±∞` bounds
   (`isUserPrimalFeasible_scaleBound_iff`, `isUserPrimalFeasible_unscale_iff`), and commutation
   with slack conversion (`slackAugmentedMatrix_scale`, `slackAugmentedRhs_scale`,
   `slackAugmentedCost_scale`, `slackAugmentedLower_scale`, `slackAugmentedUpper_scale`).
3. **Internal and active-bound LP scaling equivalences and gap invariance**: feasibility and
   optimality equivalences (`isInternalPrimalFeasible_unscale_iff`,
   `isInternalDualFeasible_unscale_iff`, `isActivePrimalFeasible_unscale_iff`,
   `isActiveDualFeasible_unscale_iff`, `isInternalPrimalOptimal_unscale_iff`,
   `isInternalDualOptimal_unscale_iff`), objective/gap invariance (`primalObj_unscale`,
   `dualObj_unscale`, `activeDualObj_unscale`, `primalDualGap_unscale`), and complementarity
   invariance (`unscalePrimal_mul_unscaleDualZ`, `unscalePrimal_dotProduct_unscaleDualZ`,
   `sum_unscalePrimal_mul_unscaleDualZ`).
4. **Unscaled residual identities, IPM termination criteria, and benchmarks**: unscaled residuals
   $(R^{-1} r_1, C r_2, C r_3, C^{-1} r_4)$ (`unscaled_residuals_eq`), $\ell_\infty$ termination
   (`IsPrimalFeasTerminated`, `IsDualFeasTerminated`, `IsRelGapTerminated`, `IsIpmTerminated`,
   `isIpmTerminated_mono`, `isIpmTerminated_zero_iff`, `isIpmTerminated_unscale_iff`), scaled
   vs. unscaled witness (`exists_scaled_terminated_not_unscaled_terminated`), `Fin 2 × Fin 3`
   benchmark (`exists_fin2_fin3_scaled_optimal_benchmark`), and uniform `relGapRatio` vs. $\mu$
   (`relGapRatio_uniform_scale_le`, `exists_uniform_scale_optTerminated_large_comp`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2508.04370v1`):
- Subsection 2.1 (Scaling, `main.tex:149-160`): Curtis–Reid positive
  diagonal row/column scaling $(R \tilde{A} C, R \tilde{b}, C \tilde{c}, C^{-1} \tilde{l},
  C^{-1} \tilde{u})$, slack conversion into the internal formulation, and primal–dual unscaling
  $(x, x^l, x^u, y, z^l, z^u) \mapsto (C x, C x^l, C x^u, R y, C^{-1} z^l, C^{-1} z^u)$.
- Subsection 3.1 (Termination, `main.tex:244-260`): primal feasibility, dual feasibility, and
  relative primal–dual gap stopping criteria, invariance of the relative gap vs scaling
  sensitivity of feasibility residuals $(R^{-1} r_1, C r_2, C r_3, C^{-1} r_4)$ and complementarity
  $\mu$, and stricter crossover termination tolerances.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2508_04370

open scoped Matrix

/-! ### 1. Curtis–Reid diagonal scaling and primal–dual unscaling maps -/

section ScalingMaps

/-- Two-sided diagonal matrix scaling $R A C = \mathrm{diag}(r) A \mathrm{diag}(d)$ applying row
scaling `r` on the left and column scaling `d` on the right. -/
@[nolint defsWithUnderscore]
def scaleMatrix {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (r : m → ℝ) (d : n → ℝ) (A : Matrix m n ℝ) : Matrix m n ℝ :=
  Matrix.diagonal r * A * Matrix.diagonal d

lemma scaleMatrix_def {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (r : m → ℝ) (d : n → ℝ) (A : Matrix m n ℝ) :
    scaleMatrix r d A = Matrix.diagonal r * A * Matrix.diagonal d := by rfl

@[simp, grind =]
lemma scaleMatrix_apply {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (r : m → ℝ) (d : n → ℝ) (A : Matrix m n ℝ) (i : m) (j : n) :
    scaleMatrix r d A i j = r i * A i j * d j := by
  rw [scaleMatrix_def, Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- Right-hand side row scaling $R b$ defined entrywise by $(R b)_i = r_i b_i$. -/
@[nolint defsWithUnderscore] def scaleRhs {m : Type*} (r b : m → ℝ) : m → ℝ := fun i ↦ r i * b i
lemma scaleRhs_def {m : Type*} (r b : m → ℝ) : scaleRhs r b = fun i ↦ r i * b i := by rfl
@[simp, grind =]
lemma scaleRhs_apply {m : Type*} (r b : m → ℝ) (i : m) : scaleRhs r b i = r i * b i := by rfl

/-- Primal cost column scaling $C c$ defined entrywise by $(C c)_j = d_j c_j$. -/
@[nolint defsWithUnderscore] def scaleCost {n : Type*} (d c : n → ℝ) : n → ℝ := fun j ↦ d j * c j
lemma scaleCost_def {n : Type*} (d c : n → ℝ) : scaleCost d c = fun j ↦ d j * c j := by rfl
@[simp, grind =]
lemma scaleCost_apply {n : Type*} (d c : n → ℝ) (j : n) : scaleCost d c j = d j * c j := by rfl

/-- Variable-bound inverse column scaling $C^{-1} v$ defined entrywise by
$(C^{-1} v)_j = d_j^{-1} v_j$. -/
@[nolint defsWithUnderscore]
noncomputable def scaleBound {n : Type*} (d v : n → ℝ) : n → ℝ := fun j ↦ (d j)⁻¹ * v j
lemma scaleBound_def {n : Type*} (d v : n → ℝ) : scaleBound d v = fun j ↦ (d j)⁻¹ * v j := by rfl
@[simp, grind =]
lemma scaleBound_apply {n : Type*} (d v : n → ℝ) (j : n) :
    scaleBound d v j = (d j)⁻¹ * v j := by rfl

/-- Extended lower-bound inverse column scaling $C^{-1} l$ on `n → WithBot ℝ`, mapping
`⊥ ↦ ⊥` and `v ↦ (d j)⁻¹ * v`. -/
@[nolint defsWithUnderscore]
noncomputable def scaleBoundBot {n : Type*} (d : n → ℝ) (l : n → WithBot ℝ) : n → WithBot ℝ :=
  fun j ↦ WithBot.map (fun v ↦ (d j)⁻¹ * v) (l j)
lemma scaleBoundBot_def {n : Type*} (d : n → ℝ) (l : n → WithBot ℝ) :
    scaleBoundBot d l = fun j ↦ WithBot.map (fun v ↦ (d j)⁻¹ * v) (l j) := by rfl
@[simp, grind =]
lemma scaleBoundBot_apply {n : Type*} (d : n → ℝ) (l : n → WithBot ℝ) (j : n) :
    scaleBoundBot d l j = WithBot.map (fun v ↦ (d j)⁻¹ * v) (l j) := by rfl

/-- Extended upper-bound inverse column scaling $C^{-1} u$ on `n → WithTop ℝ`, mapping
`⊤ ↦ ⊤` and `v ↦ (d j)⁻¹ * v`. -/
@[nolint defsWithUnderscore]
noncomputable def scaleBoundTop {n : Type*} (d : n → ℝ) (u : n → WithTop ℝ) : n → WithTop ℝ :=
  fun j ↦ WithTop.map (fun v ↦ (d j)⁻¹ * v) (u j)
lemma scaleBoundTop_def {n : Type*} (d : n → ℝ) (u : n → WithTop ℝ) :
    scaleBoundTop d u = fun j ↦ WithTop.map (fun v ↦ (d j)⁻¹ * v) (u j) := by rfl
@[simp, grind =]
lemma scaleBoundTop_apply {n : Type*} (d : n → ℝ) (u : n → WithTop ℝ) (j : n) :
    scaleBoundTop d u j = WithTop.map (fun v ↦ (d j)⁻¹ * v) (u j) := by rfl

lemma scaleBoundBot_coe {n : Type*} (d l : n → ℝ) (j : n) :
    scaleBoundBot d (fun k ↦ (l k : WithBot ℝ)) j = (scaleBound d l j : WithBot ℝ) := by rfl

lemma scaleBoundTop_coe {n : Type*} (d u : n → ℝ) (j : n) :
    scaleBoundTop d (fun k ↦ (u k : WithTop ℝ)) j = (scaleBound d u j : WithTop ℝ) := by rfl

lemma scaleBoundBot_le_coe_iff {n : Type*} {d : n → ℝ} (hd : ∀ j, 0 < d j)
    (l : n → WithBot ℝ) (x : n → ℝ) (j : n) :
    scaleBoundBot d l j ≤ (scaleBound d x j : WithBot ℝ) ↔ l j ≤ (x j : WithBot ℝ) := by
  rw [scaleBoundBot_apply]
  induction l j using WithBot.recBotCoe with
  | bot => simp
  | coe v =>
    simp only [WithBot.map_coe, WithBot.coe_le_coe, scaleBound_apply]
    exact mul_le_mul_iff_right₀ (inv_pos.mpr (hd j))

lemma coe_le_scaleBoundTop_iff {n : Type*} {d : n → ℝ} (hd : ∀ j, 0 < d j)
    (u : n → WithTop ℝ) (x : n → ℝ) (j : n) :
    (scaleBound d x j : WithTop ℝ) ≤ scaleBoundTop d u j ↔ (x j : WithTop ℝ) ≤ u j := by
  rw [scaleBoundTop_apply]
  induction u j using WithTop.recTopCoe with
  | top => simp
  | coe v =>
    simp only [WithTop.map_coe, WithTop.coe_le_coe, scaleBound_apply]
    exact mul_le_mul_iff_right₀ (inv_pos.mpr (hd j))

@[simp, grind =]
theorem lowerActiveSet_scaleBoundBot {n : Type*} [Fintype n] (d : n → ℝ)
    (l : n → WithBot ℝ) :
    lowerActiveSet (scaleBoundBot d l) = lowerActiveSet l := by
  ext j; rw [mem_lowerActiveSet_iff, mem_lowerActiveSet_iff, scaleBoundBot_apply]
  induction l j using WithBot.recBotCoe with
  | bot => simp | coe v => simp only [WithBot.map_coe, ne_eq, WithBot.coe_ne_bot]

@[simp, grind =]
theorem upperActiveSet_scaleBoundTop {n : Type*} [Fintype n] (d : n → ℝ)
    (u : n → WithTop ℝ) :
    upperActiveSet (scaleBoundTop d u) = upperActiveSet u := by
  ext j; rw [mem_upperActiveSet_iff, mem_upperActiveSet_iff, scaleBoundTop_apply]
  induction u j using WithTop.recTopCoe with
  | top => simp | coe v => simp only [WithTop.map_coe, ne_eq, WithTop.coe_ne_top]

/-- Primal variable and slack unscaling map $C x$ defined entrywise by $(C x)_j = d_j x_j$. -/
@[nolint defsWithUnderscore]
def unscalePrimal {n : Type*} (d x : n → ℝ) : n → ℝ := fun j ↦ d j * x j
lemma unscalePrimal_def {n : Type*} (d x : n → ℝ) : unscalePrimal d x = fun j ↦ d j * x j := by rfl
@[simp, grind =]
lemma unscalePrimal_apply {n : Type*} (d x : n → ℝ) (j : n) :
    unscalePrimal d x j = d j * x j := by rfl

/-- Dual equality-multiplier unscaling map $R y$ defined entrywise by $(R y)_i = r_i y_i$. -/
@[nolint defsWithUnderscore] def unscaleDualY {m : Type*} (r y : m → ℝ) : m → ℝ := fun i ↦ r i * y i
lemma unscaleDualY_def {m : Type*} (r y : m → ℝ) : unscaleDualY r y = fun i ↦ r i * y i := by rfl
@[simp, grind =]
lemma unscaleDualY_apply {m : Type*} (r y : m → ℝ) (i : m) :
    unscaleDualY r y i = r i * y i := by rfl

/-- Dual bound-multiplier unscaling map $C^{-1} z$ defined entrywise by
$(C^{-1} z)_j = d_j^{-1} z_j$. -/
@[nolint defsWithUnderscore]
noncomputable def unscaleDualZ {n : Type*} (d z : n → ℝ) : n → ℝ := fun j ↦ (d j)⁻¹ * z j
lemma unscaleDualZ_def {n : Type*} (d z : n → ℝ) :
    unscaleDualZ d z = fun j ↦ (d j)⁻¹ * z j := by rfl
@[simp, grind =]
lemma unscaleDualZ_apply {n : Type*} (d z : n → ℝ) (j : n) :
    unscaleDualZ d z j = (d j)⁻¹ * z j := by rfl

private lemma diagonal_mulVec_eq_scaleRhs {m : Type*} [Fintype m] [DecidableEq m] (r b : m → ℝ) :
    Matrix.diagonal r *ᵥ b = scaleRhs r b := by ext i; simp [Matrix.mulVec_diagonal]

private lemma diagonal_mulVec_eq_unscalePrimal {n : Type*} [Fintype n] [DecidableEq n]
    (d x : n → ℝ) : Matrix.diagonal d *ᵥ x = unscalePrimal d x := by
  ext j; simp [Matrix.mulVec_diagonal]

@[simp, grind =]
lemma scaleMatrix_ones {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : scaleMatrix (fun _ ↦ 1) (fun _ ↦ 1) A = A := by ext i j; simp

/-- Composition law for two-sided diagonal matrix scalings. -/
theorem scaleMatrix_scaleMatrix {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (r₁ r₂ : m → ℝ) (d₁ d₂ : n → ℝ) (A : Matrix m n ℝ) :
    scaleMatrix r₁ d₁ (scaleMatrix r₂ d₂ A) =
      scaleMatrix (fun i ↦ r₁ i * r₂ i) (fun j ↦ d₁ j * d₂ j) A := by
  ext i j; simp only [scaleMatrix_apply]; ring

/-- Transposing `scaleMatrix r d A` swaps the row and column diagonal scalings:
$(R A C)^\top = C A^\top R$. -/
theorem scaleMatrix_transpose {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (r : m → ℝ) (d : n → ℝ) (A : Matrix m n ℝ) :
    (scaleMatrix r d A)ᵀ = scaleMatrix d r Aᵀ := by
  ext j i; simp only [Matrix.transpose_apply, scaleMatrix_apply]; ring

/-- Matrix–vector product $(R A C) x = R (A (C x))$ expressing action on a scaled primal vector
via `unscalePrimal` and `scaleRhs`. -/
theorem scaleMatrix_mulVec {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (r : m → ℝ) (d : n → ℝ) (A : Matrix m n ℝ) (x : n → ℝ) :
    scaleMatrix r d A *ᵥ x = scaleRhs r (A *ᵥ unscalePrimal d x) := by
  rw [scaleMatrix_def, ← Matrix.mulVec_mulVec, diagonal_mulVec_eq_unscalePrimal,
    ← Matrix.mulVec_mulVec, diagonal_mulVec_eq_scaleRhs]

/-- Transpose matrix–vector product $(R A C)^\top y = C (A^\top (R y))$ expressing dual constraint
action via `unscaleDualY` and `scaleCost`. -/
theorem scaleMatrix_transpose_mulVec {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (r : m → ℝ) (d : n → ℝ) (A : Matrix m n ℝ) (y : m → ℝ) :
    (scaleMatrix r d A)ᵀ *ᵥ y = scaleCost d (Aᵀ *ᵥ unscaleDualY r y) := by
  rw [scaleMatrix_transpose, scaleMatrix_mulVec]; rfl

/-- Inverse row scaling cancels `scaleRhs` ($R^{-1} (R b) = b$) when `r` has nonzero entries. -/
theorem scaleRhs_inv_scaleRhs {m : Type*} {r : m → ℝ} (hr : ∀ i, r i ≠ 0) (b : m → ℝ) :
    scaleRhs (fun i ↦ (r i)⁻¹) (scaleRhs r b) = b := by
  ext i; simp [inv_mul_cancel_left₀ (hr i)]

/-- `scaleRhs` cancels inverse row scaling ($R (R^{-1} b) = b$) when `r` has nonzero entries. -/
theorem scaleRhs_scaleRhs_inv {m : Type*} {r : m → ℝ} (hr : ∀ i, r i ≠ 0) (b : m → ℝ) :
    scaleRhs r (scaleRhs (fun i ↦ (r i)⁻¹) b) = b := by
  ext i; simp [mul_inv_cancel_left₀ (hr i)]

/-- `unscalePrimal` cancels `scaleBound` ($C (C^{-1} v) = v$) when `d` has nonzero entries. -/
theorem unscalePrimal_scaleBound {n : Type*} {d : n → ℝ} (hd : ∀ j, d j ≠ 0) (v : n → ℝ) :
    unscalePrimal d (scaleBound d v) = v := by
  ext j; simp [mul_inv_cancel_left₀ (hd j)]

/-- `scaleBound` cancels `unscalePrimal` ($C^{-1} (C x) = x$) when `d` has nonzero entries. -/
theorem scaleBound_unscalePrimal {n : Type*} {d : n → ℝ} (hd : ∀ j, d j ≠ 0) (x : n → ℝ) :
    scaleBound d (unscalePrimal d x) = x := by
  ext j; simp [inv_mul_cancel_left₀ (hd j)]

/-- `unscaleDualZ` cancels `scaleCost` ($C^{-1} (C c) = c$) when `d` has nonzero entries. -/
theorem unscaleDualZ_scaleCost {n : Type*} {d : n → ℝ} (hd : ∀ j, d j ≠ 0) (c : n → ℝ) :
    unscaleDualZ d (scaleCost d c) = c := by
  ext j; simp [inv_mul_cancel_left₀ (hd j)]

/-- `scaleCost` cancels `unscaleDualZ` ($C (C^{-1} z) = z$) when `d` has nonzero entries. -/
theorem scaleCost_unscaleDualZ {n : Type*} {d : n → ℝ} (hd : ∀ j, d j ≠ 0) (z : n → ℝ) :
    scaleCost d (unscaleDualZ d z) = z := by
  ext j; simp [mul_inv_cancel_left₀ (hd j)]

/-- Inverse row unscaling cancels `unscaleDualY` when `r` has nonzero entries. -/
theorem unscaleDualY_inv_unscaleDualY {m : Type*} {r : m → ℝ} (hr : ∀ i, r i ≠ 0) (y : m → ℝ) :
    unscaleDualY (fun i ↦ (r i)⁻¹) (unscaleDualY r y) = y := by
  ext i; simp [inv_mul_cancel_left₀ (hr i)]

/-- `unscaleDualY` cancels inverse row unscaling when `r` has nonzero entries. -/
theorem unscaleDualY_unscaleDualY_inv {m : Type*} {r : m → ℝ} (hr : ∀ i, r i ≠ 0) (y : m → ℝ) :
    unscaleDualY r (unscaleDualY (fun i ↦ (r i)⁻¹) y) = y := by
  ext i; simp [mul_inv_cancel_left₀ (hr i)]

/-- Inverse diagonal matrix scaling cancels `scaleMatrix` when `r` and `d` have nonzero entries. -/
theorem scaleMatrix_inv_scaleMatrix {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {r : m → ℝ} {d : n → ℝ} (hr : ∀ i, r i ≠ 0) (hd : ∀ j, d j ≠ 0) (A : Matrix m n ℝ) :
    scaleMatrix (fun i ↦ (r i)⁻¹) (fun j ↦ (d j)⁻¹) (scaleMatrix r d A) = A := by
  rw [scaleMatrix_scaleMatrix]; ext i j; simp [inv_mul_cancel₀ (hr i), inv_mul_cancel₀ (hd j)]

/-- `scaleMatrix` cancels inverse diagonal matrix scaling when `r` and `d` have nonzero entries. -/
theorem scaleMatrix_scaleMatrix_inv {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {r : m → ℝ} {d : n → ℝ} (hr : ∀ i, r i ≠ 0) (hd : ∀ j, d j ≠ 0) (A : Matrix m n ℝ) :
    scaleMatrix r d (scaleMatrix (fun i ↦ (r i)⁻¹) (fun j ↦ (d j)⁻¹) A) = A := by
  rw [scaleMatrix_scaleMatrix]; ext i j; simp [mul_inv_cancel₀ (hr i), mul_inv_cancel₀ (hd j)]

/-- Action $(R A C) (C^{-1} x) = R (A x)$ of a scaled constraint matrix on an inversely scaled
primal vector when `d` has nonzero entries. -/
theorem scaleMatrix_mulVec_scaleBound {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (r : m → ℝ) {d : n → ℝ} (hd : ∀ j, d j ≠ 0) (A : Matrix m n ℝ) (x : n → ℝ) :
    scaleMatrix r d A *ᵥ scaleBound d x = scaleRhs r (A *ᵥ x) := by
  rw [scaleMatrix_mulVec, unscalePrimal_scaleBound hd]

/-- `unscalePrimal d` is bijective whenever every entry of `d` is nonzero. -/
theorem unscalePrimal_bijective {n : Type*} {d : n → ℝ} (hd : ∀ j, d j ≠ 0) :
    Function.Bijective (unscalePrimal d) :=
  ⟨fun _ _ h ↦ by simpa [scaleBound_unscalePrimal hd] using congr_arg (scaleBound d) h,
    fun x ↦ ⟨scaleBound d x, unscalePrimal_scaleBound hd x⟩⟩

/-- `scaleBound d` is bijective whenever every entry of `d` is nonzero. -/
theorem scaleBound_bijective {n : Type*} {d : n → ℝ} (hd : ∀ j, d j ≠ 0) :
    Function.Bijective (scaleBound d) :=
  ⟨fun _ _ h ↦ by simpa [unscalePrimal_scaleBound hd] using congr_arg (unscalePrimal d) h,
    fun x ↦ ⟨unscalePrimal d x, scaleBound_unscalePrimal hd x⟩⟩

/-- `unscaleDualY r` is bijective whenever every entry of `r` is nonzero. -/
theorem unscaleDualY_bijective {m : Type*} {r : m → ℝ} (hr : ∀ i, r i ≠ 0) :
    Function.Bijective (unscaleDualY r) :=
  ⟨fun _ _ h ↦ by
      simpa [unscaleDualY_inv_unscaleDualY hr] using congr_arg (unscaleDualY fun i ↦ (r i)⁻¹) h,
    fun y ↦ ⟨unscaleDualY (fun i ↦ (r i)⁻¹) y, unscaleDualY_unscaleDualY_inv hr y⟩⟩

/-- `unscaleDualZ d` is bijective whenever every entry of `d` is nonzero. -/
theorem unscaleDualZ_bijective {n : Type*} {d : n → ℝ} (hd : ∀ j, d j ≠ 0) :
    Function.Bijective (unscaleDualZ d) :=
  ⟨fun _ _ h ↦ by simpa [scaleCost_unscaleDualZ hd] using congr_arg (scaleCost d) h,
    fun z ↦ ⟨scaleCost d z, unscaleDualZ_scaleCost hd z⟩⟩

/-- Nonzero diagonal scaling preserves every column support `Matrix.colSupport`. -/
theorem colSupport_scaleMatrix {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {r : m → ℝ} {d : n → ℝ} (hr : ∀ i, r i ≠ 0) (hd : ∀ j, d j ≠ 0) (A : Matrix m n ℝ) (j : n) :
    (scaleMatrix r d A).colSupport j = A.colSupport j := by ext i; simp [hr i, hd j]

/-- Nonzero diagonal scaling preserves every row support `Matrix.rowSupport`. -/
theorem rowSupport_scaleMatrix {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {r : m → ℝ} {d : n → ℝ} (hr : ∀ i, r i ≠ 0) (hd : ∀ j, d j ≠ 0) (A : Matrix m n ℝ) (i : m) :
    (scaleMatrix r d A).rowSupport i = A.rowSupport i := by ext j; simp [hr i, hd j]

/-- Nonzero diagonal scaling preserves every column nonzero count `Matrix.colNnz`. -/
theorem colNnz_scaleMatrix {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {r : m → ℝ} {d : n → ℝ} (hr : ∀ i, r i ≠ 0) (hd : ∀ j, d j ≠ 0) (A : Matrix m n ℝ) (j : n) :
    (scaleMatrix r d A).colNnz j = A.colNnz j := by
  rw [Matrix.colNnz_def, Matrix.colNnz_def, colSupport_scaleMatrix hr hd]

/-- Nonzero diagonal scaling preserves every row nonzero count `Matrix.rowNnz`. -/
theorem rowNnz_scaleMatrix {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {r : m → ℝ} {d : n → ℝ} (hr : ∀ i, r i ≠ 0) (hd : ∀ j, d j ≠ 0) (A : Matrix m n ℝ) (i : m) :
    (scaleMatrix r d A).rowNnz i = A.rowNnz i := by
  rw [Matrix.rowNnz_def, Matrix.rowNnz_def, rowSupport_scaleMatrix hr hd]

/-- Nonzero diagonal scaling preserves total structural nonzeros `Matrix.nnz`, leaving symbolic
factorisation fill estimates invariant. -/
theorem nnz_scaleMatrix {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {r : m → ℝ} {d : n → ℝ} (hr : ∀ i, r i ≠ 0) (hd : ∀ j, d j ≠ 0) (A : Matrix m n ℝ) :
    (scaleMatrix r d A).nnz = A.nnz := by
  rw [← Matrix.sum_colNnz_eq_nnz, ← Matrix.sum_colNnz_eq_nnz]
  exact Finset.sum_congr rfl fun j _ ↦ colNnz_scaleMatrix hr hd A j

end ScalingMaps

/-! ### 2. User LP scaling equivalence and slack-augmentation compatibility -/

section UserLPScaling

/-- Adjoint identity $c^\top (C x) = (C c)^\top x$ relating `unscalePrimal` and `scaleCost`. -/
theorem primalObj_unscale {n : Type*} [Fintype n] (d c x : n → ℝ) :
    primalObj c (unscalePrimal d x) = primalObj (scaleCost d c) x := by
  rw [primalObj_def, primalObj_def]
  exact Finset.sum_congr rfl fun j _ ↦ by simp only [unscalePrimal_apply, scaleCost_apply]; ring

/-- Symmetric orientation $(C c)^\top x = c^\top (C x)$ of `primalObj_unscale`. -/
theorem primalObj_scaleCost {n : Type*} [Fintype n] (d c x : n → ℝ) :
    primalObj (scaleCost d c) x = primalObj c (unscalePrimal d x) :=
  (primalObj_unscale d c x).symm

/-- User primal objective invariance $(C \tilde{c})^\top (C^{-1} \tilde{x}) = \tilde{c}^\top
\tilde{x}$ whenever every column scaling entry is nonzero. -/
theorem primalObj_scaleCost_scaleBound {n : Type*} [Fintype n]
    {d : n → ℝ} (hd : ∀ j, d j ≠ 0) (c x : n → ℝ) :
    primalObj (scaleCost d c) (scaleBound d x) = primalObj c x := by
  rw [primalObj_scaleCost, unscalePrimal_scaleBound hd]

/-- Under strictly positive row scalings `req, rle, rge > 0` and column scaling `d > 0`, a vector
`x` is user-LP primal feasible with extended bounds `(l, u)` if and only if `scaleBound d x`
($C^{-1} x$) is user-LP primal feasible for the Curtis–Reid scaled problem with extended bounds
`(scaleBoundBot d l, scaleBoundTop d u)`. -/
theorem isUserPrimalFeasible_scaleBound_iff {meq mle mge n : Type*}
    [Fintype meq] [DecidableEq meq] [Fintype mle] [DecidableEq mle]
    [Fintype mge] [DecidableEq mge] [Fintype n] [DecidableEq n]
    {req : meq → ℝ} {rle : mle → ℝ} {rge : mge → ℝ} {d : n → ℝ}
    (hreq : ∀ i, 0 < req i) (hrle : ∀ i, 0 < rle i) (hrge : ∀ i, 0 < rge i) (hd : ∀ j, 0 < d j)
    (Aeq : Matrix meq n ℝ) (Ale : Matrix mle n ℝ) (Age : Matrix mge n ℝ)
    (beq : meq → ℝ) (ble : mle → ℝ) (bge : mge → ℝ)
    (l : n → WithBot ℝ) (u : n → WithTop ℝ) (x : n → ℝ) :
    IsUserPrimalFeasible Aeq Ale Age beq ble bge l u x ↔
      IsUserPrimalFeasible
        (scaleMatrix req d Aeq) (scaleMatrix rle d Ale) (scaleMatrix rge d Age)
        (scaleRhs req beq) (scaleRhs rle ble) (scaleRhs rge bge)
        (scaleBoundBot d l) (scaleBoundTop d u) (scaleBound d x) := by
  have hd_ne : ∀ j, d j ≠ 0 := fun j ↦ (hd j).ne'
  rw [isUserPrimalFeasible_iff, isUserPrimalFeasible_iff,
    scaleMatrix_mulVec_scaleBound req hd_ne Aeq x, scaleMatrix_mulVec_scaleBound rle hd_ne Ale x,
    scaleMatrix_mulVec_scaleBound rge hd_ne Age x]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_)))
  · simp only [funext_iff, scaleRhs_apply]
    exact forall_congr' fun i ↦ (mul_right_inj' (hreq i).ne').symm
  · exact forall_congr' fun i ↦ (mul_le_mul_iff_right₀ (hrle i)).symm
  · exact forall_congr' fun i ↦ (mul_le_mul_iff_right₀ (hrge i)).symm
  · exact forall_congr' fun j ↦ (scaleBoundBot_le_coe_iff hd l x j).symm
  · exact forall_congr' fun j ↦ (coe_le_scaleBoundTop_iff hd u x j).symm

/-- Unscaling equivalence for user-LP primal feasibility with extended bounds `(l, u)`: under
positive row and column scalings, `xHat` is feasible for the Curtis–Reid scaled user LP if and only
if `unscalePrimal d xHat` is feasible for the unscaled user LP. -/
theorem isUserPrimalFeasible_unscale_iff {meq mle mge n : Type*}
    [Fintype meq] [DecidableEq meq] [Fintype mle] [DecidableEq mle]
    [Fintype mge] [DecidableEq mge] [Fintype n] [DecidableEq n]
    {req : meq → ℝ} {rle : mle → ℝ} {rge : mge → ℝ} {d : n → ℝ}
    (hreq : ∀ i, 0 < req i) (hrle : ∀ i, 0 < rle i) (hrge : ∀ i, 0 < rge i) (hd : ∀ j, 0 < d j)
    (Aeq : Matrix meq n ℝ) (Ale : Matrix mle n ℝ) (Age : Matrix mge n ℝ)
    (beq : meq → ℝ) (ble : mle → ℝ) (bge : mge → ℝ)
    (l : n → WithBot ℝ) (u : n → WithTop ℝ) (xHat : n → ℝ) :
    IsUserPrimalFeasible Aeq Ale Age beq ble bge l u (unscalePrimal d xHat) ↔
      IsUserPrimalFeasible
        (scaleMatrix req d Aeq) (scaleMatrix rle d Ale) (scaleMatrix rge d Age)
        (scaleRhs req beq) (scaleRhs rle ble) (scaleRhs rge bge)
        (scaleBoundBot d l) (scaleBoundTop d u) xHat := by
  have hd_ne : ∀ j, d j ≠ 0 := fun j ↦ (hd j).ne'
  simpa only [scaleBound_unscalePrimal hd_ne] using
    isUserPrimalFeasible_scaleBound_iff hreq hrle hrge hd Aeq Ale Age beq ble bge l u
      (unscalePrimal d xHat)

/-- Induced row scaling vector on `meq ⊕ (mle ⊕ mge)` stacking `(req, rle, rge)`. -/
@[nolint defsWithUnderscore] def slackRowScale {meq mle mge : Type*}
    (req : meq → ℝ) (rle : mle → ℝ) (rge : mge → ℝ) : meq ⊕ (mle ⊕ mge) → ℝ :=
  Sum.elim req (Sum.elim rle rge)

/-- Induced column scaling vector on `n ⊕ (mle ⊕ mge)` combining `d` on structural columns with
inverse row scalings `rle⁻¹` and `rge⁻¹` on inequality slack columns. -/
@[nolint defsWithUnderscore] noncomputable def slackColScale {mle mge n : Type*}
    (rle : mle → ℝ) (rge : mge → ℝ) (d : n → ℝ) : n ⊕ (mle ⊕ mge) → ℝ :=
  Sum.elim d (Sum.elim (fun i ↦ (rle i)⁻¹) (fun i ↦ (rge i)⁻¹))

/-- Slack augmentation commutes with Curtis–Reid scaling whenever the inequality row scalings
`rle, rge` are nonzero. -/
theorem slackAugmentedMatrix_scale {meq mle mge n : Type*}
    [Fintype meq] [DecidableEq meq] [Fintype mle] [DecidableEq mle]
    [Fintype mge] [DecidableEq mge] [Fintype n] [DecidableEq n]
    (req : meq → ℝ) {rle : mle → ℝ} {rge : mge → ℝ} (d : n → ℝ)
    (hrle : ∀ i, rle i ≠ 0) (hrge : ∀ i, rge i ≠ 0)
    (Aeq : Matrix meq n ℝ) (Ale : Matrix mle n ℝ) (Age : Matrix mge n ℝ) :
    slackAugmentedMatrix
        (scaleMatrix req d Aeq) (scaleMatrix rle d Ale) (scaleMatrix rge d Age) =
      scaleMatrix (slackRowScale req rle rge) (slackColScale rle rge d)
        (slackAugmentedMatrix Aeq Ale Age) := by
  ext (i | (i | i)) (j | (k | k)) <;>
    simp only [slackAugmentedMatrix_def, scaleMatrix_apply, slackRowScale, slackColScale,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Sum.elim_inl, Sum.elim_inr]
  · simp
  · simp
  · exact scaleMatrix_apply rle d Ale i j
  · by_cases hik : i = k
    · subst hik; rw [Matrix.one_apply_eq, mul_one, mul_inv_cancel₀ (hrle i)]
    · rw [Matrix.one_apply_ne (by simpa using hik)]; ring
  · rw [Matrix.one_apply_ne Sum.inl_ne_inr]; ring
  · exact scaleMatrix_apply rge d Age i j
  · rw [Matrix.one_apply_ne Sum.inr_ne_inl]; ring
  · by_cases hik : i = k
    · subst hik; rw [Matrix.one_apply_eq, mul_one, mul_inv_cancel₀ (hrge i)]
    · rw [Matrix.one_apply_ne (by simpa using hik)]; ring

/-- Slack-augmented right-hand side commutes with `scaleRhs`. -/
theorem slackAugmentedRhs_scale {meq mle mge : Type*}
    (req : meq → ℝ) (rle : mle → ℝ) (rge : mge → ℝ)
    (beq : meq → ℝ) (ble : mle → ℝ) (bge : mge → ℝ) :
    slackAugmentedRhs (scaleRhs req beq) (scaleRhs rle ble) (scaleRhs rge bge) =
      scaleRhs (slackRowScale req rle rge) (slackAugmentedRhs beq ble bge) := by
  ext (i | (i | i)) <;> simp [slackRowScale]

/-- Slack-augmented cost vector commutes with `scaleCost`. -/
theorem slackAugmentedCost_scale {mle mge n : Type*}
    (rle : mle → ℝ) (rge : mge → ℝ) (d c : n → ℝ) :
    slackAugmentedCost (mle := mle) (mge := mge) (scaleCost d c) =
      scaleCost (slackColScale rle rge d) (slackAugmentedCost (mle := mle) (mge := mge) c) := by
  ext (j | (i | i)) <;> simp [slackColScale]

/-- Slack-augmented lower bounds commute with `scaleBoundBot` / `scaleBound`. -/
theorem slackAugmentedLower_scale {mle mge n : Type*}
    (rle : mle → ℝ) (rge : mge → ℝ) (d : n → ℝ) (l : n → WithBot ℝ) :
    slackAugmentedLower (mle := mle) (mge := mge) (scaleBoundBot d l) =
      scaleBound (slackColScale rle rge d) (slackAugmentedLower (mle := mle) (mge := mge) l) := by
  ext (j | (i | i))
  · simp only [slackAugmentedLower_inl, scaleBound_apply, slackColScale, Sum.elim_inl,
      scaleBoundBot_apply]
    induction l j using WithBot.recBotCoe <;> simp
  · simp [slackColScale]
  · simp [slackColScale]

/-- Slack-augmented upper bounds commute with `scaleBoundTop` / `scaleBound`. -/
theorem slackAugmentedUpper_scale {mle mge n : Type*}
    (rle : mle → ℝ) (rge : mge → ℝ) (d : n → ℝ) (u : n → WithTop ℝ) :
    slackAugmentedUpper (mle := mle) (mge := mge) (scaleBoundTop d u) =
      scaleBound (slackColScale rle rge d) (slackAugmentedUpper (mle := mle) (mge := mge) u) := by
  ext (j | (i | i))
  · simp only [slackAugmentedUpper_inl, scaleBound_apply, slackColScale, Sum.elim_inl,
      scaleBoundTop_apply]
    induction u j using WithTop.recTopCoe <;> simp
  · simp [slackColScale]
  · simp [slackColScale]

/-- Scaling structural lower bounds leaves the slack-augmented active lower-bound set unchanged. -/
theorem lowerActiveSet_slackLowerExt_scaleBound {mle mge n : Type*}
    [Fintype mle] [Fintype mge] [Fintype n] (d : n → ℝ) (l : n → WithBot ℝ) :
    lowerActiveSet (slackLowerExt (mle := mle) (mge := mge) (scaleBoundBot d l)) =
      lowerActiveSet (slackLowerExt (mle := mle) (mge := mge) l) :=
  Finset.ext fun k ↦ by
    rcases k with j | i | i
    · rw [mem_lowerActiveSet_slackLowerExt_inl, mem_lowerActiveSet_slackLowerExt_inl,
        lowerActiveSet_scaleBoundBot]
    · exact iff_of_true (mem_lowerActiveSet_slackLowerExt_inr_inl _ i)
        (mem_lowerActiveSet_slackLowerExt_inr_inl _ i)
    · exact iff_of_false (notMem_lowerActiveSet_slackLowerExt_inr_inr _ i)
        (notMem_lowerActiveSet_slackLowerExt_inr_inr _ i)

/-- Scaling structural upper bounds leaves the slack-augmented active upper-bound set unchanged. -/
theorem upperActiveSet_slackUpperExt_scaleBound {mle mge n : Type*}
    [Fintype mle] [Fintype mge] [Fintype n] (d : n → ℝ) (u : n → WithTop ℝ) :
    upperActiveSet (slackUpperExt (mle := mle) (mge := mge) (scaleBoundTop d u)) =
      upperActiveSet (slackUpperExt (mle := mle) (mge := mge) u) :=
  Finset.ext fun k ↦ by
    rcases k with j | i | i
    · rw [mem_upperActiveSet_slackUpperExt_inl, mem_upperActiveSet_slackUpperExt_inl,
        upperActiveSet_scaleBoundTop]
    · exact iff_of_false (notMem_upperActiveSet_slackUpperExt_inr_inl _ i)
        (notMem_upperActiveSet_slackUpperExt_inr_inl _ i)
    · exact iff_of_true (mem_upperActiveSet_slackUpperExt_inr_inr _ i)
        (mem_upperActiveSet_slackUpperExt_inr_inr _ i)

end UserLPScaling

/-! ### 3. Internal and active-bound LP scaling equivalences and gap invariance -/

section InternalAndActiveScaling

private lemma mul_sub_eq_iff_sub_eq_inv_mul {d x y b : ℝ} (hd : d ≠ 0) :
    d * x - d * y = b ↔ x - y = d⁻¹ * b := by
  constructor <;> intro h
  · rw [← mul_sub] at h; rw [← h, inv_mul_cancel_left₀ hd]
  · rw [← mul_sub, h, mul_inv_cancel_left₀ hd]

private lemma mul_add_eq_iff_add_eq_inv_mul {d x y b : ℝ} (hd : d ≠ 0) :
    d * x + d * y = b ↔ x + y = d⁻¹ * b := by
  simpa [sub_neg_eq_add] using mul_sub_eq_iff_sub_eq_inv_mul (y := -y) hd

/-- Under positive row and column scalings `0 < r i` and `0 < d j`, unscaling `(x, xl, xu)` via
`unscalePrimal d` is internally primal feasible if and only if `(x, xl, xu)` is internally primal
feasible for the scaled LP. -/
theorem isInternalPrimalFeasible_unscale_iff {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {r : m → ℝ} {d : n → ℝ} (hr : ∀ i, 0 < r i) (hd : ∀ j, 0 < d j)
    (A : Matrix m n ℝ) (b : m → ℝ) (l u x xl xu : n → ℝ) :
    IsInternalPrimalFeasible A b l u
        (unscalePrimal d x) (unscalePrimal d xl) (unscalePrimal d xu) ↔
      IsInternalPrimalFeasible (scaleMatrix r d A) (scaleRhs r b)
        (scaleBound d l) (scaleBound d u) x xl xu := by
  rw [isInternalPrimalFeasible_iff, isInternalPrimalFeasible_iff, scaleMatrix_mulVec]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_)))
  · simp only [funext_iff, scaleRhs_apply]
    exact forall_congr' fun i ↦ (mul_right_inj' (hr i).ne').symm
  · simp only [funext_iff, Pi.sub_apply, unscalePrimal_apply, scaleBound_apply]
    exact forall_congr' fun j ↦ mul_sub_eq_iff_sub_eq_inv_mul (hd j).ne'
  · simp only [funext_iff, Pi.add_apply, unscalePrimal_apply, scaleBound_apply]
    exact forall_congr' fun j ↦ mul_add_eq_iff_add_eq_inv_mul (hd j).ne'
  · exact forall_congr' fun j ↦ mul_nonneg_iff_of_pos_left (hd j)
  · exact forall_congr' fun j ↦ mul_nonneg_iff_of_pos_left (hd j)

/-- Under positive column scaling `0 < d j` (for arbitrary row vector `r`), unscaling
`(y, zl, zu)` via `(unscaleDualY r y, unscaleDualZ d zl, unscaleDualZ d zu)` is internally dual
feasible if and only if `(y, zl, zu)` is internally dual feasible for the scaled LP. -/
theorem isInternalDualFeasible_unscale_iff {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (r : m → ℝ) {d : n → ℝ} (hd : ∀ j, 0 < d j)
    (A : Matrix m n ℝ) (c : n → ℝ) (y : m → ℝ) (zl zu : n → ℝ) :
    IsInternalDualFeasible A c (unscaleDualY r y) (unscaleDualZ d zl) (unscaleDualZ d zu) ↔
      IsInternalDualFeasible (scaleMatrix r d A) (scaleCost d c) y zl zu := by
  rw [isInternalDualFeasible_iff, isInternalDualFeasible_iff, scaleMatrix_transpose_mulVec]
  refine and_congr ?_ (and_congr ?_ ?_)
  · simp only [funext_iff, Pi.sub_apply, Pi.add_apply, unscaleDualZ_apply, scaleCost_apply]
    refine forall_congr' fun j ↦ ⟨fun hj ↦ ?_, fun hj ↦ ?_⟩
    · have h1 := mul_inv_cancel_left₀ (hd j).ne' (zl j)
      have h2 := mul_inv_cancel_left₀ (hd j).ne' (zu j)
      have h3 := congr_arg (d j * ·) hj; linarith
    · have h1 := inv_mul_cancel_left₀ (hd j).ne' ((Aᵀ *ᵥ unscaleDualY r y) j)
      have h2 := inv_mul_cancel_left₀ (hd j).ne' (c j)
      have h3 := congr_arg ((d j)⁻¹ * ·) hj; linarith
  · exact forall_congr' fun j ↦ mul_nonneg_iff_of_pos_left (inv_pos.mpr (hd j))
  · exact forall_congr' fun j ↦ mul_nonneg_iff_of_pos_left (inv_pos.mpr (hd j))

/-- Active-bound primal feasibility equivalence under positive row and column scalings `0 < r i`
and `0 < d j`. -/
theorem isActivePrimalFeasible_unscale_iff {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (L U : Finset n) {r : m → ℝ} {d : n → ℝ} (hr : ∀ i, 0 < r i) (hd : ∀ j, 0 < d j)
    (A : Matrix m n ℝ) (b : m → ℝ) (l u x xl xu : n → ℝ) :
    IsActivePrimalFeasible L U A b l u
        (unscalePrimal d x) (unscalePrimal d xl) (unscalePrimal d xu) ↔
      IsActivePrimalFeasible L U (scaleMatrix r d A) (scaleRhs r b)
        (scaleBound d l) (scaleBound d u) x xl xu := by
  rw [isActivePrimalFeasible_iff, isActivePrimalFeasible_iff, scaleMatrix_mulVec]
  refine and_congr ?_ (and_congr ?_ ?_)
  · simp only [funext_iff, scaleRhs_apply]
    exact forall_congr' fun i ↦ (mul_right_inj' (hr i).ne').symm
  · exact forall_congr' fun j ↦ imp_congr_right fun _ ↦
      and_congr (mul_sub_eq_iff_sub_eq_inv_mul (hd j).ne') (mul_nonneg_iff_of_pos_left (hd j))
  · exact forall_congr' fun j ↦ imp_congr_right fun _ ↦
      and_congr (mul_add_eq_iff_add_eq_inv_mul (hd j).ne') (mul_nonneg_iff_of_pos_left (hd j))

/-- Active-bound dual feasibility equivalence under positive column scaling `0 < d j` (for
arbitrary row vector `r`). -/
theorem isActiveDualFeasible_unscale_iff {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (L U : Finset n) (r : m → ℝ) {d : n → ℝ} (hd : ∀ j, 0 < d j)
    (A : Matrix m n ℝ) (c : n → ℝ) (y : m → ℝ) (zl zu : n → ℝ) :
    IsActiveDualFeasible L U A c (unscaleDualY r y) (unscaleDualZ d zl) (unscaleDualZ d zu) ↔
      IsActiveDualFeasible L U (scaleMatrix r d A) (scaleCost d c) y zl zu := by
  have hinter := isInternalDualFeasible_unscale_iff r hd A c y zl zu
  rw [isInternalDualFeasible_iff, isInternalDualFeasible_iff] at hinter
  rw [isActiveDualFeasible_iff, isActiveDualFeasible_iff]
  have hvanL : (∀ j, j ∉ L → unscaleDualZ d zl j = 0) ↔ ∀ j, j ∉ L → zl j = 0 :=
    forall_congr' fun j ↦ imp_congr_right fun _ ↦ by simp [inv_ne_zero (hd j).ne']
  have hvanU : (∀ j, j ∉ U → unscaleDualZ d zu j = 0) ↔ ∀ j, j ∉ U → zu j = 0 :=
    forall_congr' fun j ↦ imp_congr_right fun _ ↦ by simp [inv_ne_zero (hd j).ne']
  tauto

/-- Dual objective invariance $b^\top (R y) + l^\top (C^{-1} z^l) - u^\top (C^{-1} z^u) =
(R b)^\top y + (C^{-1} l)^\top z^l - (C^{-1} u)^\top z^u$ under dual unscaling. -/
theorem dualObj_unscale {m n : Type*} [Fintype m] [Fintype n]
    (r : m → ℝ) (d : n → ℝ) (b : m → ℝ) (l u : n → ℝ) (y : m → ℝ) (zl zu : n → ℝ) :
    dualObj b l u (unscaleDualY r y) (unscaleDualZ d zl) (unscaleDualZ d zu) =
      dualObj (scaleRhs r b) (scaleBound d l) (scaleBound d u) y zl zu := by
  rw [dualObj_def, dualObj_def]
  congr 1; · congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by simp; ring
  · exact Finset.sum_congr rfl fun _ _ ↦ by simp; ring

/-- Active-bound dual objective invariance under dual unscaling on arbitrary active sets
$\mathcal{L}, \mathcal{U}$. -/
theorem activeDualObj_unscale {m n : Type*} [Fintype m]
    (L U : Finset n) (r : m → ℝ) (d : n → ℝ)
    (b : m → ℝ) (l u : n → ℝ) (y : m → ℝ) (zl zu : n → ℝ) :
    activeDualObj L U b l u (unscaleDualY r y) (unscaleDualZ d zl) (unscaleDualZ d zu) =
      activeDualObj L U (scaleRhs r b) (scaleBound d l) (scaleBound d u) y zl zu := by
  rw [activeDualObj_def, activeDualObj_def]
  congr 1; · congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by simp; ring
  · exact Finset.sum_congr rfl fun _ _ ↦ by simp; ring

/-- Primal–dual objective gap $f_p - f_d = c^\top x - (b^\top y + l^\top z^l - u^\top z^u)$. -/
@[nolint defsWithUnderscore] def primalDualGap {m n : Type*} [Fintype m] [Fintype n]
    (b : m → ℝ) (c l u x : n → ℝ) (y : m → ℝ) (zl zu : n → ℝ) : ℝ :=
  primalObj c x - dualObj b l u y zl zu

lemma primalDualGap_def {m n : Type*} [Fintype m] [Fintype n]
    (b : m → ℝ) (c l u x : n → ℝ) (y : m → ℝ) (zl zu : n → ℝ) :
    primalDualGap b c l u x y zl zu = primalObj c x - dualObj b l u y zl zu := by rfl

/-- Exact invariance of `primalDualGap` under $(x, y, z^l, z^u) \mapsto
(C x, R y, C^{-1} z^l, C^{-1} z^u)$. -/
theorem primalDualGap_unscale {m n : Type*} [Fintype m] [Fintype n]
    (r : m → ℝ) (d : n → ℝ) (b : m → ℝ) (c l u x : n → ℝ) (y : m → ℝ) (zl zu : n → ℝ) :
    primalDualGap b c l u (unscalePrimal d x)
        (unscaleDualY r y) (unscaleDualZ d zl) (unscaleDualZ d zu) =
      primalDualGap (scaleRhs r b) (scaleCost d c) (scaleBound d l) (scaleBound d u)
        x y zl zu := by
  rw [primalDualGap_def, primalDualGap_def, primalObj_unscale, dualObj_unscale]

/-- Coordinatewise complementarity invariance $(C x^l)_j (C^{-1} z^l)_j = x^l_j z^l_j$ under
nonzero column scaling `d`. -/
theorem unscalePrimal_mul_unscaleDualZ {n : Type*} {d : n → ℝ}
    (hd : ∀ j, d j ≠ 0) (xl zl : n → ℝ) (j : n) :
    unscalePrimal d xl j * unscaleDualZ d zl j = xl j * zl j := by
  simp only [unscalePrimal_apply, unscaleDualZ_apply]
  have hfac : (d j * xl j) * ((d j)⁻¹ * zl j) = (d j * (d j)⁻¹) * (xl j * zl j) := by ring
  rw [hfac, mul_inv_cancel₀ (hd j), one_mul]

/-- Partial-sum complementarity invariance $\sum_{j \in S} (C x^l)_j (C^{-1} z^l)_j =
\sum_{j \in S} x^l_j z^l_j$ on any active index set $S$ under nonzero column scaling. -/
theorem sum_unscalePrimal_mul_unscaleDualZ {n : Type*} {d : n → ℝ}
    (hd : ∀ j, d j ≠ 0) (S : Finset n) (xl zl : n → ℝ) :
    (∑ j ∈ S, unscalePrimal d xl j * unscaleDualZ d zl j) = ∑ j ∈ S, xl j * zl j :=
  Finset.sum_congr rfl fun j _ ↦ unscalePrimal_mul_unscaleDualZ hd xl zl j

/-- Inner-product complementarity invariance $(C x^l)^\top (C^{-1} z^l) = x^{l\top} z^l$ under
nonzero column scaling. -/
theorem unscalePrimal_dotProduct_unscaleDualZ {n : Type*} [Fintype n] {d : n → ℝ}
    (hd : ∀ j, d j ≠ 0) (xl zl : n → ℝ) :
    unscalePrimal d xl ⬝ᵥ unscaleDualZ d zl = xl ⬝ᵥ zl :=
  sum_unscalePrimal_mul_unscaleDualZ hd Finset.univ xl zl

/-- Internal primal optimality equivalence under positive row and column scalings `0 < r i` and
`0 < d j`. -/
theorem isInternalPrimalOptimal_unscale_iff {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {r : m → ℝ} {d : n → ℝ} (hr : ∀ i, 0 < r i) (hd : ∀ j, 0 < d j)
    (A : Matrix m n ℝ) (b : m → ℝ) (c l u x xl xu : n → ℝ) :
    IsInternalPrimalOptimal A b c l u
        (unscalePrimal d x) (unscalePrimal d xl) (unscalePrimal d xu) ↔
      IsInternalPrimalOptimal (scaleMatrix r d A) (scaleRhs r b)
        (scaleCost d c) (scaleBound d l) (scaleBound d u) x xl xu := by
  have hd_ne : ∀ j, d j ≠ 0 := fun j ↦ (hd j).ne'
  rw [isInternalPrimalOptimal_iff, isInternalPrimalOptimal_iff,
    isInternalPrimalFeasible_unscale_iff hr hd]
  refine and_congr_right fun _ ↦ ⟨fun h x' xl' xu' hfeas' ↦ ?_, fun h x' xl' xu' hfeas' ↦ ?_⟩
  · rw [← primalObj_unscale d c x, ← primalObj_unscale d c x']
    exact h (unscalePrimal d x') (unscalePrimal d xl') (unscalePrimal d xu')
      ((isInternalPrimalFeasible_unscale_iff hr hd A b l u x' xl' xu').mpr hfeas')
  · have hfeas_scaled :
        IsInternalPrimalFeasible (scaleMatrix r d A) (scaleRhs r b) (scaleBound d l)
          (scaleBound d u) (scaleBound d x') (scaleBound d xl') (scaleBound d xu') := by
      refine (isInternalPrimalFeasible_unscale_iff hr hd A b l u
        (scaleBound d x') (scaleBound d xl') (scaleBound d xu')).mp ?_
      simpa only [unscalePrimal_scaleBound hd_ne] using hfeas'
    have hle := h (scaleBound d x') (scaleBound d xl') (scaleBound d xu') hfeas_scaled
    rwa [← primalObj_unscale d c x, primalObj_scaleCost_scaleBound hd_ne c x'] at hle

/-- Internal dual optimality equivalence under positive row and column scalings `0 < r i` and
`0 < d j` (using bijectivity of `unscaleDualY r` and `unscaleDualZ d`). -/
theorem isInternalDualOptimal_unscale_iff {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {r : m → ℝ} {d : n → ℝ} (hr : ∀ i, 0 < r i) (hd : ∀ j, 0 < d j)
    (A : Matrix m n ℝ) (b : m → ℝ) (c l u : n → ℝ) (y : m → ℝ) (zl zu : n → ℝ) :
    IsInternalDualOptimal A b c l u
        (unscaleDualY r y) (unscaleDualZ d zl) (unscaleDualZ d zu) ↔
      IsInternalDualOptimal (scaleMatrix r d A) (scaleRhs r b)
        (scaleCost d c) (scaleBound d l) (scaleBound d u) y zl zu := by
  have hr_ne : ∀ i, r i ≠ 0 := fun i ↦ (hr i).ne'
  have hd_ne : ∀ j, d j ≠ 0 := fun j ↦ (hd j).ne'
  rw [isInternalDualOptimal_iff, isInternalDualOptimal_iff,
    isInternalDualFeasible_unscale_iff r hd]
  refine and_congr_right fun _ ↦ ⟨fun h y' zl' zu' hfeas' ↦ ?_, fun h y' zl' zu' hfeas' ↦ ?_⟩
  · rw [← dualObj_unscale r d b l u y' zl' zu', ← dualObj_unscale r d b l u y zl zu]
    exact h (unscaleDualY r y') (unscaleDualZ d zl') (unscaleDualZ d zu')
      ((isInternalDualFeasible_unscale_iff r hd A c y' zl' zu').mpr hfeas')
  · let yHat : m → ℝ := unscaleDualY (fun i ↦ (r i)⁻¹) y'
    let zlHat : n → ℝ := scaleCost d zl'
    let zuHat : n → ℝ := scaleCost d zu'
    have hyHat : unscaleDualY r yHat = y' := unscaleDualY_unscaleDualY_inv hr_ne y'
    have hzlHat : unscaleDualZ d zlHat = zl' := unscaleDualZ_scaleCost hd_ne zl'
    have hzuHat : unscaleDualZ d zuHat = zu' := unscaleDualZ_scaleCost hd_ne zu'
    have hfeas_scaled :
        IsInternalDualFeasible (scaleMatrix r d A) (scaleCost d c) yHat zlHat zuHat := by
      refine (isInternalDualFeasible_unscale_iff r hd A c yHat zlHat zuHat).mp ?_
      simpa only [hyHat, hzlHat, hzuHat] using hfeas'
    have hle := h yHat zlHat zuHat hfeas_scaled
    rwa [← dualObj_unscale r d b l u yHat zlHat zuHat, hyHat, hzlHat, hzuHat,
      ← dualObj_unscale r d b l u y zl zu] at hle

end InternalAndActiveScaling

/-! ### 4. Unscaled residual identities, IPM termination criteria, and benchmark witnesses -/

section ResidualAndTermination

/-- Forward scaling relation $r_1 = R (b - A (C x))$ for the primal equality residual. -/
theorem primalEqRes_scaleMatrix {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (r : m → ℝ) (d : n → ℝ) (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) :
    primalEqRes (scaleMatrix r d A) (scaleRhs r b) x =
      scaleRhs r (primalEqRes A b (unscalePrimal d x)) := by
  ext i; rw [primalEqRes_apply, scaleMatrix_mulVec]; simp only [scaleRhs_apply, primalEqRes_apply]
  ring

/-- Unscaled primal equality residual formula $b - A (C x) = R^{-1} r_1$ under nonzero row
scaling `r`. -/
theorem primalEqRes_unscale {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {r : m → ℝ} (hr : ∀ i, r i ≠ 0) (d : n → ℝ) (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) :
    primalEqRes A b (unscalePrimal d x) =
      scaleRhs (fun i ↦ (r i)⁻¹) (primalEqRes (scaleMatrix r d A) (scaleRhs r b) x) := by
  rw [primalEqRes_scaleMatrix, scaleRhs_inv_scaleRhs hr]

/-- Unscaled lower-bound residual formula $l - C x + C x^l = C r_2$ under nonzero column
scaling `d`. -/
theorem lowerBoundRes_unscale {n : Type*} {d : n → ℝ} (hd : ∀ j, d j ≠ 0) (l x xl : n → ℝ) :
    lowerBoundRes l (unscalePrimal d x) (unscalePrimal d xl) =
      unscalePrimal d (lowerBoundRes (scaleBound d l) x xl) := by
  ext j; simp only [lowerBoundRes_apply, unscalePrimal_apply, scaleBound_apply]
  have h := mul_inv_cancel_left₀ (hd j) (l j); linarith

/-- Unscaled upper-bound residual formula $u - C x - C x^u = C r_3$ under nonzero column
scaling `d`. -/
theorem upperBoundRes_unscale {n : Type*} {d : n → ℝ} (hd : ∀ j, d j ≠ 0) (u x xu : n → ℝ) :
    upperBoundRes u (unscalePrimal d x) (unscalePrimal d xu) =
      unscalePrimal d (upperBoundRes (scaleBound d u) x xu) := by
  ext j; simp only [upperBoundRes_apply, unscalePrimal_apply, scaleBound_apply]
  have h := mul_inv_cancel_left₀ (hd j) (u j); linarith

/-- Forward scaling relation $r_4 = C (c - A^\top (R y) - C^{-1} z^l + C^{-1} z^u)$ for the dual
feasibility residual under nonzero column scaling `d`. -/
theorem dualRes_scaleMatrix {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (r : m → ℝ) {d : n → ℝ} (hd : ∀ j, d j ≠ 0)
    (A : Matrix m n ℝ) (c : n → ℝ) (y : m → ℝ) (zl zu : n → ℝ) :
    dualRes (scaleMatrix r d A) (scaleCost d c) y zl zu =
      scaleCost d (dualRes A c (unscaleDualY r y) (unscaleDualZ d zl) (unscaleDualZ d zu)) := by
  ext j; rw [dualRes_apply, scaleMatrix_transpose_mulVec]
  simp only [scaleCost_apply, dualRes_apply, unscaleDualZ_apply]
  have h1 := mul_inv_cancel_left₀ (hd j) (zl j)
  have h2 := mul_inv_cancel_left₀ (hd j) (zu j)
  linarith

/-- Unscaled dual residual formula $c - A^\top (R y) - C^{-1} z^l + C^{-1} z^u = C^{-1} r_4$ under
nonzero column scaling `d`. -/
theorem dualRes_unscale {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (r : m → ℝ) {d : n → ℝ} (hd : ∀ j, d j ≠ 0)
    (A : Matrix m n ℝ) (c : n → ℝ) (y : m → ℝ) (zl zu : n → ℝ) :
    dualRes A c (unscaleDualY r y) (unscaleDualZ d zl) (unscaleDualZ d zu) =
      unscaleDualZ d (dualRes (scaleMatrix r d A) (scaleCost d c) y zl zu) := by
  rw [dualRes_scaleMatrix r hd, unscaleDualZ_scaleCost hd]

/-- Combined residual transformation theorem expressing all four unscaled primal–dual residuals as
$(R^{-1} r_1, C r_2, C r_3, C^{-1} r_4)$ for nonzero diagonal scalings `r` and `d`. -/
theorem unscaled_residuals_eq {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {r : m → ℝ} {d : n → ℝ} (hr : ∀ i, r i ≠ 0) (hd : ∀ j, d j ≠ 0)
    (A : Matrix m n ℝ) (b : m → ℝ) (c l u x xl xu : n → ℝ) (y : m → ℝ) (zl zu : n → ℝ) :
    let r1 := primalEqRes (scaleMatrix r d A) (scaleRhs r b) x
    let r2 := lowerBoundRes (scaleBound d l) x xl
    let r3 := upperBoundRes (scaleBound d u) x xu
    let r4 := dualRes (scaleMatrix r d A) (scaleCost d c) y zl zu
    primalEqRes A b (unscalePrimal d x) = scaleRhs (fun i ↦ (r i)⁻¹) r1 ∧
      lowerBoundRes l (unscalePrimal d x) (unscalePrimal d xl) = unscalePrimal d r2 ∧
      upperBoundRes u (unscalePrimal d x) (unscalePrimal d xu) = unscalePrimal d r3 ∧
      dualRes A c (unscaleDualY r y) (unscaleDualZ d zl) (unscaleDualZ d zu) =
        unscaleDualZ d r4 :=
  ⟨primalEqRes_unscale hr d A b x, lowerBoundRes_unscale hd l x xl,
    upperBoundRes_unscale hd u x xu, dualRes_unscale r hd A c y zl zu⟩

/-- Stacked primal block vector $\{v_1; v_2; v_3\}$ on $m \oplus (n \oplus n)$ combining an
equality-constraint vector `v1` with lower- and upper-bound vectors `v2, v3`. -/
@[nolint defsWithUnderscore]
def stackPrimalTriple {m n : Type*} (v1 : m → ℝ) (v2 v3 : n → ℝ) : m ⊕ (n ⊕ n) → ℝ :=
  Sum.elim v1 (Sum.elim v2 v3)
lemma stackPrimalTriple_def {m n : Type*} (v1 : m → ℝ) (v2 v3 : n → ℝ) :
    stackPrimalTriple v1 v2 v3 = Sum.elim v1 (Sum.elim v2 v3) := by rfl
@[simp, grind =]
lemma stackPrimalTriple_inl {m n : Type*} (v1 : m → ℝ) (v2 v3 : n → ℝ) (i : m) :
    stackPrimalTriple v1 v2 v3 (Sum.inl i) = v1 i := by rfl
@[simp, grind =]
lemma stackPrimalTriple_inr_inl {m n : Type*} (v1 : m → ℝ) (v2 v3 : n → ℝ) (j : n) :
    stackPrimalTriple v1 v2 v3 (Sum.inr (Sum.inl j)) = v2 j := by rfl
@[simp, grind =]
lemma stackPrimalTriple_inr_inr {m n : Type*} (v1 : m → ℝ) (v2 v3 : n → ℝ) (j : n) :
    stackPrimalTriple v1 v2 v3 (Sum.inr (Sum.inr j)) = v3 j := by rfl
@[simp, grind =]
lemma stackPrimalTriple_zero {m n : Type*} :
    stackPrimalTriple (0 : m → ℝ) (0 : n → ℝ) 0 = 0 := by ext (i | (j | j)) <;> rfl

private lemma vecInfNorm_le_iff_of_nonneg {k : Type*} [Fintype k] {v : k → ℝ} {B : ℝ}
    (hB : 0 ≤ B) : vecInfNorm v ≤ B ↔ ∀ j : k, |v j| ≤ B := by
  by_cases h : (Finset.univ : Finset k).Nonempty
  · simp only [vecInfNorm_def, h, ↓reduceDIte, Finset.sup'_le_iff, Finset.mem_univ,
      forall_true_left]
  · have hemp : Finset.univ = (∅ : Finset k) := Finset.not_nonempty_iff_eq_empty.mp h
    simp only [vecInfNorm_def, h, ↓reduceDIte, hB, true_iff]
    intro j
    exact absurd (Finset.mem_univ j) (by simp [hemp])

/-- Exact decomposition $\|\{v_1; v_2; v_3\}\|_\infty =
\max(\|v_1\|_\infty, \max(\|v_2\|_\infty, \|v_3\|_\infty))$ on arbitrary finite row and column
index types. -/
theorem vecInfNorm_stackPrimalTriple {m n : Type*}
    [Fintype m] [Fintype n] (v1 : m → ℝ) (v2 v3 : n → ℝ) :
    vecInfNorm (stackPrimalTriple v1 v2 v3) =
      max (vecInfNorm v1) (max (vecInfNorm v2) (vecInfNorm v3)) := by
  refine le_antisymm
      ((vecInfNorm_le_iff_of_nonneg (le_max_of_le_left (vecInfNorm_nonneg v1))).mpr ?_)
      (max_le ?_ (max_le ?_ ?_))
  · rintro (i | (j | j))
    · exact (abs_le_vecInfNorm v1 i).trans (le_max_left _ _)
    · exact (abs_le_vecInfNorm v2 j).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (abs_le_vecInfNorm v3 j).trans ((le_max_right _ _).trans (le_max_right _ _))
  · exact (vecInfNorm_le_iff_of_nonneg (vecInfNorm_nonneg _)).mpr fun i ↦
      abs_le_vecInfNorm (stackPrimalTriple v1 v2 v3) (Sum.inl i)
  · exact (vecInfNorm_le_iff_of_nonneg (vecInfNorm_nonneg _)).mpr fun j ↦
      abs_le_vecInfNorm (stackPrimalTriple v1 v2 v3) (Sum.inr (Sum.inl j))
  · exact (vecInfNorm_le_iff_of_nonneg (vecInfNorm_nonneg _)).mpr fun j ↦
      abs_le_vecInfNorm (stackPrimalTriple v1 v2 v3) (Sum.inr (Sum.inr j))

/-- Primal feasibility termination criterion
$\|\{r_1; r_2; r_3\}\|_\infty \le \tau_{\mathrm{feas}} (1 + \|\{b; l; u\}\|_\infty)$. -/
@[nolint defsWithUnderscore] def IsPrimalFeasTerminated {m n : Type*} [Fintype m] [Fintype n]
    (τFeas : ℝ) (A : Matrix m n ℝ) (b : m → ℝ) (l u x xl xu : n → ℝ) : Prop :=
  vecInfNorm (stackPrimalTriple (primalEqRes A b x) (lowerBoundRes l x xl) (upperBoundRes u x xu)) ≤
    τFeas * (1 + vecInfNorm (stackPrimalTriple b l u))
lemma isPrimalFeasTerminated_def {m n : Type*} [Fintype m] [Fintype n]
    (τFeas : ℝ) (A : Matrix m n ℝ) (b : m → ℝ) (l u x xl xu : n → ℝ) :
    IsPrimalFeasTerminated τFeas A b l u x xl xu =
      (vecInfNorm
          (stackPrimalTriple (primalEqRes A b x) (lowerBoundRes l x xl) (upperBoundRes u x xu)) ≤
        τFeas * (1 + vecInfNorm (stackPrimalTriple b l u))) := by rfl
@[simp, grind =]
lemma isPrimalFeasTerminated_iff {m n : Type*} [Fintype m] [Fintype n]
    {τFeas : ℝ} {A : Matrix m n ℝ} {b : m → ℝ} {l u x xl xu : n → ℝ} :
    IsPrimalFeasTerminated τFeas A b l u x xl xu ↔
      vecInfNorm
          (stackPrimalTriple (primalEqRes A b x) (lowerBoundRes l x xl) (upperBoundRes u x xu)) ≤
        τFeas * (1 + vecInfNorm (stackPrimalTriple b l u)) := by rfl

/-- Dual feasibility termination criterion
$\|r_4\|_\infty \le \tau_{\mathrm{feas}} (1 + \|c\|_\infty)$. -/
@[nolint defsWithUnderscore] def IsDualFeasTerminated {m n : Type*} [Fintype m] [Fintype n]
    (τFeas : ℝ) (A : Matrix m n ℝ) (c : n → ℝ) (y : m → ℝ) (zl zu : n → ℝ) : Prop :=
  vecInfNorm (dualRes A c y zl zu) ≤ τFeas * (1 + vecInfNorm c)
lemma isDualFeasTerminated_def {m n : Type*} [Fintype m] [Fintype n]
    (τFeas : ℝ) (A : Matrix m n ℝ) (c : n → ℝ) (y : m → ℝ) (zl zu : n → ℝ) :
    IsDualFeasTerminated τFeas A c y zl zu =
      (vecInfNorm (dualRes A c y zl zu) ≤ τFeas * (1 + vecInfNorm c)) := by rfl
@[simp, grind =]
lemma isDualFeasTerminated_iff {m n : Type*} [Fintype m] [Fintype n]
    {τFeas : ℝ} {A : Matrix m n ℝ} {c : n → ℝ} {y : m → ℝ} {zl zu : n → ℝ} :
    IsDualFeasTerminated τFeas A c y zl zu ↔
      vecInfNorm (dualRes A c y zl zu) ≤ τFeas * (1 + vecInfNorm c) := by rfl

/-- Relative primal–dual gap optimality termination criterion
$|f_p - f_d| \le \tau_{\mathrm{opt}} (1 + |f_p + f_d| / 2)$. -/
@[nolint defsWithUnderscore] def IsRelGapTerminated {m n : Type*} [Fintype m] [Fintype n]
    (τOpt : ℝ) (b : m → ℝ) (c l u x : n → ℝ) (y : m → ℝ) (zl zu : n → ℝ) : Prop :=
  |primalObj c x - dualObj b l u y zl zu| ≤
    τOpt * (1 + |primalObj c x + dualObj b l u y zl zu| / 2)
lemma isRelGapTerminated_def {m n : Type*} [Fintype m] [Fintype n]
    (τOpt : ℝ) (b : m → ℝ) (c l u x : n → ℝ) (y : m → ℝ) (zl zu : n → ℝ) :
    IsRelGapTerminated τOpt b c l u x y zl zu =
      (|primalObj c x - dualObj b l u y zl zu| ≤
        τOpt * (1 + |primalObj c x + dualObj b l u y zl zu| / 2)) := by rfl
@[simp, grind =]
lemma isRelGapTerminated_iff {m n : Type*} [Fintype m] [Fintype n]
    {τOpt : ℝ} {b : m → ℝ} {c l u x : n → ℝ} {y : m → ℝ} {zl zu : n → ℝ} :
    IsRelGapTerminated τOpt b c l u x y zl zu ↔
      |primalObj c x - dualObj b l u y zl zu| ≤
        τOpt * (1 + |primalObj c x + dualObj b l u y zl zu| / 2) := by rfl

/-- Combined interior-point method termination criterion requiring primal feasibility, dual
feasibility, and relative primal–dual gap tolerances to hold simultaneously. -/
@[nolint defsWithUnderscore] def IsIpmTerminated {m n : Type*} [Fintype m] [Fintype n]
    (τFeas τOpt : ℝ) (A : Matrix m n ℝ) (b : m → ℝ) (c l u x xl xu : n → ℝ)
    (y : m → ℝ) (zl zu : n → ℝ) : Prop :=
  IsPrimalFeasTerminated τFeas A b l u x xl xu ∧
    IsDualFeasTerminated τFeas A c y zl zu ∧
    IsRelGapTerminated τOpt b c l u x y zl zu
lemma isIpmTerminated_def {m n : Type*} [Fintype m] [Fintype n]
    (τFeas τOpt : ℝ) (A : Matrix m n ℝ) (b : m → ℝ) (c l u x xl xu : n → ℝ)
    (y : m → ℝ) (zl zu : n → ℝ) :
    IsIpmTerminated τFeas τOpt A b c l u x xl xu y zl zu =
      (IsPrimalFeasTerminated τFeas A b l u x xl xu ∧
        IsDualFeasTerminated τFeas A c y zl zu ∧
        IsRelGapTerminated τOpt b c l u x y zl zu) := by rfl
@[grind =]
lemma isIpmTerminated_iff {m n : Type*} [Fintype m] [Fintype n]
    {τFeas τOpt : ℝ} {A : Matrix m n ℝ} {b : m → ℝ} {c l u x xl xu : n → ℝ}
    {y : m → ℝ} {zl zu : n → ℝ} :
    IsIpmTerminated τFeas τOpt A b c l u x xl xu y zl zu ↔
      IsPrimalFeasTerminated τFeas A b l u x xl xu ∧
        IsDualFeasTerminated τFeas A c y zl zu ∧
        IsRelGapTerminated τOpt b c l u x y zl zu := by rfl

/-- Monotonicity of `IsPrimalFeasTerminated` in the feasibility tolerance `τFeas`. -/
theorem IsPrimalFeasTerminated.mono {m n : Type*}
    [Fintype m] [Fintype n]
    {τFeas' τFeas : ℝ} (hτ : τFeas' ≤ τFeas)
    {A : Matrix m n ℝ} {b : m → ℝ} {l u x xl xu : n → ℝ}
    (h : IsPrimalFeasTerminated τFeas' A b l u x xl xu) :
    IsPrimalFeasTerminated τFeas A b l u x xl xu :=
  h.trans (mul_le_mul_of_nonneg_right hτ (add_nonneg zero_le_one (vecInfNorm_nonneg _)))

/-- Monotonicity of `IsDualFeasTerminated` in the feasibility tolerance `τFeas`. -/
theorem IsDualFeasTerminated.mono {m n : Type*} [Fintype m] [Fintype n]
    {τFeas' τFeas : ℝ} (hτ : τFeas' ≤ τFeas)
    {A : Matrix m n ℝ} {c : n → ℝ} {y : m → ℝ} {zl zu : n → ℝ}
    (h : IsDualFeasTerminated τFeas' A c y zl zu) :
    IsDualFeasTerminated τFeas A c y zl zu :=
  h.trans (mul_le_mul_of_nonneg_right hτ (add_nonneg zero_le_one (vecInfNorm_nonneg _)))

/-- Monotonicity of `IsRelGapTerminated` in the optimality tolerance `τOpt`. -/
theorem IsRelGapTerminated.mono {m n : Type*} [Fintype m] [Fintype n]
    {τOpt' τOpt : ℝ} (hτ : τOpt' ≤ τOpt)
    {b : m → ℝ} {c l u x : n → ℝ} {y : m → ℝ} {zl zu : n → ℝ}
    (h : IsRelGapTerminated τOpt' b c l u x y zl zu) :
    IsRelGapTerminated τOpt b c l u x y zl zu :=
  h.trans (mul_le_mul_of_nonneg_right hτ (by positivity))

/-- Stricter crossover tolerances `τFeas' ≤ τFeas` and `τOpt' ≤ τOpt` imply standard IPM
termination `IsIpmTerminated τFeas τOpt`. -/
theorem isIpmTerminated_mono {m n : Type*} [Fintype m] [Fintype n]
    {τFeas' τFeas τOpt' τOpt : ℝ} (hFeas : τFeas' ≤ τFeas) (hOpt : τOpt' ≤ τOpt)
    {A : Matrix m n ℝ} {b : m → ℝ} {c l u x xl xu : n → ℝ} {y : m → ℝ} {zl zu : n → ℝ}
    (h : IsIpmTerminated τFeas' τOpt' A b c l u x xl xu y zl zu) :
    IsIpmTerminated τFeas τOpt A b c l u x xl xu y zl zu :=
  ⟨h.1.mono hFeas, h.2.1.mono hFeas, h.2.2.mono hOpt⟩

/-- Every internally primal feasible triple satisfies `IsPrimalFeasTerminated` for any nonnegative
tolerance `0 ≤ τFeas`. -/
theorem IsInternalPrimalFeasible.isPrimalFeasTerminated {m n : Type*}
    [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {l u x xl xu : n → ℝ}
    (hp : IsInternalPrimalFeasible A b l u x xl xu) {τFeas : ℝ} (hτ : 0 ≤ τFeas) :
    IsPrimalFeasTerminated τFeas A b l u x xl xu := by
  rw [isPrimalFeasTerminated_iff]
  have hzero :
      stackPrimalTriple (primalEqRes A b x) (lowerBoundRes l x xl) (upperBoundRes u x xu) = 0 := by
    ext (i | (j | j))
    · simp [congr_fun hp.mulVec_eq i]
    · simp; linarith [hp.sub_apply j]
    · simp; linarith [hp.add_apply j]
  rw [hzero, (vecInfNorm_eq_zero_iff 0).mpr rfl]
  exact mul_nonneg hτ (add_nonneg zero_le_one (vecInfNorm_nonneg _))

/-- Every internally dual feasible triple satisfies `IsDualFeasTerminated` for any nonnegative
tolerance `0 ≤ τFeas`. -/
theorem IsInternalDualFeasible.isDualFeasTerminated {m n : Type*}
    [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {c : n → ℝ} {y : m → ℝ} {zl zu : n → ℝ}
    (hd : IsInternalDualFeasible A c y zl zu) {τFeas : ℝ} (hτ : 0 ≤ τFeas) :
    IsDualFeasTerminated τFeas A c y zl zu := by
  rw [isDualFeasTerminated_iff]
  have hzero : dualRes A c y zl zu = 0 := by ext j; simp; linarith [hd.dual_apply j]
  rw [hzero, (vecInfNorm_eq_zero_iff 0).mpr rfl]
  exact mul_nonneg hτ (add_nonneg zero_le_one (vecInfNorm_nonneg _))

/-- Zero-tolerance `IsIpmTerminated 0 0` together with nonnegative slacks and multipliers is
equivalent to simultaneous internal primal and dual optimality with zero duality gap. -/
theorem isIpmTerminated_zero_iff {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c l u x xl xu : n → ℝ} {y : m → ℝ} {zl zu : n → ℝ}
    (hxl : ∀ j, 0 ≤ xl j) (hxu : ∀ j, 0 ≤ xu j) (hzl : ∀ j, 0 ≤ zl j) (hzu : ∀ j, 0 ≤ zu j) :
    IsIpmTerminated 0 0 A b c l u x xl xu y zl zu ↔
      IsInternalPrimalOptimal A b c l u x xl xu ∧
        IsInternalDualOptimal A b c l u y zl zu ∧
        primalObj c x = dualObj b l u y zl zu := by
  constructor
  · rintro ⟨hpT, hdT, hgT⟩
    rw [isPrimalFeasTerminated_iff, zero_mul] at hpT
    rw [isDualFeasTerminated_iff, zero_mul] at hdT
    rw [isRelGapTerminated_iff, zero_mul] at hgT
    have hp0 := (vecInfNorm_eq_zero_iff _).mp (le_antisymm hpT (vecInfNorm_nonneg _))
    have hd0 := (vecInfNorm_eq_zero_iff _).mp (le_antisymm hdT (vecInfNorm_nonneg _))
    have hpFeas : IsInternalPrimalFeasible A b l u x xl xu := isInternalPrimalFeasible_iff.mpr ⟨
      funext fun i ↦ by have hi := congr_fun hp0 (Sum.inl i); simp at hi; linarith,
      funext fun j ↦ by have hj := congr_fun hp0 (Sum.inr (Sum.inl j)); simp at hj ⊢; linarith,
      funext fun j ↦ by have hj := congr_fun hp0 (Sum.inr (Sum.inr j)); simp at hj ⊢; linarith,
      hxl, hxu⟩
    have hdFeas : IsInternalDualFeasible A c y zl zu := isInternalDualFeasible_iff.mpr
      ⟨funext fun j ↦ by have hj := congr_fun hd0 j; simp at hj ⊢; linarith, hzl, hzu⟩
    have hgap : primalObj c x = dualObj b l u y zl zu := sub_eq_zero.mp (abs_nonpos_iff.mp hgT)
    have hopt := isInternalPrimalOptimal_and_dualOptimal_of_eq hpFeas hdFeas hgap
    exact ⟨hopt.1, hopt.2, hgap⟩
  · rintro ⟨hpOpt, hdOpt, hgap⟩
    refine ⟨hpOpt.feasible.isPrimalFeasTerminated le_rfl,
      hdOpt.feasible.isDualFeasTerminated le_rfl, ?_⟩
    rw [isRelGapTerminated_iff, hgap, sub_self, abs_zero, zero_mul]

/-- Exact invariance of `IsRelGapTerminated` under $(x, y, z^l, z^u) \mapsto
(C x, R y, C^{-1} z^l, C^{-1} z^u)$: the relative primal–dual gap stopping test is unaffected by
diagonal problem scaling. -/
theorem isRelGapTerminated_unscale_iff {m n : Type*} [Fintype m] [Fintype n]
    (τOpt : ℝ) (r : m → ℝ) (d : n → ℝ)
    (b : m → ℝ) (c l u x : n → ℝ) (y : m → ℝ) (zl zu : n → ℝ) :
    IsRelGapTerminated τOpt b c l u (unscalePrimal d x)
        (unscaleDualY r y) (unscaleDualZ d zl) (unscaleDualZ d zu) ↔
      IsRelGapTerminated τOpt (scaleRhs r b) (scaleCost d c) (scaleBound d l) (scaleBound d u)
        x y zl zu := by
  rw [isRelGapTerminated_iff, isRelGapTerminated_iff, primalObj_unscale, dualObj_unscale]

/-- Equivalence between `IsPrimalFeasTerminated` on the unscaled LP/iterate and the
$(R^{-1} r_1, C r_2, C r_3)$ test expressed in terms of scaled residuals and scaled data. -/
theorem isPrimalFeasTerminated_unscale_iff {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (τFeas : ℝ) {r : m → ℝ} {d : n → ℝ} (hr : ∀ i, r i ≠ 0) (hd : ∀ j, d j ≠ 0)
    (A : Matrix m n ℝ) (b : m → ℝ) (l u x xl xu : n → ℝ) :
    let bHat := scaleRhs r b
    let lHat := scaleBound d l
    let uHat := scaleBound d u
    let r1 := primalEqRes (scaleMatrix r d A) bHat x
    let r2 := lowerBoundRes lHat x xl
    let r3 := upperBoundRes uHat x xu
    IsPrimalFeasTerminated τFeas A b l u
        (unscalePrimal d x) (unscalePrimal d xl) (unscalePrimal d xu) ↔
      vecInfNorm
          (stackPrimalTriple (scaleRhs (fun i ↦ (r i)⁻¹) r1)
            (unscalePrimal d r2) (unscalePrimal d r3)) ≤
        τFeas * (1 + vecInfNorm
          (stackPrimalTriple (scaleRhs (fun i ↦ (r i)⁻¹) bHat)
            (unscalePrimal d lHat) (unscalePrimal d uHat))) := by
  dsimp only
  rw [isPrimalFeasTerminated_iff, primalEqRes_unscale hr d A b x,
    lowerBoundRes_unscale hd l x xl, upperBoundRes_unscale hd u x xu,
    scaleRhs_inv_scaleRhs hr b, unscalePrimal_scaleBound hd l, unscalePrimal_scaleBound hd u]

/-- Equivalence between `IsDualFeasTerminated` on the unscaled LP/iterate and the $C^{-1} r_4$
test expressed in terms of the scaled dual residual and scaled cost vector. -/
theorem isDualFeasTerminated_unscale_iff {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (τFeas : ℝ) (r : m → ℝ) {d : n → ℝ} (hd : ∀ j, d j ≠ 0)
    (A : Matrix m n ℝ) (c : n → ℝ) (y : m → ℝ) (zl zu : n → ℝ) :
    let cHat := scaleCost d c
    let r4 := dualRes (scaleMatrix r d A) cHat y zl zu
    IsDualFeasTerminated τFeas A c (unscaleDualY r y) (unscaleDualZ d zl) (unscaleDualZ d zu) ↔
      vecInfNorm (unscaleDualZ d r4) ≤ τFeas * (1 + vecInfNorm (unscaleDualZ d cHat)) := by
  dsimp only
  rw [isDualFeasTerminated_iff, dualRes_unscale r hd A c y zl zu, unscaleDualZ_scaleCost hd c]

/-- Complete equivalence between `IsIpmTerminated` on the unscaled LP/iterate and the practical
unscaled residual termination test $(R^{-1} r_1, C r_2, C r_3, C^{-1} r_4)$ paired with the
scaling-invariant relative primal–dual gap test on the scaled iterate. -/
theorem isIpmTerminated_unscale_iff {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (τFeas τOpt : ℝ) {r : m → ℝ} {d : n → ℝ} (hr : ∀ i, r i ≠ 0) (hd : ∀ j, d j ≠ 0)
    (A : Matrix m n ℝ) (b : m → ℝ) (c l u x xl xu : n → ℝ) (y : m → ℝ) (zl zu : n → ℝ) :
    let bHat := scaleRhs r b
    let cHat := scaleCost d c
    let lHat := scaleBound d l
    let uHat := scaleBound d u
    let r1 := primalEqRes (scaleMatrix r d A) bHat x
    let r2 := lowerBoundRes lHat x xl
    let r3 := upperBoundRes uHat x xu
    let r4 := dualRes (scaleMatrix r d A) cHat y zl zu
    IsIpmTerminated τFeas τOpt A b c l u
        (unscalePrimal d x) (unscalePrimal d xl) (unscalePrimal d xu)
        (unscaleDualY r y) (unscaleDualZ d zl) (unscaleDualZ d zu) ↔
      vecInfNorm
          (stackPrimalTriple (scaleRhs (fun i ↦ (r i)⁻¹) r1)
            (unscalePrimal d r2) (unscalePrimal d r3)) ≤
        τFeas * (1 + vecInfNorm
          (stackPrimalTriple (scaleRhs (fun i ↦ (r i)⁻¹) bHat)
            (unscalePrimal d lHat) (unscalePrimal d uHat))) ∧
      vecInfNorm (unscaleDualZ d r4) ≤ τFeas * (1 + vecInfNorm (unscaleDualZ d cHat)) ∧
      IsRelGapTerminated τOpt bHat cHat lHat uHat x y zl zu := by
  dsimp only
  rw [isIpmTerminated_iff]
  exact and_congr (isPrimalFeasTerminated_unscale_iff τFeas hr hd A b l u x xl xu)
    (and_congr (isDualFeasTerminated_unscale_iff τFeas r hd A c y zl zu)
      (isRelGapTerminated_unscale_iff τOpt r d b c l u x y zl zu))

/-- Explicit strictly interior witness on a non-degenerate `Fin 1 × Fin 2` boxed LP demonstrating
why termination must be tested on unscaled residuals: under positive diagonal scaling
`r = ![1 / 100]`, `d = ![1 / 100, 1]` and positive tolerances `τFeas = τOpt = 1 / 100`, the
scaled iterate satisfies `IsIpmTerminated` on the scaled problem, whereas unscaling causes both
`IsPrimalFeasTerminated` and `IsDualFeasTerminated` (hence `IsIpmTerminated`) to fail on the
unscaled problem while `IsRelGapTerminated` holds identically on both. -/
theorem exists_scaled_terminated_not_unscaled_terminated :
    ∃ (A : Matrix (Fin 1) (Fin 2) ℝ) (b : Fin 1 → ℝ) (c l u : Fin 2 → ℝ)
      (r : Fin 1 → ℝ) (d : Fin 2 → ℝ) (τFeas τOpt : ℝ)
      (x xl xu : Fin 2 → ℝ) (y : Fin 1 → ℝ) (zl zu : Fin 2 → ℝ),
      (∀ i, 0 < r i) ∧ (∀ j, 0 < d j) ∧ 0 < τFeas ∧ 0 < τOpt ∧
      (∀ j, 0 < xl j) ∧ (∀ j, 0 < xu j) ∧ (∀ j, 0 < zl j) ∧ (∀ j, 0 < zu j) ∧
      IsIpmTerminated τFeas τOpt
        (scaleMatrix r d A) (scaleRhs r b) (scaleCost d c) (scaleBound d l) (scaleBound d u)
        x xl xu y zl zu ∧
      ¬ IsPrimalFeasTerminated τFeas A b l u
        (unscalePrimal d x) (unscalePrimal d xl) (unscalePrimal d xu) ∧
      ¬ IsDualFeasTerminated τFeas A c
        (unscaleDualY r y) (unscaleDualZ d zl) (unscaleDualZ d zu) ∧
      ¬ IsIpmTerminated τFeas τOpt A b c l u
        (unscalePrimal d x) (unscalePrimal d xl) (unscalePrimal d xu)
        (unscaleDualY r y) (unscaleDualZ d zl) (unscaleDualZ d zu) ∧
      IsRelGapTerminated τOpt b c l u
        (unscalePrimal d x) (unscaleDualY r y) (unscaleDualZ d zl) (unscaleDualZ d zu) := by
  let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
  let b : Fin 1 → ℝ := ![1]; let c : Fin 2 → ℝ := ![1, 1]
  let l : Fin 2 → ℝ := ![0, 0]; let u : Fin 2 → ℝ := ![2, 2]
  let r : Fin 1 → ℝ := ![1 / 100]; let d : Fin 2 → ℝ := ![1 / 100, 1]
  let τFeas : ℝ := 1 / 100; let τOpt : ℝ := 1 / 100
  let x : Fin 2 → ℝ := ![50, 23 / 50]; let xl : Fin 2 → ℝ := ![50, 23 / 50]
  let xu : Fin 2 → ℝ := ![150, 77 / 50]; let y : Fin 1 → ℝ := ![100]
  let zl : Fin 2 → ℝ := ![101 / 10000, 1 / 100]; let zu : Fin 2 → ℝ := ![1 / 10000, 1 / 100]
  have hGapScaled :
      IsRelGapTerminated τOpt (scaleRhs r b) (scaleCost d c) (scaleBound d l) (scaleBound d u)
        x y zl zu := by
    rw [isRelGapTerminated_iff, primalObj_def, dualObj_def]
    simp only [dotProduct, Fin.sum_univ_one, Fin.sum_univ_two, scaleCost_apply, scaleRhs_apply,
      scaleBound_apply]
    norm_num [b, c, l, u, r, d, x, y, zl, zu, τOpt]
  have hPrimalScaled :
      IsPrimalFeasTerminated τFeas (scaleMatrix r d A) (scaleRhs r b)
        (scaleBound d l) (scaleBound d u) x xl xu := by
    rw [isPrimalFeasTerminated_iff]
    have hResLe :
        vecInfNorm (stackPrimalTriple (primalEqRes (scaleMatrix r d A) (scaleRhs r b) x)
          (lowerBoundRes (scaleBound d l) x xl) (upperBoundRes (scaleBound d u) x xu)) ≤
          1 / 2500 := by
      rw [vecInfNorm_le_iff_of_nonneg (by norm_num)]
      rintro (i | (j | j))
      · fin_cases i
        simp only [stackPrimalTriple_inl, primalEqRes_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two, scaleMatrix_apply, scaleRhs_apply]; norm_num [A, b, r, d, x]
      · fin_cases j <;>
        · simp only [stackPrimalTriple_inr_inl, lowerBoundRes_apply, scaleBound_apply]
          norm_num [l, d, x, xl]
      · fin_cases j <;>
        · simp only [stackPrimalTriple_inr_inr, upperBoundRes_apply, scaleBound_apply]
          norm_num [u, d, x, xu]
    have hRhsGe := vecInfNorm_nonneg (stackPrimalTriple (scaleRhs r b)
      (scaleBound d l) (scaleBound d u))
    exact hResLe.trans (by dsimp only [τFeas]; linarith)
  have hDualScaled :
      IsDualFeasTerminated τFeas (scaleMatrix r d A) (scaleCost d c) y zl zu := by
    rw [isDualFeasTerminated_iff]
    have hResLe : vecInfNorm (dualRes (scaleMatrix r d A) (scaleCost d c) y zl zu) ≤ 1 / 100 := by
      rw [vecInfNorm_le_iff_of_nonneg (by norm_num)]; intro j; fin_cases j <;>
      · simp only [dualRes_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
          Matrix.transpose_apply, scaleMatrix_apply, scaleCost_apply]
        norm_num [A, c, r, d, y, zl, zu]
    have hcGe : (1 : ℝ) ≤ vecInfNorm (scaleCost d c) := by
      have h1 := abs_le_vecInfNorm (scaleCost d c) 1
      have hval : |scaleCost d c 1| = 1 := by simp only [scaleCost_apply]; norm_num [d, c]
      rwa [hval] at h1
    exact hResLe.trans (by dsimp only [τFeas]; linarith)
  have hNotPrimalUnscaled :
      ¬ IsPrimalFeasTerminated τFeas A b l u
        (unscalePrimal d x) (unscalePrimal d xl) (unscalePrimal d xu) := by
    rw [isPrimalFeasTerminated_iff]; intro hle
    have h0 := abs_le_vecInfNorm (stackPrimalTriple (primalEqRes A b (unscalePrimal d x))
      (lowerBoundRes l (unscalePrimal d x) (unscalePrimal d xl))
      (upperBoundRes u (unscalePrimal d x) (unscalePrimal d xu))) (Sum.inl 0)
    have hval : |stackPrimalTriple (primalEqRes A b (unscalePrimal d x))
        (lowerBoundRes l (unscalePrimal d x) (unscalePrimal d xl))
        (upperBoundRes u (unscalePrimal d x) (unscalePrimal d xu)) (Sum.inl 0)| = 1 / 25 := by
      simp only [stackPrimalTriple_inl, primalEqRes_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, unscalePrimal_apply]; norm_num [A, b, d, x]
    have hDataLe : vecInfNorm (stackPrimalTriple b l u) ≤ 2 := by
      rw [vecInfNorm_le_iff_of_nonneg (by norm_num)]; rintro (i | (j | j))
      · fin_cases i; norm_num [b]
      · fin_cases j <;> norm_num [l]
      · fin_cases j <;> norm_num [u]
    dsimp only [τFeas] at hle; linarith
  have hNotDualUnscaled :
      ¬ IsDualFeasTerminated τFeas A c
        (unscaleDualY r y) (unscaleDualZ d zl) (unscaleDualZ d zu) := by
    rw [isDualFeasTerminated_iff]; intro hle
    have h0 := abs_le_vecInfNorm
      (dualRes A c (unscaleDualY r y) (unscaleDualZ d zl) (unscaleDualZ d zu)) 0
    have hval :
        |dualRes A c (unscaleDualY r y) (unscaleDualZ d zl) (unscaleDualZ d zu) 0| = 1 := by
      simp only [dualRes_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
        Matrix.transpose_apply, unscaleDualY_apply, unscaleDualZ_apply]
      norm_num [A, c, r, d, y, zl, zu]
    have hcLe : vecInfNorm c ≤ 1 := by
      rw [vecInfNorm_le_iff_of_nonneg (by norm_num)]; intro j; fin_cases j <;> norm_num [c]
    dsimp only [τFeas] at hle; linarith
  refine ⟨A, b, c, l, u, r, d, τFeas, τOpt, x, xl, xu, y, zl, zu,
    fun i ↦ by fin_cases i; norm_num [r], fun j ↦ by fin_cases j <;> norm_num [d],
    by norm_num [τFeas], by norm_num [τOpt],
    fun j ↦ by fin_cases j <;> norm_num [xl], fun j ↦ by fin_cases j <;> norm_num [xu],
    fun j ↦ by fin_cases j <;> norm_num [zl], fun j ↦ by fin_cases j <;> norm_num [zu],
    ⟨hPrimalScaled, hDualScaled, hGapScaled⟩, hNotPrimalUnscaled, hNotDualUnscaled,
    fun hIpm ↦ hNotPrimalUnscaled hIpm.1,
    (isRelGapTerminated_unscale_iff τOpt r d b c l u x y zl zu).mpr hGapScaled⟩

/-- Non-degenerate `Fin 2 × Fin 3` coupled boxed linear program and primal–dual optimal solution
with distinct nontrivial positive row and column scalings `r = ![2, 5]` and `d = ![2, 4, 8]`,
simultaneously inhabiting `IsInternalPrimalOptimal`, `IsInternalDualOptimal`, and
`IsIpmTerminated` on both the scaled and unscaled formulations with common optimal value `12`. -/
theorem exists_fin2_fin3_scaled_optimal_benchmark :
    ∃ (A : Matrix (Fin 2) (Fin 3) ℝ) (b : Fin 2 → ℝ) (c l u : Fin 3 → ℝ)
      (r : Fin 2 → ℝ) (d : Fin 3 → ℝ)
      (xHat xlHat xuHat : Fin 3 → ℝ) (yHat : Fin 2 → ℝ) (zlHat zuHat : Fin 3 → ℝ),
      (∀ i, 0 < r i) ∧ r 0 ≠ r 1 ∧
      (∀ j, 0 < d j) ∧ d 0 ≠ d 1 ∧ d 1 ≠ d 2 ∧
      IsInternalPrimalOptimal (scaleMatrix r d A) (scaleRhs r b)
        (scaleCost d c) (scaleBound d l) (scaleBound d u) xHat xlHat xuHat ∧
      IsInternalDualOptimal (scaleMatrix r d A) (scaleRhs r b)
        (scaleCost d c) (scaleBound d l) (scaleBound d u) yHat zlHat zuHat ∧
      IsInternalPrimalOptimal A b c l u
        (unscalePrimal d xHat) (unscalePrimal d xlHat) (unscalePrimal d xuHat) ∧
      IsInternalDualOptimal A b c l u
        (unscaleDualY r yHat) (unscaleDualZ d zlHat) (unscaleDualZ d zuHat) ∧
      primalObj c (unscalePrimal d xHat) = 12 ∧
      dualObj b l u (unscaleDualY r yHat) (unscaleDualZ d zlHat) (unscaleDualZ d zuHat) = 12 ∧
      ∀ {τFeas τOpt : ℝ}, 0 ≤ τFeas → 0 ≤ τOpt →
        IsIpmTerminated τFeas τOpt (scaleMatrix r d A) (scaleRhs r b)
          (scaleCost d c) (scaleBound d l) (scaleBound d u)
          xHat xlHat xuHat yHat zlHat zuHat ∧
        IsIpmTerminated τFeas τOpt A b c l u
          (unscalePrimal d xHat) (unscalePrimal d xlHat) (unscalePrimal d xuHat)
          (unscaleDualY r yHat) (unscaleDualZ d zlHat) (unscaleDualZ d zuHat) := by
  let A : Matrix (Fin 2) (Fin 3) ℝ :=
    Matrix.of fun i j ↦
      if (i = 0 ∧ (j = 0 ∨ j = 1)) ∨ (i = 1 ∧ (j = 1 ∨ j = 2)) then (1 : ℝ) else 0
  let b : Fin 2 → ℝ := ![3, 4]; let c : Fin 3 → ℝ := ![1, 4, 2]
  let l : Fin 3 → ℝ := ![0, 1, 0]; let u : Fin 3 → ℝ := ![3, 3, 4]
  let r : Fin 2 → ℝ := ![2, 5]; let d : Fin 3 → ℝ := ![2, 4, 8]
  let x : Fin 3 → ℝ := ![2, 1, 3]; let xl : Fin 3 → ℝ := ![2, 0, 3]
  let xu : Fin 3 → ℝ := ![1, 2, 1]; let y : Fin 2 → ℝ := ![1, 2]
  let zl : Fin 3 → ℝ := ![0, 1, 0]; let zu : Fin 3 → ℝ := ![0, 0, 0]
  let xHat := scaleBound d x; let xlHat := scaleBound d xl; let xuHat := scaleBound d xu
  let yHat := unscaleDualY (fun i ↦ (r i)⁻¹) y
  let zlHat := scaleCost d zl; let zuHat := scaleCost d zu
  have hr : ∀ i, 0 < r i := fun i ↦ by fin_cases i <;> norm_num [r]
  have hd : ∀ j, 0 < d j := fun j ↦ by fin_cases j <;> norm_num [d]
  have hr_ne : ∀ i, r i ≠ 0 := fun i ↦ (hr i).ne'
  have hd_ne : ∀ j, d j ≠ 0 := fun j ↦ (hd j).ne'
  have hx := unscalePrimal_scaleBound hd_ne x; have hxl := unscalePrimal_scaleBound hd_ne xl
  have hxu := unscalePrimal_scaleBound hd_ne xu
  have hy := unscaleDualY_unscaleDualY_inv hr_ne y
  have hzl := unscaleDualZ_scaleCost hd_ne zl; have hzu := unscaleDualZ_scaleCost hd_ne zu
  have hpFeas : IsInternalPrimalFeasible A b l u x xl xu := by
    rw [isInternalPrimalFeasible_iff]
    refine ⟨?_, ?_, ?_, fun j ↦ by fin_cases j <;> norm_num [xl],
      fun j ↦ by fin_cases j <;> norm_num [xu]⟩
    · ext i; fin_cases i <;>
        (simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; norm_num [A, b, x])
    · ext j; fin_cases j <;> norm_num [x, xl, l]
    · ext j; fin_cases j <;> norm_num [x, xu, u]
  have hdFeas : IsInternalDualFeasible A c y zl zu := by
    rw [isInternalDualFeasible_iff]
    refine ⟨?_, fun j ↦ by fin_cases j <;> norm_num [zl],
      fun j ↦ by fin_cases j <;> norm_num [zu]⟩
    ext j; fin_cases j <;>
      (simp only [Pi.sub_apply, Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.transpose_apply]; norm_num [A, c, y, zl, zu])
  have hpVal : primalObj c x = 12 := by
    rw [primalObj_def]; simp only [dotProduct, Fin.sum_univ_three]; norm_num [c, x]
  have hdVal : dualObj b l u y zl zu = 12 := by
    rw [dualObj_def]; simp only [dotProduct, Fin.sum_univ_two, Fin.sum_univ_three]
    norm_num [b, l, u, y, zl, zu]
  have hOptUnscaled :=
    isInternalPrimalOptimal_and_dualOptimal_of_eq hpFeas hdFeas (hpVal.trans hdVal.symm)
  have hpOptUnscaled : IsInternalPrimalOptimal A b c l u
      (unscalePrimal d xHat) (unscalePrimal d xlHat) (unscalePrimal d xuHat) := by
    simpa only [xHat, xlHat, xuHat, hx, hxl, hxu] using hOptUnscaled.1
  have hdOptUnscaled : IsInternalDualOptimal A b c l u
      (unscaleDualY r yHat) (unscaleDualZ d zlHat) (unscaleDualZ d zuHat) := by
    simpa only [yHat, zlHat, zuHat, hy, hzl, hzu] using hOptUnscaled.2
  have hpOptScaled :=
    (isInternalPrimalOptimal_unscale_iff hr hd A b c l u xHat xlHat xuHat).mp hpOptUnscaled
  have hdOptScaled :=
    (isInternalDualOptimal_unscale_iff hr hd A b c l u yHat zlHat zuHat).mp hdOptUnscaled
  refine ⟨A, b, c, l, u, r, d, xHat, xlHat, xuHat, yHat, zlHat, zuHat,
    hr, by norm_num [r], hd, by norm_num [d], by norm_num [d],
    hpOptScaled, hdOptScaled, hpOptUnscaled, hdOptUnscaled,
    by simpa only [xHat, hx] using hpVal,
    by simpa only [yHat, zlHat, zuHat, hy, hzl, hzu] using hdVal, ?_⟩
  intro τFeas τOpt hτFeas hτOpt
  have hGap0Unscaled : IsRelGapTerminated τOpt b c l u (unscalePrimal d xHat)
      (unscaleDualY r yHat) (unscaleDualZ d zlHat) (unscaleDualZ d zuHat) := by
    rw [isRelGapTerminated_iff, hx, hy, hzl, hzu, hpVal, hdVal, sub_self, abs_zero]; positivity
  exact ⟨⟨hpOptScaled.feasible.isPrimalFeasTerminated hτFeas,
      hdOptScaled.feasible.isDualFeasTerminated hτFeas,
      (isRelGapTerminated_unscale_iff τOpt r d b c l u xHat yHat zlHat zuHat).mp hGap0Unscaled⟩,
    ⟨hpOptUnscaled.feasible.isPrimalFeasTerminated hτFeas,
      hdOptUnscaled.feasible.isDualFeasTerminated hτFeas, hGap0Unscaled⟩⟩

/-- Relative primal–dual gap ratio $|f_p - f_d| / (1 + |f_p + f_d| / 2)$ governing
`IsRelGapTerminated`. -/
@[nolint defsWithUnderscore] noncomputable def relGapRatio {m n : Type*} [Fintype m] [Fintype n]
    (b : m → ℝ) (c l u x : n → ℝ) (y : m → ℝ) (zl zu : n → ℝ) : ℝ :=
  |primalObj c x - dualObj b l u y zl zu| / (1 + |primalObj c x + dualObj b l u y zl zu| / 2)

lemma relGapRatio_def {m n : Type*} [Fintype m] [Fintype n]
    (b : m → ℝ) (c l u x : n → ℝ) (y : m → ℝ) (zl zu : n → ℝ) :
    relGapRatio b c l u x y zl zu =
      |primalObj c x - dualObj b l u y zl zu| /
        (1 + |primalObj c x + dualObj b l u y zl zu| / 2) := by rfl

/-- `IsRelGapTerminated` holds if and only if `relGapRatio ≤ τOpt`. -/
theorem isRelGapTerminated_iff_relGapRatio_le {m n : Type*} [Fintype m] [Fintype n]
    {τOpt : ℝ} {b : m → ℝ} {c l u x : n → ℝ} {y : m → ℝ} {zl zu : n → ℝ} :
    IsRelGapTerminated τOpt b c l u x y zl zu ↔ relGapRatio b c l u x y zl zu ≤ τOpt := by
  rw [isRelGapTerminated_iff, relGapRatio_def, div_le_iff₀ (by positivity)]

/-- Uniform objective (`α`) and primal (`β`) scaling multiplies the primal objective by `α * β`. -/
theorem primalObj_uniform_scale {n : Type*} [Fintype n] (α β : ℝ) (c x : n → ℝ) :
    primalObj (α • c) (β • x) = (α * β) * primalObj c x := by
  simp only [primalObj_smul_left, primalObj_smul_right]; ring

/-- Uniform dual (`α`) and RHS/bound (`β`) scaling multiplies the dual objective by `α * β`. -/
theorem dualObj_uniform_scale {m n : Type*} [Fintype m] [Fintype n]
    (α β : ℝ) (b : m → ℝ) (l u : n → ℝ) (y : m → ℝ) (zl zu : n → ℝ) :
    dualObj (β • b) (β • l) (β • u) (α • y) (α • zl) (α • zu) =
      (α * β) * dualObj b l u y zl zu := by
  simp only [dualObj_def, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring

/-- Uniform dual (`α`) and primal (`β`) scaling multiplies the boxed complementarity measure $\mu$
by `α * β`, demonstrating why $\mu$ depends on problem scaling. -/
theorem complementarity_uniform_scale {n : Type*} [Fintype n]
    (α β : ℝ) (xl xu zl zu : n → ℝ) :
    boxedComplementarityMu (β • xl) (β • xu) (α • zl) (α • zu) =
      (α * β) * boxedComplementarityMu xl xu zl zu := by
  simp only [boxedComplementarityMu_def, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring

/-- Exact transformation of `relGapRatio` under uniform objective (`α`) and RHS/bound (`β`)
scaling. -/
theorem relGapRatio_uniform_scale {m n : Type*} [Fintype m] [Fintype n]
    (α β : ℝ) (b : m → ℝ) (c l u x : n → ℝ) (y : m → ℝ) (zl zu : n → ℝ) :
    relGapRatio (β • b) (α • c) (β • l) (β • u) (β • x) (α • y) (α • zl) (α • zu) =
      (|α * β| * |primalObj c x - dualObj b l u y zl zu|) /
        (1 + |α * β| * |primalObj c x + dualObj b l u y zl zu| / 2) := by
  rw [relGapRatio_def, primalObj_uniform_scale, dualObj_uniform_scale, ← mul_sub, ← mul_add,
    abs_mul (α * β), abs_mul (α * β)]

/-- Uniform scale-independent upper bound on `relGapRatio`: whenever $f_p + f_d \ne 0$, the
relative primal–dual gap ratio under arbitrary uniform scaling `(α, β)` remains bounded by the
scaling-invariant pure relative gap $2 |f_p - f_d| / |f_p + f_d|$. -/
theorem relGapRatio_uniform_scale_le {m n : Type*} [Fintype m] [Fintype n]
    (α β : ℝ) (b : m → ℝ) (c l u x : n → ℝ) (y : m → ℝ) (zl zu : n → ℝ)
    (hsum : primalObj c x + dualObj b l u y zl zu ≠ 0) :
    relGapRatio (β • b) (α • c) (β • l) (β • u) (β • x) (α • y) (α • zl) (α • zu) ≤
      2 * |primalObj c x - dualObj b l u y zl zu| /
        |primalObj c x + dualObj b l u y zl zu| := by
  rw [relGapRatio_uniform_scale, div_le_div_iff₀ (by positivity) (abs_pos.mpr hsum)]
  have hId : (2 * |primalObj c x - dualObj b l u y zl zu|) *
      (1 + |α * β| * |primalObj c x + dualObj b l u y zl zu| / 2) =
      2 * |primalObj c x - dualObj b l u y zl zu| +
        (|α * β| * |primalObj c x - dualObj b l u y zl zu|) *
          |primalObj c x + dualObj b l u y zl zu| := by ring
  linarith [abs_nonneg (primalObj c x - dualObj b l u y zl zu)]

/-- For any optimality tolerance `0 < τOpt` and any threshold `M`, there exists a non-degenerate
`Fin 1 × Fin 2` boxed LP, a strictly interior primal–dual feasible point, and a positive uniform
objective scaling `0 < α` such that the scaled LP satisfies `IsIpmTerminated` (for every
`0 ≤ τFeas`, hence `IsRelGapTerminated τOpt`) while the scaled complementarity $\mu$ exceeds `M`. -/
theorem exists_uniform_scale_optTerminated_large_comp {τOpt : ℝ} (hτOpt : 0 < τOpt) (M : ℝ) :
    ∃ (A : Matrix (Fin 1) (Fin 2) ℝ) (b : Fin 1 → ℝ) (c l u x xl xu : Fin 2 → ℝ)
      (y : Fin 1 → ℝ) (zl zu : Fin 2 → ℝ) (α : ℝ),
      0 < α ∧ (∀ j, 0 < xl j) ∧ (∀ j, 0 < xu j) ∧ (∀ j, 0 < zl j) ∧ (∀ j, 0 < zu j) ∧
      IsInternalPrimalFeasible A b l u x xl xu ∧
      IsInternalDualFeasible A c y zl zu ∧
      IsInternalDualFeasible A (α • c) (α • y) (α • zl) (α • zu) ∧
      (∀ {τFeas : ℝ}, 0 ≤ τFeas →
        IsIpmTerminated τFeas τOpt A b (α • c) l u x xl xu (α • y) (α • zl) (α • zu)) ∧
      M < boxedComplementarityMu xl xu (α • zl) (α • zu) := by
  let ε : ℝ := min (1 / 4) (τOpt / 6)
  have hε : 0 < ε := lt_min (by norm_num) (by linarith)
  have hε1 : ε ≤ 1 / 4 := min_le_left _ _
  have hε2 : ε ≤ τOpt / 6 := min_le_right _ _
  let α : ℝ := (max M 0 + 1) / (3 / 2 * ε)
  have hα : 0 < α := div_pos (by linarith [le_max_right M 0]) (by linarith)
  let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  let b : Fin 1 → ℝ := fun _ ↦ 2; let c : Fin 2 → ℝ := fun _ ↦ 1
  let l : Fin 2 → ℝ := fun _ ↦ 0; let u : Fin 2 → ℝ := fun _ ↦ 2
  let x : Fin 2 → ℝ := fun _ ↦ 1; let xl : Fin 2 → ℝ := fun _ ↦ 1; let xu : Fin 2 → ℝ := fun _ ↦ 1
  let y : Fin 1 → ℝ := fun _ ↦ 1 - ε
  let zl : Fin 2 → ℝ := fun _ ↦ 2 * ε; let zu : Fin 2 → ℝ := fun _ ↦ ε
  have hpFeas : IsInternalPrimalFeasible A b l u x xl xu := isInternalPrimalFeasible_iff.mpr ⟨
    funext fun _ ↦ by simp [A, b, x, Matrix.mulVec, dotProduct],
    funext fun _ ↦ by simp [x, xl, l], funext fun _ ↦ by simp [x, xu, u]; norm_num,
    fun _ ↦ by norm_num [xl], fun _ ↦ by norm_num [xu]⟩
  have hdFeas : IsInternalDualFeasible A c y zl zu := isInternalDualFeasible_iff.mpr ⟨
    funext fun _ ↦ by simp [A, c, y, zl, zu, Matrix.mulVec, dotProduct]; ring,
    fun _ ↦ by dsimp [zl]; linarith, fun _ ↦ by dsimp [zu]; linarith⟩
  have hdFeasScaled : IsInternalDualFeasible A (α • c) (α • y) (α • zl) (α • zu) :=
    isInternalDualFeasible_iff.mpr ⟨by
        rw [Matrix.mulVec_smul, ← smul_add, ← smul_sub, (isInternalDualFeasible_iff.mp hdFeas).1],
      fun j ↦ mul_nonneg hα.le ((isInternalDualFeasible_iff.mp hdFeas).2.1 j),
      fun j ↦ mul_nonneg hα.le ((isInternalDualFeasible_iff.mp hdFeas).2.2 j)⟩
  have hpVal : primalObj c x = 2 := by simp [primalObj_def, dotProduct, c, x]
  have hdVal : dualObj b l u y zl zu = 2 - 6 * ε := by
    simp [dualObj_def, dotProduct, b, l, u, y, zl, zu]; ring
  have hGap : IsRelGapTerminated τOpt b (α • c) l u x (α • y) (α • zl) (α • zu) := by
    rw [isRelGapTerminated_iff_relGapRatio_le]
    have hle := relGapRatio_uniform_scale_le α 1 b c l u x y zl zu (by rw [hpVal, hdVal]; linarith)
    simp only [one_smul] at hle
    refine hle.trans ?_
    rw [hpVal, hdVal, abs_of_pos (by linarith : (0 : ℝ) < 2 - (2 - 6 * ε)),
      abs_of_pos (by linarith : (0 : ℝ) < 2 + (2 - 6 * ε)), div_le_iff₀ (by linarith)]
    have h2 : τOpt * 2 ≤ τOpt * (2 + (2 - 6 * ε)) :=
      mul_le_mul_of_nonneg_left (by linarith) hτOpt.le
    linarith
  have hComp : M < boxedComplementarityMu xl xu (α • zl) (α • zu) := by
    have hmu0 : boxedComplementarityMu xl xu zl zu = 3 / 2 * ε := by
      simp [boxedComplementarityMu_def, dotProduct, xl, xu, zl, zu]; ring
    have hmu := complementarity_uniform_scale α 1 xl xu zl zu
    simp only [one_smul, mul_one] at hmu
    rw [hmu, hmu0, div_mul_cancel₀ _ (by linarith)]; linarith [le_max_left M 0]
  exact ⟨A, b, c, l, u, x, xl, xu, y, zl, zu, α, hα,
    fun _ ↦ by norm_num [xl], fun _ ↦ by norm_num [xu],
    fun _ ↦ by dsimp [zl]; linarith, fun _ ↦ by dsimp [zu]; linarith,
    hpFeas, hdFeas, hdFeasScaled,
    fun hτFeas ↦ ⟨hpFeas.isPrimalFeasTerminated hτFeas,
      hdFeasScaled.isDualFeasTerminated hτFeas, hGap⟩, hComp⟩

end ResidualAndTermination

end Papers.arxiv_2508_04370
