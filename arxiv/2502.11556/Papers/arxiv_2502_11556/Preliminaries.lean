module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avinash Kumar, "Lyapunov-like Stability
   Inequality with an Asymmetric Matrix and Application to Suboptimal LQ Control Design",
   arXiv:2502.11556, https://arxiv.org/abs/2502.11556. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Riccati.ContinuousAlgebraic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

import PaperLib.Analysis.Matrix.RayleighBound
import PaperLib.Optimization.Control.Controllability.Hautus
import PaperLib.Optimization.Control.Riccati.ContinuousExistence
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Preliminaries for Asymmetric Lyapunov-Like Inequalities and Suboptimal LQR

This module formalizes the matrix-analytic, Lyapunov stability, and infinite-horizon
linear-quadratic regulation (LQR) foundations from Section 1 and Section 2 of Avinash Kumar,
*Lyapunov-like Stability Inequality with an Asymmetric Matrix and Application to Suboptimal LQ
Control Design* (`arXiv:2502.11556v7`), under standard Lean axioms:

1. **Block Schur complement, spectral positivity, and trace quadratic bounds**:
   - `Papers.arxiv_2502_11556.posDef_fromBlocks₂₂`: strict positive definiteness of a `2 × 2`
     block Hermitian matrix via the Schur complement of its positive-definite bottom-right block.
   - `Papers.arxiv_2502_11556.posDef_of_isSymm_of_neg_isHurwitzStable`,
     `Papers.arxiv_2502_11556.posDef_neg_of_isSymm_of_isHurwitzStable`,
     and `Papers.arxiv_2502_11556.isHurwitzStable_neg_of_posDef`: equivalence between Hurwitz
     stability and negative definiteness for real symmetric matrices.
   - `Papers.arxiv_2502_11556.dotProduct_mulVec_le_trace_mul`: Rayleigh-trace upper bound
     `x ⬝ᵥ (Z *ᵥ x) ≤ Z.trace * (x ⬝ᵥ x)` for real positive-semidefinite matrices `Z`.
2. **Symmetric part and quadratic-form definiteness**:
   - `Papers.arxiv_2502_11556.symmPart` and
     `Papers.arxiv_2502_11556.dotProduct_mulVec_symmPart`: the symmetric part
     `(1 / 2) • (M + Mᵀ)` preserves quadratic forms `z ⬝ᵥ (M *ᵥ z)`.
   - `Papers.arxiv_2502_11556.posDef_iff_symm_and_forall_pos` and
     `Papers.arxiv_2502_11556.neg_posDef_iff_symm_and_forall_neg`: characterizations of
     symmetric positive-definite and negative-definite real matrices via quadratic forms.
3. **Autonomous linear systems and the standard Lyapunov theorem**:
   - `Papers.arxiv_2502_11556.autonomousTrajectory`, trajectory differentiation, uniqueness, and
     asymptotic regulation under Hurwitz stability.
   - `Papers.arxiv_2502_11556.lyapunov_iff_isHurwitzStable`: `A` is Hurwitz stable if and only
     if there exists a positive-definite `P` with `-(Aᵀ * P + P * A)` positive definite.
4. **Controlled linear systems, infinite-horizon LQR, and suboptimal control**:
   - `Papers.arxiv_2502_11556.IsControlledTrajectory`,
     `Papers.arxiv_2502_11556.closedLoopTrajectory`, `Papers.arxiv_2502_11556.lqrStageCost`,
     `Papers.arxiv_2502_11556.lqrCost`, and `Papers.arxiv_2502_11556.closedLoopFeedback`.
   - `Papers.arxiv_2502_11556.ihlqr_optimal_of_isStabilizingCARE`: infinite-horizon LQR
     optimality of stabilizing CARE solutions.
   - `Papers.arxiv_2502_11556.IsGammaSuboptimalLQR` and
     `Papers.arxiv_2502_11556.gammaSuboptimalLQR_of_riccatiInequality`: sufficient Riccati
     inequality criterion for `γ`-suboptimal LQR design.

## Main declarations

- `Papers.arxiv_2502_11556.posDef_fromBlocks₂₂`
- `Papers.arxiv_2502_11556.posDef_of_isSymm_of_neg_isHurwitzStable`,
  `Papers.arxiv_2502_11556.posDef_neg_of_isSymm_of_isHurwitzStable`,
  `Papers.arxiv_2502_11556.isHurwitzStable_neg_of_posDef`,
  `Papers.arxiv_2502_11556.dotProduct_mulVec_le_trace_mul`
- `Papers.arxiv_2502_11556.symmPart`, `Papers.arxiv_2502_11556.symmPart_def`,
  `Papers.arxiv_2502_11556.symmPart_apply`, `Papers.arxiv_2502_11556.isSymm_symmPart`,
  `Papers.arxiv_2502_11556.dotProduct_mulVec_symmPart`,
  `Papers.arxiv_2502_11556.posDef_iff_symm_and_forall_pos`,
  `Papers.arxiv_2502_11556.neg_posDef_iff_symm_and_forall_neg`
- `Papers.arxiv_2502_11556.autonomousTrajectory`,
  `Papers.arxiv_2502_11556.autonomousTrajectory_def`,
  `Papers.arxiv_2502_11556.autonomousTrajectory_apply`,
  `Papers.arxiv_2502_11556.autonomousTrajectory_self`,
  `Papers.arxiv_2502_11556.hasDerivAt_autonomousTrajectory`,
  `Papers.arxiv_2502_11556.eq_autonomousTrajectory_of_hasDerivAt`,
  `Papers.arxiv_2502_11556.tendsto_autonomousTrajectory_atTop_zero_of_isHurwitzStable`,
  `Papers.arxiv_2502_11556.lyapunov_iff_isHurwitzStable`
- `Papers.arxiv_2502_11556.IsControlledTrajectory`,
  `Papers.arxiv_2502_11556.isControlledTrajectory_def`,
  `Papers.arxiv_2502_11556.isControlledTrajectory_iff`,
  `Papers.arxiv_2502_11556.closedLoopTrajectory`,
  `Papers.arxiv_2502_11556.closedLoopTrajectory_def`,
  `Papers.arxiv_2502_11556.closedLoopTrajectory_apply`,
  `Papers.arxiv_2502_11556.closedLoopTrajectory_self`,
  `Papers.arxiv_2502_11556.hasDerivAt_closedLoopTrajectory`,
  `Papers.arxiv_2502_11556.tendsto_closedLoopTrajectory_atTop_zero`,
  `Papers.arxiv_2502_11556.lqrStageCost`, `Papers.arxiv_2502_11556.lqrStageCost_def`,
  `Papers.arxiv_2502_11556.lqrStageCost_apply`, `Papers.arxiv_2502_11556.lqrStageCost_nonneg`,
  `Papers.arxiv_2502_11556.lqrCost`, `Papers.arxiv_2502_11556.lqrCost_def`,
  `Papers.arxiv_2502_11556.lqrCost_nonneg`, `Papers.arxiv_2502_11556.closedLoopFeedback`,
  `Papers.arxiv_2502_11556.closedLoopFeedback_def`,
  `Papers.arxiv_2502_11556.closedLoopFeedback_apply`,
  `Papers.arxiv_2502_11556.isControlledTrajectory_closedLoopFeedback`,
  `Papers.arxiv_2502_11556.ihlqr_optimal_of_isStabilizingCARE`,
  `Papers.arxiv_2502_11556.IsGammaSuboptimalLQR`,
  `Papers.arxiv_2502_11556.isGammaSuboptimalLQR_def`,
  `Papers.arxiv_2502_11556.isGammaSuboptimalLQR_iff`,
  `Papers.arxiv_2502_11556.gammaSuboptimalLQR_of_riccatiInequality`

## Source correspondence

Corresponds to `v5.tex`, Section 1 (Introduction) and Section 2 (Background and Problem
Formulation: Theorem 1, IHLQR 1, Problem 1, and Theorem 2).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Matrix Topology

namespace Papers.arxiv_2502_11556

/-! ### 1. Block Schur Complement, Spectral Positivity, and Trace Quadratic Bounds -/

section BlockSchurAndSpectral

/-- **Strict Schur complement criterion for `2 × 2` block matrices**: if `D` is positive
definite, then the Hermitian block matrix `fromBlocks A B Bᴴ D` is positive definite if and only
if the Schur complement `A - B * D⁻¹ * Bᴴ` is positive definite. -/
theorem posDef_fromBlocks₂₂ {m n K : Type*} [Finite m] [Fintype n] [DecidableEq n]
    [Field K] [PartialOrder K] [StarRing K] [IsOrderedRing K]
    {A : Matrix m m K} {B : Matrix m n K} {D : Matrix n n K}
    (hD : D.PosDef) :
    (Matrix.fromBlocks A B Bᴴ D).PosDef ↔ (A - B * D⁻¹ * Bᴴ).PosDef := by
  let _ := Fintype.ofFinite m
  let _ := hD.isUnit.invertible
  rw [Matrix.posDef_iff_dotProduct_mulVec, Matrix.posDef_iff_dotProduct_mulVec,
    Matrix.IsHermitian.fromBlocks₂₂ A B hD.1]
  refine and_congr_right fun _ ↦ ⟨fun h x hx ↦ ?_, fun h z hz ↦ ?_⟩
  · set y : n → K := -((D⁻¹ * Bᴴ) *ᵥ x)
    have hxy : Sum.elim x y ≠ 0 := fun h0 ↦
      hx (funext fun i ↦ by simpa using congrFun h0 (Sum.inl i))
    have hpos := h hxy
    have hschur := Matrix.schur_complement_eq₂₂ A B x y hD.1
    have hw : (D⁻¹ * Bᴴ) *ᵥ x + y = 0 := add_neg_cancel _
    rw [Matrix.dotProduct_mulVec, hschur, hw, star_zero, Matrix.zero_vecMul,
      zero_dotProduct, zero_add, ← Matrix.dotProduct_mulVec] at hpos
    exact hpos
  · rw [← Sum.elim_comp_inl_inr z] at hz ⊢
    set x : m → K := z ∘ Sum.inl
    set y : n → K := z ∘ Sum.inr
    set w : n → K := (D⁻¹ * Bᴴ) *ᵥ x + y
    rw [Matrix.dotProduct_mulVec, Matrix.schur_complement_eq₂₂ A B x y hD.1,
      ← Matrix.dotProduct_mulVec, ← Matrix.dotProduct_mulVec]
    change 0 < star w ⬝ᵥ (D *ᵥ w) + star x ⬝ᵥ ((A - B * D⁻¹ * Bᴴ) *ᵥ x)
    by_cases hx : x = 0
    · have hy : y ≠ 0 := by
        intro hy0
        apply hz
        ext (i | j) <;> simp [x, y, hx, hy0]
      have hw : w = y := by simp [w, hx]
      rw [hx, hw, Matrix.mulVec_zero, dotProduct_zero, add_zero]
      exact hD.dotProduct_mulVec_pos hy
    · exact add_pos_of_nonneg_of_pos (hD.posSemidef.dotProduct_mulVec_nonneg w) (h hx)

/-- If a real symmetric matrix `M` has `-M` Hurwitz stable, then `M` is positive definite. -/
theorem posDef_of_isSymm_of_neg_isHurwitzStable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsSymm) (hH : (-M).IsHurwitzStable) : M.PosDef := by
  have hHerm : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hM
  rw [hHerm.posDef_iff_eigenvalues_pos]
  intro i
  set v : ι → ℝ := ⇑(hHerm.eigenvectorBasis i)
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hnorm : ‖hHerm.eigenvectorBasis i‖ = 1 := hHerm.eigenvectorBasis.orthonormal.1 i
    have hzero : hHerm.eigenvectorBasis i = 0 := PiLp.ext fun j ↦ congrFun hv0 j
    rw [hzero, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hv_eig : M *ᵥ v = hHerm.eigenvalues i • v := hHerm.mulVec_eigenvectorBasis i
  set vℂ : ι → ℂ := fun j ↦ (v j : ℂ)
  have hvℂ_ne : vℂ ≠ 0 := by
    intro h0
    apply hv_ne
    ext j
    exact Complex.ofReal_eq_zero.mp (congrFun h0 j)
  have hvℂ_eig : ((-M).map (algebraMap ℝ ℂ)) *ᵥ vℂ =
      ((-hHerm.eigenvalues i : ℝ) : ℂ) • vℂ := by
    ext j
    have hj : ∑ x : ι, M j x * v x = hHerm.eigenvalues i * v j := by
      simpa [Matrix.mulVec, dotProduct] using congrFun hv_eig j
    have hj_neg : ∑ x : ι, -M j x * v x = -hHerm.eigenvalues i * v j := by
      simp_rw [neg_mul]
      rw [Finset.sum_neg_distrib, hj]
    simp only [Matrix.mulVec, dotProduct, Matrix.neg_apply, Matrix.map_apply,
      Complex.coe_algebraMap, Pi.smul_apply, smul_eq_mul, vℂ]
    exact_mod_cast hj_neg
  have hre := (Matrix.isHurwitzStable_iff_forall_eigenvector (-M)).mp hH
    ((-hHerm.eigenvalues i : ℝ) : ℂ) vℂ hvℂ_ne hvℂ_eig
  rw [Complex.ofReal_re, neg_lt_zero] at hre
  exact hre

/-- If a real symmetric matrix `A` is Hurwitz stable, then `-A` is positive definite. -/
theorem posDef_neg_of_isSymm_of_isHurwitzStable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) (hH : A.IsHurwitzStable) : (-A).PosDef :=
  posDef_of_isSymm_of_neg_isHurwitzStable hA.neg (by simpa using hH)

/-- If a real matrix `M` is positive definite, then `-M` is Hurwitz stable. -/
theorem isHurwitzStable_neg_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) : (-M).IsHurwitzStable := by
  refine Matrix.isHurwitzStable_of_posDef_lyapunov Matrix.PosDef.one ?_
  have hM_symm : Mᵀ = M := hM.isHermitian.isSymm.eq
  have heq : -((-M)ᵀ * (1 : Matrix ι ι ℝ) + (1 : Matrix ι ι ℝ) * (-M)) = (2 : ℝ) • M := by
    rw [Matrix.transpose_neg, hM_symm, Matrix.mul_one, Matrix.one_mul, ← neg_add, neg_neg,
      ← two_smul ℝ M]
  rw [heq]
  exact hM.smul (by norm_num)

/-- **Rayleigh-trace quadratic form upper bound**: for any real positive-semidefinite matrix `Z`
and vector `x`, `x ⬝ᵥ (Z *ᵥ x) ≤ Z.trace * (x ⬝ᵥ x)`. -/
theorem dotProduct_mulVec_le_trace_mul {ι : Type*} [Fintype ι]
    {Z : Matrix ι ι ℝ} (hZ : Z.PosSemidef) (x : ι → ℝ) :
    x ⬝ᵥ (Z *ᵥ x) ≤ Z.trace * (x ⬝ᵥ x) := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  let xE : EuclideanSpace ℝ ι := WithLp.toLp 2 x
  have hquad : ⟪xE, Z.toEuclideanLin xE⟫_ℝ = x ⬝ᵥ (Z *ᵥ x) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    rfl
  have hnorm : ‖xE‖ ^ 2 = x ⬝ᵥ x := by
    simpa [dotProduct, sq] using EuclideanSpace.real_norm_sq_eq xE
  have hray := hZ.isHermitian.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq xE
  have htr := hZ.eigenvalues₀_zero_le_trace
  have hmul : hZ.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ * ‖xE‖ ^ 2 ≤
      Z.trace * ‖xE‖ ^ 2 :=
    mul_le_mul_of_nonneg_right htr (sq_nonneg _)
  rw [← hquad, ← hnorm]
  exact hray.trans hmul

end BlockSchurAndSpectral

/-! ### 2. Symmetric Part and Quadratic-Form Definiteness -/

section SymmetricPart

/-- The symmetric part `(1 / 2) • (M + Mᵀ)` of a real square matrix `M`. -/
noncomputable def symmPart {ι : Type*} (M : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (1 / 2 : ℝ) • (M + Mᵀ)

/-- Definitional expansion of `symmPart`. -/
theorem symmPart_def {ι : Type*} (M : Matrix ι ι ℝ) :
    symmPart M = (1 / 2 : ℝ) • (M + Mᵀ) := rfl

/-- Entrywise evaluation of `symmPart`. -/
@[simp, grind =]
theorem symmPart_apply {ι : Type*} (M : Matrix ι ι ℝ) (i j : ι) :
    symmPart M i j = (1 / 2 : ℝ) * (M i j + M j i) := rfl

/-- The symmetric part `symmPart M` is symmetric. -/
theorem isSymm_symmPart {ι : Type*} (M : Matrix ι ι ℝ) : (symmPart M).IsSymm := by
  rw [symmPart_def, Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_add,
    Matrix.transpose_transpose, add_comm]

/-- A real matrix `M` and its symmetric part `symmPart M` induce the same quadratic form. -/
theorem dotProduct_mulVec_symmPart {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (z : ι → ℝ) :
    z ⬝ᵥ (M *ᵥ z) = z ⬝ᵥ (symmPart M *ᵥ z) := by
  have htr : z ⬝ᵥ (Mᵀ *ᵥ z) = z ⬝ᵥ (M *ᵥ z) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  rw [symmPart_def, Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add,
    htr, smul_eq_mul]
  ring

/-- A real square matrix `M` is positive definite if and only if it is symmetric and its
quadratic form `z ⬝ᵥ (M *ᵥ z)` is strictly positive for all nonzero vectors `z`. -/
theorem posDef_iff_symm_and_forall_pos {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} :
    M.PosDef ↔ M.IsSymm ∧ ∀ z : ι → ℝ, z ≠ 0 → 0 < z ⬝ᵥ (M *ᵥ z) := by
  rw [Matrix.posDef_iff_dotProduct_mulVec, Matrix.isHermitian_iff_isSymm]
  simp only [star_trivial]

/-- A real square matrix `-M` is positive definite if and only if `M` is symmetric and its
quadratic form `z ⬝ᵥ (M *ᵥ z)` is strictly negative for all nonzero vectors `z`. -/
theorem neg_posDef_iff_symm_and_forall_neg {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} :
    (-M).PosDef ↔ M.IsSymm ∧ ∀ z : ι → ℝ, z ≠ 0 → z ⬝ᵥ (M *ᵥ z) < 0 := by
  rw [posDef_iff_symm_and_forall_pos]
  simp only [Matrix.IsSymm, Matrix.transpose_neg, neg_inj, Matrix.neg_mulVec, dotProduct_neg,
    neg_pos]

end SymmetricPart

/-! ### 3. Autonomous LTI Trajectories and the Standard Lyapunov Theorem -/

section AutonomousLyapunov

/-- Solution trajectory `t ↦ exp ((t - t₀) • A) *ᵥ x₀` of the autonomous linear time-invariant
system `x'(t) = A *ᵥ x(t)` with initial state `x(t₀) = x₀`. -/
noncomputable def autonomousTrajectory {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (t₀ : ℝ) (x₀ : ι → ℝ) (t : ℝ) : ι → ℝ :=
  NormedSpace.exp ((t - t₀) • A) *ᵥ x₀

/-- Definitional expansion of `autonomousTrajectory`. -/
theorem autonomousTrajectory_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (t₀ : ℝ) (x₀ : ι → ℝ) (t : ℝ) :
    autonomousTrajectory A t₀ x₀ t = NormedSpace.exp ((t - t₀) • A) *ᵥ x₀ := rfl

/-- Coordinatewise evaluation of `autonomousTrajectory`. -/
@[simp, grind =]
theorem autonomousTrajectory_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (t₀ : ℝ) (x₀ : ι → ℝ) (t : ℝ) (i : ι) :
    autonomousTrajectory A t₀ x₀ t i = (NormedSpace.exp ((t - t₀) • A) *ᵥ x₀) i := rfl

/-- At the initial time `t₀`, `autonomousTrajectory A t₀ x₀ t₀` equals `x₀`. -/
@[simp]
theorem autonomousTrajectory_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (t₀ : ℝ) (x₀ : ι → ℝ) :
    autonomousTrajectory A t₀ x₀ t₀ = x₀ := by
  simp [autonomousTrajectory_def]

/-- `autonomousTrajectory A t₀ x₀` solves the autonomous linear ODE `x'(t) = A *ᵥ x(t)`
everywhere on `ℝ`. -/
theorem hasDerivAt_autonomousTrajectory {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (t₀ : ℝ) (x₀ : ι → ℝ) (t : ℝ) :
    HasDerivAt (autonomousTrajectory A t₀ x₀) (A *ᵥ autonomousTrajectory A t₀ x₀ t) t := by
  open scoped Matrix.Norms.L2Operator in
  let L : Matrix ι ι ℝ →L[ℝ] (ι → ℝ) :=
    { toFun := fun M ↦ M *ᵥ x₀
      map_add' := fun M N ↦ Matrix.add_mulVec M N x₀
      map_smul' := fun c M ↦ Matrix.smul_mulVec c M x₀
      cont := continuous_id.matrix_mulVec continuous_const }
  open scoped Matrix.Norms.L2Operator in
  have hsub : HasDerivAt (fun s : ℝ ↦ s - t₀) 1 t := (hasDerivAt_id t).sub_const t₀
  open scoped Matrix.Norms.L2Operator in
  have hexp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((s - t₀) • A))
      (A * NormedSpace.exp ((t - t₀) • A)) t := by
    let : NormedAlgebra ℚ (Matrix ι ι ℝ) := .restrictScalars ℚ ℝ _
    refine ((hasDerivAt_exp_smul_const' A (t - t₀)).scomp t hsub).congr_deriv ?_
    simp
  open scoped Matrix.Norms.L2Operator in
  have hcomp := L.hasFDerivAt.comp_hasDerivAt t hexp
  refine hcomp.congr_deriv ?_
  simp [L, autonomousTrajectory_def, Matrix.mulVec_mulVec]

/-- Uniqueness of solutions to the autonomous initial-value problem `x'(t) = A *ᵥ x(t)`,
`x(t₀) = x₀`. -/
theorem eq_autonomousTrajectory_of_hasDerivAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {t₀ : ℝ} {x₀ : ι → ℝ} {x : ℝ → ι → ℝ}
    (hx : ∀ t : ℝ, HasDerivAt x (A *ᵥ x t) t) (hx₀ : x t₀ = x₀) (t : ℝ) :
    x t = autonomousTrajectory A t₀ x₀ t := by
  open scoped Matrix.Norms.L2Operator in
  let mulCLM : Matrix ι ι ℝ →L[ℝ] ((ι → ℝ) →L[ℝ] (ι → ℝ)) :=
    { toFun := fun M ↦ LinearMap.toContinuousLinearMap M.mulVecLin
      map_add' := fun M N ↦ by ext v i; simp
      map_smul' := fun c M ↦ by ext v i; simp
      cont := continuous_clm_apply.mpr fun v ↦
        continuous_id.matrix_mulVec continuous_const }
  open scoped Matrix.Norms.L2Operator in
  let g : ℝ → ι → ℝ := fun s ↦ NormedSpace.exp ((t - s) • A) *ᵥ x s
  open scoped Matrix.Norms.L2Operator in
  have hg_deriv : ∀ s : ℝ, HasDerivAt g 0 s := fun s ↦ by
    let : NormedAlgebra ℚ (Matrix ι ι ℝ) := .restrictScalars ℚ ℝ _
    have hsub : HasDerivAt (fun r : ℝ ↦ t - r) (-1) s :=
      ((hasDerivAt_const s t).sub (hasDerivAt_id s)).congr_deriv (by ring)
    have hexp : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp ((t - r) • A))
        (-(NormedSpace.exp ((t - s) • A) * A)) s := by
      refine ((hasDerivAt_exp_smul_const A (t - s)).scomp s hsub).congr_deriv ?_
      simp
    have hmul := (mulCLM.hasFDerivAt.comp_hasDerivAt s hexp).clm_apply (hx s)
    refine hmul.congr_deriv ?_
    change (-(NormedSpace.exp ((t - s) • A) * A)) *ᵥ x s +
      NormedSpace.exp ((t - s) • A) *ᵥ (A *ᵥ x s) = 0
    rw [Matrix.neg_mulVec, Matrix.mulVec_mulVec, neg_add_cancel]
  have hg_const : g t = g t₀ :=
    is_const_of_deriv_eq_zero (fun s ↦ (hg_deriv s).differentiableAt)
      (fun s ↦ (hg_deriv s).deriv) t t₀
  have hgt : g t = x t := by simp [g]
  have hgt₀ : g t₀ = autonomousTrajectory A t₀ x₀ t := by
    simp [g, hx₀, autonomousTrajectory_def]
  rw [← hgt, hg_const, hgt₀]

/-- Every trajectory of a Hurwitz-stable autonomous system converges to `0` as `t → +∞`. -/
theorem tendsto_autonomousTrajectory_atTop_zero_of_isHurwitzStable
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsHurwitzStable) (t₀ : ℝ) (x₀ : ι → ℝ) :
    Filter.Tendsto (autonomousTrajectory A t₀ x₀) Filter.atTop (nhds 0) :=
  hA.tendsto_atTop_zero (hasDerivAt_autonomousTrajectory A t₀ x₀)

/-- **Standard Lyapunov stability theorem**: a real square matrix `A` is Hurwitz stable if and
only if there exists a positive-definite matrix `P` such that `-(Aᵀ * P + P * A)` is positive
definite. -/
theorem lyapunov_iff_isHurwitzStable {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) :
    A.IsHurwitzStable ↔ ∃ P : Matrix ι ι ℝ, P.PosDef ∧ (-(Aᵀ * P + P * A)).PosDef := by
  refine ⟨fun hA ↦ ?_, fun ⟨P, hP, hlyap⟩ ↦ Matrix.isHurwitzStable_of_posDef_lyapunov hP hlyap⟩
  have hAt : Aᵀ.IsHurwitzStable := hA.transpose
  have hctrl : Matrix.IsControllable Aᵀ (1 : Matrix ι ι ℝ) := by
    rw [Matrix.isControllable_iff_isObservable_transpose_field,
      Matrix.isObservable_iff_forall_eq_zero]
    intro v hv
    simpa using hv 0
  refine ⟨Matrix.infiniteControllabilityGramian Aᵀ (1 : Matrix ι ι ℝ),
    hAt.posDef_infiniteControllabilityGramian hctrl, ?_⟩
  have hlyap := hAt.mul_infiniteControllabilityGramian_add_mul_transpose (1 : Matrix ι ι ℝ)
  rw [Matrix.transpose_transpose, Matrix.transpose_one, Matrix.mul_one] at hlyap
  have hneg : -(Aᵀ * Matrix.infiniteControllabilityGramian Aᵀ (1 : Matrix ι ι ℝ) +
      Matrix.infiniteControllabilityGramian Aᵀ (1 : Matrix ι ι ℝ) * A) =
      (1 : Matrix ι ι ℝ) := by
    rw [hlyap, neg_neg]
  rw [hneg]
  exact Matrix.PosDef.one

end AutonomousLyapunov

/-! ### 4. Controlled LTI Systems, Infinite-Horizon LQR, and Suboptimal Control -/

section ControlledLQR

/-- Predicate asserting that `x` solves the controlled linear system `x'(t) = A *ᵥ x(t) + B *ᵥ u(t)`
with initial condition `x(t₀) = x₀`. -/
def IsControlledTrajectory {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (t₀ : ℝ) (x₀ : ι → ℝ)
    (x : ℝ → ι → ℝ) (u : ℝ → κ → ℝ) : Prop :=
  (∀ t : ℝ, HasDerivAt x (A *ᵥ x t + B *ᵥ u t) t) ∧ x t₀ = x₀

/-- Definitional expansion of `IsControlledTrajectory`. -/
theorem isControlledTrajectory_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (t₀ : ℝ) (x₀ : ι → ℝ)
    (x : ℝ → ι → ℝ) (u : ℝ → κ → ℝ) :
    IsControlledTrajectory A B t₀ x₀ x u =
      ((∀ t : ℝ, HasDerivAt x (A *ᵥ x t + B *ᵥ u t) t) ∧ x t₀ = x₀) := rfl

/-- Characterization of `IsControlledTrajectory`. -/
@[simp, grind =]
theorem isControlledTrajectory_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ} {t₀ : ℝ} {x₀ : ι → ℝ}
    {x : ℝ → ι → ℝ} {u : ℝ → κ → ℝ} :
    IsControlledTrajectory A B t₀ x₀ x u ↔
      (∀ t : ℝ, HasDerivAt x (A *ᵥ x t + B *ᵥ u t) t) ∧ x t₀ = x₀ := Iff.rfl

/-- Closed-loop trajectory `t ↦ exp ((t - t₀) • (A - B * R⁻¹ * Bᵀ * P)) *ᵥ x₀` generated by
state feedback `u(t) = -(R⁻¹ * Bᵀ * P) *ᵥ x(t)` starting from `x(t₀) = x₀`. -/
noncomputable def closedLoopTrajectory {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (R : Matrix κ κ ℝ) (P : Matrix ι ι ℝ) (t₀ : ℝ) (x₀ : ι → ℝ) (t : ℝ) : ι → ℝ :=
  NormedSpace.exp ((t - t₀) • (A - B * R⁻¹ * Bᵀ * P)) *ᵥ x₀

/-- Definitional expansion of `closedLoopTrajectory`. -/
theorem closedLoopTrajectory_def {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (R : Matrix κ κ ℝ) (P : Matrix ι ι ℝ) (t₀ : ℝ) (x₀ : ι → ℝ) (t : ℝ) :
    closedLoopTrajectory A B R P t₀ x₀ t =
      NormedSpace.exp ((t - t₀) • (A - B * R⁻¹ * Bᵀ * P)) *ᵥ x₀ := rfl

/-- Coordinatewise evaluation of `closedLoopTrajectory`. -/
@[simp, grind =]
theorem closedLoopTrajectory_apply {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (R : Matrix κ κ ℝ) (P : Matrix ι ι ℝ) (t₀ : ℝ) (x₀ : ι → ℝ) (t : ℝ) (i : ι) :
    closedLoopTrajectory A B R P t₀ x₀ t i =
      (NormedSpace.exp ((t - t₀) • (A - B * R⁻¹ * Bᵀ * P)) *ᵥ x₀) i := rfl

/-- At the initial time `t₀`, `closedLoopTrajectory A B R P t₀ x₀ t₀` equals `x₀`. -/
@[simp]
theorem closedLoopTrajectory_self {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (R : Matrix κ κ ℝ) (P : Matrix ι ι ℝ) (t₀ : ℝ) (x₀ : ι → ℝ) :
    closedLoopTrajectory A B R P t₀ x₀ t₀ = x₀ :=
  autonomousTrajectory_self (A - B * R⁻¹ * Bᵀ * P) t₀ x₀

/-- `closedLoopTrajectory A B R P t₀ x₀` differentiates everywhere to
`(A - B * R⁻¹ * Bᵀ * P) *ᵥ closedLoopTrajectory A B R P t₀ x₀ t`. -/
theorem hasDerivAt_closedLoopTrajectory {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (R : Matrix κ κ ℝ) (P : Matrix ι ι ℝ) (t₀ : ℝ) (x₀ : ι → ℝ) (t : ℝ) :
    HasDerivAt (closedLoopTrajectory A B R P t₀ x₀)
      ((A - B * R⁻¹ * Bᵀ * P) *ᵥ closedLoopTrajectory A B R P t₀ x₀ t) t :=
  hasDerivAt_autonomousTrajectory (A - B * R⁻¹ * Bᵀ * P) t₀ x₀ t

/-- If the closed-loop drift matrix `A - B * R⁻¹ * Bᵀ * P` is Hurwitz stable, then
`closedLoopTrajectory A B R P t₀ x₀ t` converges to `0` as `t → +∞`. -/
theorem tendsto_closedLoopTrajectory_atTop_zero {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ}
    {R : Matrix κ κ ℝ} {P : Matrix ι ι ℝ}
    (hAcl : (A - B * R⁻¹ * Bᵀ * P).IsHurwitzStable) (t₀ : ℝ) (x₀ : ι → ℝ) :
    Filter.Tendsto (closedLoopTrajectory A B R P t₀ x₀) Filter.atTop (nhds 0) :=
  tendsto_autonomousTrajectory_atTop_zero_of_isHurwitzStable hAcl t₀ x₀

/-- Instantaneous LQR quadratic stage cost `x ⬝ᵥ (Q *ᵥ x) + u ⬝ᵥ (R *ᵥ u)`. -/
def lqrStageCost {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Q : Matrix ι ι ℝ) (R : Matrix κ κ ℝ) (x : ι → ℝ) (u : κ → ℝ) : ℝ :=
  x ⬝ᵥ (Q *ᵥ x) + u ⬝ᵥ (R *ᵥ u)

/-- Definitional expansion of `lqrStageCost`. -/
theorem lqrStageCost_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Q : Matrix ι ι ℝ) (R : Matrix κ κ ℝ) (x : ι → ℝ) (u : κ → ℝ) :
    lqrStageCost Q R x u = x ⬝ᵥ (Q *ᵥ x) + u ⬝ᵥ (R *ᵥ u) := rfl

/-- Evaluation of `lqrStageCost`. -/
@[simp, grind =]
theorem lqrStageCost_apply {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Q : Matrix ι ι ℝ) (R : Matrix κ κ ℝ) (x : ι → ℝ) (u : κ → ℝ) :
    lqrStageCost Q R x u = x ⬝ᵥ (Q *ᵥ x) + u ⬝ᵥ (R *ᵥ u) := rfl

/-- Nonnegativity of `lqrStageCost` when `Q` and `R` are positive semidefinite. -/
theorem lqrStageCost_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ]
    {Q : Matrix ι ι ℝ} {R : Matrix κ κ ℝ} (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    (x : ι → ℝ) (u : κ → ℝ) :
    0 ≤ lqrStageCost Q R x u :=
  add_nonneg (by simpa only [star_trivial] using hQ.dotProduct_mulVec_nonneg x)
    (by simpa only [star_trivial] using hR.dotProduct_mulVec_nonneg u)

/-- Infinite-horizon LQR quadratic cost functional
`∫ t in Set.Ici t₀, lqrStageCost Q R (x t) (u t)`. -/
noncomputable def lqrCost {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Q : Matrix ι ι ℝ) (R : Matrix κ κ ℝ) (x : ℝ → ι → ℝ) (u : ℝ → κ → ℝ) (t₀ : ℝ) : ℝ :=
  ∫ t in Set.Ici t₀, lqrStageCost Q R (x t) (u t)

/-- Definitional expansion of `lqrCost`. -/
theorem lqrCost_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Q : Matrix ι ι ℝ) (R : Matrix κ κ ℝ) (x : ℝ → ι → ℝ) (u : ℝ → κ → ℝ) (t₀ : ℝ) :
    lqrCost Q R x u t₀ = ∫ t in Set.Ici t₀, lqrStageCost Q R (x t) (u t) := rfl

/-- Nonnegativity of `lqrCost` when `Q` and `R` are positive semidefinite. -/
theorem lqrCost_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ]
    {Q : Matrix ι ι ℝ} {R : Matrix κ κ ℝ} (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    (x : ℝ → ι → ℝ) (u : ℝ → κ → ℝ) (t₀ : ℝ) :
    0 ≤ lqrCost Q R x u t₀ :=
  MeasureTheory.integral_nonneg fun t ↦ lqrStageCost_nonneg hQ hR (x t) (u t)

/-- Linear state-feedback control law `x ↦ -(R⁻¹ * Bᵀ * P) *ᵥ x`. -/
noncomputable def closedLoopFeedback {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (B : Matrix ι κ ℝ) (R : Matrix κ κ ℝ) (P : Matrix ι ι ℝ) (x : ι → ℝ) : κ → ℝ :=
  -(R⁻¹ * Bᵀ * P) *ᵥ x

/-- Definitional expansion of `closedLoopFeedback`. -/
theorem closedLoopFeedback_def {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (B : Matrix ι κ ℝ) (R : Matrix κ κ ℝ) (P : Matrix ι ι ℝ) (x : ι → ℝ) :
    closedLoopFeedback B R P x = -(R⁻¹ * Bᵀ * P) *ᵥ x := rfl

/-- Coordinatewise evaluation of `closedLoopFeedback`. -/
@[simp, grind =]
theorem closedLoopFeedback_apply {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (B : Matrix ι κ ℝ) (R : Matrix κ κ ℝ) (P : Matrix ι ι ℝ) (x : ι → ℝ) (j : κ) :
    closedLoopFeedback B R P x j = (-(R⁻¹ * Bᵀ * P) *ᵥ x) j := rfl

/-- `closedLoopTrajectory` solves the controlled linear system under `closedLoopFeedback`. -/
theorem isControlledTrajectory_closedLoopFeedback {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (R : Matrix κ κ ℝ) (P : Matrix ι ι ℝ) (t₀ : ℝ) (x₀ : ι → ℝ) :
    IsControlledTrajectory A B t₀ x₀ (closedLoopTrajectory A B R P t₀ x₀)
      (fun t ↦ closedLoopFeedback B R P (closedLoopTrajectory A B R P t₀ x₀ t)) := by
  rw [isControlledTrajectory_iff]
  refine ⟨fun t ↦ ?_, closedLoopTrajectory_self A B R P t₀ x₀⟩
  refine (hasDerivAt_closedLoopTrajectory A B R P t₀ x₀ t).congr_deriv ?_
  rw [closedLoopFeedback_def, Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
    Matrix.sub_mulVec, sub_eq_add_neg]
  simp only [Matrix.mul_assoc]

private lemma closedLoop_stageCost_integrableOn_and_cost_add_residual {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ} {Q : Matrix ι ι ℝ} {R : Matrix κ κ ℝ}
    {P : Matrix ι ι ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef) (hPsymm : P.IsSymm)
    (hres : (-(Matrix.careResidual A B R⁻¹ Q P)).PosSemidef)
    (hAcl : (A - B * R⁻¹ * Bᵀ * P).IsHurwitzStable) (t₀ : ℝ) (x₀ : ι → ℝ) :
    let xStar := closedLoopTrajectory A B R P t₀ x₀
    let uStar := fun t ↦ closedLoopFeedback B R P (xStar t)
    let W := -(Matrix.careResidual A B R⁻¹ Q P)
    IntegrableOn (fun t ↦ lqrStageCost Q R (xStar t) (uStar t)) (Set.Ici t₀) ∧
      IntegrableOn (fun t ↦ xStar t ⬝ᵥ (W *ᵥ xStar t)) (Set.Ici t₀) ∧
      lqrCost Q R xStar uStar t₀ +
        (∫ t in Set.Ici t₀, xStar t ⬝ᵥ (W *ᵥ xStar t)) = x₀ ⬝ᵥ (P *ᵥ x₀) := by
  intro xStar uStar W
  let L : ℝ → ℝ := fun t ↦ lqrStageCost Q R (xStar t) (uStar t)
  let QW : ℝ → ℝ := fun t ↦ xStar t ⬝ᵥ (W *ᵥ xStar t)
  let S : ℝ → ℝ := fun t ↦ L t + QW t
  let g : ℝ → ℝ := fun t ↦ xStar t ⬝ᵥ (P *ᵥ xStar t)
  have hxCtrl : ∀ t : ℝ, HasDerivAt xStar (A *ᵥ xStar t + B *ᵥ uStar t) t :=
    (isControlledTrajectory_closedLoopFeedback A B R P t₀ x₀).1
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (-(S t)) t := fun t ↦ by
    have hd := Matrix.hasDerivAt_quadForm_of_hasDerivAt_trajectory A B Q hPsymm hR (hxCtrl t)
    refine hd.congr_deriv ?_
    have hfb : uStar t + Matrix.careGain B R P *ᵥ xStar t = 0 := by
      dsimp only [uStar]
      rw [closedLoopFeedback_def, Matrix.careGain_def, Matrix.neg_mulVec, neg_add_cancel]
    have hres_eq : Matrix.careResidual A B R⁻¹ Q P = -W := (neg_neg _).symm
    rw [hfb, Matrix.mulVec_zero, dotProduct_zero, add_zero, hres_eq, Matrix.neg_mulVec,
      dotProduct_neg]
    dsimp only [S, L, QW, lqrStageCost_def]
    ring
  have hL_nonneg : ∀ t : ℝ, 0 ≤ L t := fun t ↦
    lqrStageCost_nonneg hQ hR.posSemidef (xStar t) (uStar t)
  have hQW_nonneg : ∀ t : ℝ, 0 ≤ QW t := fun t ↦ by
    simpa only [star_trivial] using hres.dotProduct_mulVec_nonneg (xStar t)
  have hS_nonneg : ∀ t : ℝ, 0 ≤ S t := fun t ↦ add_nonneg (hL_nonneg t) (hQW_nonneg t)
  have hnegS_nonpos : ∀ t : ℝ, -(S t) ≤ 0 := fun t ↦ neg_nonpos.mpr (hS_nonneg t)
  have hxStar_lim : Filter.Tendsto xStar Filter.atTop (nhds 0) :=
    tendsto_closedLoopTrajectory_atTop_zero hAcl t₀ x₀
  have hg_cont_map : Continuous fun v : ι → ℝ ↦ v ⬝ᵥ (P *ᵥ v) :=
    continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
  have hg_lim : Filter.Tendsto g Filter.atTop (nhds 0) := by
    simpa only [g, Function.comp_def, Matrix.mulVec_zero, dotProduct_zero] using
      (hg_cont_map.tendsto 0).comp hxStar_lim
  have hnegS_int : IntegrableOn (fun t ↦ -(S t)) (Set.Ioi t₀) :=
    MeasureTheory.integrableOn_Ioi_deriv_of_nonpos' (fun t _ ↦ hg_deriv t)
      (fun t _ ↦ hnegS_nonpos t) hg_lim
  have hS_int_Ioi : IntegrableOn S (Set.Ioi t₀) := by
    simpa using hnegS_int.neg
  have hint_neg : ∫ t in Set.Ioi t₀, -(S t) = 0 - g t₀ :=
    MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonpos' (fun t _ ↦ hg_deriv t)
      (fun t _ ↦ hnegS_nonpos t) hg_lim
  have hg0 : g t₀ = x₀ ⬝ᵥ (P *ᵥ x₀) := by
    simp [g, xStar]
  have hS_eq_Ioi : ∫ t in Set.Ioi t₀, S t = x₀ ⬝ᵥ (P *ᵥ x₀) := by
    rw [MeasureTheory.integral_neg, hg0, zero_sub] at hint_neg
    exact neg_inj.mp hint_neg
  have hxStar_cont : Continuous xStar :=
    continuous_iff_continuousAt.mpr fun t ↦
      (hasDerivAt_closedLoopTrajectory A B R P t₀ x₀ t).continuousAt
  have huStar_cont : Continuous uStar := continuous_const.matrix_mulVec hxStar_cont
  have hL_cont : Continuous L :=
    (hxStar_cont.dotProduct (continuous_const.matrix_mulVec hxStar_cont)).add
      (huStar_cont.dotProduct (continuous_const.matrix_mulVec huStar_cont))
  have hQW_cont : Continuous QW :=
    hxStar_cont.dotProduct (continuous_const.matrix_mulVec hxStar_cont)
  have hL_int_Ioi : IntegrableOn L (Set.Ioi t₀) :=
    hS_int_Ioi.mono' hL_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦ by
      rw [Real.norm_of_nonneg (hL_nonneg t)]
      exact le_add_of_nonneg_right (hQW_nonneg t))
  have hQW_int_Ioi : IntegrableOn QW (Set.Ioi t₀) :=
    hS_int_Ioi.mono' hQW_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦ by
      rw [Real.norm_of_nonneg (hQW_nonneg t)]
      exact le_add_of_nonneg_left (hL_nonneg t))
  refine ⟨(integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr hL_int_Ioi,
    (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr hQW_int_Ioi, ?_⟩
  rw [lqrCost_def, MeasureTheory.integral_Ici_eq_integral_Ioi,
    MeasureTheory.integral_Ici_eq_integral_Ioi]
  change (∫ t in Set.Ioi t₀, L t) + (∫ t in Set.Ioi t₀, QW t) = x₀ ⬝ᵥ (P *ᵥ x₀)
  rw [← MeasureTheory.integral_add hL_int_Ioi hQW_int_Ioi]
  exact hS_eq_Ioi

/-- **Infinite-horizon LQR optimality of stabilizing CARE solutions**: if `Q` is positive
semidefinite, `R` is positive definite, and `P` is a stabilizing CARE solution for `(A, B, R, Q)`,
then the closed-loop trajectory and feedback control regulate the state to `0` with finite cost
`x₀ ⬝ᵥ (P *ᵥ x₀)`, and every regulating trajectory `(x, u)` with integrable stage cost has cost at
least `x₀ ⬝ᵥ (P *ᵥ x₀)`. -/
theorem ihlqr_optimal_of_isStabilizingCARE {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ}
    {Q : Matrix ι ι ℝ} {R : Matrix κ κ ℝ} {P : Matrix ι ι ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hP : Matrix.IsStabilizingCARE A B R Q P)
    (t₀ : ℝ) (x₀ : ι → ℝ) :
    IsControlledTrajectory A B t₀ x₀ (closedLoopTrajectory A B R P t₀ x₀)
        (fun t ↦ closedLoopFeedback B R P (closedLoopTrajectory A B R P t₀ x₀ t)) ∧
      Filter.Tendsto (closedLoopTrajectory A B R P t₀ x₀) Filter.atTop (nhds 0) ∧
      IntegrableOn
        (fun t ↦ lqrStageCost Q R (closedLoopTrajectory A B R P t₀ x₀ t)
          (closedLoopFeedback B R P (closedLoopTrajectory A B R P t₀ x₀ t)))
        (Set.Ici t₀) ∧
      lqrCost Q R (closedLoopTrajectory A B R P t₀ x₀)
        (fun t ↦ closedLoopFeedback B R P (closedLoopTrajectory A B R P t₀ x₀ t)) t₀ =
        x₀ ⬝ᵥ (P *ᵥ x₀) ∧
      ∀ (x : ℝ → ι → ℝ) (u : ℝ → κ → ℝ),
        IsControlledTrajectory A B t₀ x₀ x u →
        Filter.Tendsto x Filter.atTop (nhds 0) →
        IntegrableOn (fun t ↦ lqrStageCost Q R (x t) (u t)) (Set.Ici t₀) →
        x₀ ⬝ᵥ (P *ᵥ x₀) ≤ lqrCost Q R x u t₀ := by
  have hcl_eq : A - B * R⁻¹ * Bᵀ * P = Matrix.careClosedLoop A B R P := by
    rw [Matrix.careClosedLoop_def, Matrix.careGain_def]
    simp only [Matrix.mul_assoc]
  have hAcl : (A - B * R⁻¹ * Bᵀ * P).IsHurwitzStable := by
    rw [hcl_eq]
    exact hP.2
  have hres0 : -(Matrix.careResidual A B R⁻¹ Q P) = 0 := by
    rw [hP.1.2, neg_zero]
  have hres_psd : (-(Matrix.careResidual A B R⁻¹ Q P)).PosSemidef := by
    rw [hres0]
    exact Matrix.PosSemidef.zero
  obtain ⟨hint_star, _, hcost_add⟩ :=
    closedLoop_stageCost_integrableOn_and_cost_add_residual hQ hR hP.1.1 hres_psd hAcl t₀ x₀
  have hcost_star : lqrCost Q R (closedLoopTrajectory A B R P t₀ x₀)
      (fun t ↦ closedLoopFeedback B R P (closedLoopTrajectory A B R P t₀ x₀ t)) t₀ =
      x₀ ⬝ᵥ (P *ᵥ x₀) := by
    simpa [hres0] using hcost_add
  refine ⟨isControlledTrajectory_closedLoopFeedback A B R P t₀ x₀,
    tendsto_closedLoopTrajectory_atTop_zero hAcl t₀ x₀, hint_star, hcost_star,
    fun x u hx hx_lim hint ↦ ?_⟩
  let g : ℝ → ℝ := fun t ↦ -(x t ⬝ᵥ (P *ᵥ x t))
  let φ : ℝ → ℝ := fun t ↦ lqrStageCost Q R (x t) (u t)
  let g' : ℝ → ℝ := fun t ↦
    φ t - (u t + Matrix.careGain B R P *ᵥ x t) ⬝ᵥ (R *ᵥ (u t + Matrix.careGain B R P *ᵥ x t))
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t ↦ by
    have hd := (Matrix.hasDerivAt_quadForm_of_hasDerivAt_trajectory A B Q hP.1.1 hR (hx.1 t)).neg
    refine hd.congr_deriv ?_
    rw [hP.1.2, Matrix.zero_mulVec, dotProduct_zero, zero_sub]
    dsimp only [g', φ, lqrStageCost_def]
    ring
  have hg_cont : Continuous g :=
    continuous_iff_continuousAt.mpr fun t ↦ (hg_deriv t).continuousAt
  have hle_T : ∀ T : ℝ, t₀ ≤ T →
      x₀ ⬝ᵥ (P *ᵥ x₀) - x T ⬝ᵥ (P *ᵥ x T) ≤ ∫ t in t₀..T, φ t := fun T ht₀T ↦ by
    have hφ_int : IntegrableOn φ (Set.Icc t₀ T) :=
      (integrableOn_Icc_iff_integrableOn_Ioc (by finiteness)).mpr
        (hint.mono_set fun _ h ↦ h.1.le)
    have hφg : ∀ t ∈ Set.Ioo t₀ T, g' t ≤ φ t := fun t _ ↦
      sub_le_self _ (by simpa only [star_trivial] using hR.posSemidef.dotProduct_mulVec_nonneg _)
    have hsub := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le ht₀T
      hg_cont.continuousOn (fun t _ ↦ (hg_deriv t).hasDerivWithinAt) hφ_int hφg
    have hsub_eq : g T - g t₀ = x₀ ⬝ᵥ (P *ᵥ x₀) - x T ⬝ᵥ (P *ᵥ x T) := by
      dsimp only [g]
      rw [hx.2]
      ring
    rwa [hsub_eq] at hsub
  have hquad_cont : Continuous fun v : ι → ℝ ↦ v ⬝ᵥ (P *ᵥ v) :=
    continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
  have hquad_lim : Filter.Tendsto (fun T : ℝ ↦ x T ⬝ᵥ (P *ᵥ x T)) Filter.atTop (nhds 0) := by
    simpa only [Function.comp_def, Matrix.mulVec_zero, dotProduct_zero] using
      (hquad_cont.tendsto 0).comp hx_lim
  have hlhs_lim :
      Filter.Tendsto (fun T : ℝ ↦ x₀ ⬝ᵥ (P *ᵥ x₀) - x T ⬝ᵥ (P *ᵥ x T))
        Filter.atTop (nhds (x₀ ⬝ᵥ (P *ᵥ x₀))) := by
    simpa using tendsto_const_nhds.sub hquad_lim
  have hrhs_lim :
      Filter.Tendsto (fun T : ℝ ↦ ∫ t in t₀..T, φ t)
        Filter.atTop (nhds (lqrCost Q R x u t₀)) := by
    rw [lqrCost_def, MeasureTheory.integral_Ici_eq_integral_Ioi]
    exact MeasureTheory.intervalIntegral_tendsto_integral_Ioi t₀
      ((integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mp hint) Filter.tendsto_id
  exact le_of_tendsto_of_tendsto hlhs_lim hrhs_lim ((eventually_ge_atTop t₀).mono hle_T)

/-- Predicate stating that the linear state-feedback control law `u(t) = -(R⁻¹ * Bᵀ * P) *ᵥ x(t)`
is `γ`-suboptimal for `(A, B, Q, R)` from initial condition `x(t₀) = x₀`: `γ > 0`, the closed-loop
state converges to `0`, the stage cost is integrable on `[t₀, ∞)`, and the infinite-horizon cost
is strictly less than `γ`. -/
def IsGammaSuboptimalLQR {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (Q : Matrix ι ι ℝ) (R : Matrix κ κ ℝ) (t₀ : ℝ) (x₀ : ι → ℝ)
    (P : Matrix ι ι ℝ) (γ : ℝ) : Prop :=
  (0 < γ) ∧
    Filter.Tendsto (closedLoopTrajectory A B R P t₀ x₀) Filter.atTop (nhds 0) ∧
    IntegrableOn
      (fun t ↦ lqrStageCost Q R (closedLoopTrajectory A B R P t₀ x₀ t)
        (closedLoopFeedback B R P (closedLoopTrajectory A B R P t₀ x₀ t)))
      (Set.Ici t₀) ∧
    lqrCost Q R (closedLoopTrajectory A B R P t₀ x₀)
      (fun t ↦ closedLoopFeedback B R P (closedLoopTrajectory A B R P t₀ x₀ t)) t₀ < γ

/-- Definitional expansion of `IsGammaSuboptimalLQR`. -/
theorem isGammaSuboptimalLQR_def {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (Q : Matrix ι ι ℝ) (R : Matrix κ κ ℝ) (t₀ : ℝ) (x₀ : ι → ℝ)
    (P : Matrix ι ι ℝ) (γ : ℝ) :
    IsGammaSuboptimalLQR A B Q R t₀ x₀ P γ =
      ((0 < γ) ∧
        Filter.Tendsto (closedLoopTrajectory A B R P t₀ x₀) Filter.atTop (nhds 0) ∧
        IntegrableOn
          (fun t ↦ lqrStageCost Q R (closedLoopTrajectory A B R P t₀ x₀ t)
            (closedLoopFeedback B R P (closedLoopTrajectory A B R P t₀ x₀ t)))
          (Set.Ici t₀) ∧
        lqrCost Q R (closedLoopTrajectory A B R P t₀ x₀)
          (fun t ↦ closedLoopFeedback B R P (closedLoopTrajectory A B R P t₀ x₀ t)) t₀ < γ) :=
  rfl

/-- Characterization of `IsGammaSuboptimalLQR`. -/
@[simp, grind =]
theorem isGammaSuboptimalLQR_iff {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ}
    {Q : Matrix ι ι ℝ} {R : Matrix κ κ ℝ} {t₀ : ℝ} {x₀ : ι → ℝ}
    {P : Matrix ι ι ℝ} {γ : ℝ} :
    IsGammaSuboptimalLQR A B Q R t₀ x₀ P γ ↔
      (0 < γ) ∧
        Filter.Tendsto (closedLoopTrajectory A B R P t₀ x₀) Filter.atTop (nhds 0) ∧
        IntegrableOn
          (fun t ↦ lqrStageCost Q R (closedLoopTrajectory A B R P t₀ x₀ t)
            (closedLoopFeedback B R P (closedLoopTrajectory A B R P t₀ x₀ t)))
          (Set.Ici t₀) ∧
        lqrCost Q R (closedLoopTrajectory A B R P t₀ x₀)
          (fun t ↦ closedLoopFeedback B R P (closedLoopTrajectory A B R P t₀ x₀ t)) t₀ < γ :=
  Iff.rfl

/-- **Riccati inequality sufficient condition for `γ`-suboptimal LQR**: if `γ > 0`, `Q` is positive
semidefinite, `R` and `P` are positive definite, `-(Aᵀ * P + P * A - P * B * R⁻¹ * Bᵀ * P + Q)` is
positive definite, and `x₀ ⬝ᵥ (P *ᵥ x₀) < γ`, then the state-feedback law
`u(t) = -(R⁻¹ * Bᵀ * P) *ᵥ x(t)` is `γ`-suboptimal and the closed-loop drift matrix
`A - B * R⁻¹ * Bᵀ * P` is Hurwitz stable. -/
theorem gammaSuboptimalLQR_of_riccatiInequality {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ}
    {Q : Matrix ι ι ℝ} {R : Matrix κ κ ℝ} {t₀ : ℝ} {x₀ : ι → ℝ}
    {P : Matrix ι ι ℝ} {γ : ℝ}
    (hγ : 0 < γ) (hQ : Q.PosSemidef) (hR : R.PosDef) (hP : P.PosDef)
    (hineq : (-(Aᵀ * P + P * A - P * B * R⁻¹ * Bᵀ * P + Q)).PosDef)
    (hic : x₀ ⬝ᵥ (P *ᵥ x₀) < γ) :
    IsGammaSuboptimalLQR A B Q R t₀ x₀ P γ ∧ (A - B * R⁻¹ * Bᵀ * P).IsHurwitzStable := by
  have hPsymm : P.IsSymm := hP.isHermitian.isSymm
  have hRinv_symm : R⁻¹.IsSymm := hR.isHermitian.isSymm.inv
  have hRinvR : R⁻¹ * R = 1 :=
    Matrix.nonsing_inv_mul R ((Matrix.isUnit_iff_isUnit_det R).mp hR.isUnit)
  set Acl : Matrix ι ι ℝ := A - B * R⁻¹ * Bᵀ * P
  set K : Matrix κ ι ℝ := R⁻¹ * Bᵀ * P
  have hK_quad : Kᵀ * R * K = P * B * R⁻¹ * Bᵀ * P := by
    dsimp only [K]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hPsymm.eq,
      hRinv_symm.eq]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc R⁻¹ R, hRinvR, Matrix.one_mul]
  have hlyap_eq : -(Aclᵀ * P + P * Acl) =
      -(Aᵀ * P + P * A - P * B * R⁻¹ * Bᵀ * P + Q) + (Q + Kᵀ * R * K) := by
    have hAclT : Aclᵀ * P = Aᵀ * P - P * B * R⁻¹ * Bᵀ * P := by
      dsimp only [Acl]
      rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, hPsymm.eq, hRinv_symm.eq, Matrix.sub_mul]
      simp only [Matrix.mul_assoc]
    have hPAcl : P * Acl = P * A - P * B * R⁻¹ * Bᵀ * P := by
      dsimp only [Acl]
      rw [Matrix.mul_sub]
      simp only [Matrix.mul_assoc]
    rw [hAclT, hPAcl, hK_quad]
    abel
  have hKRK_psd : (Kᵀ * R * K).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hR.posSemidef.conjTranspose_mul_mul_same K
  have hlyap_pos : (-(Aclᵀ * P + P * Acl)).PosDef := by
    rw [hlyap_eq]
    exact hineq.add_posSemidef (hQ.add hKRK_psd)
  have hAcl : Acl.IsHurwitzStable := Matrix.isHurwitzStable_of_posDef_lyapunov hP hlyap_pos
  obtain ⟨hint_star, _, hcost_add⟩ :=
    closedLoop_stageCost_integrableOn_and_cost_add_residual hQ hR hPsymm hineq.posSemidef hAcl
      t₀ x₀
  have hW_nonneg : (0 : ℝ) ≤ ∫ t in Set.Ici t₀,
      closedLoopTrajectory A B R P t₀ x₀ t ⬝ᵥ
        ((-(Matrix.careResidual A B R⁻¹ Q P)) *ᵥ closedLoopTrajectory A B R P t₀ x₀ t) := by
    refine MeasureTheory.integral_nonneg fun t ↦ ?_
    change (0 : ℝ) ≤ _
    rw [Matrix.careResidual_def]
    simpa only [star_trivial] using hineq.posSemidef.dotProduct_mulVec_nonneg _
  have hcost_le : lqrCost Q R (closedLoopTrajectory A B R P t₀ x₀)
      (fun t ↦ closedLoopFeedback B R P (closedLoopTrajectory A B R P t₀ x₀ t)) t₀ ≤
      x₀ ⬝ᵥ (P *ᵥ x₀) := by
    linarith
  refine ⟨⟨hγ, tendsto_closedLoopTrajectory_atTop_zero hAcl t₀ x₀, hint_star,
    lt_of_le_of_lt hcost_le hic⟩, hAcl⟩

end ControlledLQR

end Papers.arxiv_2502_11556
