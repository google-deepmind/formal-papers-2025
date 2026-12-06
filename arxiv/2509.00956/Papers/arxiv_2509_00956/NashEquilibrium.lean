module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Cescon, Andrea Martin, Giancarlo
   Ferrari-Trecate, "On the Global Optimality of Linear Policies for Sinkhorn Distributionally
   Robust Linear Quadratic Control", arXiv:2509.00956 (v1), https://arxiv.org/abs/2509.00956.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.ZeroSum
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2509_00956.ExogenousTrace
public import Papers.arxiv_2509_00956.PurifiedLQG
public import Papers.arxiv_2509_00956.TraceReformulation

import PaperLib.Optimization.Minimax.SionMinimax
import Mathlib.Topology.Sion
import Papers.arxiv_2509_00956.GelbrichAmbiguity
import Papers.arxiv_2509_00956.GelbrichGeometry
import Papers.arxiv_2509_00956.GelbrichZeroClosure
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Minimax Duality, Nash Equilibrium, and Global Linear Policy Optimality

This module establishes Section 4.3 (Theorem 1) of `arXiv:2509.00956v1`: convexity,
compactness, and exact nonemptiness of the stacked exogenous Gelbrich covariance sets
`covMatrixSetW` and `covMatrixSetV`; convexity, concavity, and continuity of `traceObjective`;
noncompact--compact Sion minimax strong duality and saddle-point attainment on finite-dimensional
purified-output gains and covariance matrices; and the infinite-dimensional Nash saddle-point
theorem showing global optimality of a causal linear measurement-feedback policy and a Gaussian
worst-case disturbance law under standard Lean axioms.

## Main statements

* `Papers.«arxiv-2509.00956».convex_covMatrixSetW`,
  `Papers.«arxiv-2509.00956».convex_covMatrixSetV`,
  `Papers.«arxiv-2509.00956».isCompact_covMatrixSetW`,
  `Papers.«arxiv-2509.00956».isCompact_covMatrixSetV`,
  `Papers.«arxiv-2509.00956».covMatrixSetW_nonempty_iff`,
  `Papers.«arxiv-2509.00956».covMatrixSetV_nonempty_iff`: structural geometry and nonemptiness of
  the stacked Gelbrich covariance sets.
* `Papers.«arxiv-2509.00956».convexOn_traceObjective`,
  `Papers.«arxiv-2509.00956».concaveOn_traceObjective`,
  `Papers.«arxiv-2509.00956».continuous_traceObjective`: convexity--concavity and joint continuity
  of `traceObjective`.
* `Papers.«arxiv-2509.00956».traceLowerValue_eq_traceUpperValue`,
  `Papers.«arxiv-2509.00956».exists_isSaddlePointOn_traceObjective`,
  `Papers.«arxiv-2509.00956».exists_isNashEquilibriumOn_traceObjective`: finite-dimensional Sion
  minimax duality and saddle-point / Nash equilibrium existence.
* `Papers.«arxiv-2509.00956».upperBoundValueENNReal_eq_lowerBoundValueENNReal`,
  `Papers.«arxiv-2509.00956».primalValueENNReal_eq_dualValueENNReal`,
  `Papers.«arxiv-2509.00956».nash_equilibrium_infinite_game`,
  `Papers.«arxiv-2509.00956».exists_optimal_linear_policy`,
  `Papers.«arxiv-2509.00956».exists_optimal_gaussian_adversary`,
  `Papers.«arxiv-2509.00956».theorem1_nash`: Theorem 1, infinite-dimensional
  strong duality, Nash saddle point, global linear policy optimality, and Gaussian worst-case law.

## Source correspondence

* Section 4.3 (Lemma 1, Theorem 1): all main statements above.
-/

public section

namespace Papers.arxiv_2509_00956

noncomputable section

open MeasureTheory ProbabilityTheory Real Matrix Filter Topology
open scoped ENNReal NNReal Matrix MatrixOrder RealInnerProductSpace

section CovarianceSetGeometry

variable {T d p : ℕ}

private lemma covMatrixSetW_eq_image (Sx Sw Xhat₀ : Matrix (Fin d) (Fin d) ℝ)
    (What : Fin T → Matrix (Fin d) (Fin d) ℝ) (ε ρ₀ : ℝ) (ρw : Fin T → ℝ) :
    covMatrixSetW Sx Sw Xhat₀ What ε ρ₀ ρw =
      stackedCovWLinear T d ''
        (gelbrichMatrixSet Sx Xhat₀ ε ρ₀ ×ˢ
          Set.univ.pi fun t ↦ gelbrichMatrixSet Sw (What t) ε (ρw t)) := by
  ext Wmat
  simp only [mem_covMatrixSetW, Set.mem_image, Set.mem_prod, Set.mem_pi, Set.mem_univ,
    true_implies, Prod.exists, stackedCovWLinear_apply]
  constructor
  · rintro ⟨X₀, W, hX₀, hW, rfl⟩
    exact ⟨X₀, W, ⟨hX₀, hW⟩, rfl⟩
  · rintro ⟨X₀, W, ⟨hX₀, hW⟩, rfl⟩
    exact ⟨X₀, W, hX₀, hW, rfl⟩

private lemma covMatrixSetV_eq_image (Sv : Matrix (Fin p) (Fin p) ℝ)
    (Vhat : Fin T → Matrix (Fin p) (Fin p) ℝ) (ε : ℝ) (ρv : Fin T → ℝ) :
    covMatrixSetV Sv Vhat ε ρv =
      stackedCovVLinear T p ''
        Set.univ.pi fun t ↦ gelbrichMatrixSet Sv (Vhat t) ε (ρv t) := by
  ext Vmat
  simp only [mem_covMatrixSetV, Set.mem_image, Set.mem_pi, Set.mem_univ, true_implies,
    stackedCovVLinear_apply]
  constructor
  · rintro ⟨V, hV, rfl⟩
    exact ⟨V, hV, rfl⟩
  · rintro ⟨V, hV, rfl⟩
    exact ⟨V, hV, rfl⟩

/-- Convexity of the stacked process-noise Gelbrich covariance set `covMatrixSetW`. -/
theorem convex_covMatrixSetW {Sx Sw Xhat₀ : Matrix (Fin d) (Fin d) ℝ}
    {What : Fin T → Matrix (Fin d) (Fin d) ℝ}
    (hSx : Sx.PosDef) (hSw : Sw.PosDef) (hXhat₀ : Xhat₀.PosDef) (hWhat : ∀ t, (What t).PosDef)
    {ε ρ₀ : ℝ} {ρw : Fin T → ℝ} (hε : 0 ≤ ε) (hρ₀ : 0 ≤ ρ₀) (hρw : ∀ t, 0 ≤ ρw t) :
    Convex ℝ (covMatrixSetW Sx Sw Xhat₀ What ε ρ₀ ρw) := by
  rw [covMatrixSetW_eq_image]
  exact ((convex_gelbrichMatrixSet hSx hXhat₀ hε hρ₀).prod
    (convex_pi fun t _ ↦ convex_gelbrichMatrixSet hSw (hWhat t) hε (hρw t))).linear_image
    (stackedCovWLinear T d)

/-- Convexity of the stacked measurement-noise Gelbrich covariance set `covMatrixSetV`. -/
theorem convex_covMatrixSetV {Sv : Matrix (Fin p) (Fin p) ℝ}
    {Vhat : Fin T → Matrix (Fin p) (Fin p) ℝ}
    (hSv : Sv.PosDef) (hVhat : ∀ t, (Vhat t).PosDef)
    {ε : ℝ} {ρv : Fin T → ℝ} (hε : 0 ≤ ε) (hρv : ∀ t, 0 ≤ ρv t) :
    Convex ℝ (covMatrixSetV Sv Vhat ε ρv) := by
  rw [covMatrixSetV_eq_image]
  exact (convex_pi fun t _ ↦
    convex_gelbrichMatrixSet hSv (hVhat t) hε (hρv t)).linear_image (stackedCovVLinear T p)

/-- Compactness of the stacked process-noise Gelbrich covariance set `covMatrixSetW`. -/
theorem isCompact_covMatrixSetW {Sx Sw Xhat₀ : Matrix (Fin d) (Fin d) ℝ}
    {What : Fin T → Matrix (Fin d) (Fin d) ℝ}
    (hSx : Sx.PosDef) (hSw : Sw.PosDef) (hXhat₀ : Xhat₀.PosDef) (hWhat : ∀ t, (What t).PosDef)
    {ε : ℝ} (hε : 0 < ε) (ρ₀ : ℝ) (ρw : Fin T → ℝ) :
    IsCompact (covMatrixSetW Sx Sw Xhat₀ What ε ρ₀ ρw) := by
  rw [covMatrixSetW_eq_image]
  exact ((isCompact_gelbrichMatrixSet hSx hXhat₀ hε ρ₀).prod
    (isCompact_univ_pi fun t ↦ isCompact_gelbrichMatrixSet hSw (hWhat t) hε (ρw t))).image
    (stackedCovWLinear T d).continuous_of_finiteDimensional

/-- Compactness of the stacked measurement-noise Gelbrich covariance set `covMatrixSetV`. -/
theorem isCompact_covMatrixSetV {Sv : Matrix (Fin p) (Fin p) ℝ}
    {Vhat : Fin T → Matrix (Fin p) (Fin p) ℝ}
    (hSv : Sv.PosDef) (hVhat : ∀ t, (Vhat t).PosDef)
    {ε : ℝ} (hε : 0 < ε) (ρv : Fin T → ℝ) :
    IsCompact (covMatrixSetV Sv Vhat ε ρv) := by
  rw [covMatrixSetV_eq_image]
  exact (isCompact_univ_pi fun t ↦ isCompact_gelbrichMatrixSet hSv (hVhat t) hε (ρv t)).image
    (stackedCovVLinear T p).continuous_of_finiteDimensional

/-- Nonemptiness characterization of `covMatrixSetW` in terms of `trueMinRadius`. -/
theorem covMatrixSetW_nonempty_iff {Sx Sw Xhat₀ : Matrix (Fin d) (Fin d) ℝ}
    {What : Fin T → Matrix (Fin d) (Fin d) ℝ}
    (hSx : Sx.PosDef) (hSw : Sw.PosDef) (hXhat₀ : Xhat₀.PosDef) (hWhat : ∀ t, (What t).PosDef)
    {ε : ℝ} (hε : 0 ≤ ε) (ρ₀ : ℝ) (ρw : Fin T → ℝ) :
    (covMatrixSetW Sx Sw Xhat₀ What ε ρ₀ ρw).Nonempty ↔
      trueMinRadius Sx Xhat₀ ε ≤ ρ₀ ∧ ∀ t, trueMinRadius Sw (What t) ε ≤ ρw t := by
  constructor
  · rintro ⟨Wmat, hWmat⟩
    rcases mem_covMatrixSetW.mp hWmat with ⟨X₀, W, hX₀, hWt, rfl⟩
    exact ⟨(gelbrichMatrixSet_nonempty_iff hSx hXhat₀ hε ρ₀).mp ⟨X₀, hX₀⟩,
      fun t ↦ (gelbrichMatrixSet_nonempty_iff hSw (hWhat t) hε (ρw t)).mp ⟨W t, hWt t⟩⟩
  · rintro ⟨hρ₀, hρw⟩
    obtain ⟨X₀, hX₀⟩ := (gelbrichMatrixSet_nonempty_iff hSx hXhat₀ hε ρ₀).mpr hρ₀
    have hWt : ∀ t : Fin T, ∃ M, M ∈ gelbrichMatrixSet Sw (What t) ε (ρw t) := fun t ↦
      (gelbrichMatrixSet_nonempty_iff hSw (hWhat t) hε (ρw t)).mpr (hρw t)
    refine ⟨stackedCovW X₀ (fun t ↦ (hWt t).choose), ?_⟩
    exact mem_covMatrixSetW.mpr ⟨X₀, fun t ↦ (hWt t).choose, hX₀, fun t ↦ (hWt t).choose_spec, rfl⟩

/-- Nonemptiness characterization of `covMatrixSetV` in terms of `trueMinRadius`. -/
theorem covMatrixSetV_nonempty_iff {Sv : Matrix (Fin p) (Fin p) ℝ}
    {Vhat : Fin T → Matrix (Fin p) (Fin p) ℝ}
    (hSv : Sv.PosDef) (hVhat : ∀ t, (Vhat t).PosDef)
    {ε : ℝ} (hε : 0 ≤ ε) (ρv : Fin T → ℝ) :
    (covMatrixSetV Sv Vhat ε ρv).Nonempty ↔ ∀ t, trueMinRadius Sv (Vhat t) ε ≤ ρv t := by
  constructor
  · rintro ⟨Vmat, hVmat⟩
    rcases mem_covMatrixSetV.mp hVmat with ⟨V, hVt, rfl⟩
    exact fun t ↦ (gelbrichMatrixSet_nonempty_iff hSv (hVhat t) hε (ρv t)).mp ⟨V t, hVt t⟩
  · intro hρv
    have hVt : ∀ t : Fin T, ∃ M, M ∈ gelbrichMatrixSet Sv (Vhat t) ε (ρv t) := fun t ↦
      (gelbrichMatrixSet_nonempty_iff hSv (hVhat t) hε (ρv t)).mpr (hρv t)
    refine ⟨stackedCovV (fun t ↦ (hVt t).choose), ?_⟩
    exact mem_covMatrixSetV.mpr ⟨fun t ↦ (hVt t).choose, fun t ↦ (hVt t).choose_spec, rfl⟩

end CovarianceSetGeometry

section TraceObjectiveStructure

variable {T d m p : ℕ}

private lemma trace_quad_expansion (plant : LtvPlant T d m p)
    (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ) (R : Fin T → Matrix (Fin m) (Fin m) ℝ)
    (hQ : ∀ t, (Q t).PosSemidef)
    {Wmat : Matrix (Fin (T + 1) × Fin d) (Fin (T + 1) × Fin d) ℝ} (hW : Wmat.IsHermitian)
    (V : Matrix (Fin T × Fin m) (Fin T × Fin p) ℝ)
    (Vmat : Matrix (Fin T × Fin p) (Fin T × Fin p) ℝ) :
    let M := traceMatrixM plant Q R
    let S := stackedD plant * Wmat * (stackedD plant)ᵀ + Vmat
    let B := (stackedH plant)ᵀ * stackedQ Q * stackedG plant * Wmat * (stackedD plant)ᵀ
    (traceMatrixF1 plant Q R V * Wmat).trace + (traceMatrixF2 plant Q R V * Vmat).trace =
      ((stackedG plant)ᵀ * stackedQ Q * stackedG plant * Wmat).trace +
        (Vᵀ * M * V * S).trace + 2 * (Vᵀ * B).trace := by
  intro M S B
  have hQtr : (stackedQ Q)ᵀ = stackedQ Q := (posSemidef_stackedQ hQ).isHermitian.eq
  have hWtr : Wmatᵀ = Wmat := hW.eq
  have h1 : ((stackedD plant)ᵀ * Vᵀ * stackedR R * V * stackedD plant * Wmat).trace =
      (Vᵀ * stackedR R * V * (stackedD plant * Wmat * (stackedD plant)ᵀ)).trace := by
    calc ((stackedD plant)ᵀ * Vᵀ * stackedR R * V * stackedD plant * Wmat).trace
        = ((stackedD plant)ᵀ * (Vᵀ * stackedR R * V * stackedD plant * Wmat)).trace := by
            simp only [Matrix.mul_assoc]
      _ = (Vᵀ * stackedR R * V * stackedD plant * Wmat * (stackedD plant)ᵀ).trace :=
            Matrix.trace_mul_comm _ _
      _ = (Vᵀ * stackedR R * V * (stackedD plant * Wmat * (stackedD plant)ᵀ)).trace := by
            simp only [Matrix.mul_assoc]
  have h2a : ((stackedD plant)ᵀ * Vᵀ * (stackedH plant)ᵀ * stackedQ Q *
      stackedG plant * Wmat).trace = (Vᵀ * B).trace := by
    calc ((stackedD plant)ᵀ * Vᵀ * (stackedH plant)ᵀ * stackedQ Q *
          stackedG plant * Wmat).trace
        = ((stackedD plant)ᵀ * (Vᵀ * (stackedH plant)ᵀ * stackedQ Q *
            stackedG plant * Wmat)).trace := by simp only [Matrix.mul_assoc]
      _ = (Vᵀ * (stackedH plant)ᵀ * stackedQ Q * stackedG plant * Wmat *
            (stackedD plant)ᵀ).trace := Matrix.trace_mul_comm _ _
      _ = (Vᵀ * B).trace := by dsimp only [B]; simp only [Matrix.mul_assoc]
  have h2b : ((stackedG plant)ᵀ * stackedQ Q * stackedH plant * V *
      stackedD plant * Wmat).trace = (Vᵀ * B).trace := by
    rw [← Matrix.trace_transpose]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hQtr, hWtr, Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm Wmat _]
    simp only [Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm (stackedD plant)ᵀ _]
    dsimp only [B]; simp only [Matrix.mul_assoc]
  have hF1 : (traceMatrixF1 plant Q R V * Wmat).trace =
      (Vᵀ * M * V * (stackedD plant * Wmat * (stackedD plant)ᵀ)).trace +
      2 * (Vᵀ * B).trace + ((stackedG plant)ᵀ * stackedQ Q * stackedG plant * Wmat).trace := by
    have h2 : ((stackedH plant * V * stackedD plant + stackedG plant)ᵀ * stackedQ Q *
        (stackedH plant * V * stackedD plant + stackedG plant) * Wmat).trace =
        (Vᵀ * ((stackedH plant)ᵀ * stackedQ Q * stackedH plant) * V *
          (stackedD plant * Wmat * (stackedD plant)ᵀ)).trace +
        2 * (Vᵀ * B).trace + ((stackedG plant)ᵀ * stackedQ Q * stackedG plant * Wmat).trace := by
      have hquadH : ((stackedD plant)ᵀ * Vᵀ * (stackedH plant)ᵀ * stackedQ Q *
          stackedH plant * V * stackedD plant * Wmat).trace =
          (Vᵀ * ((stackedH plant)ᵀ * stackedQ Q * stackedH plant) * V *
            (stackedD plant * Wmat * (stackedD plant)ᵀ)).trace := by
        simp only [Matrix.mul_assoc]
        rw [Matrix.trace_mul_comm (stackedD plant)ᵀ _]
        simp only [Matrix.mul_assoc]
      have hexp : ((stackedH plant * V * stackedD plant + stackedG plant)ᵀ * stackedQ Q *
          (stackedH plant * V * stackedD plant + stackedG plant) * Wmat).trace =
          ((stackedD plant)ᵀ * Vᵀ * (stackedH plant)ᵀ * stackedQ Q *
            stackedH plant * V * stackedD plant * Wmat).trace +
          ((stackedD plant)ᵀ * Vᵀ * (stackedH plant)ᵀ * stackedQ Q *
            stackedG plant * Wmat).trace +
          ((stackedG plant)ᵀ * stackedQ Q * stackedH plant * V *
            stackedD plant * Wmat).trace +
          ((stackedG plant)ᵀ * stackedQ Q * stackedG plant * Wmat).trace := by
        simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.add_mul, Matrix.mul_add,
          Matrix.trace_add, Matrix.mul_assoc]
        ring
      rw [hexp, hquadH, h2a, h2b]; ring
    have hMsum : (Vᵀ * M * V * (stackedD plant * Wmat * (stackedD plant)ᵀ)).trace =
        (Vᵀ * stackedR R * V * (stackedD plant * Wmat * (stackedD plant)ᵀ)).trace +
        (Vᵀ * ((stackedH plant)ᵀ * stackedQ Q * stackedH plant) * V *
          (stackedD plant * Wmat * (stackedD plant)ᵀ)).trace := by
      simp only [M, traceMatrixM_def, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add,
        Matrix.mul_assoc]
    rw [traceMatrixF1_def, Matrix.add_mul, Matrix.trace_add, h1, h2, hMsum]
    ring
  have hF2 : (traceMatrixF2 plant Q R V * Vmat).trace = (Vᵀ * M * V * Vmat).trace := by
    rw [traceMatrixF2_def]
    simp only [M, traceMatrixM_def, Matrix.add_mul, Matrix.mul_add, Matrix.trace_add,
      Matrix.mul_assoc]
  have hSsum : (Vᵀ * M * V * (stackedD plant * Wmat * (stackedD plant)ᵀ)).trace +
      (Vᵀ * M * V * Vmat).trace = (Vᵀ * M * V * S).trace := by
    simp only [S, Matrix.mul_add, Matrix.trace_add]
  linarith

/-- Exact convex-combination identity for `traceObjective` in `(U, q)`. -/
theorem traceObjective_convex_comb_sub (plant : LtvPlant T d m p)
    (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ) (R : Fin T → Matrix (Fin m) (Fin m) ℝ)
    (hQ : ∀ t, (Q t).PosSemidef) (hR : ∀ t, (R t).PosSemidef)
    {Wmat : Matrix (Fin (T + 1) × Fin d) (Fin (T + 1) × Fin d) ℝ}
    {Vmat : Matrix (Fin T × Fin p) (Fin T × Fin p) ℝ}
    (hW : Wmat.IsHermitian) (hV : Vmat.IsHermitian)
    (U₁ U₂ : Matrix (Fin T × Fin m) (Fin T × Fin p) ℝ)
    (q₁ q₂ : EuclideanSpace ℝ (Fin T × Fin m))
    {a b : ℝ} (hab : a + b = 1) :
    a * traceObjective plant Q R U₁ q₁ Wmat Vmat +
      b * traceObjective plant Q R U₂ q₂ Wmat Vmat -
      traceObjective plant Q R (a • U₁ + b • U₂) (a • q₁ + b • q₂) Wmat Vmat =
      (a * b) *
        ((((U₁ - U₂)ᵀ * traceMatrixM plant Q R * (U₁ - U₂) *
            (stackedD plant * Wmat * (stackedD plant)ᵀ + Vmat)).trace) +
          ⟪q₁ - q₂, (traceMatrixM plant Q R).toEuclideanLin (q₁ - q₂)⟫) := by
  set M := traceMatrixM plant Q R
  set S := stackedD plant * Wmat * (stackedD plant)ᵀ + Vmat
  set B := (stackedH plant)ᵀ * stackedQ Q * stackedG plant * Wmat * (stackedD plant)ᵀ
  have hMpsd : M.PosSemidef := (posSemidef_stackedR hR).add
    (posSemidef_conj_transpose (posSemidef_stackedQ hQ) (stackedH plant))
  have hMtr : Mᵀ = M := hMpsd.isHermitian.eq
  have hWtr : Wmatᵀ = Wmat := hW.eq
  have hVtr : Vmatᵀ = Vmat := hV.eq
  have hStr : Sᵀ = S := by
    dsimp only [S]
    rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hWtr, hVtr, Matrix.mul_assoc]
  have hcross_mat : (U₂ᵀ * M * U₁ * S).trace = (U₁ᵀ * M * U₂ * S).trace := by
    rw [← Matrix.trace_transpose]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hMtr, hStr, Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm S _]
    simp only [Matrix.mul_assoc]
  have hsymM : M.toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hMpsd.isHermitian
  have hcross_vec : ⟪q₂, M.toEuclideanLin q₁⟫ = ⟪q₁, M.toEuclideanLin q₂⟫ :=
    (real_inner_comm _ _).trans (hsymM q₁ q₂)
  rw [traceObjective_def, traceObjective_def, traceObjective_def,
    trace_quad_expansion plant Q R hQ hW U₁ Vmat,
    trace_quad_expansion plant Q R hQ hW U₂ Vmat,
    trace_quad_expansion plant Q R hQ hW (a • U₁ + b • U₂) Vmat]
  have hlin_B : ((a • U₁ + b • U₂)ᵀ * B).trace =
      a * (U₁ᵀ * B).trace + b * (U₂ᵀ * B).trace := by
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
      Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
  have hquad_comb : ((a • U₁ + b • U₂)ᵀ * M * (a • U₁ + b • U₂) * S).trace =
      a ^ 2 * (U₁ᵀ * M * U₁ * S).trace + 2 * a * b * (U₁ᵀ * M * U₂ * S).trace +
        b ^ 2 * (U₂ᵀ * M * U₂ * S).trace := by
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Matrix.mul_assoc]
    simp only [← Matrix.mul_assoc]
    rw [hcross_mat]
    ring
  have hquad_diff : ((U₁ - U₂)ᵀ * M * (U₁ - U₂) * S).trace =
      (U₁ᵀ * M * U₁ * S).trace - 2 * (U₁ᵀ * M * U₂ * S).trace + (U₂ᵀ * M * U₂ * S).trace := by
    rw [Matrix.transpose_sub]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_assoc]
    simp only [← Matrix.mul_assoc]
    rw [hcross_mat]
    ring
  have hvec_comb : ⟪a • q₁ + b • q₂, M.toEuclideanLin (a • q₁ + b • q₂)⟫ =
      a ^ 2 * ⟪q₁, M.toEuclideanLin q₁⟫ + 2 * a * b * ⟪q₁, M.toEuclideanLin q₂⟫ +
        b ^ 2 * ⟪q₂, M.toEuclideanLin q₂⟫ := by
    simp only [map_add, map_smul, inner_add_left, inner_add_right,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real, hcross_vec]
    ring
  have hvec_diff : ⟪q₁ - q₂, M.toEuclideanLin (q₁ - q₂)⟫ =
      ⟪q₁, M.toEuclideanLin q₁⟫ - 2 * ⟪q₁, M.toEuclideanLin q₂⟫ + ⟪q₂, M.toEuclideanLin q₂⟫ := by
    simp only [map_sub, inner_sub_left, inner_sub_right, hcross_vec]
    ring
  rw [hlin_B, hquad_comb, hquad_diff, hvec_comb, hvec_diff]
  have hab_sq : ∀ x₁ x₁₂ x₂ : ℝ,
      a * x₁ + b * x₂ - (a ^ 2 * x₁ + 2 * a * b * x₁₂ + b ^ 2 * x₂) =
        (a * b) * (x₁ - 2 * x₁₂ + x₂) := fun x₁ x₁₂ x₂ ↦ by
    have ha1 : a - a ^ 2 = a * b := by
      calc a - a ^ 2 = a * (1 - a) := by ring
        _ = a * b := by rw [← hab]; ring
    have hb1 : b - b ^ 2 = a * b := by
      calc b - b ^ 2 = b * (1 - b) := by ring
        _ = a * b := by rw [← hab]; ring
    calc a * x₁ + b * x₂ - (a ^ 2 * x₁ + 2 * a * b * x₁₂ + b ^ 2 * x₂)
        = (a - a ^ 2) * x₁ - 2 * (a * b) * x₁₂ + (b - b ^ 2) * x₂ := by ring
      _ = (a * b) * (x₁ - 2 * x₁₂ + x₂) := by rw [ha1, hb1]; ring
  have hC : a * ((stackedG plant)ᵀ * stackedQ Q * stackedG plant * Wmat).trace +
      b * ((stackedG plant)ᵀ * stackedQ Q * stackedG plant * Wmat).trace -
      ((stackedG plant)ᵀ * stackedQ Q * stackedG plant * Wmat).trace = 0 := by
    calc a * ((stackedG plant)ᵀ * stackedQ Q * stackedG plant * Wmat).trace +
          b * ((stackedG plant)ᵀ * stackedQ Q * stackedG plant * Wmat).trace -
          ((stackedG plant)ᵀ * stackedQ Q * stackedG plant * Wmat).trace
        = (a + b - 1) * ((stackedG plant)ᵀ * stackedQ Q * stackedG plant * Wmat).trace := by ring
      _ = 0 := by rw [hab, sub_self, zero_mul]
  have h1 := hab_sq (U₁ᵀ * M * U₁ * S).trace (U₁ᵀ * M * U₂ * S).trace (U₂ᵀ * M * U₂ * S).trace
  have h2 := hab_sq ⟪q₁, M.toEuclideanLin q₁⟫ ⟪q₁, M.toEuclideanLin q₂⟫ ⟪q₂, M.toEuclideanLin q₂⟫
  linarith

/-- Convexity of `traceObjective plant Q R · · Wmat Vmat` on `causalLinSubmodule T m p ×ˢ Set.univ`
when `Q, R, Wmat, Vmat` are positive semidefinite. -/
theorem convexOn_traceObjective (plant : LtvPlant T d m p)
    (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ) (R : Fin T → Matrix (Fin m) (Fin m) ℝ)
    (hQ : ∀ t, (Q t).PosSemidef) (hR : ∀ t, (R t).PosSemidef)
    {Wmat : Matrix (Fin (T + 1) × Fin d) (Fin (T + 1) × Fin d) ℝ}
    {Vmat : Matrix (Fin T × Fin p) (Fin T × Fin p) ℝ}
    (hW : Wmat.PosSemidef) (hV : Vmat.PosSemidef) :
    ConvexOn ℝ ((causalLinSubmodule T m p : Set _) ×ˢ Set.univ)
      (fun x ↦ traceObjective plant Q R x.1 x.2 Wmat Vmat) := by
  refine ⟨(causalLinSubmodule T m p).convex.prod convex_univ, ?_⟩
  rintro ⟨U₁, q₁⟩ _ ⟨U₂, q₂⟩ _ a b ha hb hab
  have hM : (traceMatrixM plant Q R).PosSemidef := (posSemidef_stackedR hR).add
    (posSemidef_conj_transpose (posSemidef_stackedQ hQ) (stackedH plant))
  have hDWD : (stackedD plant * Wmat * (stackedD plant)ᵀ).PosSemidef := by
    simpa [Matrix.transpose_transpose] using
      posSemidef_conj_transpose hW (stackedD (T := T) plant)ᵀ
  have hS : (stackedD plant * Wmat * (stackedD plant)ᵀ + Vmat).PosSemidef := hDWD.add hV
  have h1 := trace_mul_nonneg_of_posSemidef (posSemidef_conj_transpose hM (U₁ - U₂)) hS
  have h2 := inner_toEuclideanLin_nonneg_of_posSemidef hM (q₁ - q₂)
  have hdiff := traceObjective_convex_comb_sub plant Q R hQ hR hW.isHermitian hV.isHermitian
    U₁ U₂ q₁ q₂ hab
  have hnn : 0 ≤ (a * b) *
      (((U₁ - U₂)ᵀ * traceMatrixM plant Q R * (U₁ - U₂) *
          (stackedD plant * Wmat * (stackedD plant)ᵀ + Vmat)).trace +
        ⟪q₁ - q₂, (traceMatrixM plant Q R).toEuclideanLin (q₁ - q₂)⟫) :=
    mul_nonneg (mul_nonneg ha hb) (add_nonneg h1 h2)
  change traceObjective plant Q R (a • U₁ + b • U₂) (a • q₁ + b • q₂) Wmat Vmat ≤
    a • traceObjective plant Q R U₁ q₁ Wmat Vmat +
      b • traceObjective plant Q R U₂ q₂ Wmat Vmat
  simp only [smul_eq_mul]
  linarith

/-- Concavity (in fact affinity) of `traceObjective plant Q R U q · ·` on any convex set `Y`. -/
theorem concaveOn_traceObjective_of_convex (plant : LtvPlant T d m p)
    (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ) (R : Fin T → Matrix (Fin m) (Fin m) ℝ)
    (U : Matrix (Fin T × Fin m) (Fin T × Fin p) ℝ) (q : EuclideanSpace ℝ (Fin T × Fin m))
    {Y : Set (Matrix (Fin (T + 1) × Fin d) (Fin (T + 1) × Fin d) ℝ ×
      Matrix (Fin T × Fin p) (Fin T × Fin p) ℝ)}
    (hY : Convex ℝ Y) :
    ConcaveOn ℝ Y (fun y ↦ traceObjective plant Q R U q y.1 y.2) := by
  refine ⟨hY, ?_⟩
  rintro ⟨W₁, V₁⟩ _ ⟨W₂, V₂⟩ _ a b _ _ hab
  change a • traceObjective plant Q R U q W₁ V₁ + b • traceObjective plant Q R U q W₂ V₂ ≤
    traceObjective plant Q R U q (a • W₁ + b • W₂) (a • V₁ + b • V₂)
  simp only [traceObjective_def, smul_eq_mul, Matrix.mul_add, Matrix.mul_smul,
    Matrix.trace_add, Matrix.trace_smul]
  have hq : (a + b) * ⟪q, (traceMatrixM plant Q R).toEuclideanLin q⟫ =
      ⟪q, (traceMatrixM plant Q R).toEuclideanLin q⟫ := by rw [hab, one_mul]
  linarith

/-- Concavity of `traceObjective plant Q R U q · ·` on `covMatrixSetW ×ˢ covMatrixSetV`. -/
theorem concaveOn_traceObjective (plant : LtvPlant T d m p)
    (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ) (R : Fin T → Matrix (Fin m) (Fin m) ℝ)
    (U : Matrix (Fin T × Fin m) (Fin T × Fin p) ℝ) (q : EuclideanSpace ℝ (Fin T × Fin m))
    {Sx Sw Xhat₀ : Matrix (Fin d) (Fin d) ℝ} {What : Fin T → Matrix (Fin d) (Fin d) ℝ}
    {Sv : Matrix (Fin p) (Fin p) ℝ} {Vhat : Fin T → Matrix (Fin p) (Fin p) ℝ}
    (hSx : Sx.PosDef) (hSw : Sw.PosDef) (hSv : Sv.PosDef)
    (hXhat₀ : Xhat₀.PosDef) (hWhat : ∀ t, (What t).PosDef) (hVhat : ∀ t, (Vhat t).PosDef)
    {ε ρ₀ : ℝ} {ρw ρv : Fin T → ℝ}
    (hε : 0 ≤ ε) (hρ₀ : 0 ≤ ρ₀) (hρw : ∀ t, 0 ≤ ρw t) (hρv : ∀ t, 0 ≤ ρv t) :
    ConcaveOn ℝ
      (covMatrixSetW Sx Sw Xhat₀ What ε ρ₀ ρw ×ˢ covMatrixSetV Sv Vhat ε ρv)
      (fun y ↦ traceObjective plant Q R U q y.1 y.2) :=
  concaveOn_traceObjective_of_convex plant Q R U q
    ((convex_covMatrixSetW hSx hSw hXhat₀ hWhat hε hρ₀ hρw).prod
      (convex_covMatrixSetV hSv hVhat hε hρv))

private lemma continuous_matrix_entry {α β : Type*} (i : α) (j : β) :
    Continuous (fun M : Matrix α β ℝ ↦ M i j) :=
  (continuous_apply j).comp (continuous_apply i)

private lemma continuous_matrix_mul_fst {α β γ : Type*} [Fintype β]
    {X : Type*} [TopologicalSpace X] {f : X → Matrix α β ℝ} {g : X → Matrix β γ ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ f x * g x) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  change Continuous (fun x ↦ ∑ k : β, f x i k * g x k j)
  exact continuous_finsetSum Finset.univ fun k _ ↦
    ((continuous_matrix_entry i k).comp hf).mul ((continuous_matrix_entry k j).comp hg)

private lemma continuous_matrix_mul_const {α β γ : Type*} [Fintype β]
    {X : Type*} [TopologicalSpace X] {f : X → Matrix α β ℝ}
    (hf : Continuous f) (C : Matrix β γ ℝ) :
    Continuous (fun x ↦ f x * C) :=
  continuous_matrix_mul_fst hf continuous_const

private lemma continuous_const_mul_matrix {α β γ : Type*} [Fintype β]
    {X : Type*} [TopologicalSpace X] (C : Matrix α β ℝ) {g : X → Matrix β γ ℝ}
    (hg : Continuous g) :
    Continuous (fun x ↦ C * g x) :=
  continuous_matrix_mul_fst continuous_const hg

private lemma continuous_matrix_transpose {α β : Type*}
    {X : Type*} [TopologicalSpace X] {f : X → Matrix α β ℝ} (hf : Continuous f) :
    Continuous (fun x ↦ (f x)ᵀ) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦ (continuous_matrix_entry j i).comp hf

private lemma continuous_matrix_trace {α : Type*} [Fintype α] :
    Continuous (fun M : Matrix α α ℝ ↦ M.trace) :=
  continuous_finsetSum Finset.univ fun i _ ↦ continuous_matrix_entry i i

private lemma continuous_traceMatrixF1 (plant : LtvPlant T d m p)
    (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ) (R : Fin T → Matrix (Fin m) (Fin m) ℝ) :
    Continuous (fun U : Matrix (Fin T × Fin m) (Fin T × Fin p) ℝ ↦
      traceMatrixF1 plant Q R U) := by
  have hU : Continuous (fun U : Matrix (Fin T × Fin m) (Fin T × Fin p) ℝ ↦ U) := continuous_id
  have hHUDG : Continuous (fun U : Matrix (Fin T × Fin m) (Fin T × Fin p) ℝ ↦
      stackedH plant * U * stackedD plant + stackedG plant) :=
    (continuous_matrix_mul_const (continuous_const_mul_matrix (stackedH plant) hU)
      (stackedD plant)).add continuous_const
  have ht1 : Continuous (fun U : Matrix (Fin T × Fin m) (Fin T × Fin p) ℝ ↦
      (stackedD plant)ᵀ * Uᵀ * stackedR R * U * stackedD plant) :=
    continuous_matrix_mul_const
      (continuous_matrix_mul_fst
        (continuous_matrix_mul_const
          (continuous_const_mul_matrix (stackedD plant)ᵀ (continuous_matrix_transpose hU))
          (stackedR R))
        hU)
      (stackedD plant)
  have ht2 : Continuous (fun U : Matrix (Fin T × Fin m) (Fin T × Fin p) ℝ ↦
      (stackedH plant * U * stackedD plant + stackedG plant)ᵀ * stackedQ Q *
        (stackedH plant * U * stackedD plant + stackedG plant)) :=
    continuous_matrix_mul_fst
      (continuous_matrix_mul_const (continuous_matrix_transpose hHUDG) (stackedQ Q))
      hHUDG
  have heq : (fun U : Matrix (Fin T × Fin m) (Fin T × Fin p) ℝ ↦ traceMatrixF1 plant Q R U) =
      fun U ↦ (stackedD plant)ᵀ * Uᵀ * stackedR R * U * stackedD plant +
        (stackedH plant * U * stackedD plant + stackedG plant)ᵀ * stackedQ Q *
          (stackedH plant * U * stackedD plant + stackedG plant) := by
    funext U
    exact traceMatrixF1_def plant Q R U
  rw [heq]
  exact ht1.add ht2

private lemma continuous_traceMatrixF2 (plant : LtvPlant T d m p)
    (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ) (R : Fin T → Matrix (Fin m) (Fin m) ℝ) :
    Continuous (fun U : Matrix (Fin T × Fin m) (Fin T × Fin p) ℝ ↦
      traceMatrixF2 plant Q R U) := by
  have hU : Continuous (fun U : Matrix (Fin T × Fin m) (Fin T × Fin p) ℝ ↦ U) := continuous_id
  have ht1 : Continuous (fun U : Matrix (Fin T × Fin m) (Fin T × Fin p) ℝ ↦
      Uᵀ * stackedR R * U) :=
    continuous_matrix_mul_fst
      (continuous_matrix_mul_const (continuous_matrix_transpose hU) (stackedR R))
      hU
  have ht2 : Continuous (fun U : Matrix (Fin T × Fin m) (Fin T × Fin p) ℝ ↦
      Uᵀ * (stackedH plant)ᵀ * stackedQ Q * stackedH plant * U) :=
    continuous_matrix_mul_fst
      (continuous_matrix_mul_const
        (continuous_matrix_mul_const
          (continuous_matrix_mul_const (continuous_matrix_transpose hU) (stackedH plant)ᵀ)
          (stackedQ Q))
        (stackedH plant))
      hU
  have heq : (fun U : Matrix (Fin T × Fin m) (Fin T × Fin p) ℝ ↦ traceMatrixF2 plant Q R U) =
      fun U ↦ Uᵀ * stackedR R * U +
        Uᵀ * (stackedH plant)ᵀ * stackedQ Q * stackedH plant * U := by
    funext U
    exact traceMatrixF2_def plant Q R U
  rw [heq]
  exact ht1.add ht2

/-- Joint continuity of `traceObjective plant Q R` in `(U, q)` and `(Wmat, Vmat)`. -/
theorem continuous_traceObjective (plant : LtvPlant T d m p)
    (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ) (R : Fin T → Matrix (Fin m) (Fin m) ℝ) :
    Continuous (Function.uncurry fun
      (x : Matrix (Fin T × Fin m) (Fin T × Fin p) ℝ × EuclideanSpace ℝ (Fin T × Fin m))
      (y : Matrix (Fin (T + 1) × Fin d) (Fin (T + 1) × Fin d) ℝ ×
        Matrix (Fin T × Fin p) (Fin T × Fin p) ℝ) ↦
      traceObjective plant Q R x.1 x.2 y.1 y.2) := by
  rw [show (Function.uncurry fun
      (x : Matrix (Fin T × Fin m) (Fin T × Fin p) ℝ × EuclideanSpace ℝ (Fin T × Fin m))
      (y : Matrix (Fin (T + 1) × Fin d) (Fin (T + 1) × Fin d) ℝ ×
        Matrix (Fin T × Fin p) (Fin T × Fin p) ℝ) ↦
      traceObjective plant Q R x.1 x.2 y.1 y.2) =
      fun z ↦ (traceMatrixF1 plant Q R z.1.1 * z.2.1).trace +
        (traceMatrixF2 plant Q R z.1.1 * z.2.2).trace +
        ⟪z.1.2, (traceMatrixM plant Q R).toEuclideanLin z.1.2⟫ from
    funext fun z ↦ traceObjective_def plant Q R z.1.1 z.1.2 z.2.1 z.2.2]
  refine ((continuous_matrix_trace.comp (continuous_matrix_mul_fst
    ((continuous_traceMatrixF1 plant Q R).comp (continuous_fst.comp continuous_fst))
    (continuous_fst.comp continuous_snd))).add
    (continuous_matrix_trace.comp (continuous_matrix_mul_fst
    ((continuous_traceMatrixF2 plant Q R).comp (continuous_fst.comp continuous_fst))
    (continuous_snd.comp continuous_snd)))).add
    (continuous_inner.comp ((continuous_snd.comp continuous_fst).prodMk
      ((traceMatrixM plant Q R).toEuclideanLin.continuous_of_finiteDimensional.comp
        (continuous_snd.comp continuous_fst))))

end TraceObjectiveStructure

section FiniteDimSionDuality

variable {T d m p : ℕ}

/-- Identification of `traceLowerValue` with `GameTheory.maximinValue` on `(Xfin, Yfin)`. -/
theorem traceLowerValue_eq_maximinValue (plant : LtvPlant T d m p)
    (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ) (R : Fin T → Matrix (Fin m) (Fin m) ℝ)
    (Sx Sw Xhat₀ : Matrix (Fin d) (Fin d) ℝ) (What : Fin T → Matrix (Fin d) (Fin d) ℝ)
    (Sv : Matrix (Fin p) (Fin p) ℝ) (Vhat : Fin T → Matrix (Fin p) (Fin p) ℝ)
    (ε ρ₀ : ℝ) (ρw ρv : Fin T → ℝ) :
    traceLowerValue plant Q R Sx Sw Xhat₀ What Sv Vhat ε ρ₀ ρw ρv =
      GameTheory.maximinValue
        ((causalLinSubmodule T m p : Set _) ×ˢ Set.univ)
        (covMatrixSetW Sx Sw Xhat₀ What ε ρ₀ ρw ×ˢ covMatrixSetV Sv Vhat ε ρv)
        (fun x y ↦ traceObjective plant Q R x.1 x.2 y.1 y.2) := by
  rw [traceLowerValue_def, GameTheory.maximinValue_def]
  congr 1
  ext val
  simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Prod.exists]
  constructor
  · rintro ⟨Wmat, hW, Vmat, hV, rfl⟩
    refine ⟨Wmat, Vmat, ⟨hW, hV⟩, ?_⟩
    congr 1; ext c; simp [eq_comm]
  · rintro ⟨Wmat, Vmat, ⟨hW, hV⟩, rfl⟩
    refine ⟨Wmat, hW, Vmat, hV, ?_⟩
    congr 1; ext c; simp [eq_comm]

/-- Identification of `traceUpperValue` with `GameTheory.minimaxValue` on `(Xfin, Yfin)`. -/
theorem traceUpperValue_eq_minimaxValue (plant : LtvPlant T d m p)
    (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ) (R : Fin T → Matrix (Fin m) (Fin m) ℝ)
    (Sx Sw Xhat₀ : Matrix (Fin d) (Fin d) ℝ) (What : Fin T → Matrix (Fin d) (Fin d) ℝ)
    (Sv : Matrix (Fin p) (Fin p) ℝ) (Vhat : Fin T → Matrix (Fin p) (Fin p) ℝ)
    (ε ρ₀ : ℝ) (ρw ρv : Fin T → ℝ) :
    traceUpperValue plant Q R Sx Sw Xhat₀ What Sv Vhat ε ρ₀ ρw ρv =
      GameTheory.minimaxValue
        ((causalLinSubmodule T m p : Set _) ×ˢ Set.univ)
        (covMatrixSetW Sx Sw Xhat₀ What ε ρ₀ ρw ×ˢ covMatrixSetV Sv Vhat ε ρv)
        (fun x y ↦ traceObjective plant Q R x.1 x.2 y.1 y.2) := by
  rw [traceUpperValue_def, GameTheory.minimaxValue_def]
  congr 1
  ext val
  simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Set.mem_univ, and_true, Prod.exists]
  constructor
  · rintro ⟨U, hU, q, rfl⟩
    refine ⟨U, q, hU, ?_⟩
    congr 1; ext c; simp [eq_comm]
  · rintro ⟨U, q, hU, rfl⟩
    refine ⟨U, hU, q, ?_⟩
    congr 1; ext c; simp [eq_comm]

private abbrev tracePrimalSet (T m p : ℕ) :
    Set (Matrix (Fin T × Fin m) (Fin T × Fin p) ℝ × EuclideanSpace ℝ (Fin T × Fin m)) :=
  (causalLinSubmodule T m p : Set _) ×ˢ Set.univ

private abbrev traceDualSet {T d p : ℕ}
    (Sx Sw Xhat₀ : Matrix (Fin d) (Fin d) ℝ) (What : Fin T → Matrix (Fin d) (Fin d) ℝ)
    (Sv : Matrix (Fin p) (Fin p) ℝ) (Vhat : Fin T → Matrix (Fin p) (Fin p) ℝ)
    (ε ρ₀ : ℝ) (ρw ρv : Fin T → ℝ) :
    Set (Matrix (Fin (T + 1) × Fin d) (Fin (T + 1) × Fin d) ℝ ×
      Matrix (Fin T × Fin p) (Fin T × Fin p) ℝ) :=
  covMatrixSetW Sx Sw Xhat₀ What ε ρ₀ ρw ×ˢ covMatrixSetV Sv Vhat ε ρv

private abbrev tracePayoff {T d m p : ℕ} (plant : LtvPlant T d m p)
    (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ) (R : Fin T → Matrix (Fin m) (Fin m) ℝ) :
    (Matrix (Fin T × Fin m) (Fin T × Fin p) ℝ × EuclideanSpace ℝ (Fin T × Fin m)) →
      (Matrix (Fin (T + 1) × Fin d) (Fin (T + 1) × Fin d) ℝ ×
        Matrix (Fin T × Fin p) (Fin T × Fin p) ℝ) → ℝ :=
  fun x y ↦ traceObjective plant Q R x.1 x.2 y.1 y.2

private lemma bddAbove_traceObjective (plant : LtvPlant T d m p)
    (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ) (R : Fin T → Matrix (Fin m) (Fin m) ℝ)
    {Y : Set (Matrix (Fin (T + 1) × Fin d) (Fin (T + 1) × Fin d) ℝ ×
      Matrix (Fin T × Fin p) (Fin T × Fin p) ℝ)}
    (hY_comp : IsCompact Y)
    (x : Matrix (Fin T × Fin m) (Fin T × Fin p) ℝ × EuclideanSpace ℝ (Fin T × Fin m)) :
    BddAbove ((fun y ↦ traceObjective plant Q R x.1 x.2 y.1 y.2) '' Y) :=
  (hY_comp.image_of_continuousOn
    ((continuous_traceObjective plant Q R).comp
      (continuous_const.prodMk continuous_id)).continuousOn).bddAbove

private lemma bddBelow_traceObjective_of_posSemidef (plant : LtvPlant T d m p)
    (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ) (R : Fin T → Matrix (Fin m) (Fin m) ℝ)
    (hQ : ∀ t, (Q t).PosSemidef) (hR : ∀ t, (R t).PosSemidef)
    {Y : Set (Matrix (Fin (T + 1) × Fin d) (Fin (T + 1) × Fin d) ℝ ×
      Matrix (Fin T × Fin p) (Fin T × Fin p) ℝ)}
    (hY_psd : ∀ y ∈ Y, y.1.PosSemidef ∧ y.2.PosSemidef) :
    ∀ y ∈ Y,
      BddBelow ((fun x : Matrix (Fin T × Fin m) (Fin T × Fin p) ℝ ×
          EuclideanSpace ℝ (Fin T × Fin m) ↦
        traceObjective plant Q R x.1 x.2 y.1 y.2) '' tracePrimalSet T m p) := by
  intro y hy
  refine ⟨0, ?_⟩
  rintro _ ⟨⟨U, q⟩, _, rfl⟩
  exact traceObjective_nonneg plant Q R hQ hR U q (hY_psd y hy).1 (hY_psd y hy).2

private lemma sion_trace_minimax_attainment_of_compact (plant : LtvPlant T d m p)
    (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ) (R : Fin T → Matrix (Fin m) (Fin m) ℝ)
    (hQ : ∀ t, (Q t).PosSemidef) (hR : ∀ t, (R t).PosDef)
    {Y : Set (Matrix (Fin (T + 1) × Fin d) (Fin (T + 1) × Fin d) ℝ ×
      Matrix (Fin T × Fin p) (Fin T × Fin p) ℝ)}
    (hY_ne : Y.Nonempty) (hY_conv : Convex ℝ Y) (hY_comp : IsCompact Y)
    (hY_psd : ∀ y ∈ Y, y.1.PosSemidef ∧ y.2.PosSemidef) :
    ∃ yStar ∈ Y,
      sInf ((fun x : Matrix (Fin T × Fin m) (Fin T × Fin p) ℝ ×
          EuclideanSpace ℝ (Fin T × Fin m) ↦
          traceObjective plant Q R x.1 x.2 yStar.1 yStar.2) '' tracePrimalSet T m p) =
        GameTheory.minimaxValue (tracePrimalSet T m p) Y
          (fun x y ↦ traceObjective plant Q R x.1 x.2 y.1 y.2) ∧
        GameTheory.maximinValue (tracePrimalSet T m p) Y
          (fun x y ↦ traceObjective plant Q R x.1 x.2 y.1 y.2) =
        GameTheory.minimaxValue (tracePrimalSet T m p) Y
          (fun x y ↦ traceObjective plant Q R x.1 x.2 y.1 y.2) := by
  let Xfin := tracePrimalSet T m p
  let Lfin := tracePayoff plant Q R
  have hRpsd : ∀ t, (R t).PosSemidef := fun t ↦ (hR t).posSemidef
  have hX_ne : Xfin.Nonempty := ⟨(0, 0), (causalLinSubmodule T m p).zero_mem, Set.mem_univ _⟩
  have hbdd_below : ∀ y ∈ Y, BddBelow ((fun x ↦ Lfin x y) '' Xfin) :=
    bddBelow_traceObjective_of_posSemidef plant Q R hQ hRpsd hY_psd
  have hcont := continuous_traceObjective plant Q R
  have hlsc : ∀ y ∈ Y, LowerSemicontinuousOn (fun x ↦ Lfin x y) Xfin := fun y _ ↦
    (hcont.comp (continuous_id.prodMk continuous_const)).continuousOn.lowerSemicontinuousOn
  have hqconv : ∀ y ∈ Y, QuasiconvexOn ℝ Xfin (fun x ↦ Lfin x y) := fun y hy ↦
    (convexOn_traceObjective plant Q R hQ hRpsd (hY_psd y hy).1 (hY_psd y hy).2).quasiconvexOn
  have husc : ∀ x ∈ Xfin, UpperSemicontinuousOn (fun y ↦ Lfin x y) Y := fun x _ ↦
    (hcont.comp (continuous_const.prodMk continuous_id)).continuousOn.upperSemicontinuousOn
  have hqconc : ∀ x ∈ Xfin, QuasiconcaveOn ℝ Y (fun y ↦ Lfin x y) := fun x _ ↦
    (concaveOn_traceObjective_of_convex plant Q R x.1 x.2 hY_conv).quasiconcaveOn
  exact Optimization.exists_sInf_eq_minimaxValue_of_quasiconvexOn
    hX_ne hY_ne hY_comp hbdd_below hlsc hqconv husc hqconc

private lemma posDef_sub_smul_one_posSemidef {ι : Type*} [Finite ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    ∃ δ : ℝ, 0 < δ ∧ (A - δ • (1 : Matrix ι ι ℝ)).PosSemidef := by
  have : Fintype ι := Fintype.ofFinite ι
  by_cases hne : (Finset.univ : Finset ι).Nonempty
  · let b := hA.isHermitian.eigenvectorBasis
    let ev := hA.isHermitian.eigenvalues
    let δ : ℝ := Finset.inf' Finset.univ hne ev
    have hδpos : 0 < δ := (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hA.eigenvalues_pos i
    refine ⟨δ, hδpos, ?_⟩
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hA.isHermitian.sub (Matrix.isHermitian_one.smul (star_trivial _)), fun x ↦ ?_⟩
    let u : EuclideanSpace ℝ ι := WithLp.toLp 2 x
    have hu : u = ∑ j, ⟪b j, u⟫ • b j := by
      simpa [OrthonormalBasis.repr_apply_apply] using (b.sum_repr u).symm
    have hquad_u : ⟪u, A.toEuclideanLin u⟫ = ∑ j, ev j * ‖⟪b j, u⟫‖ ^ 2 := by
      conv_lhs => rw [hu]
      exact Matrix.IsHermitian.inner_toEuclideanLin_sum_smul_eigenvectorBasis hA.isHermitian _
    have hnorm : ∑ j, ‖⟪b j, u⟫‖ ^ 2 = ‖u‖ ^ 2 := by
      simpa [real_inner_comm] using b.sum_sq_norm_inner_right u
    have hquad_dot : star x ⬝ᵥ A *ᵥ x = ⟪u, A.toEuclideanLin u⟫ := by
      simp only [u, star_trivial, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        PiLp.inner_apply, RCLike.inner_apply', conj_trivial, dotProduct, mulVec]
    have hnorm_dot : star x ⬝ᵥ x = ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq u]
      simp only [u, star_trivial, dotProduct, Real.norm_eq_abs, sq_abs]
      simp only [sq]
    have hle : δ * (star x ⬝ᵥ x) ≤ star x ⬝ᵥ A *ᵥ x := by
      rw [hquad_dot, hnorm_dot, hquad_u, ← hnorm, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
        (Finset.inf'_le _ (Finset.mem_univ i)) (sq_nonneg _)
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul]
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty, Finset.univ_eq_empty_iff] at hne
    refine ⟨1, one_pos, ?_⟩
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x ↦ by simp⟩
    ext i j
    exact False.elim (hne.false i)

private lemma lowerSemicontinuous_sSup_traceObjective (plant : LtvPlant T d m p)
    (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ) (R : Fin T → Matrix (Fin m) (Fin m) ℝ)
    {Y : Set (Matrix (Fin (T + 1) × Fin d) (Fin (T + 1) × Fin d) ℝ ×
      Matrix (Fin T × Fin p) (Fin T × Fin p) ℝ)}
    (hY_ne : Y.Nonempty) (hY_comp : IsCompact Y) :
    LowerSemicontinuous fun
      (x : Matrix (Fin T × Fin m) (Fin T × Fin p) ℝ × EuclideanSpace ℝ (Fin T × Fin m)) ↦
      sSup ((fun y ↦ traceObjective plant Q R x.1 x.2 y.1 y.2) '' Y) := by
  let X := Matrix (Fin T × Fin m) (Fin T × Fin p) ℝ × EuclideanSpace ℝ (Fin T × Fin m)
  have hcont := continuous_traceObjective plant Q R
  have hbdd : ∀ x : X, BddAbove ((fun y ↦ traceObjective plant Q R x.1 x.2 y.1 y.2) '' Y) :=
    fun x ↦
      (hY_comp.image_of_continuousOn
        (hcont.comp (continuous_const.prodMk continuous_id)).continuousOn).bddAbove
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro c
  have heq : (fun x : X ↦ sSup ((fun y ↦ traceObjective plant Q R x.1 x.2 y.1 y.2) '' Y)) ⁻¹'
      Set.Ioi c =
      ⋃ y ∈ Y, ((fun x : X ↦ traceObjective plant Q R x.1 x.2 y.1 y.2) ⁻¹' Set.Ioi c) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_iUnion, exists_prop]
    constructor
    · intro hlt
      obtain ⟨_, ⟨y, hy, rfl⟩, hy_lt⟩ := exists_lt_of_lt_csSup (hY_ne.image _) hlt
      exact ⟨y, hy, hy_lt⟩
    · rintro ⟨y, hy, hlt⟩
      exact lt_of_lt_of_le hlt (le_csSup (hbdd x) ⟨y, hy, rfl⟩)
  rw [heq]
  exact isOpen_biUnion fun y _ ↦
    isOpen_Ioi.preimage
      (hcont.comp (continuous_id.prodMk (continuous_const : Continuous fun _ : X ↦ y)))

private lemma coercivity_traceObjective (plant : LtvPlant T d m p)
    (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ) (R : Fin T → Matrix (Fin m) (Fin m) ℝ)
    (hQ : ∀ t, (Q t).PosSemidef) (hR : ∀ t, (R t).PosDef)
    {W₀ : Matrix (Fin (T + 1) × Fin d) (Fin (T + 1) × Fin d) ℝ}
    {V₀ : Matrix (Fin T × Fin p) (Fin T × Fin p) ℝ}
    (hW₀ : W₀.PosDef) (hV₀ : V₀.PosDef) :
    ∃ k δM C₀ : ℝ, 0 < k ∧ 0 < δM ∧ 0 ≤ C₀ ∧
      ∀ (U : Matrix (Fin T × Fin m) (Fin T × Fin p) ℝ)
        (q : EuclideanSpace ℝ (Fin T × Fin m)),
        k * (∑ a : Fin T × Fin m, ∑ b : Fin T × Fin p, U a b ^ 2) - C₀ + δM * ‖q‖ ^ 2 ≤
          traceObjective plant Q R U q W₀ V₀ := by
  let M := traceMatrixM plant Q R
  let S₀ := stackedD plant * W₀ * (stackedD plant)ᵀ + V₀
  let B₀ := (stackedH plant)ᵀ * stackedQ Q * stackedG plant * W₀ * (stackedD plant)ᵀ
  have hM : M.PosDef := posDef_traceMatrixM plant Q R hQ hR
  have hDWD : (stackedD plant * W₀ * (stackedD plant)ᵀ).PosSemidef := by
    simpa [Matrix.transpose_transpose] using
      posSemidef_conj_transpose hW₀.posSemidef (stackedD (T := T) plant)ᵀ
  have hS₀ : S₀.PosDef := by
    have h := hV₀.add_posSemidef hDWD
    rwa [add_comm V₀ _] at h
  obtain ⟨δM, hδM, hMsub⟩ := posDef_sub_smul_one_posSemidef hM
  obtain ⟨δS, hδS, hSsub⟩ := posDef_sub_smul_one_posSemidef hS₀
  let k : ℝ := δS * δM / 2
  have hkpos : 0 < k := by positivity
  let C₀ : ℝ := ∑ a : Fin T × Fin m, ∑ b : Fin T × Fin p, B₀ a b ^ 2 / k
  have hC₀_nn : 0 ≤ C₀ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  refine ⟨k, δM, C₀, hkpos, hδM, hC₀_nn, fun U q ↦ ?_⟩
  have hUMU : (Uᵀ * M * U).PosSemidef := posSemidef_conj_transpose hM.posSemidef U
  have hUUt : (U * Uᵀ).PosSemidef := by
    have h := posSemidef_conj_transpose (Matrix.PosSemidef.one (n := Fin T × Fin p) (R := ℝ)) Uᵀ
    simpa only [Matrix.transpose_transpose, Matrix.mul_one] using h
  have htr1 : δS * (Uᵀ * M * U).trace ≤ (Uᵀ * M * U * S₀).trace := by
    have h := trace_mul_nonneg_of_posSemidef hUMU hSsub
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub,
      Matrix.trace_smul, smul_eq_mul] at h
    linarith
  have htr2 : δM * (U * Uᵀ).trace ≤ (M * (U * Uᵀ)).trace := by
    have h := trace_mul_nonneg_of_posSemidef hMsub hUUt
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub,
      Matrix.trace_smul, smul_eq_mul] at h
    linarith
  have htr_comm : (M * (U * Uᵀ)).trace = (Uᵀ * M * U).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (M * U) Uᵀ, ← Matrix.mul_assoc]
  have hUUt_eq : (U * Uᵀ).trace =
      ∑ a : Fin T × Fin m, ∑ b : Fin T × Fin p, U a b ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
  have hquadU : (δS * δM) * (∑ a : Fin T × Fin m, ∑ b : Fin T × Fin p, U a b ^ 2) ≤
      (Uᵀ * M * U * S₀).trace := by
    rw [hUUt_eq, htr_comm] at htr2
    calc (δS * δM) * (∑ a : Fin T × Fin m, ∑ b : Fin T × Fin p, U a b ^ 2)
        = δS * (δM * ∑ a : Fin T × Fin m, ∑ b : Fin T × Fin p, U a b ^ 2) := mul_assoc _ _ _
      _ ≤ δS * (Uᵀ * M * U).trace := mul_le_mul_of_nonneg_left htr2 hδS.le
      _ ≤ (Uᵀ * M * U * S₀).trace := htr1
  have hlinB : -k * (∑ a : Fin T × Fin m, ∑ b : Fin T × Fin p, U a b ^ 2) - C₀ ≤
      2 * (Uᵀ * B₀).trace := by
    have htrB : 2 * (Uᵀ * B₀).trace =
        ∑ a : Fin T × Fin m, ∑ b : Fin T × Fin p, 2 * (U a b * B₀ a b) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Finset.mul_sum]
      rw [Finset.sum_comm]
    have hpt : ∀ a b, -(k * U a b ^ 2) - B₀ a b ^ 2 / k ≤ 2 * (U a b * B₀ a b) := by
      intro a b
      have hsq : 0 ≤ (k * U a b + B₀ a b) ^ 2 / k := div_nonneg (sq_nonneg _) hkpos.le
      have hid : (k * U a b + B₀ a b) ^ 2 / k =
          k * U a b ^ 2 + 2 * (U a b * B₀ a b) + B₀ a b ^ 2 / k := by
        field_simp; ring
      linarith
    rw [htrB, neg_mul, Finset.mul_sum]
    calc -(∑ a, k * ∑ b, U a b ^ 2) - C₀
        = ∑ a, ∑ b, (-(k * U a b ^ 2) - B₀ a b ^ 2 / k) := by
            simp only [C₀, Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
      _ ≤ ∑ a, ∑ b, 2 * (U a b * B₀ a b) :=
          Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ hpt a b
  have hq_lb : δM * ‖q‖ ^ 2 ≤ ⟪q, M.toEuclideanLin q⟫ := by
    have hq_pos : 0 ≤ ⟪q,
        (M - δM • (1 : Matrix (Fin T × Fin m) (Fin T × Fin m) ℝ)).toEuclideanLin q⟫ :=
      inner_toEuclideanLin_nonneg_of_posSemidef hMsub q
    simp only [map_sub, map_smul, Matrix.toLpLin_one, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.id_apply, inner_sub_right, inner_smul_right,
      real_inner_self_eq_norm_sq] at hq_pos
    linarith
  have hG_nn : 0 ≤ ((stackedG plant)ᵀ * stackedQ Q * stackedG plant * W₀).trace :=
    trace_mul_nonneg_of_posSemidef
      (posSemidef_conj_transpose (posSemidef_stackedQ hQ) (stackedG plant)) hW₀.posSemidef
  have h2k : (δS * δM) * (∑ a : Fin T × Fin m, ∑ b : Fin T × Fin p, U a b ^ 2) =
      2 * (k * ∑ a : Fin T × Fin m, ∑ b : Fin T × Fin p, U a b ^ 2) := by
    dsimp only [k]; ring
  rw [h2k] at hquadU
  calc k * (∑ a : Fin T × Fin m, ∑ b : Fin T × Fin p, U a b ^ 2) - C₀ + δM * ‖q‖ ^ 2
      = 0 + (2 * (k * ∑ a : Fin T × Fin m, ∑ b : Fin T × Fin p, U a b ^ 2) +
          (-k * ∑ a : Fin T × Fin m, ∑ b : Fin T × Fin p, U a b ^ 2 - C₀)) +
          δM * ‖q‖ ^ 2 := by ring
    _ ≤ ((stackedG plant)ᵀ * stackedQ Q * stackedG plant * W₀).trace +
          ((Uᵀ * M * U * S₀).trace + 2 * (Uᵀ * B₀).trace) +
          ⟪q, M.toEuclideanLin q⟫ :=
        add_le_add (add_le_add hG_nn (add_le_add hquadU hlinB)) hq_lb
    _ = ((stackedG plant)ᵀ * stackedQ Q * stackedG plant * W₀).trace +
          (Uᵀ * M * U * S₀).trace + 2 * (Uᵀ * B₀).trace + ⟪q, M.toEuclideanLin q⟫ := by ring
    _ = traceObjective plant Q R U q W₀ V₀ := by
        rw [traceObjective_def, trace_quad_expansion plant Q R hQ hW₀.isHermitian U V₀]

private lemma exists_min_traceObjective_sup_of_compact (plant : LtvPlant T d m p)
    (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ) (R : Fin T → Matrix (Fin m) (Fin m) ℝ)
    (hQ : ∀ t, (Q t).PosSemidef) (hR : ∀ t, (R t).PosDef)
    {Y : Set (Matrix (Fin (T + 1) × Fin d) (Fin (T + 1) × Fin d) ℝ ×
      Matrix (Fin T × Fin p) (Fin T × Fin p) ℝ)}
    (hY_comp : IsCompact Y)
    (hY_pd : ∃ y₀ ∈ Y, y₀.1.PosDef ∧ y₀.2.PosDef) :
    ∃ Ustar ∈ causalLinSubmodule T m p,
      ∀ x ∈ tracePrimalSet T m p,
        sSup ((fun y ↦ traceObjective plant Q R Ustar 0 y.1 y.2) '' Y) ≤
          sSup ((fun y ↦ traceObjective plant Q R x.1 x.2 y.1 y.2) '' Y) := by
  let Xfin := tracePrimalSet T m p
  let Lfin := tracePayoff plant Q R
  obtain ⟨⟨W₀, V₀⟩, hW₀V₀, hW₀, hV₀⟩ := hY_pd
  have hY_ne : Y.Nonempty := ⟨(W₀, V₀), hW₀V₀⟩
  have hbdd_above : ∀ x, BddAbove ((fun y ↦ Lfin x y) '' Y) :=
    bddAbove_traceObjective plant Q R hY_comp
  let φ : Matrix (Fin T × Fin m) (Fin T × Fin p) ℝ × EuclideanSpace ℝ (Fin T × Fin m) → ℝ :=
    fun x ↦ sSup ((fun y ↦ Lfin x y) '' Y)
  have hφ_lsc : LowerSemicontinuous φ :=
    lowerSemicontinuous_sSup_traceObjective plant Q R hY_ne hY_comp
  obtain ⟨k, δM, C₀, hkpos, hδM, hC₀_nn, hcoercive⟩ :=
    coercivity_traceObjective plant Q R hQ hR hW₀ hV₀
  let M₀ : ℝ := max (φ (0, 0) + C₀ + 1) 1
  have hM₀_gt : φ (0, 0) + C₀ < M₀ := by
    linarith [le_max_left (φ (0, 0) + C₀ + 1) 1]
  let Rbox : ℝ := max 1 (max (M₀ / k) (M₀ / δM))
  have hR1 : 1 ≤ Rbox := le_max_left _ _
  have hRk : M₀ / k ≤ Rbox := (le_max_left _ _).trans (le_max_right _ _)
  have hRδ : M₀ / δM ≤ Rbox := (le_max_right _ _).trans (le_max_right _ _)
  have hRpos : 0 < Rbox := lt_of_lt_of_le one_pos hR1
  let Kbox : Set (Matrix (Fin T × Fin m) (Fin T × Fin p) ℝ ×
      EuclideanSpace ℝ (Fin T × Fin m)) :=
    (Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ Set.Icc (-Rbox) Rbox) ×ˢ
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin T × Fin m)) Rbox
  have hKbox_comp : IsCompact Kbox :=
    (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
      (isCompact_closedBall 0 Rbox)
  have hXfin_closed : IsClosed Xfin :=
    (causalLinSubmodule T m p).isClosed_of_finiteDimensional.prod isClosed_univ
  have hXK_comp : IsCompact (Xfin ∩ Kbox) :=
    hKbox_comp.of_isClosed_subset (hXfin_closed.inter hKbox_comp.isClosed) Set.inter_subset_right
  have h00_mem : ((0 : Matrix (Fin T × Fin m) (Fin T × Fin p) ℝ),
      (0 : EuclideanSpace ℝ (Fin T × Fin m))) ∈ Xfin ∩ Kbox := by
    refine ⟨⟨(causalLinSubmodule T m p).zero_mem, Set.mem_univ _⟩, ⟨?_, ?_⟩⟩
    · intro _ _ _ _
      simp only [Matrix.zero_apply]
      exact ⟨by linarith, hRpos.le⟩
    · exact Metric.mem_closedBall_self hRpos.le
  obtain ⟨⟨Ustar, qmin⟩, hUq_mem, hMin⟩ :=
    (hφ_lsc.lowerSemicontinuousOn (Xfin ∩ Kbox)).exists_isMinOn ⟨(0, 0), h00_mem⟩ hXK_comp
  have houtside : ∀ U q, (U, q) ∉ Kbox → φ (0, 0) < φ (U, q) := by
    intro U q hnot
    have hLφ : Lfin (U, q) (W₀, V₀) ≤ φ (U, q) :=
      le_csSup (hbdd_above (U, q)) ⟨(W₀, V₀), hW₀V₀, rfl⟩
    have hgt : M₀ - C₀ ≤ Lfin (U, q) (W₀, V₀) := by
      have hsq_nn : 0 ≤ ∑ a : Fin T × Fin m, ∑ b : Fin T × Fin p, U a b ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hq_nn : 0 ≤ δM * ‖q‖ ^ 2 := mul_nonneg hδM.le (sq_nonneg _)
      have hc := hcoercive U q
      by_cases hUin : U ∈ Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ Set.Icc (-Rbox) Rbox
      · have hqout : ¬ (q ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin T × Fin m)) Rbox) :=
          fun hq ↦ hnot ⟨hUin, hq⟩
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at hqout
        have hRsq : Rbox ≤ Rbox * Rbox := le_mul_of_one_le_left hRpos.le hR1
        have hqsq : Rbox * Rbox < ‖q‖ ^ 2 := by nlinarith
        have hMle : M₀ ≤ δM * ‖q‖ ^ 2 := by
          calc M₀ = δM * (M₀ / δM) := (mul_div_cancel₀ M₀ hδM.ne').symm
            _ ≤ δM * Rbox := mul_le_mul_of_nonneg_left hRδ hδM.le
            _ ≤ δM * ‖q‖ ^ 2 := mul_le_mul_of_nonneg_left (hRsq.trans hqsq.le) hδM.le
        have hk_nn : 0 ≤ k * ∑ a : Fin T × Fin m, ∑ b : Fin T × Fin p, U a b ^ 2 :=
          mul_nonneg hkpos.le hsq_nn
        linarith
      · change ¬ (∀ a ∈ Set.univ, ∀ b ∈ Set.univ, U a b ∈ Set.Icc (-Rbox) Rbox) at hUin
        simp only [Set.mem_univ, true_implies, Set.mem_Icc, not_forall, not_and, not_le] at hUin
        obtain ⟨a, b, hab⟩ := hUin
        have hRlt : Rbox < |U a b| := by
          by_cases hneg : U a b < -Rbox
          · rw [abs_of_neg (by linarith)]; linarith
          · push Not at hneg
            have hgt : Rbox < U a b := hab hneg
            rw [abs_of_nonneg (by linarith)]
            exact hgt
        have hRsq : Rbox ≤ Rbox * Rbox := le_mul_of_one_le_left hRpos.le hR1
        have hab_sq : Rbox * Rbox < U a b ^ 2 := by
          have : U a b ^ 2 = |U a b| * |U a b| := by rw [← sq, sq_abs]
          rw [this]
          nlinarith
        have hsingle : U a b ^ 2 ≤ ∑ a' : Fin T × Fin m, ∑ b' : Fin T × Fin p, U a' b' ^ 2 :=
          (Finset.single_le_sum (f := fun b' ↦ U a b' ^ 2) (fun _ _ ↦ sq_nonneg _)
            (Finset.mem_univ b)).trans
            (Finset.single_le_sum (f := fun a' ↦ ∑ b' : Fin T × Fin p, U a' b' ^ 2)
              (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ a))
        have hMle : M₀ ≤ k * ∑ a' : Fin T × Fin m, ∑ b' : Fin T × Fin p, U a' b' ^ 2 := by
          calc M₀ = k * (M₀ / k) := (mul_div_cancel₀ M₀ hkpos.ne').symm
            _ ≤ k * Rbox := mul_le_mul_of_nonneg_left hRk hkpos.le
            _ ≤ k * U a b ^ 2 := mul_le_mul_of_nonneg_left (hRsq.trans hab_sq.le) hkpos.le
            _ ≤ k * ∑ a' : Fin T × Fin m, ∑ b' : Fin T × Fin p, U a' b' ^ 2 :=
                mul_le_mul_of_nonneg_left hsingle hkpos.le
        linarith
    linarith
  have hMin_all : ∀ x ∈ Xfin, φ (Ustar, qmin) ≤ φ x := by
    intro x hx
    by_cases hxK : x ∈ Kbox
    · exact hMin ⟨hx, hxK⟩
    · exact (hMin h00_mem).trans (houtside x.1 x.2 hxK).le
  have hM : (traceMatrixM plant Q R).PosDef := posDef_traceMatrixM plant Q R hQ hR
  have hq0 : φ (Ustar, 0) ≤ φ (Ustar, qmin) := by
    refine csSup_le (Set.Nonempty.image _ hY_ne) ?_
    rintro _ ⟨y, hy, rfl⟩
    have hle : Lfin (Ustar, 0) y ≤ Lfin (Ustar, qmin) y := by
      dsimp only [Lfin]
      simp only [traceObjective_def, inner_zero_left, add_zero]
      linarith [inner_toEuclideanLin_nonneg_of_posSemidef hM.posSemidef qmin]
    exact hle.trans (le_csSup (hbdd_above (Ustar, qmin)) ⟨y, hy, rfl⟩)
  exact ⟨Ustar, hUq_mem.1.1, fun x hx ↦ hq0.trans (hMin_all x hx)⟩

private lemma exists_isSaddlePointOn_traceObjective_of_compact (plant : LtvPlant T d m p)
    (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ) (R : Fin T → Matrix (Fin m) (Fin m) ℝ)
    (hQ : ∀ t, (Q t).PosSemidef) (hR : ∀ t, (R t).PosDef)
    {Y : Set (Matrix (Fin (T + 1) × Fin d) (Fin (T + 1) × Fin d) ℝ ×
      Matrix (Fin T × Fin p) (Fin T × Fin p) ℝ)}
    (hY_conv : Convex ℝ Y) (hY_comp : IsCompact Y)
    (hY_psd : ∀ y ∈ Y, y.1.PosSemidef ∧ y.2.PosSemidef)
    (hY_pd : ∃ y₀ ∈ Y, y₀.1.PosDef ∧ y₀.2.PosDef) :
    ∃ Ustar ∈ causalLinSubmodule T m p,
      ∃ yStar ∈ Y,
        IsSaddlePointOn (tracePrimalSet T m p) Y (tracePayoff plant Q R) (Ustar, 0) yStar := by
  let Xfin := tracePrimalSet T m p
  let Lfin := tracePayoff plant Q R
  have hRpsd : ∀ t, (R t).PosSemidef := fun t ↦ (hR t).posSemidef
  have hY_ne : Y.Nonempty := let ⟨y₀, hy₀, _⟩ := hY_pd; ⟨y₀, hy₀⟩
  obtain ⟨yStar, hyStar, hMinStar, _⟩ :=
    sion_trace_minimax_attainment_of_compact plant Q R hQ hR hY_ne hY_conv hY_comp hY_psd
  obtain ⟨Ustar, hUstar, hUmin⟩ :=
    exists_min_traceObjective_sup_of_compact plant Q R hQ hR hY_comp hY_pd
  have hX_ne : Xfin.Nonempty := ⟨(0, 0), (causalLinSubmodule T m p).zero_mem, Set.mem_univ _⟩
  have hbdd_above : ∀ x ∈ Xfin, BddAbove ((fun y ↦ Lfin x y) '' Y) := fun x _ ↦
    bddAbove_traceObjective plant Q R hY_comp x
  have hbdd_below : ∀ y ∈ Y, BddBelow ((fun x ↦ Lfin x y) '' Xfin) :=
    bddBelow_traceObjective_of_posSemidef plant Q R hQ hRpsd hY_psd
  have hsup_eq_minimax :
      sSup ((fun y ↦ Lfin (Ustar, 0) y) '' Y) = GameTheory.minimaxValue Xfin Y Lfin := by
    rw [GameTheory.minimaxValue_def]
    refine le_antisymm ?_ ?_
    · refine le_csInf (hX_ne.image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      exact hUmin x hx
    · have hBdd : BddBelow ((fun x ↦ sSup ((fun y ↦ Lfin x y) '' Y)) '' Xfin) :=
        ⟨sSup ((fun y ↦ Lfin (Ustar, 0) y) '' Y), by
          rintro _ ⟨x, hx, rfl⟩
          exact hUmin x hx⟩
      exact csInf_le hBdd ⟨(Ustar, 0), ⟨hUstar, Set.mem_univ _⟩, rfl⟩
  refine ⟨Ustar, hUstar, yStar, hyStar, fun x hx y hy ↦ ?_⟩
  have h1 : Lfin (Ustar, 0) y ≤ sSup ((fun y' ↦ Lfin (Ustar, 0) y') '' Y) :=
    le_csSup (hbdd_above (Ustar, 0) ⟨hUstar, Set.mem_univ _⟩) ⟨y, hy, rfl⟩
  have h2 : sInf ((fun x' ↦ Lfin x' yStar) '' Xfin) ≤ Lfin x yStar :=
    csInf_le (hbdd_below yStar hyStar) ⟨x, hx, rfl⟩
  exact (h1.trans_eq (hsup_eq_minimax.trans hMinStar.symm)).trans h2

/-- Existence of a saddle point `(Ustar, 0) × (Wstar, Vstar)` for the finite-dimensional trace
game on `(causalLinSubmodule T m p ×ˢ Set.univ) × (covMatrixSetW ×ˢ covMatrixSetV)` for `0 ≤ ε`. -/
theorem exists_isSaddlePointOn_traceObjective (plant : LtvPlant T d m p)
    (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ) (R : Fin T → Matrix (Fin m) (Fin m) ℝ)
    (Sx Sw Xhat₀ : Matrix (Fin d) (Fin d) ℝ) (What : Fin T → Matrix (Fin d) (Fin d) ℝ)
    (Sv : Matrix (Fin p) (Fin p) ℝ) (Vhat : Fin T → Matrix (Fin p) (Fin p) ℝ)
    (ε ρ₀ : ℝ) (ρw ρv : Fin T → ℝ)
    (hSx : Sx.PosDef) (hSw : Sw.PosDef) (hSv : Sv.PosDef)
    (hXhat₀ : Xhat₀.PosDef) (hWhat : ∀ t, (What t).PosDef) (hVhat : ∀ t, (Vhat t).PosDef)
    (hQ : ∀ t, (Q t).PosSemidef) (hR : ∀ t, (R t).PosDef)
    (hε : 0 ≤ ε) (hρ₀ : trueMinRadius Sx Xhat₀ ε ≤ ρ₀)
    (hρw : ∀ t, trueMinRadius Sw (What t) ε ≤ ρw t)
    (hρv : ∀ t, trueMinRadius Sv (Vhat t) ε ≤ ρv t) :
    ∃ Ustar ∈ causalLinSubmodule T m p,
      ∃ Wstar ∈ covMatrixSetW Sx Sw Xhat₀ What ε ρ₀ ρw,
      ∃ Vstar ∈ covMatrixSetV Sv Vhat ε ρv,
        IsSaddlePointOn
          ((causalLinSubmodule T m p : Set _) ×ˢ Set.univ)
          (covMatrixSetW Sx Sw Xhat₀ What ε ρ₀ ρw ×ˢ covMatrixSetV Sv Vhat ε ρv)
          (fun x y ↦ traceObjective plant Q R x.1 x.2 y.1 y.2)
          (Ustar, 0) (Wstar, Vstar) ∧
        traceLowerValue plant Q R Sx Sw Xhat₀ What Sv Vhat ε ρ₀ ρw ρv =
          traceObjective plant Q R Ustar 0 Wstar Vstar ∧
        traceUpperValue plant Q R Sx Sw Xhat₀ What Sv Vhat ε ρ₀ ρw ρv =
          traceObjective plant Q R Ustar 0 Wstar Vstar := by
  let Xfin := tracePrimalSet T m p
  let Yfin := traceDualSet Sx Sw Xhat₀ What Sv Vhat ε ρ₀ ρw ρv
  let Lfin := tracePayoff plant Q R
  have hRpsd : ∀ t, (R t).PosSemidef := fun t ↦ (hR t).posSemidef
  have hρ₀_nn : 0 ≤ ρ₀ := (trueMinRadius_nonneg hSx hXhat₀ hε).trans hρ₀
  have hρw_nn : ∀ t, 0 ≤ ρw t := fun t ↦ (trueMinRadius_nonneg hSw (hWhat t) hε).trans (hρw t)
  have hρv_nn : ∀ t, 0 ≤ ρv t := fun t ↦ (trueMinRadius_nonneg hSv (hVhat t) hε).trans (hρv t)
  have hYfin_pd_all : ∀ y ∈ Yfin, y.1.PosDef ∧ y.2.PosDef := fun _ hy ↦
    ⟨posDef_of_mem_covMatrixSetW hy.1, posDef_of_mem_covMatrixSetV hy.2⟩
  have hYfin_psd : ∀ y ∈ Yfin, y.1.PosSemidef ∧ y.2.PosSemidef := fun y hy ↦
    ⟨(hYfin_pd_all y hy).1.posSemidef, (hYfin_pd_all y hy).2.posSemidef⟩
  have hbdd_below : ∀ y ∈ Yfin, BddBelow ((fun x ↦ Lfin x y) '' Xfin) :=
    bddBelow_traceObjective_of_posSemidef plant Q R hQ hRpsd hYfin_psd
  have hYfin_ne : Yfin.Nonempty :=
    ((covMatrixSetW_nonempty_iff hSx hSw hXhat₀ hWhat hε ρ₀ ρw).mpr ⟨hρ₀, hρw⟩).prod
      ((covMatrixSetV_nonempty_iff hSv hVhat hε ρv).mpr hρv)
  have hmain :
      ∃ Ustar ∈ causalLinSubmodule T m p,
        ∃ Wstar ∈ covMatrixSetW Sx Sw Xhat₀ What ε ρ₀ ρw,
        ∃ Vstar ∈ covMatrixSetV Sv Vhat ε ρv,
          IsSaddlePointOn Xfin Yfin Lfin (Ustar, 0) (Wstar, Vstar) ∧
          ∀ x ∈ Xfin, BddAbove ((fun y ↦ Lfin x y) '' Yfin) := by
    rcases eq_or_lt_of_le hε with rfl | hε_pos
    · let Ypsd := covMatrixSetWPSD Xhat₀ What ρ₀ ρw ×ˢ covMatrixSetVPSD Vhat ρv
      have hsub : Yfin ⊆ Ypsd := Set.prod_mono
        (covMatrixSetW_zero_subset_covMatrixSetWPSD Sx Sw Xhat₀ What ρ₀ ρw)
        (covMatrixSetV_zero_subset_covMatrixSetVPSD Sv Vhat ρv)
      have hYpsd_conv : Convex ℝ Ypsd :=
        (convex_covMatrixSetWPSD hXhat₀ hWhat hρ₀_nn hρw_nn).prod
          (convex_covMatrixSetVPSD hVhat hρv_nn)
      have hYpsd_comp : IsCompact Ypsd :=
        (isCompact_covMatrixSetWPSD hXhat₀ hWhat ρ₀ ρw).prod
          (isCompact_covMatrixSetVPSD hVhat ρv)
      have hYpsd_psd : ∀ y ∈ Ypsd, y.1.PosSemidef ∧ y.2.PosSemidef := fun _ hy ↦
        ⟨posSemidef_of_mem_covMatrixSetWPSD hy.1, posSemidef_of_mem_covMatrixSetVPSD hy.2⟩
      have hYpsd_pd : ∃ y₀ ∈ Ypsd, y₀.1.PosDef ∧ y₀.2.PosDef :=
        let ⟨y₀, hy₀⟩ := hYfin_ne; ⟨y₀, hsub hy₀, hYfin_pd_all y₀ hy₀⟩
      obtain ⟨Ustar, hUstar, ⟨Wpsd, Vpsd⟩, hWVpsd, hsaddle_psd⟩ :=
        exists_isSaddlePointOn_traceObjective_of_compact plant Q R hQ hR
          hYpsd_conv hYpsd_comp hYpsd_psd hYpsd_pd
      obtain ⟨Wstar, hWstar, hWsub⟩ :=
        exists_posDef_ge_of_mem_covMatrixSetWPSD hSx hSw hXhat₀ hWhat hWVpsd.1
      obtain ⟨Vstar, hVstar, hVsub⟩ :=
        exists_posDef_ge_of_mem_covMatrixSetVPSD hSv hVhat hWVpsd.2
      have hXstar : (Ustar, (0 : EuclideanSpace ℝ (Fin T × Fin m))) ∈ Xfin :=
        ⟨hUstar, Set.mem_univ _⟩
      refine ⟨Ustar, hUstar, Wstar, hWstar, Vstar, hVstar, fun x hx y hy ↦ ?_, fun x _ ↦
        (bddAbove_traceObjective plant Q R hYpsd_comp x).mono (Set.image_mono hsub)⟩
      exact (hsaddle_psd (Ustar, 0) hXstar y (hsub hy)).trans
        ((hsaddle_psd x hx (Wpsd, Vpsd) hWVpsd).trans
          (traceObjective_mono_of_posSemidef plant Q R hQ hRpsd x.1 x.2 hWsub hVsub))
    · have hYfin_conv : Convex ℝ Yfin :=
        (convex_covMatrixSetW hSx hSw hXhat₀ hWhat hε_pos.le hρ₀_nn hρw_nn).prod
          (convex_covMatrixSetV hSv hVhat hε_pos.le hρv_nn)
      have hYfin_comp : IsCompact Yfin :=
        (isCompact_covMatrixSetW hSx hSw hXhat₀ hWhat hε_pos ρ₀ ρw).prod
          (isCompact_covMatrixSetV hSv hVhat hε_pos ρv)
      have hYfin_pd : ∃ y₀ ∈ Yfin, y₀.1.PosDef ∧ y₀.2.PosDef :=
        let ⟨y₀, hy₀⟩ := hYfin_ne; ⟨y₀, hy₀, hYfin_pd_all y₀ hy₀⟩
      obtain ⟨Ustar, hUstar, ⟨Wstar, Vstar⟩, hWVstar, hsaddle⟩ :=
        exists_isSaddlePointOn_traceObjective_of_compact plant Q R hQ hR
          hYfin_conv hYfin_comp hYfin_psd hYfin_pd
      exact ⟨Ustar, hUstar, Wstar, hWVstar.1, Vstar, hWVstar.2, hsaddle, fun x _ ↦
        bddAbove_traceObjective plant Q R hYfin_comp x⟩
  obtain ⟨Ustar, hUstar, Wstar, hWstar, Vstar, hVstar, hsaddle, hbdd_above⟩ := hmain
  have hXstar : (Ustar, (0 : EuclideanSpace ℝ (Fin T × Fin m))) ∈ Xfin := ⟨hUstar, Set.mem_univ _⟩
  have hWVstar : (Wstar, Vstar) ∈ Yfin := ⟨hWstar, hVstar⟩
  refine ⟨Ustar, hUstar, Wstar, hWstar, Vstar, hVstar, hsaddle, ?_, ?_⟩
  · rw [traceLowerValue_eq_maximinValue]
    change GameTheory.maximinValue Xfin Yfin Lfin = Lfin (Ustar, 0) (Wstar, Vstar)
    exact GameTheory.maximinValue_eq_of_isSaddlePointOn hXstar hWVstar hsaddle hbdd_below
  · rw [traceUpperValue_eq_minimaxValue]
    change GameTheory.minimaxValue Xfin Yfin Lfin = Lfin (Ustar, 0) (Wstar, Vstar)
    exact GameTheory.minimaxValue_eq_of_isSaddlePointOn hXstar hWVstar hsaddle hbdd_above

/-- Finite-dimensional Sion minimax strong duality for `0 ≤ ε`:
`traceLowerValue = traceUpperValue`. -/
theorem traceLowerValue_eq_traceUpperValue (plant : LtvPlant T d m p)
    (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ) (R : Fin T → Matrix (Fin m) (Fin m) ℝ)
    (Sx Sw Xhat₀ : Matrix (Fin d) (Fin d) ℝ) (What : Fin T → Matrix (Fin d) (Fin d) ℝ)
    (Sv : Matrix (Fin p) (Fin p) ℝ) (Vhat : Fin T → Matrix (Fin p) (Fin p) ℝ)
    (ε ρ₀ : ℝ) (ρw ρv : Fin T → ℝ)
    (hSx : Sx.PosDef) (hSw : Sw.PosDef) (hSv : Sv.PosDef)
    (hXhat₀ : Xhat₀.PosDef) (hWhat : ∀ t, (What t).PosDef) (hVhat : ∀ t, (Vhat t).PosDef)
    (hQ : ∀ t, (Q t).PosSemidef) (hR : ∀ t, (R t).PosDef)
    (hε : 0 ≤ ε) (hρ₀ : trueMinRadius Sx Xhat₀ ε ≤ ρ₀)
    (hρw : ∀ t, trueMinRadius Sw (What t) ε ≤ ρw t)
    (hρv : ∀ t, trueMinRadius Sv (Vhat t) ε ≤ ρv t) :
    traceLowerValue plant Q R Sx Sw Xhat₀ What Sv Vhat ε ρ₀ ρw ρv =
      traceUpperValue plant Q R Sx Sw Xhat₀ What Sv Vhat ε ρ₀ ρw ρv :=
  let ⟨_, _, _, _, _, _, _, h1, h2⟩ := exists_isSaddlePointOn_traceObjective plant Q R
    Sx Sw Xhat₀ What Sv Vhat ε ρ₀ ρw ρv hSx hSw hSv hXhat₀ hWhat hVhat hQ hR hε hρ₀ hρw hρv
  h1.trans h2.symm

/-- Existence of a pure Nash equilibrium for `GameTheory.zeroSumPayoff` on the finite-dimensional
trace game `(Xfin, Yfin)`. -/
theorem exists_isNashEquilibriumOn_traceObjective (plant : LtvPlant T d m p)
    (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ) (R : Fin T → Matrix (Fin m) (Fin m) ℝ)
    (Sx Sw Xhat₀ : Matrix (Fin d) (Fin d) ℝ) (What : Fin T → Matrix (Fin d) (Fin d) ℝ)
    (Sv : Matrix (Fin p) (Fin p) ℝ) (Vhat : Fin T → Matrix (Fin p) (Fin p) ℝ)
    (ε ρ₀ : ℝ) (ρw ρv : Fin T → ℝ)
    (hSx : Sx.PosDef) (hSw : Sw.PosDef) (hSv : Sv.PosDef)
    (hXhat₀ : Xhat₀.PosDef) (hWhat : ∀ t, (What t).PosDef) (hVhat : ∀ t, (Vhat t).PosDef)
    (hQ : ∀ t, (Q t).PosSemidef) (hR : ∀ t, (R t).PosDef)
    (hε : 0 ≤ ε) (hρ₀ : trueMinRadius Sx Xhat₀ ε ≤ ρ₀)
    (hρw : ∀ t, trueMinRadius Sw (What t) ε ≤ ρw t)
    (hρv : ∀ t, trueMinRadius Sv (Vhat t) ε ≤ ρv t) :
    ∃ Ustar ∈ causalLinSubmodule T m p,
      ∃ Wstar ∈ covMatrixSetW Sx Sw Xhat₀ What ε ρ₀ ρw,
      ∃ Vstar ∈ covMatrixSetV Sv Vhat ε ρv,
        GameTheory.IsNashEquilibriumOn
          (GameTheory.twoPlayerSet
            ((causalLinSubmodule T m p : Set _) ×ˢ Set.univ)
            (covMatrixSetW Sx Sw Xhat₀ What ε ρ₀ ρw ×ˢ covMatrixSetV Sv Vhat ε ρv))
          (GameTheory.zeroSumPayoff (fun x y ↦ traceObjective plant Q R x.1 x.2 y.1 y.2))
          (GameTheory.twoPlayerProfile (Ustar, 0) (Wstar, Vstar)) := by
  obtain ⟨Ustar, hUstar, Wstar, hWstar, Vstar, hVstar, hsaddle, _⟩ :=
    exists_isSaddlePointOn_traceObjective plant Q R Sx Sw Xhat₀ What Sv Vhat ε ρ₀ ρw ρv
      hSx hSw hSv hXhat₀ hWhat hVhat hQ hR hε hρ₀ hρw hρv
  exact ⟨Ustar, hUstar, Wstar, hWstar, Vstar, hVstar,
    (GameTheory.isNashEquilibriumOn_zeroSumPayoff_iff_isSaddlePointOn).mpr
      ⟨⟨hUstar, Set.mem_univ _⟩, ⟨hWstar, hVstar⟩, hsaddle⟩⟩

end FiniteDimSionDuality

section InfiniteGameTheorem1

variable {T d m p : ℕ}

/-- Equality of the infinite-dimensional Gelbrich upper bound and Gaussian lower bound in `ℝ≥0∞`. -/
theorem upperBoundValueENNReal_eq_lowerBoundValueENNReal (plant : LtvPlant T d m p)
    (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ) (R : Fin T → Matrix (Fin m) (Fin m) ℝ)
    (Sx Sw Xhat₀ : Matrix (Fin d) (Fin d) ℝ) (What : Fin T → Matrix (Fin d) (Fin d) ℝ)
    (Sv : Matrix (Fin p) (Fin p) ℝ) (Vhat : Fin T → Matrix (Fin p) (Fin p) ℝ)
    (ε ρ₀ : ℝ) (ρw ρv : Fin T → ℝ)
    (hSx : Sx.PosDef) (hSw : Sw.PosDef) (hSv : Sv.PosDef)
    (hXhat₀ : Xhat₀.PosDef) (hWhat : ∀ t, (What t).PosDef) (hVhat : ∀ t, (Vhat t).PosDef)
    (hQ : ∀ t, (Q t).PosSemidef) (hR : ∀ t, (R t).PosDef)
    (hε : 0 ≤ ε) (hρ₀ : trueMinRadius Sx Xhat₀ ε ≤ ρ₀)
    (hρw : ∀ t, trueMinRadius Sw (What t) ε ≤ ρw t)
    (hρv : ∀ t, trueMinRadius Sv (Vhat t) ε ≤ ρv t) :
    upperBoundValueENNReal plant Q R Sx Sw Xhat₀ What Sv Vhat ε ρ₀ ρw ρv =
      lowerBoundValueENNReal plant Q R Sx Sw Xhat₀ What Sv Vhat ε ρ₀ ρw ρv := by
  rw [upperBoundValueENNReal_eq_traceUpperValue plant Q R Sx Sw Xhat₀ What Sv Vhat ε ρ₀ ρw ρv
      hSx hSw hSv hXhat₀ hWhat hVhat hQ hR hε,
    lowerBoundValueENNReal_eq_traceLowerValue plant Q R Sx Sw Xhat₀ What Sv Vhat ε ρ₀ ρw ρv
      hSx hSw hSv hXhat₀ hWhat hVhat hQ hR hε,
    traceLowerValue_eq_traceUpperValue plant Q R Sx Sw Xhat₀ What Sv Vhat ε ρ₀ ρw ρv
      hSx hSw hSv hXhat₀ hWhat hVhat hQ hR hε hρ₀ hρw hρv]

/-- Strong minimax duality `primalValueENNReal = dualValueENNReal` for the infinite-dimensional
Sinkhorn DR-LQG game. -/
theorem primalValueENNReal_eq_dualValueENNReal (plant : LtvPlant T d m p)
    (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ) (R : Fin T → Matrix (Fin m) (Fin m) ℝ)
    (Sx Sw Xhat₀ : Matrix (Fin d) (Fin d) ℝ) (What : Fin T → Matrix (Fin d) (Fin d) ℝ)
    (Sv : Matrix (Fin p) (Fin p) ℝ) (Vhat : Fin T → Matrix (Fin p) (Fin p) ℝ)
    (ε ρ₀ : ℝ) (ρw ρv : Fin T → ℝ)
    (hSx : Sx.PosDef) (hSw : Sw.PosDef) (hSv : Sv.PosDef)
    (hXhat₀ : Xhat₀.PosDef) (hWhat : ∀ t, (What t).PosDef) (hVhat : ∀ t, (Vhat t).PosDef)
    (hQ : ∀ t, (Q t).PosSemidef) (hR : ∀ t, (R t).PosDef)
    (hε : 0 ≤ ε) (hρ₀ : trueMinRadius Sx Xhat₀ ε ≤ ρ₀)
    (hρw : ∀ t, trueMinRadius Sw (What t) ε ≤ ρw t)
    (hρv : ∀ t, trueMinRadius Sv (Vhat t) ε ≤ ρv t) :
    primalValueENNReal plant Q R Sx Sw Xhat₀ What Sv Vhat ε ρ₀ ρw ρv =
      dualValueENNReal plant Q R Sx Sw Xhat₀ What Sv Vhat ε ρ₀ ρw ρv := by
  have hρ₀_nn : 0 ≤ ρ₀ := (trueMinRadius_nonneg hSx hXhat₀ hε).trans hρ₀
  have hρw_nn : ∀ t, 0 ≤ ρw t := fun t ↦ (trueMinRadius_nonneg hSw (hWhat t) hε).trans (hρw t)
  have hρv_nn : ∀ t, 0 ≤ ρv t := fun t ↦ (trueMinRadius_nonneg hSv (hVhat t) hε).trans (hρv t)
  have h1 := lowerBoundValueENNReal_le_dualValueENNReal plant Q R Sx Sw Xhat₀ What Sv Vhat
    hSx hSw hSv hXhat₀ hWhat hVhat ε ρ₀ ρw ρv hε hρ₀_nn hρw_nn hρv_nn
  have h2 := dualValueENNReal_le_primalValueENNReal plant Q R Sx Sw Xhat₀ What Sv Vhat
    ε ρ₀ ρw ρv
  have h3 := primalValueENNReal_le_upperBoundValueENNReal plant Q R Sx Sw Xhat₀ What Sv Vhat
    hSx hSw hSv hXhat₀ hWhat hVhat ε ρ₀ ρw ρv hε hρ₀_nn hρw_nn hρv_nn
  have h4 := upperBoundValueENNReal_eq_lowerBoundValueENNReal plant Q R Sx Sw Xhat₀ What Sv Vhat
    ε ρ₀ ρw ρv hSx hSw hSv hXhat₀ hWhat hVhat hQ hR hε hρ₀ hρw hρv
  exact le_antisymm (h3.trans (h4.trans_le h1)) h2

/-- Existence of a Nash saddle point `(polStar, Pstar)` for the infinite-dimensional
Sinkhorn DR-LQG game, where `polStar` is causal linear measurement-feedback and `Pstar` is a
zero-mean independent Gaussian product law. -/
theorem nash_equilibrium_infinite_game (plant : LtvPlant T d m p)
    (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ) (R : Fin T → Matrix (Fin m) (Fin m) ℝ)
    (Sx Sw Xhat₀ : Matrix (Fin d) (Fin d) ℝ) (What : Fin T → Matrix (Fin d) (Fin d) ℝ)
    (Sv : Matrix (Fin p) (Fin p) ℝ) (Vhat : Fin T → Matrix (Fin p) (Fin p) ℝ)
    (ε ρ₀ : ℝ) (ρw ρv : Fin T → ℝ)
    (hSx : Sx.PosDef) (hSw : Sw.PosDef) (hSv : Sv.PosDef)
    (hXhat₀ : Xhat₀.PosDef) (hWhat : ∀ t, (What t).PosDef) (hVhat : ∀ t, (Vhat t).PosDef)
    (hQ : ∀ t, (Q t).PosSemidef) (hR : ∀ t, (R t).PosDef)
    (hε : 0 ≤ ε) (hρ₀ : trueMinRadius Sx Xhat₀ ε ≤ ρ₀)
    (hρw : ∀ t, trueMinRadius Sw (What t) ε ≤ ρw t)
    (hρv : ∀ t, trueMinRadius Sv (Vhat t) ε ≤ ρv t) :
    ∃ Ustar ∈ causalLinSubmodule T m p,
      ∃ Pstar ∈ gaussianSinkhornSet Sx Sw Xhat₀ What Sv Vhat ε ρ₀ ρw ρv,
        let polStar := purifiedAffinePolicy plant Ustar 0
        IsCausalPolicy polStar ∧
        toOutputLinGain plant Ustar ∈ causalLinSubmodule T m p ∧
        polStar = linearCausalPolicy (toOutputLinGain plant Ustar) 0 ∧
        Pstar ∈ productSinkhornSet Sx Sw Xhat₀ What Sv Vhat ε ρ₀ ρw ρv ∧
        IsSaddlePointOn
          { pol : CausalPolicyFn T p m | IsCausalPolicy pol }
          (productSinkhornSet Sx Sw Xhat₀ What Sv Vhat ε ρ₀ ρw ρv)
          (fun pol P ↦ expectedCostENNReal plant Q R P pol)
          polStar Pstar ∧
        expectedCostENNReal plant Q R Pstar polStar =
          primalValueENNReal plant Q R Sx Sw Xhat₀ What Sv Vhat ε ρ₀ ρw ρv := by
  have hRpsd : ∀ t, (R t).PosSemidef := fun t ↦ (hR t).posSemidef
  have hρ₀_nn : 0 ≤ ρ₀ := (trueMinRadius_nonneg hSx hXhat₀ hε).trans hρ₀
  have hρw_nn : ∀ t, 0 ≤ ρw t := fun t ↦ (trueMinRadius_nonneg hSw (hWhat t) hε).trans (hρw t)
  have hρv_nn : ∀ t, 0 ≤ ρv t := fun t ↦ (trueMinRadius_nonneg hSv (hVhat t) hε).trans (hρv t)
  obtain ⟨Ustar, hUstar, Wstar, hWstar, Vstar, hVstar, hsaddle, _, _⟩ :=
    exists_isSaddlePointOn_traceObjective plant Q R Sx Sw Xhat₀ What Sv Vhat ε ρ₀ ρw ρv
      hSx hSw hSv hXhat₀ hWhat hVhat hQ hR hε hρ₀ hρw hρv
  rcases mem_covMatrixSetW.mp hWstar with ⟨X₀star, Wseq, hX₀star, hWseq, hWstar_eq⟩
  rcases mem_covMatrixSetV.mp hVstar with ⟨Vseq, hVseq, hVstar_eq⟩
  let polStar := purifiedAffinePolicy plant Ustar 0
  let Pstar := exogProductMeasure (multivariateGaussian 0 X₀star)
    (fun t ↦ multivariateGaussian 0 (Wseq t)) (fun t ↦ multivariateGaussian 0 (Vseq t))
  have hPstar_gauss : Pstar ∈ gaussianSinkhornSet Sx Sw Xhat₀ What Sv Vhat ε ρ₀ ρw ρv :=
    ⟨X₀star, Wseq, Vseq, hX₀star, hWseq, hVseq, rfl⟩
  have hPstar_sink : Pstar ∈ productSinkhornSet Sx Sw Xhat₀ What Sv Vhat ε ρ₀ ρw ρv :=
    gaussianSinkhornSet_subset_productSinkhornSet
      hSx hSw hSv hXhat₀ hWhat hVhat hε hρ₀_nn hρw_nn hρv_nn hPstar_gauss
  have hpolStar_lin : polStar = linearCausalPolicy (toOutputLinGain plant Ustar) 0 := by
    simp [polStar, purifiedAffinePolicy_def]
  have hX₀pos : X₀star.PosDef := (mem_gelbrichMatrixSet.mp hX₀star).1
  have hWpos : ∀ t, (Wseq t).PosDef := fun t ↦ (mem_gelbrichMatrixSet.mp (hWseq t)).1
  have hVpos : ∀ t, (Vseq t).PosDef := fun t ↦ (mem_gelbrichMatrixSet.mp (hVseq t)).1
  have hsaddle_inf : IsSaddlePointOn
      { pol : CausalPolicyFn T p m | IsCausalPolicy pol }
      (productSinkhornSet Sx Sw Xhat₀ What Sv Vhat ε ρ₀ ρw ρv)
      (fun pol P ↦ expectedCostENNReal plant Q R P pol)
      polStar Pstar := by
    intro pol hpol P hP
    have hP_gelb : P ∈ productGelbrichSet Sx Sw Xhat₀ What Sv Vhat ε ρ₀ ρw ρv :=
      productSinkhornSet_subset_productGelbrichSet
        hSx hSw hSv hXhat₀ hWhat hVhat hε hρ₀_nn hρw_nn hρv_nn hP
    rcases mem_productGelbrichSet.mp hP_gelb with ⟨P₀, Pw, Pv, hP₀, hPw, hPv, rfl⟩
    have hP₀' := mem_gelbrichAmbiguitySet.mp hP₀
    have hPw' := fun t ↦ mem_gelbrichAmbiguitySet.mp (hPw t)
    have hPv' := fun t ↦ mem_gelbrichAmbiguitySet.mp (hPv t)
    have : IsProbabilityMeasure P₀ := hP₀'.1
    have : ∀ t, IsProbabilityMeasure (Pw t) := fun t ↦ (hPw' t).1
    have : ∀ t, IsProbabilityMeasure (Pv t) := fun t ↦ (hPv' t).1
    let Wmat := stackedCovW (TauCeti.covMatrix P₀) (fun t ↦ TauCeti.covMatrix (Pw t))
    let Vmat := stackedCovV (fun t ↦ TauCeti.covMatrix (Pv t))
    have hWmat : Wmat ∈ covMatrixSetW Sx Sw Xhat₀ What ε ρ₀ ρw :=
      ⟨TauCeti.covMatrix P₀, fun t ↦ TauCeti.covMatrix (Pw t),
        ⟨hP₀'.2.2.2.1, hP₀'.2.2.2.2⟩, fun t ↦ ⟨(hPw' t).2.2.2.1, (hPw' t).2.2.2.2⟩, rfl⟩
    have hVmat : Vmat ∈ covMatrixSetV Sv Vhat ε ρv :=
      ⟨fun t ↦ TauCeti.covMatrix (Pv t), fun t ↦ ⟨(hPv' t).2.2.2.1, (hPv' t).2.2.2.2⟩, rfl⟩
    have hleft_eq : expectedCostENNReal plant Q R (exogProductMeasure P₀ Pw Pv) polStar =
        ENNReal.ofReal (traceObjective plant Q R Ustar 0 Wmat Vmat) :=
      expectedCostENNReal_purifiedAffinePolicy plant Q R hQ hRpsd hUstar 0
        hP₀'.2.1 (fun t ↦ (hPw' t).2.1) (fun t ↦ (hPv' t).2.1)
        hP₀'.2.2.1 (fun t ↦ (hPw' t).2.2.1) (fun t ↦ (hPv' t).2.2.1)
    have hleft_le : expectedCostENNReal plant Q R (exogProductMeasure P₀ Pw Pv) polStar ≤
        ENNReal.ofReal (traceObjective plant Q R Ustar 0 Wstar Vstar) := by
      rw [hleft_eq]
      exact ENNReal.ofReal_le_ofReal
        (hsaddle (Ustar, 0) ⟨hUstar, Set.mem_univ _⟩ (Wmat, Vmat) ⟨hWmat, hVmat⟩)
    obtain ⟨Uopt, hUopt, _, hFunc⟩ :=
      exists_optimal_purifiedAffinePolicy_of_gaussian plant Q R hQ hR hX₀pos hWpos hVpos
    have hopt_ge : traceObjective plant Q R Ustar 0 Wstar Vstar ≤
        traceObjective plant Q R Uopt 0 (stackedCovW X₀star Wseq) (stackedCovV Vseq) := by
      rw [← hWstar_eq, ← hVstar_eq]
      exact hsaddle (Uopt, 0) ⟨hUopt, Set.mem_univ _⟩ (Wstar, Vstar) ⟨hWstar, hVstar⟩
    have hright_le : ENNReal.ofReal (traceObjective plant Q R Ustar 0 Wstar Vstar) ≤
        expectedCostENNReal plant Q R Pstar pol :=
      (ENNReal.ofReal_le_ofReal hopt_ge).trans (hFunc pol hpol)
    exact hleft_le.trans hright_le
  have hval_eq : expectedCostENNReal plant Q R Pstar polStar =
      primalValueENNReal plant Q R Sx Sw Xhat₀ What Sv Vhat ε ρ₀ ρw ρv := by
    have hprimal_le : primalValueENNReal plant Q R Sx Sw Xhat₀ What Sv Vhat ε ρ₀ ρw ρv ≤
        expectedCostENNReal plant Q R Pstar polStar := by
      rw [primalValueENNReal_def]
      have h1 : sInf { val : ℝ≥0∞ | ∃ pol : CausalPolicyFn T p m, IsCausalPolicy pol ∧
          val = sSup { c : ℝ≥0∞ |
            ∃ P ∈ productSinkhornSet Sx Sw Xhat₀ What Sv Vhat ε ρ₀ ρw ρv,
              c = expectedCostENNReal plant Q R P pol } } ≤
          sSup { c : ℝ≥0∞ | ∃ P ∈ productSinkhornSet Sx Sw Xhat₀ What Sv Vhat ε ρ₀ ρw ρv,
            c = expectedCostENNReal plant Q R P polStar } :=
        sInf_le ⟨polStar, isCausalPolicy_purifiedAffinePolicy plant Ustar 0, rfl⟩
      refine h1.trans (sSup_le fun _ ⟨P, hP, hc⟩ ↦ ?_)
      exact hc ▸ hsaddle_inf polStar (isCausalPolicy_purifiedAffinePolicy plant Ustar 0) P hP
    have hprimal_ge : expectedCostENNReal plant Q R Pstar polStar ≤
        primalValueENNReal plant Q R Sx Sw Xhat₀ What Sv Vhat ε ρ₀ ρw ρv := by
      rw [primalValueENNReal_eq_dualValueENNReal plant Q R Sx Sw Xhat₀ What Sv Vhat
        ε ρ₀ ρw ρv hSx hSw hSv hXhat₀ hWhat hVhat hQ hR hε hρ₀ hρw hρv,
        dualValueENNReal_def]
      have h1 : expectedCostENNReal plant Q R Pstar polStar ≤
          sInf { c : ℝ≥0∞ | ∃ pol : CausalPolicyFn T p m, IsCausalPolicy pol ∧
            c = expectedCostENNReal plant Q R Pstar pol } :=
        le_sInf fun _ ⟨pol, hpol, hc⟩ ↦ hc ▸ hsaddle_inf pol hpol Pstar hPstar_sink
      exact h1.trans (le_sSup ⟨Pstar, hPstar_sink, rfl⟩)
    exact le_antisymm hprimal_ge hprimal_le
  exact ⟨Ustar, hUstar, Pstar, hPstar_gauss, isCausalPolicy_purifiedAffinePolicy plant Ustar 0,
    toOutputLinGain_mem_causalLinSubmodule plant hUstar, hpolStar_lin, hPstar_sink,
    hsaddle_inf, hval_eq⟩

/-- Global optimality of a causal linear measurement-feedback policy over all causal measurable
policies in the infinite-dimensional Sinkhorn DR-LQG minimax problem. -/
theorem exists_optimal_linear_policy (plant : LtvPlant T d m p)
    (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ) (R : Fin T → Matrix (Fin m) (Fin m) ℝ)
    (Sx Sw Xhat₀ : Matrix (Fin d) (Fin d) ℝ) (What : Fin T → Matrix (Fin d) (Fin d) ℝ)
    (Sv : Matrix (Fin p) (Fin p) ℝ) (Vhat : Fin T → Matrix (Fin p) (Fin p) ℝ)
    (ε ρ₀ : ℝ) (ρw ρv : Fin T → ℝ)
    (hSx : Sx.PosDef) (hSw : Sw.PosDef) (hSv : Sv.PosDef)
    (hXhat₀ : Xhat₀.PosDef) (hWhat : ∀ t, (What t).PosDef) (hVhat : ∀ t, (Vhat t).PosDef)
    (hQ : ∀ t, (Q t).PosSemidef) (hR : ∀ t, (R t).PosDef)
    (hε : 0 ≤ ε) (hρ₀ : trueMinRadius Sx Xhat₀ ε ≤ ρ₀)
    (hρw : ∀ t, trueMinRadius Sw (What t) ε ≤ ρw t)
    (hρv : ∀ t, trueMinRadius Sv (Vhat t) ε ≤ ρv t) :
    ∃ Ustar ∈ causalLinSubmodule T m p,
      let polStar := purifiedAffinePolicy plant Ustar 0
      IsCausalPolicy polStar ∧
      toOutputLinGain plant Ustar ∈ causalLinSubmodule T m p ∧
      polStar = linearCausalPolicy (toOutputLinGain plant Ustar) 0 ∧
      (∀ pol : CausalPolicyFn T p m, IsCausalPolicy pol →
        sSup { c : ℝ≥0∞ | ∃ P ∈ productSinkhornSet Sx Sw Xhat₀ What Sv Vhat ε ρ₀ ρw ρv,
          c = expectedCostENNReal plant Q R P polStar } ≤
        sSup { c : ℝ≥0∞ | ∃ P ∈ productSinkhornSet Sx Sw Xhat₀ What Sv Vhat ε ρ₀ ρw ρv,
          c = expectedCostENNReal plant Q R P pol }) := by
  obtain ⟨Ustar, hUstar, Pstar, _, hpolStar, hKstar, hlin, hPstar_sink, hsaddle, _⟩ :=
    nash_equilibrium_infinite_game plant Q R Sx Sw Xhat₀ What Sv Vhat ε ρ₀ ρw ρv
      hSx hSw hSv hXhat₀ hWhat hVhat hQ hR hε hρ₀ hρw hρv
  refine ⟨Ustar, hUstar, hpolStar, hKstar, hlin, fun pol hpol ↦ ?_⟩
  refine sSup_le ?_
  rintro _ ⟨P, hP, rfl⟩
  exact (hsaddle pol hpol P hP).trans (le_sSup ⟨Pstar, hPstar_sink, rfl⟩)

/-- Existence of a zero-mean Gaussian worst-case disturbance distribution attaining the dual
maximin problem over `productSinkhornSet`. -/
theorem exists_optimal_gaussian_adversary (plant : LtvPlant T d m p)
    (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ) (R : Fin T → Matrix (Fin m) (Fin m) ℝ)
    (Sx Sw Xhat₀ : Matrix (Fin d) (Fin d) ℝ) (What : Fin T → Matrix (Fin d) (Fin d) ℝ)
    (Sv : Matrix (Fin p) (Fin p) ℝ) (Vhat : Fin T → Matrix (Fin p) (Fin p) ℝ)
    (ε ρ₀ : ℝ) (ρw ρv : Fin T → ℝ)
    (hSx : Sx.PosDef) (hSw : Sw.PosDef) (hSv : Sv.PosDef)
    (hXhat₀ : Xhat₀.PosDef) (hWhat : ∀ t, (What t).PosDef) (hVhat : ∀ t, (Vhat t).PosDef)
    (hQ : ∀ t, (Q t).PosSemidef) (hR : ∀ t, (R t).PosDef)
    (hε : 0 ≤ ε) (hρ₀ : trueMinRadius Sx Xhat₀ ε ≤ ρ₀)
    (hρw : ∀ t, trueMinRadius Sw (What t) ε ≤ ρw t)
    (hρv : ∀ t, trueMinRadius Sv (Vhat t) ε ≤ ρv t) :
    ∃ Pstar ∈ gaussianSinkhornSet Sx Sw Xhat₀ What Sv Vhat ε ρ₀ ρw ρv,
      Pstar ∈ productSinkhornSet Sx Sw Xhat₀ What Sv Vhat ε ρ₀ ρw ρv ∧
      (∀ P ∈ productSinkhornSet Sx Sw Xhat₀ What Sv Vhat ε ρ₀ ρw ρv,
        sInf { c : ℝ≥0∞ | ∃ pol : CausalPolicyFn T p m, IsCausalPolicy pol ∧
          c = expectedCostENNReal plant Q R P pol } ≤
        sInf { c : ℝ≥0∞ | ∃ pol : CausalPolicyFn T p m, IsCausalPolicy pol ∧
          c = expectedCostENNReal plant Q R Pstar pol }) := by
  obtain ⟨Ustar, _, Pstar, hPstar_gauss, hpolStar, _, _, hPstar_sink, hsaddle, _⟩ :=
    nash_equilibrium_infinite_game plant Q R Sx Sw Xhat₀ What Sv Vhat ε ρ₀ ρw ρv
      hSx hSw hSv hXhat₀ hWhat hVhat hQ hR hε hρ₀ hρw hρv
  refine ⟨Pstar, hPstar_gauss, hPstar_sink, fun P hP ↦ ?_⟩
  refine le_sInf ?_
  rintro _ ⟨pol, hpol, rfl⟩
  have h1 : sInf { c : ℝ≥0∞ | ∃ pol : CausalPolicyFn T p m, IsCausalPolicy pol ∧
      c = expectedCostENNReal plant Q R P pol } ≤
      expectedCostENNReal plant Q R P (purifiedAffinePolicy plant Ustar 0) :=
    sInf_le ⟨purifiedAffinePolicy plant Ustar 0, hpolStar, rfl⟩
  exact h1.trans (hsaddle pol hpol P hP)

/-- **Theorem 1 (Section 4.3 of `arXiv:2509.00956v1`)** for all `0 ≤ ε`
(including the unregularized 2-Wasserstein boundary `ε = 0`):
1. The Gelbrich upper bound equals the Gaussian Sinkhorn lower bound
   (`upperBoundValueENNReal = lowerBoundValueENNReal`).
2. Strong minimax duality holds for the infinite-dimensional Sinkhorn DR-LQG game
   (`primalValueENNReal = dualValueENNReal`).
3. There exists a causal linear measurement-feedback policy `polStar` globally optimal over all
   causal measurable policies.
4. There exists a zero-mean independent Gaussian product law `Pstar ∈ gaussianSinkhornSet`
   worst-case over all product Sinkhorn distributions.
5. `(polStar, Pstar)` forms a Nash saddle point of the infinite-dimensional zero-sum game. -/
theorem theorem1_nash (plant : LtvPlant T d m p)
    (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ) (R : Fin T → Matrix (Fin m) (Fin m) ℝ)
    (Sx Sw Xhat₀ : Matrix (Fin d) (Fin d) ℝ) (What : Fin T → Matrix (Fin d) (Fin d) ℝ)
    (Sv : Matrix (Fin p) (Fin p) ℝ) (Vhat : Fin T → Matrix (Fin p) (Fin p) ℝ)
    (ε ρ₀ : ℝ) (ρw ρv : Fin T → ℝ)
    (hSx : Sx.PosDef) (hSw : Sw.PosDef) (hSv : Sv.PosDef)
    (hXhat₀ : Xhat₀.PosDef) (hWhat : ∀ t, (What t).PosDef) (hVhat : ∀ t, (Vhat t).PosDef)
    (hQ : ∀ t, (Q t).PosSemidef) (hR : ∀ t, (R t).PosDef)
    (hε : 0 ≤ ε) (hρ₀ : trueMinRadius Sx Xhat₀ ε ≤ ρ₀)
    (hρw : ∀ t, trueMinRadius Sw (What t) ε ≤ ρw t)
    (hρv : ∀ t, trueMinRadius Sv (Vhat t) ε ≤ ρv t) :
    upperBoundValueENNReal plant Q R Sx Sw Xhat₀ What Sv Vhat ε ρ₀ ρw ρv =
      lowerBoundValueENNReal plant Q R Sx Sw Xhat₀ What Sv Vhat ε ρ₀ ρw ρv ∧
    primalValueENNReal plant Q R Sx Sw Xhat₀ What Sv Vhat ε ρ₀ ρw ρv =
      dualValueENNReal plant Q R Sx Sw Xhat₀ What Sv Vhat ε ρ₀ ρw ρv ∧
    ∃ Ustar ∈ causalLinSubmodule T m p,
      ∃ Pstar ∈ gaussianSinkhornSet Sx Sw Xhat₀ What Sv Vhat ε ρ₀ ρw ρv,
        let polStar := purifiedAffinePolicy plant Ustar 0
        IsCausalPolicy polStar ∧
        toOutputLinGain plant Ustar ∈ causalLinSubmodule T m p ∧
        polStar = linearCausalPolicy (toOutputLinGain plant Ustar) 0 ∧
        Pstar ∈ productSinkhornSet Sx Sw Xhat₀ What Sv Vhat ε ρ₀ ρw ρv ∧
        (∀ pol : CausalPolicyFn T p m, IsCausalPolicy pol →
          sSup { c : ℝ≥0∞ | ∃ P ∈ productSinkhornSet Sx Sw Xhat₀ What Sv Vhat ε ρ₀ ρw ρv,
            c = expectedCostENNReal plant Q R P polStar } ≤
          sSup { c : ℝ≥0∞ | ∃ P ∈ productSinkhornSet Sx Sw Xhat₀ What Sv Vhat ε ρ₀ ρw ρv,
            c = expectedCostENNReal plant Q R P pol }) ∧
        (∀ P ∈ productSinkhornSet Sx Sw Xhat₀ What Sv Vhat ε ρ₀ ρw ρv,
          sInf { c : ℝ≥0∞ | ∃ pol : CausalPolicyFn T p m, IsCausalPolicy pol ∧
            c = expectedCostENNReal plant Q R P pol } ≤
          sInf { c : ℝ≥0∞ | ∃ pol : CausalPolicyFn T p m, IsCausalPolicy pol ∧
            c = expectedCostENNReal plant Q R Pstar pol }) ∧
        IsSaddlePointOn
          { pol : CausalPolicyFn T p m | IsCausalPolicy pol }
          (productSinkhornSet Sx Sw Xhat₀ What Sv Vhat ε ρ₀ ρw ρv)
          (fun pol P ↦ expectedCostENNReal plant Q R P pol)
          polStar Pstar := by
  obtain ⟨Ustar, hUstar, Pstar, hPstar_gauss, hpolStar, hKstar, hlin, hPstar_sink, hsaddle, _⟩ :=
    nash_equilibrium_infinite_game plant Q R Sx Sw Xhat₀ What Sv Vhat ε ρ₀ ρw ρv
      hSx hSw hSv hXhat₀ hWhat hVhat hQ hR hε hρ₀ hρw hρv
  refine ⟨
    upperBoundValueENNReal_eq_lowerBoundValueENNReal plant Q R Sx Sw Xhat₀ What Sv Vhat
      ε ρ₀ ρw ρv hSx hSw hSv hXhat₀ hWhat hVhat hQ hR hε hρ₀ hρw hρv,
    primalValueENNReal_eq_dualValueENNReal plant Q R Sx Sw Xhat₀ What Sv Vhat
      ε ρ₀ ρw ρv hSx hSw hSv hXhat₀ hWhat hVhat hQ hR hε hρ₀ hρw hρv,
    Ustar, hUstar, Pstar, hPstar_gauss, hpolStar, hKstar, hlin, hPstar_sink, ?_, ?_, hsaddle⟩
  · intro pol hpol
    refine sSup_le ?_
    rintro _ ⟨P, hP, rfl⟩
    exact (hsaddle pol hpol P hP).trans (le_sSup ⟨Pstar, hPstar_sink, rfl⟩)
  · intro P hP
    refine le_sInf ?_
    rintro _ ⟨pol, hpol, rfl⟩
    have h1 : sInf { c : ℝ≥0∞ | ∃ pol : CausalPolicyFn T p m, IsCausalPolicy pol ∧
        c = expectedCostENNReal plant Q R P pol } ≤
        expectedCostENNReal plant Q R P (purifiedAffinePolicy plant Ustar 0) :=
      sInf_le ⟨purifiedAffinePolicy plant Ustar 0, hpolStar, rfl⟩
    exact h1.trans (hsaddle pol hpol P hP)

end InfiniteGameTheorem1

end

end Papers.arxiv_2509_00956
