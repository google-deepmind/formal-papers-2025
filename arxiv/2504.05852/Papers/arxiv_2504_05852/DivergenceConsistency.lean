module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolaj T. Mücke, Benjamin Sanderse,
   "Physics-aware generative models for turbulent fluid flows through energy-consistent
   stochastic interpolants", arXiv:2504.05852 (v1), https://arxiv.org/abs/2504.05852. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Dependence.Correlation
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Papers.arxiv_2504_05852.StochasticInterpolant
public import TauCeti.MeasureTheory.OptimalTransport.Cost.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Lp.Matrix
import Mathlib.Topology.Order.IntermediateValue

/-!
# Divergence-Consistency, Two-Step Poisson Projection, Rollouts, and Evaluation Metrics

Formalizes Section 3.3, Appendix A.2 (face-averaging filter commutation and two-step discrete
Poisson projection), Algorithm 3, and Appendix C metrics of Nikolaj T. Mücke and Benjamin
Sanderse, *Physics-aware generative models for turbulent fluid flows through energy-consistent
stochastic interpolants* (`arXiv:2504.05852v1`), proved under standard Lean axioms.

## Main declarations
* `Papers.arxiv_2504_05852.discreteDivFreeSubspace`,
  `Papers.arxiv_2504_05852.discreteFilter_mem_discreteDivFreeSubspace`,
  `Papers.arxiv_2504_05852.div2D_faceAvg`: discrete divergence-free subspace and periodic 2D
  staggered MAC face-averaging commutation.
* `Papers.arxiv_2504_05852.poissonMatrix`, `Papers.arxiv_2504_05852.poissonProjectionMatrix`,
  `Papers.arxiv_2504_05852.poissonProjectionMatrix_toEuclideanLin_eq_starProjection`,
  `Papers.arxiv_2504_05852.poissonPotential_iff_starProjection`: closed-form and
  gauge-invariant two-step Poisson projection equivalence with `Submodule.starProjection`.
* `Papers.arxiv_2504_05852.projectedGenerativeStep`,
  `Papers.arxiv_2504_05852.eulerMaruyamaSDEStep`, `Papers.arxiv_2504_05852.heunSDEStep`,
  `Papers.arxiv_2504_05852.generatedTrajectoryRollout`,
  `Papers.arxiv_2504_05852.stochasticTrajectoryRollout`: Equations (19a)–(19b) and Algorithm 3
  (`sections/methodology.tex`, lines 159–179; `sections/implementation.tex`, line 39).
* `Papers.arxiv_2504_05852.trajectoryMSE`, `Papers.arxiv_2504_05852.gridKineticEnergy`,
  `Papers.arxiv_2504_05852.rateOfChange`, `Papers.arxiv_2504_05852.energyWasserstein1EDist`,
  `Papers.arxiv_2504_05852.empiricalEnergyWasserstein1EDist`,
  `Papers.arxiv_2504_05852.trajectoryPearsonCorr`: Appendix C evaluation metrics.

## Source correspondence
* `sections/methodology.tex` (§3.3, lines 152–180): Equations (19a)–(19b), Algorithm 3
  (lines 167–179).
* `sections/implementation.tex` (line 39): Heun SDE integrator (`heunSDEStep`).
* `sections/appendix_NS.tex` (§A.2, lines 33–59): discrete filter commutation (line 35) and
  two-step Poisson projection (lines 51–58).
* `sections/appendix_metrics_and_qoi.tex` (lines 1–27): MSE, kinetic energy, rate of change,
  population and empirical Wasserstein-1 distance on kinetic-energy laws, and Pearson correlation
  drop threshold.
-/

public section
noncomputable section
namespace Papers.arxiv_2504_05852
open Filter Function Matrix MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal Matrix NNReal ProbabilityTheory RealInnerProductSpace Topology

/-! ### 1. Discrete Divergence Subspace and Periodic Staggered Face-Averaging Filter -/
section DiscreteDivergenceAndFilter

/-- Discrete divergence-free subspace `ker M_h ⊆ ℝ^d` (`sections/appendix_NS.tex`, Eq. (A.4)). -/
@[nolint defsWithUnderscore]
def discreteDivFreeSubspace {m d : ℕ} (M_h : Matrix (Fin m) (Fin d) ℝ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d)) := LinearMap.ker M_h.toEuclideanLin
theorem discreteDivFreeSubspace_def {m d : ℕ} (M_h : Matrix (Fin m) (Fin d) ℝ) :
    discreteDivFreeSubspace M_h = LinearMap.ker M_h.toEuclideanLin := by rfl
@[simp, grind =] theorem mem_discreteDivFreeSubspace_iff {m d : ℕ} {M_h : Matrix (Fin m) (Fin d) ℝ}
    {u : EuclideanSpace ℝ (Fin d)} : u ∈ discreteDivFreeSubspace M_h ↔ M_h *ᵥ u.ofLp = 0 := by
  rw [discreteDivFreeSubspace, LinearMap.mem_ker, ← (WithLp.ofLp_injective 2).eq_iff,
    Matrix.ofLp_toLpLin, WithLp.ofLp_zero, Matrix.toLin'_apply]
/-- **General discrete filter–divergence commutation** (`sections/appendix_NS.tex`, Eq. (A.4)):
if `M_h * A = B * M_H`, filtering maps `discreteDivFreeSubspace M_H` into
`discreteDivFreeSubspace M_h`. -/
theorem discreteFilter_mem_discreteDivFreeSubspace {m m_f d D : ℕ}
    {M_h : Matrix (Fin m) (Fin d) ℝ} {M_H : Matrix (Fin m_f) (Fin D) ℝ}
    {A : Matrix (Fin d) (Fin D) ℝ} {B : Matrix (Fin m) (Fin m_f) ℝ} (hcomm : M_h * A = B * M_H)
    {u_h : EuclideanSpace ℝ (Fin D)} (hu : u_h ∈ discreteDivFreeSubspace M_H) :
    A.toEuclideanLin u_h ∈ discreteDivFreeSubspace M_h ∧ M_h *ᵥ (A *ᵥ u_h.ofLp) = 0 := by
  rw [mem_discreteDivFreeSubspace_iff] at hu
  have h0 : M_h *ᵥ (A *ᵥ u_h.ofLp) = 0 := by
    rw [Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec, hu, Matrix.mulVec_zero]
  exact ⟨by rwa [mem_discreteDivFreeSubspace_iff, Matrix.ofLp_toLpLin, Matrix.toLin'_apply], h0⟩
/-- Periodic index-doubling map `i ↦ 2 * i` from `ZMod N` to `ZMod (2 * N)`. -/
@[nolint defsWithUnderscore]
def fineIdx {N : ℕ} (i : ZMod N) : ZMod (2 * N) := ((2 * ZMod.val i : ℕ) : ZMod (2 * N))
theorem fineIdx_def {N : ℕ} (i : ZMod N) :
    fineIdx i = ((2 * ZMod.val i : ℕ) : ZMod (2 * N)) := by rfl
@[simp, grind =] theorem fineIdx_zero (N : ℕ) : fineIdx (0 : ZMod N) = 0 := by simp [fineIdx]
private lemma fineIdx_add_one {N : ℕ} [NeZero N] (i : ZMod N) :
    fineIdx (i + 1) = fineIdx i + 2 := by
  have hi : (((i + 1).val : ℤ) : ZMod N) = ((i.val + 1 : ℤ) : ZMod N) := by
    push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ N).mp hi
  have h2 : ((2 * N : ℕ) : ℤ) ∣ ((2 * i.val + 2 : ℕ) : ℤ) - ((2 * (i + 1).val : ℕ) : ℤ) :=
    ⟨k, by push_cast at hk ⊢; linarith⟩
  simpa [fineIdx] using (ZMod.intCast_eq_intCast_iff_dvd_sub
    ((2 * (i + 1).val : ℕ) : ℤ) ((2 * i.val + 2 : ℕ) : ℤ) (2 * N)).mpr h2
/-- Discrete cell flux divergence on a periodic 2D staggered MAC grid `ZMod M × ZMod M`. -/
@[nolint defsWithUnderscore]
def div2D (M : ℕ) (uX uY : ZMod M × ZMod M → ℝ) (p : ZMod M × ZMod M) : ℝ :=
  (uX (p.1 + 1, p.2) - uX p) + (uY (p.1, p.2 + 1) - uY p)
theorem div2D_def (M : ℕ) (uX uY : ZMod M × ZMod M → ℝ) (p : ZMod M × ZMod M) :
    div2D M uX uY p = (uX (p.1 + 1, p.2) - uX p) + (uY (p.1, p.2 + 1) - uY p) := by rfl
@[simp, grind =] theorem div2D_apply (M : ℕ) (uX uY : ZMod M × ZMod M → ℝ) (i j : ZMod M) :
    div2D M uX uY (i, j) = (uX (i + 1, j) - uX (i, j)) + (uY (i, j + 1) - uY (i, j)) := by rfl
/-- Horizontal `2N × 2N → N × N` staggered face-averaging filter (`appendix_NS.tex`, line 33). -/
@[nolint defsWithUnderscore]
def faceAvgX (N : ℕ) (uX : ZMod (2 * N) × ZMod (2 * N) → ℝ) (p : ZMod N × ZMod N) : ℝ :=
  (1 / 2 : ℝ) * (uX (fineIdx p.1, fineIdx p.2) + uX (fineIdx p.1, fineIdx p.2 + 1))
theorem faceAvgX_def (N : ℕ) (uX : ZMod (2 * N) × ZMod (2 * N) → ℝ) (p : ZMod N × ZMod N) :
    faceAvgX N uX p = (1 / 2 : ℝ) *
      (uX (fineIdx p.1, fineIdx p.2) + uX (fineIdx p.1, fineIdx p.2 + 1)) := by rfl
@[simp, grind =] theorem faceAvgX_apply (N : ℕ) (uX : ZMod (2 * N) × ZMod (2 * N) → ℝ)
    (i j : ZMod N) : faceAvgX N uX (i, j) =
      (1 / 2 : ℝ) * (uX (fineIdx i, fineIdx j) + uX (fineIdx i, fineIdx j + 1)) := by rfl
/-- Vertical `2N × 2N → N × N` staggered face-averaging filter. -/
@[nolint defsWithUnderscore]
def faceAvgY (N : ℕ) (uY : ZMod (2 * N) × ZMod (2 * N) → ℝ) (p : ZMod N × ZMod N) : ℝ :=
  (1 / 2 : ℝ) * (uY (fineIdx p.1, fineIdx p.2) + uY (fineIdx p.1 + 1, fineIdx p.2))
theorem faceAvgY_def (N : ℕ) (uY : ZMod (2 * N) × ZMod (2 * N) → ℝ) (p : ZMod N × ZMod N) :
    faceAvgY N uY p = (1 / 2 : ℝ) *
      (uY (fineIdx p.1, fineIdx p.2) + uY (fineIdx p.1 + 1, fineIdx p.2)) := by rfl
@[simp, grind =] theorem faceAvgY_apply (N : ℕ) (uY : ZMod (2 * N) × ZMod (2 * N) → ℝ)
    (i j : ZMod N) : faceAvgY N uY (i, j) =
      (1 / 2 : ℝ) * (uY (fineIdx i, fineIdx j) + uY (fineIdx i + 1, fineIdx j)) := by rfl
/-- Sum over the `2 × 2` block of fine cells refining coarse cell `p : ZMod N × ZMod N`. -/
@[nolint defsWithUnderscore]
def cellSum (N : ℕ) (f : ZMod (2 * N) × ZMod (2 * N) → ℝ) (p : ZMod N × ZMod N) : ℝ :=
  f (fineIdx p.1, fineIdx p.2) + f (fineIdx p.1 + 1, fineIdx p.2) +
    f (fineIdx p.1, fineIdx p.2 + 1) + f (fineIdx p.1 + 1, fineIdx p.2 + 1)
theorem cellSum_def (N : ℕ) (f : ZMod (2 * N) × ZMod (2 * N) → ℝ) (p : ZMod N × ZMod N) :
    cellSum N f p = f (fineIdx p.1, fineIdx p.2) + f (fineIdx p.1 + 1, fineIdx p.2) +
      f (fineIdx p.1, fineIdx p.2 + 1) + f (fineIdx p.1 + 1, fineIdx p.2 + 1) := by rfl
@[simp, grind =] theorem cellSum_apply (N : ℕ) (f : ZMod (2 * N) × ZMod (2 * N) → ℝ)
    (i j : ZMod N) : cellSum N f (i, j) = f (fineIdx i, fineIdx j) + f (fineIdx i + 1, fineIdx j) +
      f (fineIdx i, fineIdx j + 1) + f (fineIdx i + 1, fineIdx j + 1) := by rfl
/-- **Exact staggered face-averaging telescoping identity**: internal fine-cell fluxes at
`2i + 1` and `2j + 1` cancel pairwise, so coarse `div2D` is `(1 / 2) * cellSum` of fine `div2D`. -/
theorem div2D_faceAvg {N : ℕ} [NeZero N] (uX uY : ZMod (2 * N) × ZMod (2 * N) → ℝ)
    (p : ZMod N × ZMod N) : div2D N (faceAvgX N uX) (faceAvgY N uY) p =
      (1 / 2 : ℝ) * cellSum N (div2D (2 * N) uX uY) p := by
  rcases p with ⟨i, j⟩
  have h11 : (1 : ZMod (2 * N)) + 1 = 2 := by norm_num
  simp only [div2D, faceAvgX, faceAvgY, cellSum, fineIdx_add_one, add_assoc, h11]; ring
/-- Physical grid-size scaled version of `div2D_faceAvg` (`1 / (2h)` coarse vs `1 / h` fine). -/
theorem div2D_faceAvg_gridScaled {N : ℕ} [NeZero N] (h : ℝ)
    (uX uY : ZMod (2 * N) × ZMod (2 * N) → ℝ) (p : ZMod N × ZMod N) :
    (1 / (2 * h)) * div2D N (faceAvgX N uX) (faceAvgY N uY) p =
      (1 / 4 : ℝ) * cellSum N (fun q ↦ (1 / h) * div2D (2 * N) uX uY q) p := by
  have hh : 1 / (2 * h) = (1 / 2 : ℝ) * (1 / h) := by rw [one_div, mul_inv, ← one_div, ← one_div]
  rw [hh, div2D_faceAvg]; simp only [cellSum]; ring
/-- Fine-grid divergence-free periodic staggered fields have divergence-free coarse face-averages
(`sections/appendix_NS.tex`, Eq. (A.4)). -/
theorem div2D_faceAvg_eq_zero {N : ℕ} [NeZero N] {uX uY : ZMod (2 * N) × ZMod (2 * N) → ℝ}
    (hFine : div2D (2 * N) uX uY = 0) : div2D N (faceAvgX N uX) (faceAvgY N uY) = 0 := by
  ext p; rw [div2D_faceAvg, hFine]; simp [cellSum]
private def curlX (M : ℕ) (ψ : ZMod M × ZMod M → ℝ) (p : ZMod M × ZMod M) : ℝ :=
  ψ (p.1, p.2 + 1) - ψ p
private def curlY (M : ℕ) (ψ : ZMod M × ZMod M → ℝ) (p : ZMod M × ZMod M) : ℝ :=
  -(ψ (p.1 + 1, p.2) - ψ p)
/-- **Joint non-vacuity of periodic staggered face-averaging for `N ≥ 2`**. -/
theorem exists_nonzero_divFree_periodic_staggered {N : ℕ} [NeZero N] (hN : 2 ≤ N) :
    ∃ uX uY : ZMod (2 * N) × ZMod (2 * N) → ℝ, uX ≠ 0 ∧ uY ≠ 0 ∧ div2D (2 * N) uX uY = 0 ∧
      faceAvgX N uX ≠ 0 ∧ div2D N (faceAvgX N uX) (faceAvgY N uY) = 0 := by
  classical
  have : NeZero (2 * N) := ⟨by omega⟩
  have h10 : (1 : ZMod (2 * N)) ≠ 0 := fun h ↦ by
    have hv := congrArg ZMod.val h; rw [ZMod.val_one'' (by omega), ZMod.val_zero] at hv; omega
  have h2c : ((2 : ℕ) : ZMod (2 * N)) ≠ 0 := fun h ↦ by
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv; omega
  have h20 : (2 : ZMod (2 * N)) ≠ 0 := by simpa using h2c
  have h11 : (1 : ZMod (2 * N)) + 1 = 2 := by norm_num
  let ψ : ZMod (2 * N) × ZMod (2 * N) → ℝ := fun p ↦ if p.1 = 0 ∧ p.2 ≠ 0 then 1 else 0
  have hfine : div2D (2 * N) (curlX (2 * N) ψ) (curlY (2 * N) ψ) = 0 := by
    ext ⟨i, j⟩; simp only [div2D, curlX, curlY, Pi.zero_apply]; ring
  refine ⟨curlX (2 * N) ψ, curlY (2 * N) ψ, fun h0 ↦ ?_, fun h0 ↦ ?_, hfine, fun h0 ↦ ?_,
    div2D_faceAvg_eq_zero hfine⟩
  · have hv := congrFun h0 (0, 0); simp [curlX, ψ, h10] at hv
  · have hv := congrFun h0 (0, 1); simp [curlY, ψ, h10] at hv
  · have hv := congrFun h0 (0, 0)
    simp only [faceAvgX_apply, fineIdx_zero, zero_add, curlX, h11, ψ, true_and, ne_eq,
      not_true_eq_false, and_false, ↓reduceIte, h10, not_false_eq_true, h20, Pi.zero_apply] at hv
    norm_num at hv
end DiscreteDivergenceAndFilter

/-! ### 2. Two-Step Discrete Poisson Projection and Hilbert Orthogonal Projection -/
section PoissonProjection
variable {m d : ℕ}
/-- Discrete Poisson matrix `L_h = M_h M_h^T` (`sections/appendix_NS.tex`, line 54). -/
@[nolint defsWithUnderscore]
def poissonMatrix (M_h : Matrix (Fin m) (Fin d) ℝ) : Matrix (Fin m) (Fin m) ℝ := M_h * M_hᵀ
theorem poissonMatrix_def (M_h : Matrix (Fin m) (Fin d) ℝ) :
    poissonMatrix M_h = M_h * M_hᵀ := by rfl
@[simp, grind =] theorem poissonMatrix_apply (M_h : Matrix (Fin m) (Fin d) ℝ) (i j : Fin m) :
    poissonMatrix M_h i j = ∑ k : Fin d, M_h i k * M_h j k := by
  simp [poissonMatrix, Matrix.mul_apply]
/-- Symmetry `(M_h M_h^T)^T = M_h M_h^T` of `poissonMatrix`. -/
theorem isSymm_poissonMatrix (M_h : Matrix (Fin m) (Fin d) ℝ) : (poissonMatrix M_h).IsSymm := by
  rw [Matrix.IsSymm, poissonMatrix, Matrix.transpose_mul, Matrix.transpose_transpose]
/-- Positive semidefiniteness of `poissonMatrix M_h`. -/
theorem posSemidef_poissonMatrix (M_h : Matrix (Fin m) (Fin d) ℝ) :
    (poissonMatrix M_h).PosSemidef := by
  simpa only [poissonMatrix, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose M_h
/-- `poissonMatrix M_h` is positive definite iff `M_h^T` is injective. -/
theorem posDef_poissonMatrix_iff {M_h : Matrix (Fin m) (Fin d) ℝ} :
    (poissonMatrix M_h).PosDef ↔ Function.Injective M_hᵀ.mulVec := by
  refine ⟨fun hPD x y hxy ↦ hPD.mulVec_injective ?_, fun hinj ↦ ?_⟩
  · rw [poissonMatrix, ← Matrix.mulVec_mulVec, hxy, Matrix.mulVec_mulVec]
  · simpa only [poissonMatrix, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.PosDef.mul_conjTranspose_self M_h
        (fun x y hxy ↦ hinj (by simpa only [Matrix.mulVec_transpose] using hxy))

/-- Positive definiteness of `poissonMatrix M_h` iff `IsUnit (poissonMatrix M_h).det`. -/
theorem posDef_poissonMatrix_iff_isUnit_det {M_h : Matrix (Fin m) (Fin d) ℝ} :
    (poissonMatrix M_h).PosDef ↔ IsUnit (poissonMatrix M_h).det := by
  rw [(posSemidef_poissonMatrix M_h).posDef_iff_isUnit, Matrix.isUnit_iff_isUnit_det]

/-- Closed-form discrete Poisson projection matrix `Π = I - M_h^T L_h^{-1} M_h`
(`sections/appendix_NS.tex`). -/
@[nolint defsWithUnderscore]
def poissonProjectionMatrix (M_h : Matrix (Fin m) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  1 - M_hᵀ * (poissonMatrix M_h)⁻¹ * M_h
theorem poissonProjectionMatrix_def (M_h : Matrix (Fin m) (Fin d) ℝ) :
    poissonProjectionMatrix M_h = 1 - M_hᵀ * (poissonMatrix M_h)⁻¹ * M_h := by rfl

/-- Symmetry `Π^T = Π` of `poissonProjectionMatrix M_h`. -/
theorem isSymm_poissonProjectionMatrix (M_h : Matrix (Fin m) (Fin d) ℝ) :
    (poissonProjectionMatrix M_h).IsSymm := by
  rw [Matrix.IsSymm, poissonProjectionMatrix, Matrix.transpose_sub, Matrix.transpose_one,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_nonsing_inv, (isSymm_poissonMatrix M_h).eq, Matrix.mul_assoc]

/-- **Unique two-step Poisson solve under nonsingular `L_h`**
(`sections/appendix_NS.tex`, lines 55–57). -/
theorem unique_poissonPotential_and_update {M_h : Matrix (Fin m) (Fin d) ℝ}
    (hL : IsUnit (poissonMatrix M_h).det) (u : EuclideanSpace ℝ (Fin d)) :
    (∀ φ : Fin m → ℝ, poissonMatrix M_h *ᵥ φ = M_h *ᵥ u.ofLp ↔
        φ = (poissonMatrix M_h)⁻¹ *ᵥ (M_h *ᵥ u.ofLp)) ∧
      u.ofLp - M_hᵀ *ᵥ ((poissonMatrix M_h)⁻¹ *ᵥ (M_h *ᵥ u.ofLp)) =
        poissonProjectionMatrix M_h *ᵥ u.ofLp := by
  refine ⟨fun φ ↦ ⟨fun hφ ↦ ?_, fun hφ ↦ ?_⟩, ?_⟩
  · have hmul := congrArg ((poissonMatrix M_h)⁻¹ *ᵥ ·) hφ
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hL, Matrix.one_mulVec] at hmul
  · rw [hφ, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hL, Matrix.one_mulVec]
  · rw [poissonProjectionMatrix, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec]

private lemma mul_poissonProjectionMatrix {M_h : Matrix (Fin m) (Fin d) ℝ}
    (hL : IsUnit (poissonMatrix M_h).det) : M_h * poissonProjectionMatrix M_h = 0 := by
  rw [poissonProjectionMatrix_def, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, ← poissonMatrix_def, Matrix.mul_nonsing_inv _ hL, Matrix.one_mul, sub_self]

/-- Exact divergence-freeness `M_h (Π u) = 0` and membership in `discreteDivFreeSubspace M_h`. -/
theorem poissonProjectionMatrix_mem_discreteDivFreeSubspace {M_h : Matrix (Fin m) (Fin d) ℝ}
    (hL : IsUnit (poissonMatrix M_h).det) (u : EuclideanSpace ℝ (Fin d)) :
    M_h *ᵥ (poissonProjectionMatrix M_h *ᵥ u.ofLp) = 0 ∧
      (poissonProjectionMatrix M_h).toEuclideanLin u ∈ discreteDivFreeSubspace M_h := by
  have h0 : M_h *ᵥ (poissonProjectionMatrix M_h *ᵥ u.ofLp) = 0 := by
    rw [Matrix.mulVec_mulVec, mul_poissonProjectionMatrix hL, Matrix.zero_mulVec]
  exact ⟨h0, by rwa [mem_discreteDivFreeSubspace_iff, Matrix.ofLp_toLpLin, Matrix.toLin'_apply]⟩

/-- Idempotence `Π * Π = Π` when `IsUnit (poissonMatrix M_h).det`. -/
theorem poissonProjectionMatrix_mul_self {M_h : Matrix (Fin m) (Fin d) ℝ}
    (hL : IsUnit (poissonMatrix M_h).det) :
    poissonProjectionMatrix M_h * poissonProjectionMatrix M_h = poissonProjectionMatrix M_h := by
  have hzero : poissonProjectionMatrix M_h * M_hᵀ = 0 := by
    rw [← (isSymm_poissonProjectionMatrix M_h).eq, ← Matrix.transpose_mul,
      mul_poissonProjectionMatrix hL, Matrix.transpose_zero]
  nth_rw 2 [poissonProjectionMatrix_def]
  rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hzero,
    Matrix.zero_mul, Matrix.zero_mul, sub_zero]

/-- **Discrete Helmholtz–Hodge orthogonal complement**: `(ker M_h)ᗮ = range M_h^T`. -/
theorem orthogonal_discreteDivFreeSubspace (M_h : Matrix (Fin m) (Fin d) ℝ) :
    (discreteDivFreeSubspace M_h)ᗮ = LinearMap.range M_hᵀ.toEuclideanLin := by
  have hadj : M_h.toEuclideanLin.adjoint = M_hᵀ.toEuclideanLin := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.toEuclideanLin_conjTranspose_eq_adjoint M_h).symm
  rw [discreteDivFreeSubspace, LinearMap.orthogonal_ker, hadj]

/-- **Exact equivalence of closed-form `Π = I - M_h^T L_h^{-1} M_h` with `starProjection`**. -/
theorem poissonProjectionMatrix_toEuclideanLin_eq_starProjection {M_h : Matrix (Fin m) (Fin d) ℝ}
    (hL : IsUnit (poissonMatrix M_h).det) (u : EuclideanSpace ℝ (Fin d)) :
    (poissonProjectionMatrix M_h).toEuclideanLin u =
      (discreteDivFreeSubspace M_h).starProjection u := by
  symm; refine Submodule.eq_starProjection_of_mem_orthogonal
    (poissonProjectionMatrix_mem_discreteDivFreeSubspace hL u).2 ?_
  rw [orthogonal_discreteDivFreeSubspace]
  refine ⟨WithLp.toLp 2 ((poissonMatrix M_h)⁻¹ *ᵥ (M_h *ᵥ u.ofLp)), WithLp.ofLp_injective 2 ?_⟩
  rw [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, WithLp.ofLp_toLp, WithLp.ofLp_sub,
    Matrix.ofLp_toLpLin, Matrix.toLin'_apply, poissonProjectionMatrix, Matrix.sub_mulVec,
    Matrix.one_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, sub_sub_cancel]

/-- **Unconditional solvability of `L_h φ = M_h u`** for every `M_h`. -/
theorem exists_poissonPotential (M_h : Matrix (Fin m) (Fin d) ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    ∃ φ : Fin m → ℝ, poissonMatrix M_h *ᵥ φ = M_h *ᵥ u.ofLp := by
  have horth : u - (discreteDivFreeSubspace M_h).starProjection u ∈
      LinearMap.range M_hᵀ.toEuclideanLin := by
    rw [← orthogonal_discreteDivFreeSubspace]; exact Submodule.sub_starProjection_mem_orthogonal u
  rcases horth with ⟨Φ, hΦ⟩
  have hproj : M_h *ᵥ ((discreteDivFreeSubspace M_h).starProjection u).ofLp = 0 :=
    mem_discreteDivFreeSubspace_iff.mp (Submodule.starProjection_apply_mem _ u)
  have hΦ' : M_hᵀ *ᵥ Φ.ofLp = u.ofLp - ((discreteDivFreeSubspace M_h).starProjection u).ofLp := by
    simpa only [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, WithLp.ofLp_sub] using
      congrArg WithLp.ofLp hΦ
  exact ⟨Φ.ofLp, by
    rw [poissonMatrix, ← Matrix.mulVec_mulVec, hΦ', Matrix.mulVec_sub, hproj, sub_zero]⟩

/-- **Gauge-invariant two-step Poisson projection theorem**
(`sections/appendix_NS.tex`, lines 55–57): `L_h φ = M_h u` iff
`u - M_h^T φ = (discreteDivFreeSubspace M_h).starProjection u`. -/
theorem poissonPotential_iff_starProjection (M_h : Matrix (Fin m) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (φ : Fin m → ℝ) :
    poissonMatrix M_h *ᵥ φ = M_h *ᵥ u.ofLp ↔
      WithLp.toLp 2 (u.ofLp - M_hᵀ *ᵥ φ) = (discreteDivFreeSubspace M_h).starProjection u := by
  set v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (u.ofLp - M_hᵀ *ᵥ φ)
  have huv_orth : u - v ∈ (discreteDivFreeSubspace M_h)ᗮ := by
    rw [orthogonal_discreteDivFreeSubspace]
    exact ⟨WithLp.toLp 2 φ, WithLp.ofLp_injective 2 (by simp [v])⟩
  refine ⟨fun hφ ↦ ?_, fun hv_eq ↦ ?_⟩
  · have hv_mem : v ∈ discreteDivFreeSubspace M_h := by
      rw [mem_discreteDivFreeSubspace_iff]; simp only [v, Matrix.mulVec_sub]
      rw [Matrix.mulVec_mulVec, ← poissonMatrix_def, hφ, sub_self]
    exact (Submodule.eq_starProjection_of_mem_orthogonal hv_mem huv_orth).symm
  · have hv_mem : v ∈ discreteDivFreeSubspace M_h :=
      hv_eq ▸ Submodule.starProjection_apply_mem (discreteDivFreeSubspace M_h) u
    rw [mem_discreteDivFreeSubspace_iff] at hv_mem; simp only [v, Matrix.mulVec_sub] at hv_mem
    rw [Matrix.mulVec_mulVec, ← poissonMatrix_def] at hv_mem; exact (sub_eq_zero.mp hv_mem).symm

/-- Variational `L²` optimality of discrete Poisson projection. -/
theorem norm_sub_starProjection_le (M_h : Matrix (Fin m) (Fin d) ℝ) (u : EuclideanSpace ℝ (Fin d))
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ∈ discreteDivFreeSubspace M_h) :
    ‖u - (discreteDivFreeSubspace M_h).starProjection u‖ ≤ ‖u - v‖ := by
  set p := (discreteDivFreeSubspace M_h).starProjection u
  have hpv := (discreteDivFreeSubspace M_h).sub_mem (Submodule.starProjection_apply_mem _ u) hv
  have hsq : ‖u - p‖ ^ 2 ≤ ‖u - v‖ ^ 2 := by
    rw [show u - v = (u - p) + (p - v) by abel, norm_add_sq_real,
      Submodule.starProjection_inner_eq_zero u (p - v) hpv]; linarith [sq_nonneg ‖p - v‖]
  nlinarith [norm_nonneg (u - p), norm_nonneg (u - v)]

private lemma norm_sq_eq_starProjection_add_sub (M_h : Matrix (Fin m) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    ‖u‖ ^ 2 = ‖(discreteDivFreeSubspace M_h).starProjection u‖ ^ 2 +
      ‖u - (discreteDivFreeSubspace M_h).starProjection u‖ ^ 2 := by
  set p := (discreteDivFreeSubspace M_h).starProjection u
  have hinner : ⟪p, u - p⟫ = 0 := by
    rw [real_inner_comm]
    exact Submodule.starProjection_inner_eq_zero u p (Submodule.starProjection_apply_mem _ u)
  nth_rw 1 [← add_sub_cancel p u]; rw [norm_add_sq_real, hinner]; ring

/-- Squared-norm contraction `‖Π u‖² ≤ ‖u‖²` under discrete Poisson projection. -/
theorem norm_sq_starProjection_le (M_h : Matrix (Fin m) (Fin d) ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    ‖(discreteDivFreeSubspace M_h).starProjection u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  rw [norm_sq_eq_starProjection_add_sub M_h u]
  linarith [sq_nonneg ‖u - (discreteDivFreeSubspace M_h).starProjection u‖]

/-- **Strict squared-norm dissipation criterion**: `‖Π u‖² < ‖u‖² ↔ M_h u ≠ 0`. -/
theorem norm_sq_starProjection_lt_iff (M_h : Matrix (Fin m) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    ‖(discreteDivFreeSubspace M_h).starProjection u‖ ^ 2 < ‖u‖ ^ 2 ↔ M_h *ᵥ u.ofLp ≠ 0 := by
  rw [norm_sq_eq_starProjection_add_sub M_h u]
  have hpos_iff : 0 < ‖u - (discreteDivFreeSubspace M_h).starProjection u‖ ^ 2 ↔
      M_h *ᵥ u.ofLp ≠ 0 := by
    rw [sq_pos_iff, norm_ne_zero_iff, sub_ne_zero, ne_comm, ne_eq, ne_eq,
      Submodule.starProjection_eq_self_iff, mem_discreteDivFreeSubspace_iff]
  exact ⟨fun hlt ↦ hpos_iff.mp (by linarith), fun hne ↦ by linarith [hpos_iff.mpr hne]⟩

/-- Two-cell staggered 1D divergence matrix `[-1, 1, 0; 0, -1, 1] : Matrix (Fin 2) (Fin 3) ℝ`. -/
@[nolint defsWithUnderscore]
def twoCellStaggeredDivMatrix : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of fun i j ↦
  if j.val = i.val then (-1 : ℝ) else if j.val = i.val + 1 then (1 : ℝ) else 0
theorem twoCellStaggeredDivMatrix_def : twoCellStaggeredDivMatrix = Matrix.of fun i j ↦
    if j.val = i.val then (-1 : ℝ) else if j.val = i.val + 1 then (1 : ℝ) else 0 := by rfl

/-- Joint non-vacuity of invertible-Poisson hypotheses on `twoCellStaggeredDivMatrix`. -/
theorem isUnit_det_and_nontrivial_twoCellStaggeredDivMatrix :
    (poissonMatrix twoCellStaggeredDivMatrix).det = 3 ∧
      IsUnit (poissonMatrix twoCellStaggeredDivMatrix).det ∧
      (poissonMatrix twoCellStaggeredDivMatrix).PosDef ∧
      (∃ u : EuclideanSpace ℝ (Fin 3),
        u ≠ 0 ∧ u ∈ discreteDivFreeSubspace twoCellStaggeredDivMatrix) ∧
      (∃ w : EuclideanSpace ℝ (Fin 3), twoCellStaggeredDivMatrix *ᵥ w.ofLp ≠ 0) := by
  have hdet : (poissonMatrix twoCellStaggeredDivMatrix).det = 3 := by
    simp [poissonMatrix, twoCellStaggeredDivMatrix, Matrix.det_fin_two, Matrix.mul_apply,
      Fin.sum_univ_three]; norm_num
  have hunit : IsUnit (poissonMatrix twoCellStaggeredDivMatrix).det :=
    hdet ▸ isUnit_iff_ne_zero.mpr (by norm_num)
  refine ⟨hdet, hunit, posDef_poissonMatrix_iff_isUnit_det.mpr hunit, ?_, ?_⟩
  · refine ⟨WithLp.toLp 2 (fun _ : Fin 3 ↦ (1 : ℝ)), fun h0 ↦ ?_, ?_⟩
    · have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 0) h0; simp at h1
    · rw [mem_discreteDivFreeSubspace_iff]; ext i; fin_cases i <;>
        simp [twoCellStaggeredDivMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · refine ⟨WithLp.toLp 2 (fun j : Fin 3 ↦ if j = 0 then (1 : ℝ) else 0), fun h0 ↦ ?_⟩
    have h1 := congrFun h0 0; simp [twoCellStaggeredDivMatrix, Matrix.mulVec, dotProduct] at h1
end PoissonProjection

/-! ### 3. Divergence-Consistent Generative Step and Trajectory Rollout -/

section GenerativeStepAndRollout
variable {m d : ℕ} {Ω : Type*}

/-- Divergence-consistent terminal generative step `ū_h^{n+1} = Π X_1(ω)` (`methodology.tex`,
§3.3, Equation (19b)). -/
@[nolint defsWithUnderscore]
def projectedGenerativeStep (M_h : Matrix (Fin m) (Fin d) ℝ)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  (discreteDivFreeSubspace M_h).starProjection (X 1 ω)
theorem projectedGenerativeStep_def (M_h : Matrix (Fin m) (Fin d) ℝ)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) : projectedGenerativeStep M_h X =
      fun ω ↦ (discreteDivFreeSubspace M_h).starProjection (X 1 ω) := by rfl
@[simp, grind =] theorem projectedGenerativeStep_apply (M_h : Matrix (Fin m) (Fin d) ℝ)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) : projectedGenerativeStep M_h X ω =
      (discreteDivFreeSubspace M_h).starProjection (X 1 ω) := by rfl

/-- **Hard realization-wise divergence-freeness** (`sections/methodology.tex`, line 155). -/
theorem mulVec_projectedGenerativeStep (M_h : Matrix (Fin m) (Fin d) ℝ)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    M_h *ᵥ (projectedGenerativeStep M_h X ω).ofLp = 0 :=
  mem_discreteDivFreeSubspace_iff.mp (Submodule.starProjection_apply_mem _ (X 1 ω))

/-- Under invertible `poissonMatrix M_h`, `projectedGenerativeStep` equals `(Π (X 1 ω))`. -/
theorem projectedGenerativeStep_eq_poissonProjectionMatrix {M_h : Matrix (Fin m) (Fin d) ℝ}
    (hL : IsUnit (poissonMatrix M_h).det) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    projectedGenerativeStep M_h X ω = (poissonProjectionMatrix M_h).toEuclideanLin (X 1 ω) :=
  (poissonProjectionMatrix_toEuclideanLin_eq_starProjection hL (X 1 ω)).symm

section MeasurableSDE
variable [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {W : Fin d → ℝ≥0 → Ω → ℝ}
  {P : Measure Ω} {hW : ∀ k : Fin d, IsFilteredPreBrownianReal ℱ (W k) P}
  {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
  {γ : ℝ → ℝ} {u_n : Ω → EuclideanSpace ℝ (Fin d)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}

/-- Strong measurability of `projectedGenerativeStep M_h X` for any `IsGenerativeInterpolantSDE`. -/
theorem stronglyMeasurable_projectedGenerativeStep (M_h : Matrix (Fin m) (Fin d) ℝ)
    (hSDE : IsGenerativeInterpolantSDE ℱ W P hW b γ u_n X) :
    StronglyMeasurable (projectedGenerativeStep M_h X) :=
  ((discreteDivFreeSubspace M_h).starProjection.continuous.comp_stronglyMeasurable
    ((isGenerativeInterpolantSDE_iff.mp hSDE).isStronglyPredictable.stronglyAdapted 1)).mono
      (ℱ.le 1)

/-- `L²(P)` integrability (`MemLp · 2 P`) of `projectedGenerativeStep M_h X`. -/
theorem memLp_projectedGenerativeStep (M_h : Matrix (Fin m) (Fin d) ℝ)
    (hSDE : IsGenerativeInterpolantSDE ℱ W P hW b γ u_n X) :
    MemLp (projectedGenerativeStep M_h X) 2 P := by
  have hX1 : MemLp (X 1) 2 P := (isGenerativeInterpolantSDE_iff.mp hSDE).memLp 1
  exact hX1.mono ((discreteDivFreeSubspace M_h).starProjection.continuous.comp_aestronglyMeasurable
    hX1.aestronglyMeasurable) (.of_forall fun ω ↦ Submodule.norm_starProjection_apply_le _ (X 1 ω))

/-- **Exact law preservation when `X 1` is `P`-a.s. divergence-free**. -/
theorem hasLaw_projectedGenerativeStep_of_ae_divFree
    {μ₁ : Measure (EuclideanSpace ℝ (Fin d))} (M_h : Matrix (Fin m) (Fin d) ℝ)
    (hdiv : ∀ᵐ ω ∂P, M_h *ᵥ (X 1 ω).ofLp = 0) (hlaw : HasLaw (X 1) μ₁ P) :
    HasLaw (projectedGenerativeStep M_h X) μ₁ P :=
  hlaw.congr <| hdiv.mono fun _ hω ↦
    Submodule.starProjection_eq_self_iff.mpr (mem_discreteDivFreeSubspace_iff.mpr hω)
end MeasurableSDE

section Rollout
variable {N_τ : ℕ} (M_h : Matrix (Fin m) (Fin d) ℝ)
  (sdeStep : Fin N_τ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
    EuclideanSpace ℝ (Fin d))

/-- Autoregressive trajectory rollout of Algorithm 3. -/
@[nolint defsWithUnderscore]
def generatedTrajectoryRollout (u₀ : EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => u₀
  | n_t + 1 => let uCurr := generatedTrajectoryRollout u₀ n_t
      (discreteDivFreeSubspace M_h).starProjection
        (Fin.foldl N_τ (fun x j ↦ sdeStep j x uCurr) uCurr)
theorem generatedTrajectoryRollout_def (u₀ : EuclideanSpace ℝ (Fin d)) :
    generatedTrajectoryRollout M_h sdeStep u₀ 0 = u₀ ∧
      ∀ n_t : ℕ, generatedTrajectoryRollout M_h sdeStep u₀ (n_t + 1) =
        let uCurr := generatedTrajectoryRollout M_h sdeStep u₀ n_t
        (discreteDivFreeSubspace M_h).starProjection
          (Fin.foldl N_τ (fun x j ↦ sdeStep j x uCurr) uCurr) := ⟨by rfl, fun _ ↦ by rfl⟩
@[simp, grind =] theorem generatedTrajectoryRollout_zero (u₀ : EuclideanSpace ℝ (Fin d)) :
    generatedTrajectoryRollout M_h sdeStep u₀ 0 = u₀ := by rfl
@[simp, grind =] theorem generatedTrajectoryRollout_succ (u₀ : EuclideanSpace ℝ (Fin d)) (n_t : ℕ) :
    generatedTrajectoryRollout M_h sdeStep u₀ (n_t + 1) =
      let uCurr := generatedTrajectoryRollout M_h sdeStep u₀ n_t
      (discreteDivFreeSubspace M_h).starProjection
        (Fin.foldl N_τ (fun x j ↦ sdeStep j x uCurr) uCurr) := by rfl

/-- Every generated state `ū_h^{n_t}` (`n_t ≥ 1`) in Algorithm 3 is discretely divergence-free. -/
theorem mulVec_generatedTrajectoryRollout_of_pos (u₀ : EuclideanSpace ℝ (Fin d)) {n_t : ℕ}
    (hn : 1 ≤ n_t) : M_h *ᵥ (generatedTrajectoryRollout M_h sdeStep u₀ n_t).ofLp = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [generatedTrajectoryRollout_succ, ← mem_discreteDivFreeSubspace_iff]
  exact Submodule.starProjection_apply_mem _ _

/-- When `M_h u₀ = 0`, the entire rollout `{ū_h^{n_t}}_{n_t ≥ 0}` is discretely divergence-free. -/
theorem mulVec_generatedTrajectoryRollout {u₀ : EuclideanSpace ℝ (Fin d)}
    (hu₀ : M_h *ᵥ u₀.ofLp = 0) (n_t : ℕ) :
    M_h *ᵥ (generatedTrajectoryRollout M_h sdeStep u₀ n_t).ofLp = 0 := by
  rcases n_t with _ | k
  · exact hu₀
  · exact mulVec_generatedTrajectoryRollout_of_pos M_h sdeStep u₀ (Nat.succ_pos k)
end Rollout

section StochasticIntegratorsAndRollout
variable {m d : ℕ} {Ω : Type*}

/-- One Euler–Maruyama pseudo-time step on `[0, 1]` for the additive-noise generative SDE
`dX_τ = b(X_τ, uCond, τ) dτ + γ_τ dW_τ` (`sections/methodology.tex`, Equation (19a)). -/
@[nolint defsWithUnderscore]
def eulerMaruyamaSDEStep
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (γ : ℝ → ℝ) (Δτ τ : ℝ) (ΔW x uCond : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  x + Δτ • b x uCond τ + γ τ • ΔW

theorem eulerMaruyamaSDEStep_def
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (γ : ℝ → ℝ) (Δτ τ : ℝ) (ΔW x uCond : EuclideanSpace ℝ (Fin d)) :
    eulerMaruyamaSDEStep b γ Δτ τ ΔW x uCond = x + Δτ • b x uCond τ + γ τ • ΔW := by rfl

/-- One stochastic Heun (predictor–corrector) pseudo-time step for the additive-noise generative SDE
`dX_τ = b(X_τ, uCond, τ) dτ + γ_τ dW_τ` (`sections/implementation.tex`, line 39;
`sections/methodology.tex`, Algorithm 3). -/
@[nolint defsWithUnderscore]
def heunSDEStep
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (γ : ℝ → ℝ) (Δτ τ : ℝ) (ΔW x uCond : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  let xPred := x + Δτ • b x uCond τ + γ τ • ΔW
  x + (Δτ / 2 : ℝ) • (b x uCond τ + b xPred uCond (τ + Δτ)) +
    ((1 / 2 : ℝ) * (γ τ + γ (τ + Δτ))) • ΔW

theorem heunSDEStep_def
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (γ : ℝ → ℝ) (Δτ τ : ℝ) (ΔW x uCond : EuclideanSpace ℝ (Fin d)) :
    heunSDEStep b γ Δτ τ ΔW x uCond =
      let xPred := x + Δτ • b x uCond τ + γ τ • ΔW
      x + (Δτ / 2 : ℝ) • (b x uCond τ + b xPred uCond (τ + Δτ)) +
        ((1 / 2 : ℝ) * (γ τ + γ (τ + Δτ))) • ΔW := by rfl

theorem eulerMaruyamaSDEStep_zero_noise
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (γ : ℝ → ℝ) (Δτ τ : ℝ) (x uCond : EuclideanSpace ℝ (Fin d)) :
    eulerMaruyamaSDEStep b γ Δτ τ 0 x uCond = x + Δτ • b x uCond τ := by
  simp [eulerMaruyamaSDEStep]

theorem heunSDEStep_zero_noise_const (v : EuclideanSpace ℝ (Fin d)) (γ : ℝ → ℝ)
    (Δτ τ : ℝ) (x uCond : EuclideanSpace ℝ (Fin d)) :
    heunSDEStep (fun _ _ _ ↦ v) γ Δτ τ 0 x uCond = x + Δτ • v := by
  simp only [heunSDEStep, smul_zero, add_zero]
  rw [← two_smul ℝ v, smul_smul]
  ring_nf

/-- Brownian increment `W_{n_t, (j+1)/N_τ} - W_{n_t, j/N_τ}` for pseudo-time step `j : Fin N_τ`
at physical time step `n_t : ℕ` on `[0, 1]`. -/
@[nolint defsWithUnderscore]
def wienerStepIncrements (N_τ : ℕ) (W : ℕ → Fin d → ℝ≥0 → Ω → ℝ) (n_t : ℕ) (j : Fin N_τ)
    (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  euclideanWiener (W n_t) ((((j : ℕ) + 1 : ℝ) / (N_τ : ℝ))).toNNReal ω -
    euclideanWiener (W n_t) (((j : ℕ) : ℝ) / (N_τ : ℝ)).toNNReal ω

theorem wienerStepIncrements_def (N_τ : ℕ) (W : ℕ → Fin d → ℝ≥0 → Ω → ℝ) (n_t : ℕ) (j : Fin N_τ)
    (ω : Ω) :
    wienerStepIncrements N_τ W n_t j ω =
      euclideanWiener (W n_t) ((((j : ℕ) + 1 : ℝ) / (N_τ : ℝ))).toNNReal ω -
        euclideanWiener (W n_t) (((j : ℕ) : ℝ) / (N_τ : ℝ)).toNNReal ω := by rfl

/-- Stochastic projected trajectory rollout of Algorithm 3 (`sections/methodology.tex`,
lines 167–179; `sections/implementation.tex`, line 39), driving an explicit pseudo-time SDE step
(such as `eulerMaruyamaSDEStep b γ` or `heunSDEStep b γ`) with per-step noise increments `ΔW` and
applying the discrete divergence-free projection `Π` at the end of each physical step. -/
@[nolint defsWithUnderscore]
def stochasticTrajectoryRollout {N_τ : ℕ} (M_h : Matrix (Fin m) (Fin d) ℝ)
    (step : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ΔW : ℕ → Fin N_τ → Ω → EuclideanSpace ℝ (Fin d))
    (u₀ : Ω → EuclideanSpace ℝ (Fin d)) : ℕ → Ω → EuclideanSpace ℝ (Fin d)
  | 0 => u₀
  | n_t + 1 => fun ω ↦
      let uCurr := stochasticTrajectoryRollout M_h step ΔW u₀ n_t ω
      let Δτ : ℝ := 1 / (N_τ : ℝ)
      (discreteDivFreeSubspace M_h).starProjection
        (Fin.foldl N_τ (fun x j ↦ step Δτ ((j : ℝ) * Δτ) (ΔW n_t j ω) x uCurr) uCurr)

theorem stochasticTrajectoryRollout_def {N_τ : ℕ} (M_h : Matrix (Fin m) (Fin d) ℝ)
    (step : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ΔW : ℕ → Fin N_τ → Ω → EuclideanSpace ℝ (Fin d))
    (u₀ : Ω → EuclideanSpace ℝ (Fin d)) :
    stochasticTrajectoryRollout M_h step ΔW u₀ 0 = u₀ ∧
      ∀ n_t : ℕ, stochasticTrajectoryRollout M_h step ΔW u₀ (n_t + 1) = fun ω ↦
        let uCurr := stochasticTrajectoryRollout M_h step ΔW u₀ n_t ω
        let Δτ : ℝ := 1 / (N_τ : ℝ)
        (discreteDivFreeSubspace M_h).starProjection
          (Fin.foldl N_τ (fun x j ↦ step Δτ ((j : ℝ) * Δτ) (ΔW n_t j ω) x uCurr) uCurr) :=
  ⟨by rfl, fun _ ↦ by rfl⟩

@[simp, grind =] theorem stochasticTrajectoryRollout_zero {N_τ : ℕ}
    (M_h : Matrix (Fin m) (Fin d) ℝ)
    (step : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ΔW : ℕ → Fin N_τ → Ω → EuclideanSpace ℝ (Fin d))
    (u₀ : Ω → EuclideanSpace ℝ (Fin d)) :
    stochasticTrajectoryRollout M_h step ΔW u₀ 0 = u₀ := by rfl

@[simp, grind =] theorem stochasticTrajectoryRollout_succ {N_τ : ℕ}
    (M_h : Matrix (Fin m) (Fin d) ℝ)
    (step : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ΔW : ℕ → Fin N_τ → Ω → EuclideanSpace ℝ (Fin d))
    (u₀ : Ω → EuclideanSpace ℝ (Fin d)) (n_t : ℕ) (ω : Ω) :
    stochasticTrajectoryRollout M_h step ΔW u₀ (n_t + 1) ω =
      let uCurr := stochasticTrajectoryRollout M_h step ΔW u₀ n_t ω
      let Δτ : ℝ := 1 / (N_τ : ℝ)
      (discreteDivFreeSubspace M_h).starProjection
        (Fin.foldl N_τ (fun x j ↦ step Δτ ((j : ℝ) * Δτ) (ΔW n_t j ω) x uCurr) uCurr) := by rfl

/-- When the increment schedule `ΔW₀` is fixed across physical steps, `stochasticTrajectoryRollout`
agrees pathwise with `generatedTrajectoryRollout`. -/
theorem stochasticTrajectoryRollout_constNoise_eq_generatedTrajectoryRollout {N_τ : ℕ}
    (M_h : Matrix (Fin m) (Fin d) ℝ)
    (step : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ΔW₀ : Fin N_τ → Ω → EuclideanSpace ℝ (Fin d))
    (u₀ : Ω → EuclideanSpace ℝ (Fin d)) (n_t : ℕ) (ω : Ω) :
    stochasticTrajectoryRollout M_h step (fun _ ↦ ΔW₀) u₀ n_t ω =
      generatedTrajectoryRollout M_h
        (fun j ↦ step (1 / (N_τ : ℝ)) ((j : ℝ) * (1 / (N_τ : ℝ))) (ΔW₀ j ω)) (u₀ ω) n_t := by
  induction n_t with
  | zero => rfl
  | succ n ih =>
    simp only [stochasticTrajectoryRollout_succ, generatedTrajectoryRollout_succ, ih]

/-- Every generated sample state `ū_h^{n_t}(ω)` (`n_t ≥ 1`) in `stochasticTrajectoryRollout` is
realization-wise discretely divergence-free. -/
theorem mulVec_stochasticTrajectoryRollout_of_pos {N_τ : ℕ} (M_h : Matrix (Fin m) (Fin d) ℝ)
    (step : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ΔW : ℕ → Fin N_τ → Ω → EuclideanSpace ℝ (Fin d))
    (u₀ : Ω → EuclideanSpace ℝ (Fin d)) {n_t : ℕ} (hn : 1 ≤ n_t) (ω : Ω) :
    M_h *ᵥ (stochasticTrajectoryRollout M_h step ΔW u₀ n_t ω).ofLp = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [stochasticTrajectoryRollout_succ, ← mem_discreteDivFreeSubspace_iff]
  exact Submodule.starProjection_apply_mem _ _

/-- When `u₀(ω)` is discretely divergence-free, the entire `stochasticTrajectoryRollout` is
realization-wise discretely divergence-free for every `n_t ≥ 0` and sample `ω`. -/
theorem mulVec_stochasticTrajectoryRollout {N_τ : ℕ} (M_h : Matrix (Fin m) (Fin d) ℝ)
    (step : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ΔW : ℕ → Fin N_τ → Ω → EuclideanSpace ℝ (Fin d))
    {u₀ : Ω → EuclideanSpace ℝ (Fin d)} (hu₀ : ∀ ω, M_h *ᵥ (u₀ ω).ofLp = 0)
    (n_t : ℕ) (ω : Ω) :
    M_h *ᵥ (stochasticTrajectoryRollout M_h step ΔW u₀ n_t ω).ofLp = 0 := by
  rcases n_t with _ | k
  · exact hu₀ ω
  · exact mulVec_stochasticTrajectoryRollout_of_pos M_h step ΔW u₀ (Nat.succ_pos k) ω

section MeasurableRollout
variable [MeasurableSpace Ω]

theorem measurable_eulerMaruyamaSDEStep
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    (γ : ℝ → ℝ) (Δτ τ : ℝ)
    (hb : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      b q.1 q.2 τ)) :
    Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d) ↦ eulerMaruyamaSDEStep b γ Δτ τ q.1 q.2.1 q.2.2) := by
  have hx : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) ↦ q.2.1) := measurable_fst.comp measurable_snd
  have hu : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) ↦ q.2.2) := measurable_snd.comp measurable_snd
  exact (hx.add ((hb.comp (hx.prodMk hu)).const_smul Δτ)).add
    (measurable_fst.const_smul (γ τ))

theorem measurable_heunSDEStep
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    (γ : ℝ → ℝ) (Δτ τ : ℝ)
    (hb0 : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      b q.1 q.2 τ))
    (hb1 : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      b q.1 q.2 (τ + Δτ))) :
    Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d) ↦ heunSDEStep b γ Δτ τ q.1 q.2.1 q.2.2) := by
  have hx : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) ↦ q.2.1) := measurable_fst.comp measurable_snd
  have hu : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) ↦ q.2.2) := measurable_snd.comp measurable_snd
  have hxPred : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) ↦ q.2.1 + Δτ • b q.2.1 q.2.2 τ + γ τ • q.1) :=
    (hx.add ((hb0.comp (hx.prodMk hu)).const_smul Δτ)).add (measurable_fst.const_smul (γ τ))
  exact (hx.add (((hb0.comp (hx.prodMk hu)).add
    (hb1.comp (hxPred.prodMk hu))).const_smul (Δτ / 2))).add
      (measurable_fst.const_smul ((1 / 2 : ℝ) * (γ τ + γ (τ + Δτ))))

private lemma measurable_fin_foldl {α : Type*} [MeasurableSpace α] :
    ∀ {N : ℕ} {f : Ω → Fin N → α → α} (_ : ∀ j, Measurable (fun p : Ω × α ↦ f p.1 j p.2))
      {init : Ω → α} (_ : Measurable init),
      Measurable (fun ω ↦ Fin.foldl N (fun x j ↦ f ω j x) (init ω))
  | 0, _, _, _, hinit => by simpa [Fin.foldl_zero] using hinit
  | k + 1, f, hf, init, hinit => by
    simp_rw [Fin.foldl_succ_last]
    exact (hf (Fin.last k)).comp
      (measurable_id.prodMk (measurable_fin_foldl (fun j ↦ hf j.castSucc) hinit))

/-- Measurability of `stochasticTrajectoryRollout` at every physical step `n_t : ℕ`. -/
theorem measurable_stochasticTrajectoryRollout {N_τ : ℕ} (M_h : Matrix (Fin m) (Fin d) ℝ)
    {step : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hstep : ∀ Δτ τ, Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) ↦ step Δτ τ q.1 q.2.1 q.2.2))
    {ΔW : ℕ → Fin N_τ → Ω → EuclideanSpace ℝ (Fin d)} (hΔW : ∀ n_t j, Measurable (ΔW n_t j))
    {u₀ : Ω → EuclideanSpace ℝ (Fin d)} (hu₀ : Measurable u₀) (n_t : ℕ) :
    Measurable (stochasticTrajectoryRollout M_h step ΔW u₀ n_t) := by
  induction n_t with
  | zero => exact hu₀
  | succ n ih =>
    refine (discreteDivFreeSubspace M_h).starProjection.continuous.measurable.comp ?_
    refine measurable_fin_foldl (f := fun ω j x ↦
      step (1 / (N_τ : ℝ)) ((j : ℝ) * (1 / (N_τ : ℝ))) (ΔW n j ω) x
        (stochasticTrajectoryRollout M_h step ΔW u₀ n ω)) (fun j ↦ ?_) ih
    exact (hstep (1 / (N_τ : ℝ)) ((j : ℝ) * (1 / (N_τ : ℝ)))).comp
      (((hΔW n j).comp measurable_fst).prodMk
        (measurable_snd.prodMk (ih.comp measurable_fst)))

/-- Pre-Brownian `wienerStepIncrements` are square-integrable (`MemLp · 2 P`). -/
theorem memLp_wienerStepIncrements {P : Measure Ω} (N_τ : ℕ)
    {W : ℕ → Fin d → ℝ≥0 → Ω → ℝ} (hW : ∀ n_t i, IsPreBrownianReal (W n_t i) P)
    (n_t : ℕ) (j : Fin N_τ) :
    MemLp (wienerStepIncrements N_τ W n_t j) 2 P :=
  (memLp_euclideanWiener (hW n_t) _).sub (memLp_euclideanWiener (hW n_t) _)

/-- Pre-Brownian `wienerStepIncrements` have zero Bochner expectation. -/
theorem integral_wienerStepIncrements {P : Measure Ω} (N_τ : ℕ)
    {W : ℕ → Fin d → ℝ≥0 → Ω → ℝ} (hW : ∀ n_t i, IsPreBrownianReal (W n_t i) P)
    (n_t : ℕ) (j : Fin N_τ) :
    ∫ ω, wienerStepIncrements N_τ W n_t j ω ∂P = 0 := by
  cases d with
  | zero =>
    simp [show wienerStepIncrements N_τ W n_t j = 0 from funext fun _ ↦ Subsingleton.elim _ _]
  | succ _ =>
    have := ((hW n_t 0).hasLaw_eval 0).isProbabilityMeasure
    rw [show wienerStepIncrements N_τ W n_t j = fun ω ↦
        euclideanWiener (W n_t) ((((j : ℕ) + 1 : ℝ) / (N_τ : ℝ))).toNNReal ω -
          euclideanWiener (W n_t) (((j : ℕ) : ℝ) / (N_τ : ℝ)).toNNReal ω from rfl,
      integral_sub ((memLp_euclideanWiener (hW n_t) _).integrable one_le_two)
        ((memLp_euclideanWiener (hW n_t) _).integrable one_le_two),
      integral_euclideanWiener (hW n_t), integral_euclideanWiener (hW n_t), sub_zero]
end MeasurableRollout

/-- Concrete non-vacuity witness for Algorithm 3 with `heunSDEStep`, `linearNoiseSchedule`, and
`twoCellStaggeredDivMatrix` (`N_τ = 2`) over a non-singleton sample space `Bool`: starting from
non-zero divergence-free `u₀ = (1, 1, 1)`, the 2-step Heun iterate acquires non-zero discrete
divergence, distinct noise samples `true` and `false` yield distinct projected rollout states at
`n_t = 1`, and the projected rollout state is non-zero and discretely divergence-free for every
`(n_t, ω)`. -/
theorem exists_heun_stochasticTrajectoryRollout_witness :
    ∃ (b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
      (ΔW : ℕ → Fin 2 → Bool → EuclideanSpace ℝ (Fin 3))
      (u₀ : Bool → EuclideanSpace ℝ (Fin 3)),
      (∀ ω, u₀ ω ≠ 0) ∧
      (∀ ω, twoCellStaggeredDivMatrix *ᵥ (u₀ ω).ofLp = 0) ∧
      twoCellStaggeredDivMatrix *ᵥ (Fin.foldl 2 (fun x j ↦
        heunSDEStep b linearNoiseSchedule (1 / 2) ((j : ℝ) * (1 / 2)) (ΔW 0 j true) x (u₀ true))
        (u₀ true)).ofLp ≠ 0 ∧
      stochasticTrajectoryRollout twoCellStaggeredDivMatrix (heunSDEStep b linearNoiseSchedule)
        ΔW u₀ 1 true ≠
      stochasticTrajectoryRollout twoCellStaggeredDivMatrix (heunSDEStep b linearNoiseSchedule)
        ΔW u₀ 1 false ∧
      stochasticTrajectoryRollout twoCellStaggeredDivMatrix (heunSDEStep b linearNoiseSchedule)
        ΔW u₀ 1 true ≠ 0 ∧
      ∀ n_t ω, twoCellStaggeredDivMatrix *ᵥ (stochasticTrajectoryRollout twoCellStaggeredDivMatrix
        (heunSDEStep b linearNoiseSchedule) ΔW u₀ n_t ω).ofLp = 0 := by
  let b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun _ _ _ ↦ WithLp.toLp 2 ![1, 0, 0]
  let ΔW : ℕ → Fin 2 → Bool → EuclideanSpace ℝ (Fin 3) :=
    fun _ _ ω ↦ if ω then WithLp.toLp 2 ![0, 1, 0] else WithLp.toLp 2 ![0, -1, 0]
  let u₀ : Bool → EuclideanSpace ℝ (Fin 3) := fun _ ↦ WithLp.toLp 2 ![1, 1, 1]
  have hu0_ne : ∀ ω, u₀ ω ≠ 0 := fun _ h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 0) h
    norm_num [u₀] at h0
  have hu0_div : ∀ ω, twoCellStaggeredDivMatrix *ᵥ (u₀ ω).ofLp = 0 := fun _ ↦ by
    ext i
    fin_cases i <;>
      simp [twoCellStaggeredDivMatrix, u₀, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  let xPreTrue : EuclideanSpace ℝ (Fin 3) := Fin.foldl 2 (fun x j ↦
    heunSDEStep b linearNoiseSchedule (1 / 2) ((j : ℝ) * (1 / 2)) (ΔW 0 j true) x (u₀ true))
    (u₀ true)
  let xPreFalse : EuclideanSpace ℝ (Fin 3) := Fin.foldl 2 (fun x j ↦
    heunSDEStep b linearNoiseSchedule (1 / 2) ((j : ℝ) * (1 / 2)) (ΔW 0 j false) x (u₀ false))
    (u₀ false)
  have hxPreTrue_eq : xPreTrue = WithLp.toLp 2 ![2, 11 / 10, 1] := by
    ext i
    simp only [xPreTrue, Fin.foldl_succ_last, Fin.foldl_zero, Fin.val_castSucc,
      Nat.cast_zero, zero_mul, Fin.val_last, Nat.cast_one, one_mul, heunSDEStep, b, ΔW, u₀,
      linearNoiseSchedule_def, ↓reduceIte]
    fin_cases i <;> norm_num
  have hxPreFalse_eq : xPreFalse = WithLp.toLp 2 ![2, 9 / 10, 1] := by
    ext i
    simp only [xPreFalse, Fin.foldl_succ_last, Fin.foldl_zero, Fin.val_castSucc,
      Nat.cast_zero, zero_mul, Fin.val_last, Nat.cast_one, one_mul, heunSDEStep, b, ΔW, u₀,
      linearNoiseSchedule_def, Bool.false_eq_true, ↓reduceIte]
    fin_cases i <;> norm_num
  have hPre_div : twoCellStaggeredDivMatrix *ᵥ xPreTrue.ofLp ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    rw [hxPreTrue_eq] at h0
    simp [twoCellStaggeredDivMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0
    norm_num at h0
  have hdiff_ne : stochasticTrajectoryRollout twoCellStaggeredDivMatrix
      (heunSDEStep b linearNoiseSchedule) ΔW u₀ 1 true ≠
    stochasticTrajectoryRollout twoCellStaggeredDivMatrix
      (heunSDEStep b linearNoiseSchedule) ΔW u₀ 1 false := by
    intro heq
    have hmem : u₀ true ∈ discreteDivFreeSubspace twoCellStaggeredDivMatrix :=
      mem_discreteDivFreeSubspace_iff.mpr (hu0_div true)
    have hproj : (discreteDivFreeSubspace twoCellStaggeredDivMatrix).starProjection
        (xPreTrue - xPreFalse) = 0 := by
      rw [map_sub, sub_eq_zero]
      simpa [stochasticTrajectoryRollout_succ, xPreTrue, xPreFalse] using heq
    have horth := Submodule.starProjection_inner_eq_zero (xPreTrue - xPreFalse) (u₀ true) hmem
    rw [hproj, sub_zero, hxPreTrue_eq, hxPreFalse_eq, PiLp.inner_apply, Fin.sum_univ_three] at horth
    simp [u₀] at horth
    norm_num at horth
  have h1_ne : stochasticTrajectoryRollout twoCellStaggeredDivMatrix
      (heunSDEStep b linearNoiseSchedule) ΔW u₀ 1 true ≠ 0 := by
    intro h1
    have hmem : u₀ true ∈ discreteDivFreeSubspace twoCellStaggeredDivMatrix :=
      mem_discreteDivFreeSubspace_iff.mpr (hu0_div true)
    have hproj :
        (discreteDivFreeSubspace twoCellStaggeredDivMatrix).starProjection xPreTrue = 0 := by
      simpa [stochasticTrajectoryRollout_succ, xPreTrue] using h1
    have horth := Submodule.starProjection_inner_eq_zero xPreTrue (u₀ true) hmem
    rw [hproj, sub_zero, hxPreTrue_eq, PiLp.inner_apply, Fin.sum_univ_three] at horth
    simp [u₀] at horth
    norm_num at horth
  exact ⟨b, ΔW, u₀, hu0_ne, hu0_div, hPre_div, hdiff_ne, h1_ne,
    fun n_t ω ↦ mulVec_stochasticTrajectoryRollout twoCellStaggeredDivMatrix
      (heunSDEStep b linearNoiseSchedule) ΔW hu0_div n_t ω⟩

end StochasticIntegratorsAndRollout
end GenerativeStepAndRollout

/-! ### 4. Appendix C Trajectory and Distributional Evaluation Metrics -/

section EvaluationMetrics
variable {d : ℕ}

/-- Trajectory MSE `(1 / (N_T * N_x)) * ∑_{n=1}^{N_T} ‖uTrue^n - uGen^n‖₂²` (Appendix C). -/
@[nolint defsWithUnderscore]
def trajectoryMSE {N_T : ℕ} (N_x : ℕ) (uTrue uGen : Fin N_T → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / ((N_T : ℝ) * (N_x : ℝ))) * ∑ n : Fin N_T, ‖uTrue n - uGen n‖ ^ 2
theorem trajectoryMSE_def {N_T : ℕ} (N_x : ℕ) (uTrue uGen : Fin N_T → EuclideanSpace ℝ (Fin d)) :
    trajectoryMSE N_x uTrue uGen =
      (1 / ((N_T : ℝ) * (N_x : ℝ))) * ∑ n : Fin N_T, ‖uTrue n - uGen n‖ ^ 2 := by rfl
theorem trajectoryMSE_nonneg {N_T : ℕ} (N_x : ℕ)
    (uTrue uGen : Fin N_T → EuclideanSpace ℝ (Fin d)) : 0 ≤ trajectoryMSE N_x uTrue uGen :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
theorem trajectoryMSE_comm {N_T : ℕ} (N_x : ℕ) (uTrue uGen : Fin N_T → EuclideanSpace ℝ (Fin d)) :
    trajectoryMSE N_x uTrue uGen = trajectoryMSE N_x uGen uTrue := by
  simp_rw [trajectoryMSE, norm_sub_rev]

/-- Faithfulness of `trajectoryMSE` for `0 < N_T` and `0 < N_x`. -/
theorem trajectoryMSE_eq_zero_iff {N_T N_x : ℕ} (hNT : 0 < N_T) (hNx : 0 < N_x)
    {uTrue uGen : Fin N_T → EuclideanSpace ℝ (Fin d)} :
    trajectoryMSE N_x uTrue uGen = 0 ↔ uTrue = uGen := by
  have hscale : (1 / ((N_T : ℝ) * (N_x : ℝ))) ≠ 0 := by positivity
  rw [trajectoryMSE, mul_eq_zero, or_iff_right hscale,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp only [Finset.mem_univ, forall_true_left, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]
  exact funext_iff.symm

/-- Grid-scaled kinetic energy `E(u) = (1 / (2 h²)) ‖u‖₂²` matching the literal formula in
Appendix C (`sections/appendix_metrics_and_qoi.tex`, lines 7–11), where `h` denotes the stated
equidistant spatial grid size (see `README.md ## Formalization Notes` on constant `h⁴` scaling
relative to cell-area quadrature `(h² / 2) ‖u‖₂²`, as noted in `sections/methodology.tex:35` and
`sections/appendix_NS.tex:47`). -/
@[nolint defsWithUnderscore]
def gridKineticEnergy (h : ℝ) (u : EuclideanSpace ℝ (Fin d)) : ℝ := (1 / (2 * h ^ 2)) * ‖u‖ ^ 2
theorem gridKineticEnergy_def (h : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    gridKineticEnergy h u = (1 / (2 * h ^ 2)) * ‖u‖ ^ 2 := by rfl
@[simp, grind =] theorem gridKineticEnergy_zero (h : ℝ) :
    gridKineticEnergy h (0 : EuclideanSpace ℝ (Fin d)) = 0 := by simp [gridKineticEnergy]
theorem gridKineticEnergy_nonneg (h : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    0 ≤ gridKineticEnergy h u := mul_nonneg (one_div_nonneg.mpr (by positivity)) (sq_nonneg _)

/-- For `h ≠ 0`, `gridKineticEnergy h u = 0 ↔ u = 0`. -/
theorem gridKineticEnergy_eq_zero_iff {h : ℝ} (hh : h ≠ 0) {u : EuclideanSpace ℝ (Fin d)} :
    gridKineticEnergy h u = 0 ↔ u = 0 := by
  have hs : (1 / (2 * h ^ 2)) ≠ 0 := one_div_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hh))
  rw [gridKineticEnergy, mul_eq_zero, or_iff_right hs, sq_eq_zero_iff, norm_eq_zero]

/-- For `h ≠ 0`, `gridKineticEnergy h u` differs from 2D cell-area quadrature `(h² / 2) ‖u‖₂²`
by the constant positive factor `1 / h⁴`. -/
theorem gridKineticEnergy_eq_inv_pow_four_mul_quadrature {h : ℝ} (hh : h ≠ 0)
    (u : EuclideanSpace ℝ (Fin d)) :
    gridKineticEnergy h u = (1 / h ^ 4) * ((h ^ 2 / 2 : ℝ) * ‖u‖ ^ 2) := by
  rw [gridKineticEnergy_def]
  field_simp

/-- Discrete Poisson projection never increases `gridKineticEnergy`. -/
theorem gridKineticEnergy_starProjection_le {m : ℕ} (h : ℝ) (M_h : Matrix (Fin m) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    gridKineticEnergy h ((discreteDivFreeSubspace M_h).starProjection u) ≤ gridKineticEnergy h u :=
  mul_le_mul_of_nonneg_left (norm_sq_starProjection_le M_h u) (one_div_nonneg.mpr (by positivity))

/-- Stepwise `ℓ¹` rate of change `RoC = ‖(uCurr - uPrev) / Δt‖₁` (Appendix C). -/
@[nolint defsWithUnderscore]
def rateOfChange (Δt : ℝ) (uPrev uCurr : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, |((uCurr - uPrev).ofLp i) / Δt|
theorem rateOfChange_def (Δt : ℝ) (uPrev uCurr : EuclideanSpace ℝ (Fin d)) :
    rateOfChange Δt uPrev uCurr = ∑ i : Fin d, |((uCurr - uPrev).ofLp i) / Δt| := by rfl
theorem rateOfChange_nonneg (Δt : ℝ) (uPrev uCurr : EuclideanSpace ℝ (Fin d)) :
    0 ≤ rateOfChange Δt uPrev uCurr := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- For `0 < Δt`, `rateOfChange` factors as `(1 / Δt) * ∑_i |uCurr_i - uPrev_i|`. -/
theorem rateOfChange_eq_inv_mul_sum {Δt : ℝ} (hΔt : 0 < Δt)
    (uPrev uCurr : EuclideanSpace ℝ (Fin d)) :
    rateOfChange Δt uPrev uCurr = (1 / Δt) * ∑ i : Fin d, |(uCurr - uPrev).ofLp i| := by
  rw [rateOfChange, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [abs_div, abs_of_pos hΔt, one_div, inv_mul_eq_div]

/-- Steady-state characterization (`appendix_metrics_and_qoi.tex`, line 17) for `0 < Δt`. -/
theorem rateOfChange_eq_zero_iff {Δt : ℝ} (hΔt : 0 < Δt)
    {uPrev uCurr : EuclideanSpace ℝ (Fin d)} :
    rateOfChange Δt uPrev uCurr = 0 ↔ uCurr = uPrev := by
  rw [rateOfChange_eq_inv_mul_sum hΔt, mul_eq_zero, or_iff_right (one_div_ne_zero hΔt.ne'),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)]
  simp only [Finset.mem_univ, forall_true_left, abs_eq_zero, WithLp.ofLp_sub, Pi.sub_apply,
    sub_eq_zero]
  exact ⟨fun h ↦ WithLp.ofLp_injective 2 (funext h), fun h i ↦ by rw [h]⟩

/-- Triangle inequality for `rateOfChange` across intermediate state `u₁`. -/
theorem rateOfChange_triangle (Δt : ℝ) (u₀ u₁ u₂ : EuclideanSpace ℝ (Fin d)) :
    rateOfChange Δt u₀ u₂ ≤ rateOfChange Δt u₀ u₁ + rateOfChange Δt u₁ u₂ := by
  rw [rateOfChange, rateOfChange, rateOfChange, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [show (u₂ - u₀).ofLp i / Δt = (u₁ - u₀).ofLp i / Δt + (u₂ - u₁).ofLp i / Δt by
    simp only [WithLp.ofLp_sub, Pi.sub_apply]; ring]
  exact abs_add_le _ _

section DistributionalAndCorrelation
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Pushforward law of total grid-scaled kinetic energy `ω ↦ E(U(ω))` on `ℝ` (Appendix C). -/
@[nolint defsWithUnderscore]
def energyLaw (P : Measure Ω) (h : ℝ) (U : Ω → EuclideanSpace ℝ (Fin d)) : Measure ℝ :=
  P.map (fun ω ↦ gridKineticEnergy h (U ω))
theorem energyLaw_def (P : Measure Ω) (h : ℝ) (U : Ω → EuclideanSpace ℝ (Fin d)) :
    energyLaw P h U = P.map (fun ω ↦ gridKineticEnergy h (U ω)) := by rfl

/-- Extended Wasserstein-1 distance `W₁(energyLaw P h U, energyLaw P h V)` via
`TauCeti.wassersteinEDist 1` (`sections/appendix_metrics_and_qoi.tex`, lines 19–23). -/
@[nolint defsWithUnderscore]
def energyWasserstein1EDist (P : Measure Ω) (h : ℝ)
    (U V : Ω → EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  TauCeti.wassersteinEDist 1 (energyLaw P h U) (energyLaw P h V)
theorem energyWasserstein1EDist_def (P : Measure Ω) (h : ℝ)
    (U V : Ω → EuclideanSpace ℝ (Fin d)) : energyWasserstein1EDist P h U V =
      TauCeti.wassersteinEDist 1 (energyLaw P h U) (energyLaw P h V) := by rfl

/-- **Kantorovich coupling-infimum representation of `TauCeti.wassersteinEDist 1` on `ℝ`**. -/
theorem wassersteinEDist_one_real_eq_iInf (μ ν : Measure ℝ) :
    TauCeti.wassersteinEDist 1 μ ν =
      ⨅ (π : Measure (ℝ × ℝ)) (_ : TauCeti.IsCoupling π μ ν),
        ∫⁻ z, ENNReal.ofReal |z.1 - z.2| ∂π := by
  rw [TauCeti.wassersteinEDist_one_eq_transportCost continuous_edist.measurable,
    TauCeti.transportCost_def]
  refine iInf_congr fun π ↦ iInf_congr fun _ ↦ lintegral_congr fun z ↦ ?_
  rw [edist_dist, Real.dist_eq]

/-- **Joint-realization displacement bound for `energyWasserstein1EDist`**. -/
theorem energyWasserstein1EDist_le_lintegral {P : Measure Ω} (h : ℝ)
    {U V : Ω → EuclideanSpace ℝ (Fin d)} (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    energyWasserstein1EDist P h U V ≤
      ∫⁻ ω, ENNReal.ofReal |gridKineticEnergy h (U ω) - gridKineticEnergy h (V ω)| ∂P := by
  have hcE : Continuous (gridKineticEnergy (d := d) h) := by unfold gridKineticEnergy; fun_prop
  set eU : Ω → ℝ := fun ω ↦ gridKineticEnergy h (U ω)
  set eV : Ω → ℝ := fun ω ↦ gridKineticEnergy h (V ω)
  have heU : AEMeasurable eU P := hcE.measurable.comp_aemeasurable hU
  have heV : AEMeasurable eV P := hcE.measurable.comp_aemeasurable hV
  have hπ : TauCeti.IsCoupling (P.map fun ω ↦ (eU ω, eV ω)) (energyLaw P h U) (energyLaw P h V) :=
    TauCeti.isCoupling_map_prodMk_of_aemeasurable heU heV rfl rfl
  have hcost : Measurable (fun z : ℝ × ℝ ↦ ENNReal.ofReal |z.1 - z.2|) :=
    (continuous_abs.comp (continuous_fst.sub continuous_snd)).measurable.ennreal_ofReal
  rw [energyWasserstein1EDist, wassersteinEDist_one_real_eq_iInf]
  exact (iInf₂_le (P.map fun ω ↦ (eU ω, eV ω)) hπ).trans_eq
    (lintegral_map' hcost.aemeasurable (heU.prodMk heV))
/-- Separation of kinetic-energy distributions by `energyWasserstein1EDist` under finite `P`. -/
theorem energyWasserstein1EDist_eq_zero_iff {P : Measure Ω} [IsFiniteMeasure P] (h : ℝ)
    {U V : Ω → EuclideanSpace ℝ (Fin d)} :
    energyWasserstein1EDist P h U V = 0 ↔ energyLaw P h U = energyLaw P h V := by
  rw [energyWasserstein1EDist_def, energyLaw_def, energyLaw_def]
  exact TauCeti.wassersteinEDist_eq_zero_iff one_ne_zero ENNReal.one_ne_top _ _
/-- Time-indexed Pearson correlation trajectory via `ProbabilityTheory.pearsonCorr`. -/
@[nolint defsWithUnderscore]
def trajectoryPearsonCorr (μ : Measure Ω) (uTrue uGen : ℝ → Ω → ℝ) (t : ℝ) : ℝ :=
  ProbabilityTheory.pearsonCorr (uTrue t) (uGen t) μ
theorem trajectoryPearsonCorr_def (μ : Measure Ω) (uTrue uGen : ℝ → Ω → ℝ) (t : ℝ) :
    trajectoryPearsonCorr μ uTrue uGen t =
      ProbabilityTheory.pearsonCorr (uTrue t) (uGen t) μ := by rfl
@[simp, grind =] theorem trajectoryPearsonCorr_apply (μ : Measure Ω) (uTrue uGen : ℝ → Ω → ℝ)
    (t : ℝ) : trajectoryPearsonCorr μ uTrue uGen t =
      ProbabilityTheory.pearsonCorr (uTrue t) (uGen t) μ := by rfl
/-- Initial unit correlation (`t = 0`, `0 < Var`) and `[-1, 1]` range of `trajectoryPearsonCorr`. -/
theorem trajectoryPearsonCorr_zero_eq_one_and_mem_Icc {μ : Measure Ω} [IsFiniteMeasure μ]
    {uTrue uGen : ℝ → Ω → ℝ} (hinit : uGen 0 =ᵐ[μ] uTrue 0) (hL2 : MemLp (uTrue 0) 2 μ)
    (hVar : 0 < Var[uTrue 0; μ]) {t : ℝ} (hT : MemLp (uTrue t) 2 μ) (hG : MemLp (uGen t) 2 μ) :
    trajectoryPearsonCorr μ uTrue uGen 0 = 1 ∧
      trajectoryPearsonCorr μ uTrue uGen t ∈ Set.Icc (-1) 1 :=
  ⟨by rw [trajectoryPearsonCorr_apply, ProbabilityTheory.pearsonCorr_congr (.rfl) hinit]
      exact ProbabilityTheory.pearsonCorr_self hL2 hVar,
   ProbabilityTheory.pearsonCorr_mem_Icc hT hG⟩
end DistributionalAndCorrelation
/-- Reported correlation-drop threshold `0.8 = 4 / 5` (`appendix_metrics_and_qoi.tex`, line 27). -/
@[nolint defsWithUnderscore]
def corrDropThreshold : ℝ := 4 / 5
theorem corrDropThreshold_def : corrDropThreshold = 4 / 5 := by rfl
/-- Horizon predicate asserting `corr ≥ ρMin` throughout `[0, T]` (Appendix C, line 27). -/
@[nolint defsWithUnderscore]
def maintainsCorrAbove (ρMin : ℝ) (corr : ℝ → ℝ) (T : ℝ) : Prop := ∀ t ∈ Set.Icc 0 T, ρMin ≤ corr t
theorem maintainsCorrAbove_def (ρMin : ℝ) (corr : ℝ → ℝ) (T : ℝ) :
    maintainsCorrAbove ρMin corr T = (∀ t ∈ Set.Icc 0 T, ρMin ≤ corr t) := by rfl
@[simp, grind =] theorem maintainsCorrAbove_iff {ρMin : ℝ} {corr : ℝ → ℝ} {T : ℝ} :
    maintainsCorrAbove ρMin corr T ↔ ∀ t ∈ Set.Icc 0 T, ρMin ≤ corr t := by rfl
/-- **Threshold-crossing guarantee**: if `corr` is continuous on `[0, T]` (`0 ≤ T`) with
`ρMin ≤ corr 0` and `corr T < ρMin`, then `corr` crosses `ρMin` at some `tDrop ∈ [0, T)`. -/
theorem exists_corr_drop_crossing {ρMin T : ℝ} {corr : ℝ → ℝ} (hT0 : 0 ≤ T)
    (hc : ContinuousOn corr (Set.Icc 0 T)) (h0 : ρMin ≤ corr 0) (hT : corr T < ρMin) :
    ¬ maintainsCorrAbove ρMin corr T ∧ ∃ tDrop ∈ Set.Ico 0 T, corr tDrop = ρMin := by
  refine ⟨fun h ↦ not_lt_of_ge (h T ⟨hT0, le_rfl⟩) hT, ?_⟩
  rcases intermediate_value_Icc' hT0 hc ⟨hT.le, h0⟩ with ⟨tDrop, ht, hcorr⟩
  exact ⟨tDrop, ⟨ht.1, lt_of_le_of_ne ht.2 fun heq ↦ by linarith [heq ▸ hcorr]⟩, hcorr⟩

/-- Empirical kinetic-energy distribution `(1 / N_T) ∑_{n=1}^{N_T} δ_{E(u^n)}` on `ℝ`
(`sections/appendix_metrics_and_qoi.tex`, lines 19–23). -/
@[nolint defsWithUnderscore]
def empiricalEnergyLaw {N_T : ℕ} (h : ℝ) (u : Fin N_T → EuclideanSpace ℝ (Fin d)) : Measure ℝ :=
  (TauCeti.Probability.empiricalFiniteMeasure (fun n : Fin N_T ↦ gridKineticEnergy h (u n)) :
    Measure ℝ)
theorem empiricalEnergyLaw_def {N_T : ℕ} (h : ℝ) (u : Fin N_T → EuclideanSpace ℝ (Fin d)) :
    empiricalEnergyLaw h u =
      (TauCeti.Probability.empiricalFiniteMeasure (fun n : Fin N_T ↦ gridKineticEnergy h (u n)) :
        Measure ℝ) := by rfl

/-- Pushforward equivalence between `empiricalEnergyLaw` and `energyLaw` of the empirical state
measure on `EuclideanSpace ℝ (Fin d)`. -/
theorem empiricalEnergyLaw_eq_energyLaw {N_T : ℕ} (h : ℝ)
    (u : Fin N_T → EuclideanSpace ℝ (Fin d)) :
    empiricalEnergyLaw h u =
      energyLaw (TauCeti.Probability.empiricalFiniteMeasure u :
        Measure (EuclideanSpace ℝ (Fin d))) h id := by
  have hcE : Continuous (gridKineticEnergy (d := d) h) := by
    unfold gridKineticEnergy; fun_prop
  have hmap := congrArg (fun ν : FiniteMeasure ℝ ↦ (ν : Measure ℝ))
    (TauCeti.Probability.map_empiricalFiniteMeasure hcE.measurable u)
  simpa [empiricalEnergyLaw_def, energyLaw_def, Function.comp_def] using hmap.symm

/-- Empirical trajectory kinetic-energy Wasserstein-1 distance
`W₁(empiricalEnergyLaw h uTrue, empiricalEnergyLaw h uGen)` (`appendix_metrics_and_qoi.tex`). -/
@[nolint defsWithUnderscore]
def empiricalEnergyWasserstein1EDist {N_T : ℕ} (h : ℝ)
    (uTrue uGen : Fin N_T → EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  TauCeti.wassersteinEDist 1 (empiricalEnergyLaw h uTrue) (empiricalEnergyLaw h uGen)
theorem empiricalEnergyWasserstein1EDist_def {N_T : ℕ} (h : ℝ)
    (uTrue uGen : Fin N_T → EuclideanSpace ℝ (Fin d)) :
    empiricalEnergyWasserstein1EDist h uTrue uGen =
      TauCeti.wassersteinEDist 1 (empiricalEnergyLaw h uTrue) (empiricalEnergyLaw h uGen) := by
  rfl
theorem empiricalEnergyWasserstein1EDist_self {N_T : ℕ} (h : ℝ)
    (u : Fin N_T → EuclideanSpace ℝ (Fin d)) :
    empiricalEnergyWasserstein1EDist h u u = 0 :=
  TauCeti.wassersteinEDist_self 1 (empiricalEnergyLaw h u)
theorem empiricalEnergyWasserstein1EDist_comm {N_T : ℕ} (h : ℝ)
    (uTrue uGen : Fin N_T → EuclideanSpace ℝ (Fin d)) :
    empiricalEnergyWasserstein1EDist h uTrue uGen =
      empiricalEnergyWasserstein1EDist h uGen uTrue :=
  TauCeti.wassersteinEDist_comm continuous_edist.measurable 1 _ _
theorem empiricalEnergyWasserstein1EDist_eq_zero_iff {N_T : ℕ} (h : ℝ)
    {uTrue uGen : Fin N_T → EuclideanSpace ℝ (Fin d)} :
    empiricalEnergyWasserstein1EDist h uTrue uGen = 0 ↔
      empiricalEnergyLaw h uTrue = empiricalEnergyLaw h uGen := by
  rw [empiricalEnergyWasserstein1EDist_def, empiricalEnergyLaw_def, empiricalEnergyLaw_def]
  exact TauCeti.wassersteinEDist_eq_zero_iff one_ne_zero ENNReal.one_ne_top _ _

private abbrev fairBoolProdMeasure : Measure (Bool × Bool) :=
  ProbabilityTheory.fairBoolMeasure.prod ProbabilityTheory.fairBoolMeasure

private theorem integral_fairBoolProdMeasure (f : Bool × Bool → ℝ) :
    ∫ p, f p ∂fairBoolProdMeasure =
      ((f (false, false) + f (false, true)) / 2 +
        (f (true, false) + f (true, true)) / 2) / 2 := by
  rw [fairBoolProdMeasure, MeasureTheory.integral_prod _ (Integrable.of_finite)]
  simp only [ProbabilityTheory.integral_fairBoolMeasure]

private theorem rademacher_prod_pearsonCorr (t : ℝ) :
    trajectoryPearsonCorr fairBoolProdMeasure
      (fun _ (p : Bool × Bool) ↦ ProbabilityTheory.rademacherBool p.1)
      (fun s (p : Bool × Bool) ↦
        (1 - s) * ProbabilityTheory.rademacherBool p.1 +
          s * ProbabilityTheory.rademacherBool p.2) t =
      (1 - t) / √((1 - t) ^ 2 + t ^ 2) := by
  set X : Bool × Bool → ℝ := fun p ↦ ProbabilityTheory.rademacherBool p.1
  set Y : ℝ → Bool × Bool → ℝ := fun s p ↦
    (1 - s) * ProbabilityTheory.rademacherBool p.1 + s * ProbabilityTheory.rademacherBool p.2
  have hEX : ∫ p, X p ∂fairBoolProdMeasure = 0 := by
    rw [integral_fairBoolProdMeasure]
    simp [X, ProbabilityTheory.rademacherBool_false, ProbabilityTheory.rademacherBool_true]
  have hEY : ∫ p, Y t p ∂fairBoolProdMeasure = 0 := by
    rw [integral_fairBoolProdMeasure]
    simp [Y, ProbabilityTheory.rademacherBool_false, ProbabilityTheory.rademacherBool_true]
    ring
  have hVX : Var[X; fairBoolProdMeasure] = 1 := by
    rw [ProbabilityTheory.variance_eq_integral (Integrable.of_finite.aemeasurable), hEX,
      integral_fairBoolProdMeasure]
    simp [X, ProbabilityTheory.rademacherBool_false, ProbabilityTheory.rademacherBool_true]
  have hVY : Var[Y t; fairBoolProdMeasure] = (1 - t) ^ 2 + t ^ 2 := by
    rw [ProbabilityTheory.variance_eq_integral (Integrable.of_finite.aemeasurable), hEY,
      integral_fairBoolProdMeasure]
    simp [Y, ProbabilityTheory.rademacherBool_false, ProbabilityTheory.rademacherBool_true]
    ring
  have hCov : cov[X, Y t; fairBoolProdMeasure] = 1 - t := by
    rw [ProbabilityTheory.covariance, hEX, hEY, integral_fairBoolProdMeasure]
    simp [X, Y, ProbabilityTheory.rademacherBool_false, ProbabilityTheory.rademacherBool_true]
    ring
  rw [trajectoryPearsonCorr_apply, ProbabilityTheory.pearsonCorr_def, hCov, hVX, hVY,
    Real.sqrt_one, one_mul]

/-- Non-vacuity witness for `trajectoryPearsonCorr`, `corrDropThreshold`, and
`exists_corr_drop_crossing` on a fair product Bernoulli space (`Ω = Bool × Bool`). -/
theorem exists_trajectoryPearsonCorr_drop_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (uTrue uGen : ℝ → Ω → ℝ),
      0 < Var[uTrue 0; μ] ∧
      trajectoryPearsonCorr μ uTrue uGen 0 = 1 ∧
      trajectoryPearsonCorr μ uTrue uGen 1 < corrDropThreshold ∧
      ∃ tDrop ∈ Set.Ico (0 : ℝ) 1,
        trajectoryPearsonCorr μ uTrue uGen tDrop = corrDropThreshold := by
  let uTrue : ℝ → Bool × Bool → ℝ := fun _ p ↦ ProbabilityTheory.rademacherBool p.1
  let uGen : ℝ → Bool × Bool → ℝ := fun t p ↦
    (1 - t) * ProbabilityTheory.rademacherBool p.1 +
      t * ProbabilityTheory.rademacherBool p.2
  refine ⟨Bool × Bool, inferInstance, fairBoolProdMeasure, inferInstance, uTrue, uGen, ?_, ?_, ?_,
    ?_⟩
  · rw [ProbabilityTheory.variance_eq_integral (Integrable.of_finite.aemeasurable)]
    have hEX : ∫ p, uTrue 0 p ∂fairBoolProdMeasure = 0 := by
      rw [integral_fairBoolProdMeasure]
      simp [uTrue, ProbabilityTheory.rademacherBool_false, ProbabilityTheory.rademacherBool_true]
    rw [hEX, integral_fairBoolProdMeasure]
    simp [uTrue, ProbabilityTheory.rademacherBool_false, ProbabilityTheory.rademacherBool_true]
  · rw [rademacher_prod_pearsonCorr]
    norm_num
  · rw [rademacher_prod_pearsonCorr, corrDropThreshold]
    norm_num
  · have hc : ContinuousOn (trajectoryPearsonCorr fairBoolProdMeasure uTrue uGen)
        (Set.Icc 0 1) := by
      have heq : trajectoryPearsonCorr fairBoolProdMeasure uTrue uGen =
          fun t ↦ (1 - t) / √((1 - t) ^ 2 + t ^ 2) := funext rademacher_prod_pearsonCorr
      rw [heq]
      refine (Continuous.div (by fun_prop) (by fun_prop) fun t ↦
        ne_of_gt (Real.sqrt_pos.mpr (by nlinarith [sq_nonneg (t - 1 / 2)]))).continuousOn
    have h0 : corrDropThreshold ≤ trajectoryPearsonCorr fairBoolProdMeasure uTrue uGen 0 := by
      rw [rademacher_prod_pearsonCorr, corrDropThreshold]
      norm_num
    have h1 : trajectoryPearsonCorr fairBoolProdMeasure uTrue uGen 1 < corrDropThreshold := by
      rw [rademacher_prod_pearsonCorr, corrDropThreshold]
      norm_num
    exact (exists_corr_drop_crossing zero_le_one hc h0 h1).2

end EvaluationMetrics
end Papers.arxiv_2504_05852
