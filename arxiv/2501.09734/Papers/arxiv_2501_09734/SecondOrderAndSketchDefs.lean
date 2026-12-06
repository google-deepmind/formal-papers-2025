module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Coralia Cartis, Zhen Shao, Edward Tansley,
   "Random Subspace Cubic-Regularization Methods, with Applications to Low-Rank Functions",
   arXiv:2501.09734 (v1), https://arxiv.org/abs/2501.09734. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomMatrix.HaarOrthogonalMinors
public import Papers.arxiv_2501_09734.Defs

/-!
# Dynamic Sketching, Second-Order, and Alternative Ensemble Definitions (`arXiv:2501.09734v1`)

This module defines the dynamic sketch-size algorithm R-ARC-D (§5), subspace and full-space
second-order criticality predicates and decrease functions (§6), alternative sketching matrix
ensembles (Appendix A), and sparse-Hessian true-iteration conditions (Appendix B) from
`arXiv:2501.09734v1`.

## Main declarations

* Dynamic R-ARC (`alg:R-ARC-D`, §5): `IsRARCDExecution`, `sketchedHessianRank`, `maxSketchedRank`,
  `adaptiveSketchUpdate`.
* Second-order criticality (§6.1 and §6.2): `minSymmEigenvalue`, `IsSubspaceHessianTrueIter`,
  `subspaceSecondOrderCrit`, `subspaceSecondOrderDecreaseFn`,
  `subspaceSecondOrderCappedDecreaseFn`, `fullSpaceSecondOrderCrit`, `SymmRankDecomposition`,
  `IsFullSpaceSecondOrderTrueIter`, `curvatureFactorM`, `fullSpaceSecondOrderDecreaseFn`,
  `fullSpaceSecondOrderCappedDecreaseFn`, `IsRARCSecondOrderExecution`.
* Alternative sketching ensembles (Appendix A): `IsSHashingLaw`, `IsSHashingVariantLaw`,
  `IsScaledSamplingLaw`, `natBitDot`, `walshHadamardMatrix`, `IsRademacherDiagLaw`, `IsSRHTLaw`,
  `IsHRHTLaw`, `IsHaarOrthogonalLaw`, `IsScaledHaarLaw`.
* Sparse-Hessian definitions (Appendix B): `sparseHessianConst`, `IsSparseHessianTrueIter`,
  `IsSparseHessianTrueIterBeforeCrit`, `sparseHessianDecreaseFn`.

## Source correspondence

* `main.tex` (`arXiv:2501.09734v1`):
  `\label{alg:R-ARC-D}`,
  unlabelled scaled-Haar definition (`main.tex:1758-1760`),
  `\label{tmp-2022-1-14-10}`.

## Formalization Notes

* In `alg:R-ARC-D` (`main.tex:832`), `\alpha_0 = \alphaMax \gamma^p` omits the subscript `1` on
  `\gamma_1` from `alg:generic` (`main.tex:197`); formalized consistently with `\gamma_1^p`.
* In `\label{def:HRHT}` (`main.tex:1734`), `m \leq n` is a typographical vestige for `l \leq d`
  (matching `\label{def:SRHT}` at `main.tex:1721`, where `\label{def:SRHT}` at `main.tex:1729`
  similarly writes `S_h` for `S_s`).
* See `README.md#formalization-notes` for full details on downstream theorem-statement
  discrepancies.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_09734

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Matrix Matrix.Norms.L2Operator NNReal RealInnerProductSpace

/-! ### 5. Dynamic Sketch-Size Variant R-ARC-D -/

/-- Stochastic execution of dynamic R-ARC-D where the sketch dimension
`l k ω ≥ 1` is `ℱ k`-predictable (chosen at the end of iteration `k - 1`), `l (k + 1) ω ≥ l k ω`,
and conditioned on `ℱ k` (hence on `l k ω = m`), `U k m` is drawn independently from the `m × d`
sketching law `μ m`. -/
structure IsRARCDExecution {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) (cfg : GenericAlgConfig d) (κT : ℝ)
    (μ : ∀ l : ℕ, Measure (Matrix (Fin l) (Fin d) ℝ))
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (ℱ : ℕ → MeasurableSpace Ω)
    (l : ℕ → Ω → ℕ)
    (U : ℕ → ∀ m : ℕ, Ω → Matrix (Fin m) (Fin d) ℝ)
    (sHat : ℕ → Ω → ∀ m : ℕ, EuclideanSpace ℝ (Fin m))
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (α : ℕ → Ω → ℝ) : Prop where
  hκT_nonneg : 0 ≤ κT
  hl_pos : ∀ k ω, 1 ≤ l k ω
  hl_mono : ∀ k ω, l k ω ≤ l (k + 1) ω
  hl_meas : ∀ k, Measurable[ℱ k] (l k)
  hU_meas : ∀ k m, Measurable[ℱ (k + 1)] (U k m)
  hsHat_meas : ∀ k m, Measurable[ℱ (k + 1)] (fun ω ↦ sHat k ω m)
  hU_law : ∀ k m, 1 ≤ m → HasLaw (U k m) (μ m) P
  hU_indep : ∀ k m, 1 ≤ m → Indep (ℱ k) (MeasurableSpace.comap (U k m) inferInstance) P
  hstep : ∀ k ω,
    IsRARCFirstOrderStep f (x k ω) (U k (l k ω) ω) (α k ω) κT (sHat k ω (l k ω))
  hgen : IsGenericExecution cfg ℱ x
    (fun k ω ↦ (U k (l k ω) ω)ᵀ.toEuclideanLin (sHat k ω (l k ω))) α
    (fun k ω ↦ IsRARCSuccessful f cfg.θ (x k ω) (U k (l k ω) ω) (sHat k ω (l k ω)))

/-- Sketched Hessian rank `\hat{r}_k = \mathrm{rank}(S_k ∇²f(x_k) S_kᵀ)` (`main.tex:892`). -/
def sketchedHessianRank {l d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin l) (Fin d) ℝ) : ℕ :=
  (S * hessianMatrix f x * Sᵀ).rank

@[simp, grind =]
theorem sketchedHessianRank_apply {l d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin l) (Fin d) ℝ) :
    sketchedHessianRank f x S = (S * hessianMatrix f x * Sᵀ).rank := by
  unfold sketchedHessianRank
  rfl

/-- Running maximum `\hat{R}_k = \max_{0 ≤ j ≤ k} \hat{r}_j` of sketched Hessian ranks
(`main.tex:892`). -/
def maxSketchedRank (rHat : ℕ → ℕ) (k : ℕ) : ℕ :=
  (Finset.range (k + 1)).sup' Finset.nonempty_range_add_one rHat

theorem maxSketchedRank_def (rHat : ℕ → ℕ) (k : ℕ) :
    maxSketchedRank rHat k = (Finset.range (k + 1)).sup' Finset.nonempty_range_add_one rHat := by
  unfold maxSketchedRank
  rfl

@[simp, grind =]
theorem maxSketchedRank_zero (rHat : ℕ → ℕ) : maxSketchedRank rHat 0 = rHat 0 := by
  simp [maxSketchedRank_def]

@[simp, grind =]
theorem maxSketchedRank_succ (rHat : ℕ → ℕ) (k : ℕ) :
    maxSketchedRank rHat (k + 1) = max (maxSketchedRank rHat k) (rHat (k + 1)) := by
  simp [maxSketchedRank_def, Finset.range_add_one, max_comm]

/-- Adaptive sketch-dimension update rule (`\label{eq:l_k:update:step}`, with `⌈C \hat{R}_k + D⌉₊`
per Footnote 5 of `main.tex:901` when `C, D : ℝ` are real constants). -/
def adaptiveSketchUpdate (C D : ℝ) (rHat : ℕ → ℕ) (k l_k : ℕ) : ℕ :=
  if k = 0 ∨ maxSketchedRank rHat (k - 1) < maxSketchedRank rHat k then
    max (Nat.ceil (C * (maxSketchedRank rHat k : ℝ) + D)) l_k
  else
    l_k

theorem adaptiveSketchUpdate_def (C D : ℝ) (rHat : ℕ → ℕ) (k l_k : ℕ) :
    adaptiveSketchUpdate C D rHat k l_k =
      if k = 0 ∨ maxSketchedRank rHat (k - 1) < maxSketchedRank rHat k then
        max (Nat.ceil (C * (maxSketchedRank rHat k : ℝ) + D)) l_k
      else
        l_k := by
  unfold adaptiveSketchUpdate
  rfl

/-! ### 6. Second-order criticality definitions (`§6.1` and `§6.2`) -/

/-- Minimum eigenvalue `λ_min(A)` of a real `n × n` matrix `A`, defined via its symmetrization
`(1 / 2) • (A + Aᵀ)` as `(hSymm.eigenvaluesInc ⟨0, hn⟩)` for `n ≥ 1` (so for every symmetric matrix
`A`, `minSymmEigenvalue A` is the least eigenvalue of `A`). -/
def minSymmEigenvalue {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  if hn : 0 < n then
    let B : Matrix (Fin n) (Fin n) ℝ := (1 / 2 : ℝ) • (A + Aᵀ)
    have hB : B.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      simp [B, Matrix.transpose_add, add_comm]
    hB.eigenvaluesInc ⟨0, by simpa using hn⟩
  else 0

theorem minSymmEigenvalue_eq_eigenvaluesInc {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hn : 0 < n) :
    minSymmEigenvalue A = hA.eigenvaluesInc ⟨0, by simpa using hn⟩ := by
  have hAT : Aᵀ = A := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hA
  have hB_eq : (1 / 2 : ℝ) • (A + Aᵀ) = A := by
    rw [hAT, ← two_smul ℝ A, smul_smul]
    norm_num
  unfold minSymmEigenvalue
  simp only [hn, ↓reduceDIte]
  congr! 1

/-- Subspace second-order `S_max`-true iteration:
`‖S_k‖₂ ≤ S_max`. -/
def IsSubspaceHessianTrueIter {l d : ℕ} (S : Matrix (Fin l) (Fin d) ℝ) (sMax : ℝ) : Prop :=
  ‖S‖ ≤ sMax

@[simp, grind =]
theorem isSubspaceHessianTrueIter_iff {l d : ℕ} {S : Matrix (Fin l) (Fin d) ℝ} {sMax : ℝ} :
    IsSubspaceHessianTrueIter S sMax ↔ ‖S‖ ≤ sMax := by
  unfold IsSubspaceHessianTrueIter
  rfl

/-- Subspace second-order criticality measure `k ↦ -λ_min(S_k ∇²f(x_k) S_kᵀ)`, so
`subspaceSecondOrderCrit ≤ ε_H ↔ λ_min(S_k ∇²f(x_k) S_kᵀ) ≥ -ε_H`. -/
def subspaceSecondOrderCrit {Ω : Type*} {l d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (S : ℕ → Ω → Matrix (Fin l) (Fin d) ℝ)
    (k : ℕ) (ω : Ω) : ℝ :=
  -minSymmEigenvalue (S k ω * hessianMatrix f (x k ω) * (S k ω)ᵀ)

theorem subspaceSecondOrderCrit_apply {Ω : Type*} {l d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (S : ℕ → Ω → Matrix (Fin l) (Fin d) ℝ) (k : ℕ) (ω : Ω) :
    subspaceSecondOrderCrit f x S k ω =
      -minSymmEigenvalue (S k ω * hessianMatrix f (x k ω) * (S k ω)ᵀ) := by
  unfold subspaceSecondOrderCrit
  rfl

@[simp, grind =]
theorem subspaceSecondOrderCrit_le_iff {Ω : Type*} {l d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {S : ℕ → Ω → Matrix (Fin l) (Fin d) ℝ} {k : ℕ} {ω : Ω} {εH : ℝ} :
    subspaceSecondOrderCrit f x S k ω ≤ εH ↔
      -εH ≤ minSymmEigenvalue (S k ω * hessianMatrix f (x k ω) * (S k ω)ᵀ) := by
  rw [subspaceSecondOrderCrit_apply, neg_le]

/-- Subspace second-order decrease formula `h(ε_H, α_k) = (θ ε_H³ / (3 α_k)) (2 S_max² / α_k +
κ_S)⁻³`. -/
def subspaceSecondOrderDecreaseFn (θ sMax κS εH α : ℝ) : ℝ :=
  (θ * εH ^ 3 / (3 * α)) * (2 * sMax ^ 2 / α + κS)⁻¹ ^ 3

theorem subspaceSecondOrderDecreaseFn_def (θ sMax κS εH α : ℝ) :
    subspaceSecondOrderDecreaseFn θ sMax κS εH α =
      (θ * εH ^ 3 / (3 * α)) * (2 * sMax ^ 2 / α + κS)⁻¹ ^ 3 := by
  unfold subspaceSecondOrderDecreaseFn
  rfl

/-- Monotone envelope `\bar{h}(ε_H, α) = min (h(ε_H, min α α_max), h(ε_H, α_max))` on `(0, ∞)`,
which coincides with `subspaceSecondOrderDecreaseFn` on `(0, α_max]` whenever `κ_S = 0` or
`κ_S * α_max ≤ 4 * sMax ^ 2`, while remaining globally non-decreasing for arbitrary `κ_S ≥ 0`. -/
def subspaceSecondOrderCappedDecreaseFn (θ αMax sMax κS εH α : ℝ) : ℝ :=
  min (subspaceSecondOrderDecreaseFn θ sMax κS εH (min α αMax))
    (subspaceSecondOrderDecreaseFn θ sMax κS εH αMax)

theorem subspaceSecondOrderCappedDecreaseFn_def (θ αMax sMax κS εH α : ℝ) :
    subspaceSecondOrderCappedDecreaseFn θ αMax sMax κS εH α =
      min (subspaceSecondOrderDecreaseFn θ sMax κS εH (min α αMax))
        (subspaceSecondOrderDecreaseFn θ sMax κS εH αMax) := by
  unfold subspaceSecondOrderCappedDecreaseFn
  rfl

/-- Full-space second-order criticality measure `k ↦ -λ_min(∇²f(x_k))`. -/
def fullSpaceSecondOrderCrit {Ω : Type*} {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (k : ℕ) (ω : Ω) : ℝ :=
  -minSymmEigenvalue (hessianMatrix f (x k ω))

theorem fullSpaceSecondOrderCrit_apply {Ω : Type*} {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (ω : Ω) :
    fullSpaceSecondOrderCrit f x k ω = -minSymmEigenvalue (hessianMatrix f (x k ω)) := by
  unfold fullSpaceSecondOrderCrit
  rfl

@[simp, grind =]
theorem fullSpaceSecondOrderCrit_le_iff {Ω : Type*} {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {k : ℕ} {ω : Ω} {εH : ℝ} :
    fullSpaceSecondOrderCrit f x k ω ≤ εH ↔
      -εH ≤ minSymmEigenvalue (hessianMatrix f (x k ω)) := by
  rw [fullSpaceSecondOrderCrit_apply, neg_le]

/-- Spectral rank-`r` decomposition data (`1 ≤ r ≤ d`) of a symmetric matrix `H : Matrix (Fin d)
(Fin d) ℝ`: orthonormal columns `U : Matrix (Fin d) (Fin r)
ℝ` (`Uᵀ * U = 1`) and non-increasing eigenvalues `lam : Fin r → ℝ` (`Antitone lam`) such that
`H = U * Matrix.diagonal lam * Uᵀ`. When `H` has minimum eigenvalue `< 0`, `lam` at index
`⟨r - 1, _⟩` equals `minSymmEigenvalue H`. -/
structure SymmRankDecomposition {d r : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) where
  /-- Orthonormal `d × r` eigenvector matrix `U` (`Uᵀ * U = 1`). -/
  U : Matrix (Fin d) (Fin r) ℝ
  /-- Non-increasing eigenvalue vector `λ_1 ≥ … ≥ λ_r` (`Antitone lam`). -/
  lam : Fin r → ℝ
  hU_orth : Uᵀ * U = 1
  hlam_anti : Antitone lam
  hH_eq : H = U * Matrix.diagonal lam * Uᵀ

/-- Full-space second-order `(ε_S, S_max)`-true iteration:
`‖S_k‖₂ ≤ S_max` and `∇²f(x_k)` admits a rank-`r` orthonormal eigendecomposition (`1 ≤ r ≤ d`)
whose last eigenvector `u_{r-1}` (corresponding to the smallest eigenvalue `λ_r`) satisfies
`1 - ε_S ≤ ‖w_r‖₂² ≤ 1 + ε_S` and `(⟪w_i, w_r⟫)² ≤ 16 l⁻¹ (1 + ε_S)` for all `i ≠ r - 1`, where
`w_i = S_k u_i`. -/
def IsFullSpaceSecondOrderTrueIter {l d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin l) (Fin d) ℝ)
    (r : ℕ) (hr : 1 ≤ r) (εS sMax : ℝ) : Prop :=
  ‖S‖ ≤ sMax ∧
    ∃ D : SymmRankDecomposition (r := r) (hessianMatrix f x),
      let idxLast : Fin r := ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩
      let w : Fin r → EuclideanSpace ℝ (Fin l) :=
        fun i ↦ S.toEuclideanLin (WithLp.toLp 2 (fun j ↦ D.U j i))
      (1 - εS ≤ ‖w idxLast‖ ^ 2 ∧ ‖w idxLast‖ ^ 2 ≤ 1 + εS) ∧
        ∀ i : Fin r, i ≠ idxLast →
          ⟪w i, w idxLast⟫_ℝ ^ 2 ≤ 16 * (l : ℝ)⁻¹ * (1 + εS)

@[simp, grind =]
theorem isFullSpaceSecondOrderTrueIter_iff {l d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {S : Matrix (Fin l) (Fin d) ℝ}
    {r : ℕ} {hr : 1 ≤ r} {εS sMax : ℝ} :
    IsFullSpaceSecondOrderTrueIter f x S r hr εS sMax ↔
      ‖S‖ ≤ sMax ∧
        ∃ D : SymmRankDecomposition (r := r) (hessianMatrix f x),
          let idxLast : Fin r := ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩
          let w : Fin r → EuclideanSpace ℝ (Fin l) :=
            fun i ↦ S.toEuclideanLin (WithLp.toLp 2 (fun j ↦ D.U j i))
          (1 - εS ≤ ‖w idxLast‖ ^ 2 ∧ ‖w idxLast‖ ^ 2 ≤ 1 + εS) ∧
            ∀ i : Fin r, i ≠ idxLast →
              ⟪w i, w idxLast⟫_ℝ ^ 2 ≤ 16 * (l : ℝ)⁻¹ * (1 + εS) := by
  unfold IsFullSpaceSecondOrderTrueIter
  rfl

/-- Curvature factor `m(ε_S, r, l, κ_H) = 1 - ε_S + 16 ((r - 1) / l) ((1 + ε_S) / (1 - ε_S))
κ_H`. -/
def curvatureFactorM (εS : ℝ) (r l : ℕ) (κH : ℝ) : ℝ :=
  1 - εS + 16 * (((r - 1 : ℕ) : ℝ) / (l : ℝ)) * ((1 + εS) / (1 - εS)) * κH

theorem curvatureFactorM_def (εS : ℝ) (r l : ℕ) (κH : ℝ) :
    curvatureFactorM εS r l κH =
      1 - εS + 16 * (((r - 1 : ℕ) : ℝ) / (l : ℝ)) * ((1 + εS) / (1 - εS)) * κH := by
  unfold curvatureFactorM
  rfl

/-- Full-space second-order decrease formula `h(ε_H, α_k)`. -/
def fullSpaceSecondOrderDecreaseFn (θ sMax κS εS : ℝ) (r l : ℕ) (κH εH α : ℝ) : ℝ :=
  (θ * εH ^ 3 * curvatureFactorM εS r l κH ^ 3 / (3 * α)) *
    (2 * sMax ^ 2 / α + κS)⁻¹ ^ 3

theorem fullSpaceSecondOrderDecreaseFn_def (θ sMax κS εS : ℝ) (r l : ℕ) (κH εH α : ℝ) :
    fullSpaceSecondOrderDecreaseFn θ sMax κS εS r l κH εH α =
      (θ * εH ^ 3 * curvatureFactorM εS r l κH ^ 3 / (3 * α)) *
        (2 * sMax ^ 2 / α + κS)⁻¹ ^ 3 := by
  unfold fullSpaceSecondOrderDecreaseFn
  rfl

/-- Globally non-decreasing envelope of `fullSpaceSecondOrderDecreaseFn` on `(0, α_max]`. -/
def fullSpaceSecondOrderCappedDecreaseFn (θ αMax sMax κS εS : ℝ) (r l : ℕ) (κH εH α : ℝ) : ℝ :=
  min (fullSpaceSecondOrderDecreaseFn θ sMax κS εS r l κH εH (min α αMax))
    (fullSpaceSecondOrderDecreaseFn θ sMax κS εS r l κH εH αMax)

theorem fullSpaceSecondOrderCappedDecreaseFn_def (θ αMax sMax κS εS : ℝ) (r l : ℕ)
    (κH εH α : ℝ) :
    fullSpaceSecondOrderCappedDecreaseFn θ αMax sMax κS εS r l κH εH α =
      min (fullSpaceSecondOrderDecreaseFn θ sMax κS εS r l κH εH (min α αMax))
        (fullSpaceSecondOrderDecreaseFn θ sMax κS εS r l κH εH αMax) := by
  unfold fullSpaceSecondOrderCappedDecreaseFn
  rfl

/-- Stochastic execution of fixed-dimension R-ARC including the second-order
curvature condition. -/
structure IsRARCSecondOrderExecution {Ω : Type*} [mΩ : MeasurableSpace Ω] {l d : ℕ}
    (P : Measure Ω) (cfg : GenericAlgConfig d) (κT κS : ℝ)
    (μ : Measure (Matrix (Fin l) (Fin d) ℝ))
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (ℱ : ℕ → MeasurableSpace Ω)
    (S : ℕ → Ω → Matrix (Fin l) (Fin d) ℝ)
    (sHat : ℕ → Ω → EuclideanSpace ℝ (Fin l))
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (α : ℕ → Ω → ℝ) : Prop where
  hκT_nonneg : 0 ≤ κT
  hκS_nonneg : 0 ≤ κS
  hS_meas : ∀ k, Measurable[ℱ (k + 1)] (S k)
  hsHat_meas : ∀ k, Measurable[ℱ (k + 1)] (sHat k)
  hS_law : ∀ k, HasLaw (S k) μ P
  hS_indep : ∀ k, Indep (ℱ k) (MeasurableSpace.comap (S k) inferInstance) P
  hstep : ∀ k ω, IsRARCSecondOrderStep f (x k ω) (S k ω) (α k ω) κT κS (sHat k ω)
  hgen : IsGenericExecution cfg ℱ x (fun k ω ↦ (S k ω)ᵀ.toEuclideanLin (sHat k ω)) α
    (fun k ω ↦ IsRARCSuccessful f cfg.θ (x k ω) (S k ω) (sHat k ω))

/-! ### 7. Alternative sketching matrix ensembles (Appendix A) -/

/-- Uniform distribution on `s`-element subsets of `Fin l` (`s ≤ l`) paired with independent
Rademacher signs `±1`, forming an `s`-hashing matrix. -/
def IsSHashingLaw {Ω : Type*} [MeasurableSpace Ω] {l d s : ℕ}
    (S : Ω → Matrix (Fin l) (Fin d) ℝ) (P : Measure Ω) : Prop :=
  1 ≤ s ∧ s ≤ l ∧
    ∃ (I : Fin d → Ω → {A : Finset (Fin l) // A.card = s})
      (ξ : Fin d → Fin l → Ω → Bool),
      (∀ j, Measurable (I j)) ∧
      (∀ j i, Measurable (ξ j i)) ∧
      iIndepFun (fun j ω ↦ (I j ω, fun i ↦ ξ j i ω)) P ∧
      (∀ j (A : {A : Finset (Fin l) // A.card = s}) (b : Fin l → Bool),
        P.real {ω | I j ω = A ∧ (∀ i, ξ j i ω = b i)} =
          ((Nat.choose l s : ℝ) * (2 : ℝ) ^ l)⁻¹) ∧
      (∀ ω i j, S ω i j =
        if i ∈ (I j ω).1 then
          (if ξ j i ω then (1 : ℝ) else -1) / Real.sqrt (s : ℝ)
        else 0)

@[simp, grind =]
theorem isSHashingLaw_iff {Ω : Type*} [MeasurableSpace Ω] {l d s : ℕ}
    {S : Ω → Matrix (Fin l) (Fin d) ℝ} {P : Measure Ω} :
    IsSHashingLaw (s := s) S P ↔
      1 ≤ s ∧ s ≤ l ∧
        ∃ (I : Fin d → Ω → {A : Finset (Fin l) // A.card = s})
          (ξ : Fin d → Fin l → Ω → Bool),
          (∀ j, Measurable (I j)) ∧
          (∀ j i, Measurable (ξ j i)) ∧
          iIndepFun (fun j ω ↦ (I j ω, fun i ↦ ξ j i ω)) P ∧
          (∀ j (A : {A : Finset (Fin l) // A.card = s}) (b : Fin l → Bool),
            P.real {ω | I j ω = A ∧ (∀ i, ξ j i ω = b i)} =
              ((Nat.choose l s : ℝ) * (2 : ℝ) ^ l)⁻¹) ∧
          (∀ ω i j, S ω i j =
            if i ∈ (I j ω).1 then
              (if ξ j i ω then (1 : ℝ) else -1) / Real.sqrt (s : ℝ)
            else 0) := by
  unfold IsSHashingLaw
  rfl

/-- Block-partition `s`-hashing variant matrix (`cartis_hashing` / `Zhen-PhD`, referenced in
`\label{def:HRHT}`): for `1 ≤ s` and `l = s * b`, each column `j` independently picks one row
uniformly in each of the `s` blocks of size `b` with independent `±1 / √s` signs. -/
def IsSHashingVariantLaw {Ω : Type*} [MeasurableSpace Ω] {l d s : ℕ}
    (S : Ω → Matrix (Fin l) (Fin d) ℝ) (P : Measure Ω) : Prop :=
  1 ≤ s ∧ ∃ (b : ℕ) (_ : 1 ≤ b) (hl : l = s * b)
    (blk : Fin d → Fin s → Ω → Fin b) (ξ : Fin d → Fin s → Ω → Bool),
    (∀ j r, Measurable (blk j r)) ∧
    (∀ j r, Measurable (ξ j r)) ∧
    iIndepFun (fun j ω ↦ (fun r ↦ blk j r ω, fun r ↦ ξ j r ω)) P ∧
    (∀ j (u : Fin s → Fin b) (sgn : Fin s → Bool),
      P.real {ω | (∀ r, blk j r ω = u r) ∧ (∀ r, ξ j r ω = sgn r)} =
        (((b : ℝ) ^ s) * (2 : ℝ) ^ s)⁻¹) ∧
    (∀ ω i j, S ω i j =
      let r : Fin s := ⟨i.val / b, by
        have hi : i.val < s * b := hl ▸ i.isLt
        exact Nat.div_lt_of_lt_mul (by simpa [mul_comm] using hi)⟩
      if i.val % b = (blk j r ω).val then
        (if ξ j r ω then (1 : ℝ) else -1) / Real.sqrt (s : ℝ)
      else 0)

@[simp, grind =]
theorem isSHashingVariantLaw_iff {Ω : Type*} [MeasurableSpace Ω] {l d s : ℕ}
    {S : Ω → Matrix (Fin l) (Fin d) ℝ} {P : Measure Ω} :
    IsSHashingVariantLaw (s := s) S P ↔
      1 ≤ s ∧ ∃ (b : ℕ) (_ : 1 ≤ b) (hl : l = s * b)
        (blk : Fin d → Fin s → Ω → Fin b) (ξ : Fin d → Fin s → Ω → Bool),
        (∀ j r, Measurable (blk j r)) ∧
        (∀ j r, Measurable (ξ j r)) ∧
        iIndepFun (fun j ω ↦ (fun r ↦ blk j r ω, fun r ↦ ξ j r ω)) P ∧
        (∀ j (u : Fin s → Fin b) (sgn : Fin s → Bool),
          P.real {ω | (∀ r, blk j r ω = u r) ∧ (∀ r, ξ j r ω = sgn r)} =
            (((b : ℝ) ^ s) * (2 : ℝ) ^ s)⁻¹) ∧
        (∀ ω i j, S ω i j =
          let r : Fin s := ⟨i.val / b, by
            have hi : i.val < s * b := hl ▸ i.isLt
            exact Nat.div_lt_of_lt_mul (by simpa [mul_comm] using hi)⟩
          if i.val % b = (blk j r ω).val then
            (if ξ j r ω then (1 : ℝ) else -1) / Real.sqrt (s : ℝ)
          else 0) := by
  unfold IsSHashingVariantLaw
  rfl

/-- Scaled row-sampling matrix law: `l ≥ 1`, `d ≥ 1`, and independently for
each row `i ∈ Fin l`, an index `idx i ω ∈ Fin d` is drawn uniformly at random and
`S ω i j = √(d / l)` for `j = idx i ω` (`0` otherwise). -/
def IsScaledSamplingLaw {Ω : Type*} [MeasurableSpace Ω] {l d : ℕ}
    (S : Ω → Matrix (Fin l) (Fin d) ℝ) (P : Measure Ω) : Prop :=
  1 ≤ l ∧ 1 ≤ d ∧
    ∃ idx : Fin l → Ω → Fin d,
      (∀ i, Measurable (idx i)) ∧
      iIndepFun idx P ∧
      (∀ i j, P.real {ω | idx i ω = j} = (d : ℝ)⁻¹) ∧
      (∀ ω i j, S ω i j = if j = idx i ω then Real.sqrt ((d : ℝ) / (l : ℝ)) else 0)

@[simp, grind =]
theorem isScaledSamplingLaw_iff {Ω : Type*} [MeasurableSpace Ω] {l d : ℕ}
    {S : Ω → Matrix (Fin l) (Fin d) ℝ} {P : Measure Ω} :
    IsScaledSamplingLaw S P ↔
      1 ≤ l ∧ 1 ≤ d ∧
        ∃ idx : Fin l → Ω → Fin d,
          (∀ i, Measurable (idx i)) ∧
          iIndepFun idx P ∧
          (∀ i j, P.real {ω | idx i ω = j} = (d : ℝ)⁻¹) ∧
          (∀ ω i j, S ω i j = if j = idx i ω then Real.sqrt ((d : ℝ) / (l : ℝ)) else 0) := by
  unfold IsScaledSamplingLaw
  rfl

/-- Bitwise binary inner product `⟨a, b⟩₂ = ∑_{t < k} (a.testBit t && b.testBit t)` used in the
Walsh–Hadamard matrix. -/
def natBitDot (a b : ℕ) : ℕ :=
  ((Finset.range (Nat.log2 (max a b) + 1)).filter fun t ↦ a.testBit t && b.testBit t).card

theorem natBitDot_def (a b : ℕ) :
    natBitDot a b =
      ((Finset.range (Nat.log2 (max a b) + 1)).filter fun t ↦ a.testBit t && b.testBit t).card := by
  unfold natBitDot
  rfl

/-- The `d × d` normalized Walsh–Hadamard matrix `H_{ij} = d^{-1/2} (-1)^{⟨i_2, j_2⟩}`
(`\label{def:SRHT}`; Lean's `Fin d` is `0`-indexed, matching `(i - 1)_2` for
`1`-indexed `i ∈ {1, …, d}`). -/
def walshHadamardMatrix (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ (Real.sqrt (d : ℝ))⁻¹ * (-1 : ℝ) ^ natBitDot i.val j.val

@[simp, grind =]
theorem walshHadamardMatrix_apply (d : ℕ) (i j : Fin d) :
    walshHadamardMatrix d i j = (Real.sqrt (d : ℝ))⁻¹ * (-1 : ℝ) ^ natBitDot i.val j.val := by
  unfold walshHadamardMatrix
  rfl

/-- Random `d × d` Rademacher sign diagonal matrix law (`D = diag(±1)` with i.i.d. uniform `±1`
diagonal entries; `\label{def:SRHT}`). -/
def IsRademacherDiagLaw {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (D : Ω → Matrix (Fin d) (Fin d) ℝ) (P : Measure Ω) : Prop :=
  ∃ ε : Fin d → Ω → Bool,
    (∀ j, Measurable (ε j)) ∧
    iIndepFun ε P ∧
    (∀ j (b : Bool), P.real {ω | ε j ω = b} = (2 : ℝ)⁻¹) ∧
    (∀ ω, D ω = Matrix.diagonal fun j ↦ if ε j ω then (1 : ℝ) else -1)

@[simp, grind =]
theorem isRademacherDiagLaw_iff {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {D : Ω → Matrix (Fin d) (Fin d) ℝ} {P : Measure Ω} :
    IsRademacherDiagLaw D P ↔
      ∃ ε : Fin d → Ω → Bool,
        (∀ j, Measurable (ε j)) ∧
        iIndepFun ε P ∧
        (∀ j (b : Bool), P.real {ω | ε j ω = b} = (2 : ℝ)⁻¹) ∧
        (∀ ω, D ω = Matrix.diagonal fun j ↦ if ε j ω then (1 : ℝ) else -1) := by
  unfold IsRademacherDiagLaw
  rfl

/-- Subsampled Randomized Hadamard Transform (SRHT) law: `S = S_s * H * D` with
`l ≤ d`, `D` a Rademacher diagonal matrix, `H` the `d × d` Walsh–Hadamard matrix (`d = 2^q`), and
`S_s` an independent `l × d` scaled sampling matrix. -/
def IsSRHTLaw {Ω : Type*} [MeasurableSpace Ω] {l d : ℕ}
    (S : Ω → Matrix (Fin l) (Fin d) ℝ) (P : Measure Ω) : Prop :=
  l ≤ d ∧ (∃ q : ℕ, d = 2 ^ q) ∧
    ∃ (Ss : Ω → Matrix (Fin l) (Fin d) ℝ) (D : Ω → Matrix (Fin d) (Fin d) ℝ),
      Measurable Ss ∧ Measurable D ∧
      IsScaledSamplingLaw Ss P ∧
      IsRademacherDiagLaw D P ∧
      IndepFun Ss D P ∧
      ∀ ω, S ω = Ss ω * walshHadamardMatrix d * D ω

@[simp, grind =]
theorem isSRHTLaw_iff {Ω : Type*} [MeasurableSpace Ω] {l d : ℕ}
    {S : Ω → Matrix (Fin l) (Fin d) ℝ} {P : Measure Ω} :
    IsSRHTLaw S P ↔
      l ≤ d ∧ (∃ q : ℕ, d = 2 ^ q) ∧
        ∃ (Ss : Ω → Matrix (Fin l) (Fin d) ℝ) (D : Ω → Matrix (Fin d) (Fin d) ℝ),
          Measurable Ss ∧ Measurable D ∧
          IsScaledSamplingLaw Ss P ∧
          IsRademacherDiagLaw D P ∧
          IndepFun Ss D P ∧
          ∀ ω, S ω = Ss ω * walshHadamardMatrix d * D ω := by
  unfold IsSRHTLaw
  rfl

/-- Hashed Randomized Hadamard Transform (HRHT) law: `S = S_h * H * D` with
`l ≤ d`, `D` a Rademacher diagonal matrix, `H` the `d × d` Walsh–Hadamard matrix (`d = 2^q`), and
`S_h` an independent `l × d` `s`-hashing or `s`-hashing variant matrix. -/
def IsHRHTLaw {Ω : Type*} [MeasurableSpace Ω] {l d s : ℕ}
    (S : Ω → Matrix (Fin l) (Fin d) ℝ) (P : Measure Ω) : Prop :=
  l ≤ d ∧ (∃ q : ℕ, d = 2 ^ q) ∧
    ∃ (Sh : Ω → Matrix (Fin l) (Fin d) ℝ) (D : Ω → Matrix (Fin d) (Fin d) ℝ),
      Measurable Sh ∧ Measurable D ∧
      (IsSHashingLaw (s := s) Sh P ∨ IsSHashingVariantLaw (s := s) Sh P) ∧
      IsRademacherDiagLaw D P ∧
      IndepFun Sh D P ∧
      ∀ ω, S ω = Sh ω * walshHadamardMatrix d * D ω

@[simp, grind =]
theorem isHRHTLaw_iff {Ω : Type*} [MeasurableSpace Ω] {l d s : ℕ}
    {S : Ω → Matrix (Fin l) (Fin d) ℝ} {P : Measure Ω} :
    IsHRHTLaw (s := s) S P ↔
      l ≤ d ∧ (∃ q : ℕ, d = 2 ^ q) ∧
        ∃ (Sh : Ω → Matrix (Fin l) (Fin d) ℝ) (D : Ω → Matrix (Fin d) (Fin d) ℝ),
          Measurable Sh ∧ Measurable D ∧
          (IsSHashingLaw (s := s) Sh P ∨ IsSHashingVariantLaw (s := s) Sh P) ∧
          IsRademacherDiagLaw D P ∧
          IndepFun Sh D P ∧
          ∀ ω, S ω = Sh ω * walshHadamardMatrix d * D ω := by
  unfold IsHRHTLaw
  rfl

/-- Haar-distributed orthogonal random matrix, distributed according to the
canonical normalized Haar measure `ProbabilityTheory.haarOrthogonalMeasure d` on
`Matrix.orthogonalGroup (Fin d) ℝ`. -/
def IsHaarOrthogonalLaw {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (U : Ω → Matrix.orthogonalGroup (Fin d) ℝ) (P : Measure Ω) : Prop :=
  HasLaw U (ProbabilityTheory.haarOrthogonalMeasure d) P

@[simp, grind =]
theorem isHaarOrthogonalLaw_iff {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {U : Ω → Matrix.orthogonalGroup (Fin d) ℝ} {P : Measure Ω} :
    IsHaarOrthogonalLaw U P ↔ HasLaw U (ProbabilityTheory.haarOrthogonalMeasure d) P := by
  unfold IsHaarOrthogonalLaw
  rfl

/-- Scaled Haar-distributed rectangular random matrix (`main.tex:1758-1760`): for `1 ≤ l ≤ d`,
`S = √(d / l) • \tilde{S}` where `\tilde{S}` consists of the first `l` rows of a Haar-distributed
orthogonal matrix `U : Ω → Matrix.orthogonalGroup (Fin d) ℝ`. -/
def IsScaledHaarLaw {Ω : Type*} [MeasurableSpace Ω] {l d : ℕ}
    (S : Ω → Matrix (Fin l) (Fin d) ℝ) (P : Measure Ω) : Prop :=
  1 ≤ l ∧ ∃ (hld : l ≤ d) (U : Ω → Matrix.orthogonalGroup (Fin d) ℝ),
    IsHaarOrthogonalLaw U P ∧
      ∀ ω, S ω = Real.sqrt ((d : ℝ) / (l : ℝ)) •
        (U ω : Matrix (Fin d) (Fin d) ℝ).submatrix (Fin.castLE hld) id

@[simp, grind =]
theorem isScaledHaarLaw_iff {Ω : Type*} [MeasurableSpace Ω] {l d : ℕ}
    {S : Ω → Matrix (Fin l) (Fin d) ℝ} {P : Measure Ω} :
    IsScaledHaarLaw S P ↔
      1 ≤ l ∧ ∃ (hld : l ≤ d) (U : Ω → Matrix.orthogonalGroup (Fin d) ℝ),
        IsHaarOrthogonalLaw U P ∧
          ∀ ω, S ω = Real.sqrt ((d : ℝ) / (l : ℝ)) •
            (U ω : Matrix (Fin d) (Fin d) ℝ).submatrix (Fin.castLE hld) id := by
  unfold IsScaledHaarLaw
  rfl

/-! ### 8. Sparse-Hessian true iterations (Appendix B) -/

/-- Constant `c_k = √(4 (1 - ε_S)^{1/2} S_max / (3 α_max))` from
`\label{def:true:CBGN:SparseHess}`. -/
def sparseHessianConst (εS sMax αMax : ℝ) : ℝ :=
  Real.sqrt (4 * Real.sqrt (1 - εS) * sMax / (3 * αMax))

theorem sparseHessianConst_def (εS sMax αMax : ℝ) :
    sparseHessianConst εS sMax αMax =
      Real.sqrt (4 * Real.sqrt (1 - εS) * sMax / (3 * αMax)) := by
  unfold sparseHessianConst
  rfl

/-- Sparse-Hessian `(ε_S, S_max)`-true iteration (`\label{def:true:CBGN:SparseHess}`, lines
`1775-1785`). -/
def IsSparseHessianTrueIter {l d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin l) (Fin d) ℝ)
    (αMax ε εS sMax : ℝ) : Prop :=
  ‖S * hessianMatrix f x‖ ≤ sparseHessianConst εS sMax αMax * Real.sqrt ε ∧
    (1 - εS) * ε ^ 2 ≤ ‖S.toEuclideanLin (gradient f x)‖ ^ 2 ∧
    ‖S‖ ≤ sMax

@[simp, grind =]
theorem isSparseHessianTrueIter_iff {l d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {S : Matrix (Fin l) (Fin d) ℝ}
    {αMax ε εS sMax : ℝ} :
    IsSparseHessianTrueIter f x S αMax ε εS sMax ↔
      ‖S * hessianMatrix f x‖ ≤ sparseHessianConst εS sMax αMax * Real.sqrt ε ∧
        (1 - εS) * ε ^ 2 ≤ ‖S.toEuclideanLin (gradient f x)‖ ^ 2 ∧
        ‖S‖ ≤ sMax := by
  unfold IsSparseHessianTrueIter
  rfl

/-- Pre-criticality sparse-Hessian true iteration (`IsSparseHessianTrueIterBeforeCrit`): requires
the gradient lower bound `(1 - ε_S) ε² ≤ ‖S_k ∇f(x_k)‖₂²` only at non-critical points
`ε < ‖∇f(x_k)‖₂` (avoiding the Ekeland vacuity at critical points where `‖∇f(x)‖₂ = 0`). -/
def IsSparseHessianTrueIterBeforeCrit {l d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin l) (Fin d) ℝ)
    (αMax ε εS sMax : ℝ) : Prop :=
  ‖S * hessianMatrix f x‖ ≤ sparseHessianConst εS sMax αMax * Real.sqrt ε ∧
    (ε < ‖gradient f x‖ →
      (1 - εS) * ε ^ 2 ≤ ‖S.toEuclideanLin (gradient f x)‖ ^ 2) ∧
    ‖S‖ ≤ sMax

@[simp, grind =]
theorem isSparseHessianTrueIterBeforeCrit_iff {l d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {S : Matrix (Fin l) (Fin d) ℝ}
    {αMax ε εS sMax : ℝ} :
    IsSparseHessianTrueIterBeforeCrit f x S αMax ε εS sMax ↔
      ‖S * hessianMatrix f x‖ ≤ sparseHessianConst εS sMax αMax * Real.sqrt ε ∧
        (ε < ‖gradient f x‖ →
          (1 - εS) * ε ^ 2 ≤ ‖S.toEuclideanLin (gradient f x)‖ ^ 2) ∧
        ‖S‖ ≤ sMax := by
  unfold IsSparseHessianTrueIterBeforeCrit
  rfl

/-- Sparse-Hessian decrease function `h(ε, α_k) = (θ α_k² ε^{3/2} / 3) ((1 - ε_S)^{1/2} / (3 S_max
α_max))^{3/2}`. -/
def sparseHessianDecreaseFn (θ αMax εS sMax ε α : ℝ) : ℝ :=
  (θ * α ^ 2 * ε ^ ((3 : ℝ) / 2) / 3) *
    (Real.sqrt (1 - εS) / (3 * sMax * αMax)) ^ ((3 : ℝ) / 2)

theorem sparseHessianDecreaseFn_def (θ αMax εS sMax ε α : ℝ) :
    sparseHessianDecreaseFn θ αMax εS sMax ε α =
      (θ * α ^ 2 * ε ^ ((3 : ℝ) / 2) / 3) *
        (Real.sqrt (1 - εS) / (3 * sMax * αMax)) ^ ((3 : ℝ) / 2) := by
  unfold sparseHessianDecreaseFn
  rfl

end Papers.arxiv_2501_09734
