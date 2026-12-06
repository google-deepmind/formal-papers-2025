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

public import PaperLib.Analysis.Matrix.Interlacing
public import PaperLib.NumericalAnalysis.LinearAlgebra.ObliviousSketch.Defs
public import PaperLib.NumericalAnalysis.LinearAlgebra.ObliviousSketch.GaussianOSE
public import PaperLib.Optimization.SecondOrder.SecondOrderStationarity
public import PaperLib.Probability.RandomMatrix.GaussianComparison
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Core Definitions for Random Subspace Cubic-Regularization (`arXiv:2501.09734v1`, §§1–4)

This module defines the shared mathematical objects, random subspace embedding notions, low-rank
function classes, generic random-model optimization trajectories, and the fixed-dimension Random
Subspace Adaptive Regularization using Cubics (R-ARC) algorithm from Sections 1–4 of
`arXiv:2501.09734v1`, under standard Lean axioms on canonical `EuclideanSpace`, `Matrix`,
`MeasureTheory`, and `TauCeti` calculus carriers.

## Main declarations

* Subspace embeddings, scaled Gaussians, and low-rank functions: `hessianMatrix`,
  `IsRangeSubspaceEmbedding`, `IsSetObliviousEmbedding`, `IsScaledGaussianLaw`,
  `HasSubspaceVariation`, `HasEffectiveRank`.
* Generic framework (`alg:generic`, `AA2`–`AA5`): `ReachesCriticalityBy`, `BeforeCriticality`,
  `GenericAlgConfig`, `IsGenericExecution`, `trueIndicator`, `SatisfiesTrueProbAssumption`,
  `SatisfiesSuccessBelowThreshold`, `SatisfiesModelDecrease`, `SatisfiesMonotoneObjective`,
  `tauAlpha`, `alphaMin`, `iterationPrefactor`.
* R-ARC (`alg:R-ARC`, §4): `cubicTaylorModel`, `cubicRegModel`, `cubicRegModelGradVec`,
  `cubicRegModelHessMat`, `IsRARCFirstOrderStep`, `IsRARCSecondOrderStep`, `IsRARCSuccessful`,
  `IsRARCExecution`, `gradHessAugMatrix`, `IsFirstOrderTrueIter`, `firstOrderCrit`,
  `rarcAlphaLow`, `firstOrderDecreaseFn`.

## Source correspondence

* `main.tex` (`arXiv:2501.09734v1`):
  `\label{def:sketch}`, unlabelled oblivious-embedding definition (`main.tex:115-117`),
  `\label{eq:hEpsAlphaCB}`.

## Formalization Notes

* In `alg:R-ARC` (`main.tex:359`), `\alpha_0 = \alphaMax \gamma^p` omits the subscript `1` on
  `\gamma_1` from `alg:generic` (`main.tex:197`); formalized consistently with `\gamma_1^p`.
* See `README.md#formalization-notes` for full details on downstream theorem-statement
  discrepancies.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_09734

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Matrix Matrix.Norms.L2Operator NNReal RealInnerProductSpace

/-! ### 1. Euclidean Hessian matrices, subspace embeddings, and scaled Gaussians -/

/-- The `d × d` real Hessian matrix of `f : EuclideanSpace ℝ (Fin d) → ℝ` at `x`, obtained from the
canonical Hilbert-space `TauCeti.hessianOperator f x` via `Matrix.toEuclideanCLM.symm`. -/
def hessianMatrix {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm (TauCeti.hessianOperator f x)

theorem hessianMatrix_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    hessianMatrix f x =
      (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm (TauCeti.hessianOperator f x) := by
  unfold hessianMatrix
  rfl

@[simp, grind =]
theorem toEuclideanCLM_hessianMatrix {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (hessianMatrix f x) =
      TauCeti.hessianOperator f x := by
  rw [hessianMatrix_def]
  exact StarAlgEquiv.apply_symm_apply (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)) _

@[simp, grind =]
theorem toEuclideanLin_hessianMatrix {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x v : EuclideanSpace ℝ (Fin d)) :
    (hessianMatrix f x).toEuclideanLin v = TauCeti.hessianOperator f x v := by
  rw [← Matrix.toEuclideanCLM_apply, toEuclideanCLM_hessianMatrix]

theorem isSymm_hessianMatrix {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : ContDiffAt ℝ 2 f x) :
    (hessianMatrix f x).IsSymm := by
  have hsa : IsSelfAdjoint (TauCeti.hessianOperator f x) := hf.isSelfAdjoint_hessianOperator
  have hadj : (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (hessianMatrix f x)).adjoint =
      Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (hessianMatrix f x) := by
    simpa [toEuclideanCLM_hessianMatrix] using hsa.adjoint_eq
  rw [Matrix.adjoint_toEuclideanCLM, Matrix.conjTranspose_eq_transpose_of_trivial] at hadj
  exact (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).injective hadj

theorem isHermitian_hessianMatrix {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : ContDiffAt ℝ 2 f x) :
    (hessianMatrix f x).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_hessianMatrix hf

/-- An `ε`-subspace embedding for the column range of `B : Matrix (Fin d)
(Fin k) ℝ` is a sketching matrix `S : Matrix (Fin l) (Fin d) ℝ` preserving squared Euclidean norms
on `range B` within factor `1 ± ε`. -/
def IsRangeSubspaceEmbedding {l d k : ℕ} (B : Matrix (Fin d) (Fin k) ℝ)
    (S : Matrix (Fin l) (Fin d) ℝ) (ε : ℝ) : Prop :=
  ∀ y ∈ LinearMap.range B.toEuclideanLin,
    (1 - ε) * ‖y‖ ^ 2 ≤ ‖S.toEuclideanLin y‖ ^ 2 ∧
      ‖S.toEuclideanLin y‖ ^ 2 ≤ (1 + ε) * ‖y‖ ^ 2

@[simp, grind =]
theorem isRangeSubspaceEmbedding_iff {l d k : ℕ} {B : Matrix (Fin d) (Fin k) ℝ}
    {S : Matrix (Fin l) (Fin d) ℝ} {ε : ℝ} :
    IsRangeSubspaceEmbedding B S ε ↔
      ∀ y ∈ LinearMap.range B.toEuclideanLin,
        (1 - ε) * ‖y‖ ^ 2 ≤ ‖S.toEuclideanLin y‖ ^ 2 ∧
          ‖S.toEuclideanLin y‖ ^ 2 ≤ (1 + ε) * ‖y‖ ^ 2 := by
  unfold IsRangeSubspaceEmbedding
  rfl

theorem isRangeSubspaceEmbedding_iff_isSubspaceEmbedding {l d k : ℕ}
    {B : Matrix (Fin d) (Fin k) ℝ} {S : Matrix (Fin l) (Fin d) ℝ} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    IsRangeSubspaceEmbedding B S ε ↔
      S.IsSubspaceEmbedding (LinearMap.range B.toEuclideanLin) ε := by
  rw [Matrix.isSubspaceEmbedding_iff, isRangeSubspaceEmbedding_iff]
  exact ⟨fun h ↦ ⟨hε0, hε1, h⟩, fun h ↦ h.2.2⟩

/-- An `(ε, δ)`-oblivious embedding for sets of vectors of a given family (`main.tex:115-117`): a
probability law `μ` on `Matrix (Fin l) (Fin d) ℝ` embeds any fixed set `Y ∈ 𝒴` within squared-norm
distortion `ε` with probability at least `1 - δ`. -/
def IsSetObliviousEmbedding {l d : ℕ} (μ : Measure (Matrix (Fin l) (Fin d) ℝ))
    (𝒴 : Set (Set (EuclideanSpace ℝ (Fin d)))) (ε δ : ℝ) : Prop :=
  IsProbabilityMeasure μ ∧
    ∀ Y ∈ 𝒴, 1 - δ ≤ μ.real {S : Matrix (Fin l) (Fin d) ℝ |
      ∀ y ∈ Y, (1 - ε) * ‖y‖ ^ 2 ≤ ‖S.toEuclideanLin y‖ ^ 2 ∧
        ‖S.toEuclideanLin y‖ ^ 2 ≤ (1 + ε) * ‖y‖ ^ 2}

@[simp, grind =]
theorem isSetObliviousEmbedding_iff {l d : ℕ} {μ : Measure (Matrix (Fin l) (Fin d) ℝ)}
    {𝒴 : Set (Set (EuclideanSpace ℝ (Fin d)))} {ε δ : ℝ} :
    IsSetObliviousEmbedding μ 𝒴 ε δ ↔
      IsProbabilityMeasure μ ∧
        ∀ Y ∈ 𝒴, 1 - δ ≤ μ.real {S : Matrix (Fin l) (Fin d) ℝ |
          ∀ y ∈ Y, (1 - ε) * ‖y‖ ^ 2 ≤ ‖S.toEuclideanLin y‖ ^ 2 ∧
            ‖S.toEuclideanLin y‖ ^ 2 ≤ (1 + ε) * ‖y‖ ^ 2} := by
  unfold IsSetObliviousEmbedding
  rfl

/-- A random `l × d` real matrix `S` on `(Ω, P)` is a *scaled Gaussian matrix* when `l ≥ 1` and
its entries are i.i.d. `N(0, l⁻¹)`, equivalently `S` has
law `Matrix.scaledGaussianMatrixMeasure l d` (`TauCeti.Probability.scaledGaussianMatrix l d
(√l)⁻¹`). -/
def IsScaledGaussianLaw {Ω : Type*} [MeasurableSpace Ω] {l d : ℕ}
    (S : Ω → Matrix (Fin l) (Fin d) ℝ) (P : Measure Ω) : Prop :=
  1 ≤ l ∧ HasLaw S (Matrix.scaledGaussianMatrixMeasure l d) P

@[simp, grind =]
theorem isScaledGaussianLaw_iff {Ω : Type*} [MeasurableSpace Ω] {l d : ℕ}
    {S : Ω → Matrix (Fin l) (Fin d) ℝ} {P : Measure Ω} :
    IsScaledGaussianLaw S P ↔ 1 ≤ l ∧ HasLaw S (Matrix.scaledGaussianMatrixMeasure l d) P := by
  unfold IsScaledGaussianLaw
  rfl

/-! ### 2. Low-rank functions -/

/-- A function `f : EuclideanSpace ℝ (Fin d) → ℝ` varies only within an `r`-dimensional subspace
(`r ≤ d`) if there exists a linear subspace `T` of dimension `r` along whose orthogonal complement
`Tᗮ` the function is invariant (`f (x_T + x_perp) = f x_T`). -/
def HasSubspaceVariation {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (r : ℕ) : Prop :=
  r ≤ d ∧ ∃ T : Submodule ℝ (EuclideanSpace ℝ (Fin d)),
    Module.finrank ℝ T = r ∧
      ∀ xT ∈ T, ∀ xPerp ∈ Tᗮ, f (xT + xPerp) = f xT

@[simp, grind =]
theorem hasSubspaceVariation_iff {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {r : ℕ} :
    HasSubspaceVariation f r ↔
      r ≤ d ∧ ∃ T : Submodule ℝ (EuclideanSpace ℝ (Fin d)),
        Module.finrank ℝ T = r ∧
          ∀ xT ∈ T, ∀ xPerp ∈ Tᗮ, f (xT + xPerp) = f xT := by
  unfold HasSubspaceVariation
  rfl

/-- A function `f : EuclideanSpace ℝ (Fin d) → ℝ` has *effective rank* `r`
if `r` is the least natural number `r ≤ d` for which `HasSubspaceVariation f r` holds. -/
def HasEffectiveRank {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (r : ℕ) : Prop :=
  IsLeast {q : ℕ | HasSubspaceVariation f q} r

@[simp, grind =]
theorem hasEffectiveRank_iff {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {r : ℕ} :
    HasEffectiveRank f r ↔
      HasSubspaceVariation f r ∧ ∀ q : ℕ, HasSubspaceVariation f q → r ≤ q := by
  unfold HasEffectiveRank
  simp [IsLeast, lowerBounds]

/-! ### 3. Generic random-model optimization framework -/

/-- Hitting-time predicate for `\label{eqn::nEps}`: the event `{N_ε ≤ N}` where `N_ε = min {k :
crit_k ≤ ε}` is equivalent to `∃ k ≤ N, crit k ω ≤ ε`, and `k < N_ε` is equivalent to
`∀ j ≤ k, ε < crit j ω`. Using `∃ k ≤ N, crit k ω ≤ ε` avoids any junk value when the criticality
threshold is never reached. -/
def ReachesCriticalityBy {Ω : Type*} (crit : ℕ → Ω → ℝ) (ε : ℝ) (N : ℕ) (ω : Ω) : Prop :=
  ∃ k ≤ N, crit k ω ≤ ε

@[simp, grind =]
theorem reachesCriticalityBy_iff {Ω : Type*} {crit : ℕ → Ω → ℝ} {ε : ℝ} {N : ℕ} {ω : Ω} :
    ReachesCriticalityBy crit ε N ω ↔ ∃ k ≤ N, crit k ω ≤ ε := by
  unfold ReachesCriticalityBy
  rfl

/-- Event `{k < N_ε}` (`main.tex:226-231`): no iterate index `j ≤ k` has achieved
`crit j ω ≤ ε`. -/
def BeforeCriticality {Ω : Type*} (crit : ℕ → Ω → ℝ) (ε : ℝ) (k : ℕ) (ω : Ω) : Prop :=
  ∀ j ≤ k, ε < crit j ω

@[simp, grind =]
theorem beforeCriticality_iff {Ω : Type*} {crit : ℕ → Ω → ℝ} {ε : ℝ} {k : ℕ} {ω : Ω} :
    BeforeCriticality crit ε k ω ↔ ∀ j ≤ k, ε < crit j ω := by
  unfold BeforeCriticality
  rfl

theorem not_reachesCriticalityBy_iff_beforeCriticality {Ω : Type*} {crit : ℕ → Ω → ℝ}
    {ε : ℝ} {N : ℕ} {ω : Ω} :
    ¬ ReachesCriticalityBy crit ε N ω ↔ BeforeCriticality crit ε N ω := by
  simp [reachesCriticalityBy_iff, beforeCriticality_iff]

/-- Hyperparameters of the generic random-model optimization framework. -/
structure GenericAlgConfig (d : ℕ) where
  /-- Step-size contraction factor `γ₁ ∈ (0, 1)`. -/
  γ₁ : ℝ
  /-- Expansion exponent `c ∈ ℕ⁺` determining `γ₂ = γ₁ ^ (-c)`. -/
  c : ℕ
  /-- Sufficient-decrease parameter `θ ∈ (0, 1)`. -/
  θ : ℝ
  /-- Step-size ceiling `α_max > 0`. -/
  αMax : ℝ
  /-- Initial step-size exponent `p ∈ ℕ⁺` determining `α₀ = α_max * γ₁ ^ p`. -/
  p : ℕ
  /-- Deterministic initial iterate `x₀ ∈ ℝ^d`. -/
  x₀ : EuclideanSpace ℝ (Fin d)
  hγ₁_pos : 0 < γ₁
  hγ₁_lt_one : γ₁ < 1
  hc_pos : 1 ≤ c
  hθ_pos : 0 < θ
  hθ_lt_one : θ < 1
  hαMax_pos : 0 < αMax
  hp_pos : 1 ≤ p

/-- Expansion factor `γ₂ = 1 / γ₁ ^ c`. -/
def GenericAlgConfig.γ₂ {d : ℕ} (cfg : GenericAlgConfig d) : ℝ :=
  1 / cfg.γ₁ ^ cfg.c

@[simp, grind =]
theorem GenericAlgConfig.γ₂_def {d : ℕ} (cfg : GenericAlgConfig d) :
    cfg.γ₂ = 1 / cfg.γ₁ ^ cfg.c := by
  unfold GenericAlgConfig.γ₂
  rfl

/-- Initial step-size parameter `α₀ = α_max * γ₁ ^ p`. -/
def GenericAlgConfig.α₀ {d : ℕ} (cfg : GenericAlgConfig d) : ℝ :=
  cfg.αMax * cfg.γ₁ ^ cfg.p

@[simp, grind =]
theorem GenericAlgConfig.α₀_def {d : ℕ} (cfg : GenericAlgConfig d) :
    cfg.α₀ = cfg.αMax * cfg.γ₁ ^ cfg.p := by
  unfold GenericAlgConfig.α₀
  rfl

/-- Stochastic execution of `\label{alg:generic}` adapted to a filtration `ℱ` on `(Ω, P)`:
`x k` and `α k` are `ℱ k`-measurable, while the trial step `s k` and the sufficient-decrease
decision `succ k` are `ℱ (k + 1)`-measurable, updating `(x, α)` via Step 3 of `alg:generic`. -/
structure IsGenericExecution {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}
    (cfg : GenericAlgConfig d) (ℱ : ℕ → MeasurableSpace Ω)
    (x s : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (α : ℕ → Ω → ℝ)
    (succ : ℕ → Ω → Prop) : Prop where
  hℱ_mono : ∀ k, ℱ k ≤ ℱ (k + 1)
  hℱ_le : ∀ k, ℱ k ≤ mΩ
  hx_meas : ∀ k, Measurable[ℱ k] (x k)
  hα_meas : ∀ k, Measurable[ℱ k] (α k)
  hs_meas : ∀ k, Measurable[ℱ (k + 1)] (s k)
  hsucc_meas : ∀ k, MeasurableSet[ℱ (k + 1)] {ω | succ k ω}
  hx_zero : ∀ ω, x 0 ω = cfg.x₀
  hα_zero : ∀ ω, α 0 ω = cfg.α₀
  hx_succ : ∀ k ω,
    (succ k ω → x (k + 1) ω = x k ω + s k ω) ∧ (¬ succ k ω → x (k + 1) ω = x k ω)
  hα_succ : ∀ k ω,
    (succ k ω → α (k + 1) ω = min cfg.αMax (cfg.γ₂ * α k ω)) ∧
      (¬ succ k ω → α (k + 1) ω = cfg.γ₁ * α k ω)

/-- Indicator random variable `T_k ∈ {0, 1}` of a true iteration. -/
def trueIndicator {Ω : Type*} (isTrue : ℕ → Ω → Prop) (k : ℕ) (ω : Ω) : ℝ :=
  have := Classical.propDecidable (isTrue k ω)
  if isTrue k ω then 1 else 0

@[simp, grind =]
theorem trueIndicator_of_true {Ω : Type*} {isTrue : ℕ → Ω → Prop} {k : ℕ} {ω : Ω}
    (h : isTrue k ω) : trueIndicator isTrue k ω = 1 := by
  unfold trueIndicator
  classical simp [h]

@[simp, grind =]
theorem trueIndicator_of_false {Ω : Type*} {isTrue : ℕ → Ω → Prop} {k : ℕ} {ω : Ω}
    (h : ¬ isTrue k ω) : trueIndicator isTrue k ω = 0 := by
  unfold trueIndicator
  classical simp [h]

/-- Filtered probability formulation of Assumption 2.1: `δ_S ∈ (0, 1)`, `{isTrue k}`
is `ℱ (k + 1)`-measurable, and conditioned on the history `ℱ k` up to iterate `x_k` (which includes
`T₀, …, T_{k-1}` and `x_k`), iteration `k` is true with conditional probability at least
`1 - δ_S` a.e. -/
def SatisfiesTrueProbAssumption {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (ℱ : ℕ → MeasurableSpace Ω) (isTrue : ℕ → Ω → Prop) (δS : ℝ) : Prop :=
  0 < δS ∧ δS < 1 ∧
    (∀ k, MeasurableSet[ℱ (k + 1)] {ω | isTrue k ω}) ∧
    (∀ k, ∀ᵐ ω ∂P, 1 - δS ≤ P[trueIndicator isTrue k | ℱ k] ω)

@[simp, grind =]
theorem satisfiesTrueProbAssumption_iff {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : ℕ → MeasurableSpace Ω} {isTrue : ℕ → Ω → Prop} {δS : ℝ} :
    SatisfiesTrueProbAssumption P ℱ isTrue δS ↔
      0 < δS ∧ δS < 1 ∧
        (∀ k, MeasurableSet[ℱ (k + 1)] {ω | isTrue k ω}) ∧
        (∀ k, ∀ᵐ ω ∂P, 1 - δS ≤ P[trueIndicator isTrue k | ℱ k] ω) := by
  unfold SatisfiesTrueProbAssumption
  rfl

/-- Assumption 2.2 at a given accuracy `ε > 0` and threshold `α_low > 0`: every
true iteration before criticality (`k < N_ε`) with `α_k ≤ α_low` is successful. -/
def SatisfiesSuccessBelowThreshold {Ω : Type*} (crit : ℕ → Ω → ℝ) (isTrue succ : ℕ → Ω → Prop)
    (α : ℕ → Ω → ℝ) (ε αLow : ℝ) : Prop :=
  0 < αLow ∧ ∀ k ω, isTrue k ω → BeforeCriticality crit ε k ω → α k ω ≤ αLow → succ k ω

@[simp, grind =]
theorem satisfiesSuccessBelowThreshold_iff {Ω : Type*} {crit : ℕ → Ω → ℝ}
    {isTrue succ : ℕ → Ω → Prop} {α : ℕ → Ω → ℝ} {ε αLow : ℝ} :
    SatisfiesSuccessBelowThreshold crit isTrue succ α ε αLow ↔
      0 < αLow ∧ ∀ k ω, isTrue k ω → BeforeCriticality crit ε k ω → α k ω ≤ αLow → succ k ω := by
  unfold SatisfiesSuccessBelowThreshold
  rfl

/-- Assumption 2.3: `h : ℝ → ℝ → ℝ` is nonnegative, monotone non-decreasing in each
argument on `(0, ∞) × (0, ∞)`, strictly positive when both arguments are strictly positive, and
bounds `f (x_k) - f (x_k + s_k) ≥ h ε α_k` on every true successful iteration before
criticality. -/
def SatisfiesModelDecrease {Ω : Type*} {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (crit : ℕ → Ω → ℝ) (isTrue succ : ℕ → Ω → Prop)
    (x s : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (α : ℕ → Ω → ℝ)
    (h : ℝ → ℝ → ℝ) (ε : ℝ) : Prop :=
  (∀ z₁ z₂, 0 ≤ z₁ → 0 ≤ z₂ → 0 ≤ h z₁ z₂) ∧
    (∀ z₁ z₁' z₂ z₂', 0 < z₁ → z₁ ≤ z₁' → 0 < z₂ → z₂ ≤ z₂' → h z₁ z₂ ≤ h z₁' z₂') ∧
    (∀ z₁ z₂, 0 < z₁ → 0 < z₂ → 0 < h z₁ z₂) ∧
    (∀ k ω, isTrue k ω → succ k ω → BeforeCriticality crit ε k ω →
      h ε (α k ω) ≤ f (x k ω) - f (x k ω + s k ω))

@[simp, grind =]
theorem satisfiesModelDecrease_iff {Ω : Type*} {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {crit : ℕ → Ω → ℝ} {isTrue succ : ℕ → Ω → Prop}
    {x s : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {α : ℕ → Ω → ℝ}
    {h : ℝ → ℝ → ℝ} {ε : ℝ} :
    SatisfiesModelDecrease f crit isTrue succ x s α h ε ↔
      (∀ z₁ z₂, 0 ≤ z₁ → 0 ≤ z₂ → 0 ≤ h z₁ z₂) ∧
        (∀ z₁ z₁' z₂ z₂', 0 < z₁ → z₁ ≤ z₁' → 0 < z₂ → z₂ ≤ z₂' → h z₁ z₂ ≤ h z₁' z₂') ∧
        (∀ z₁ z₂, 0 < z₁ → 0 < z₂ → 0 < h z₁ z₂) ∧
        (∀ k ω, isTrue k ω → succ k ω → BeforeCriticality crit ε k ω →
          h ε (α k ω) ≤ f (x k ω) - f (x k ω + s k ω)) := by
  unfold SatisfiesModelDecrease
  rfl

/-- Assumption 2.4: objective values `f (x_k)` are non-increasing across all
iterations `k ∈ ℕ`. -/
def SatisfiesMonotoneObjective {Ω : Type*} {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ k ω, f (x (k + 1) ω) ≤ f (x k ω)

@[simp, grind =]
theorem satisfiesMonotoneObjective_iff {Ω : Type*} {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)} :
    SatisfiesMonotoneObjective f x ↔ ∀ k ω, f (x (k + 1) ω) ≤ f (x k ω) := by
  unfold SatisfiesMonotoneObjective
  rfl

/-- Step-size exponent `τ_α = ⌈log_{γ₁} (min (α_low / α₀, 1 / γ₂))⌉₊`. -/
def tauAlpha {d : ℕ} (cfg : GenericAlgConfig d) (αLow : ℝ) : ℕ :=
  Nat.ceil (Real.log (min (αLow / cfg.α₀) (1 / cfg.γ₂)) / Real.log cfg.γ₁)

theorem tauAlpha_def {d : ℕ} (cfg : GenericAlgConfig d) (αLow : ℝ) :
    tauAlpha cfg αLow =
      Nat.ceil (Real.log (min (αLow / cfg.α₀) (1 / cfg.γ₂)) / Real.log cfg.γ₁) := by
  unfold tauAlpha
  rfl

/-- Threshold step size `α_min = α₀ * γ₁ ^ τ_α`. -/
def alphaMin {d : ℕ} (cfg : GenericAlgConfig d) (αLow : ℝ) : ℝ :=
  cfg.α₀ * cfg.γ₁ ^ tauAlpha cfg αLow

theorem alphaMin_def {d : ℕ} (cfg : GenericAlgConfig d) (αLow : ℝ) :
    alphaMin cfg αLow = cfg.α₀ * cfg.γ₁ ^ tauAlpha cfg αLow := by
  unfold alphaMin
  rfl

/-- Rate prefactor `g(δ_S, δ₁) = ((1 - δ_S)(1 - δ₁) - 1 + c / (c + 1)²)^⁻¹`. -/
def iterationPrefactor (c : ℕ) (δS δ₁ : ℝ) : ℝ :=
  ((1 - δS) * (1 - δ₁) - 1 + (c : ℝ) / ((c : ℝ) + 1) ^ 2)⁻¹

theorem iterationPrefactor_def (c : ℕ) (δS δ₁ : ℝ) :
    iterationPrefactor c δS δ₁ =
      ((1 - δS) * (1 - δ₁) - 1 + (c : ℝ) / ((c : ℝ) + 1) ^ 2)⁻¹ := by
  unfold iterationPrefactor
  rfl

/-! ### 4. Random Subspace Cubic-Regularization Algorithm R-ARC -/

/-- Second-order sketched Taylor model `\hat{q}_k(\hat{s})` of `ŝ ↦ f (x_k + S_kᵀ ŝ)` around
`0`. -/
def cubicTaylorModel {l d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin l) (Fin d) ℝ)
    (sHat : EuclideanSpace ℝ (Fin l)) : ℝ :=
  f x + ⟪S.toEuclideanLin (gradient f x), sHat⟫_ℝ +
    (1 / 2 : ℝ) * ⟪sHat, (S * hessianMatrix f x * Sᵀ).toEuclideanLin sHat⟫_ℝ

theorem cubicTaylorModel_def {l d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin l) (Fin d) ℝ)
    (sHat : EuclideanSpace ℝ (Fin l)) :
    cubicTaylorModel f x S sHat =
      f x + ⟪S.toEuclideanLin (gradient f x), sHat⟫_ℝ +
        (1 / 2 : ℝ) * ⟪sHat, (S * hessianMatrix f x * Sᵀ).toEuclideanLin sHat⟫_ℝ := by
  unfold cubicTaylorModel
  rfl

@[simp, grind =]
theorem cubicTaylorModel_zero {l d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin l) (Fin d) ℝ) :
    cubicTaylorModel f x S 0 = f x := by
  simp [cubicTaylorModel_def]

/-- Reduced cubically-regularized model `\hat{m}_k(\hat{s}) = \hat{q}_k(\hat{s}) + (1 / (3 α_k))
‖S_kᵀ ŝ‖³`. -/
def cubicRegModel {l d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin l) (Fin d) ℝ) (α : ℝ)
    (sHat : EuclideanSpace ℝ (Fin l)) : ℝ :=
  cubicTaylorModel f x S sHat + (1 / (3 * α)) * ‖Sᵀ.toEuclideanLin sHat‖ ^ 3

theorem cubicRegModel_def {l d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin l) (Fin d) ℝ) (α : ℝ)
    (sHat : EuclideanSpace ℝ (Fin l)) :
    cubicRegModel f x S α sHat =
      cubicTaylorModel f x S sHat + (1 / (3 * α)) * ‖Sᵀ.toEuclideanLin sHat‖ ^ 3 := by
  unfold cubicRegModel
  rfl

@[simp, grind =]
theorem cubicRegModel_zero {l d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin l) (Fin d) ℝ) (α : ℝ) :
    cubicRegModel f x S α 0 = f x := by
  simp [cubicRegModel_def]

/-- Explicit closed-form gradient vector `∇ \hat{m}_k(\hat{s}) = S_k ∇f(x_k) + S_k ∇²f(x_k) S_kᵀ ŝ
+ (1 / α_k) ‖S_kᵀ ŝ‖ S_k S_kᵀ ŝ`. Proven equal to `gradient
(cubicRegModel f x S α) sHat` whenever `f` is `C²` at `x`. -/
def cubicRegModelGradVec {l d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin l) (Fin d) ℝ) (α : ℝ)
    (sHat : EuclideanSpace ℝ (Fin l)) : EuclideanSpace ℝ (Fin l) :=
  S.toEuclideanLin (gradient f x) +
    (S * hessianMatrix f x * Sᵀ).toEuclideanLin sHat +
    ((1 / α) * ‖Sᵀ.toEuclideanLin sHat‖) • (S * Sᵀ).toEuclideanLin sHat

theorem cubicRegModelGradVec_def {l d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin l) (Fin d) ℝ) (α : ℝ)
    (sHat : EuclideanSpace ℝ (Fin l)) :
    cubicRegModelGradVec f x S α sHat =
      S.toEuclideanLin (gradient f x) +
        (S * hessianMatrix f x * Sᵀ).toEuclideanLin sHat +
        ((1 / α) * ‖Sᵀ.toEuclideanLin sHat‖) • (S * Sᵀ).toEuclideanLin sHat := by
  unfold cubicRegModelGradVec
  rfl

/-- Explicit Hessian matrix `∇² \hat{m}_k(\hat{s})` for `S_kᵀ ŝ ≠ 0`,
proven equal to `hessianMatrix (cubicRegModel f x S α) sHat` whenever `f` is `C²` at `x` and
`Sᵀ.toEuclideanLin sHat ≠ 0` (and equal to `S * hessianMatrix f x * Sᵀ` when
`Sᵀ.toEuclideanLin sHat = 0`). -/
def cubicRegModelHessMat {l d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin l) (Fin d) ℝ) (α : ℝ)
    (sHat : EuclideanSpace ℝ (Fin l)) : Matrix (Fin l) (Fin l) ℝ :=
  let v := (S * Sᵀ).toEuclideanLin sHat
  let ns := ‖Sᵀ.toEuclideanLin sHat‖
  S * hessianMatrix f x * Sᵀ +
    (1 / α) • (ns⁻¹ • Matrix.vecMulVec v.ofLp v.ofLp + ns • (S * Sᵀ))

theorem cubicRegModelHessMat_def {l d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin l) (Fin d) ℝ) (α : ℝ)
    (sHat : EuclideanSpace ℝ (Fin l)) :
    cubicRegModelHessMat f x S α sHat =
      S * hessianMatrix f x * Sᵀ +
        (1 / α) •
          (‖Sᵀ.toEuclideanLin sHat‖⁻¹ •
              Matrix.vecMulVec ((S * Sᵀ).toEuclideanLin sHat).ofLp
                ((S * Sᵀ).toEuclideanLin sHat).ofLp +
            ‖Sᵀ.toEuclideanLin sHat‖ • (S * Sᵀ)) := by
  unfold cubicRegModelHessMat
  rfl

/-- First-order approximate subproblem termination conditions in `\label{alg:R-ARC}`:
`\hat{m}_k(\hat{s}_k) ≤ \hat{m}_k(0)` and
`‖∇\hat{m}_k(\hat{s}_k)‖₂ ≤ κ_T ‖S_kᵀ \hat{s}_k‖₂²`. -/
def IsRARCFirstOrderStep {l d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin l) (Fin d) ℝ) (α κT : ℝ)
    (sHat : EuclideanSpace ℝ (Fin l)) : Prop :=
  cubicRegModel f x S α sHat ≤ cubicRegModel f x S α 0 ∧
    ‖gradient (cubicRegModel f x S α) sHat‖ ≤ κT * ‖Sᵀ.toEuclideanLin sHat‖ ^ 2

@[simp, grind =]
theorem isRARCFirstOrderStep_iff {l d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {S : Matrix (Fin l) (Fin d) ℝ} {α κT : ℝ}
    {sHat : EuclideanSpace ℝ (Fin l)} :
    IsRARCFirstOrderStep f x S α κT sHat ↔
      cubicRegModel f x S α sHat ≤ cubicRegModel f x S α 0 ∧
        ‖gradient (cubicRegModel f x S α) sHat‖ ≤ κT * ‖Sᵀ.toEuclideanLin sHat‖ ^ 2 := by
  unfold IsRARCFirstOrderStep
  rfl

/-- Second-order subproblem curvature termination condition in
`\label{alg:R-ARC}`: `∇² \hat{m}_k(\hat{s}_k) ⪰ -κ_S ‖S_kᵀ \hat{s}_k‖₂ I_l`, i.e.
`yᵀ ∇² \hat{m}_k(\hat{s}_k) y ≥ -κ_S ‖S_kᵀ \hat{s}_k‖₂ ‖y‖₂²` for all `y ∈ ℝ^l`. Using the
canonical Fréchet Hessian `hessianMatrix (cubicRegModel f x S α) sHat` handles both
`S_kᵀ \hat{s}_k ≠ 0` (where it equals `cubicRegModelHessMat`) and `S_kᵀ \hat{s}_k = 0`. -/
def IsRARCSecondOrderStep {l d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin l) (Fin d) ℝ) (α κT κS : ℝ)
    (sHat : EuclideanSpace ℝ (Fin l)) : Prop :=
  IsRARCFirstOrderStep f x S α κT sHat ∧
    ∀ y : EuclideanSpace ℝ (Fin l),
      -κS * ‖Sᵀ.toEuclideanLin sHat‖ * ‖y‖ ^ 2 ≤
        ⟪y, (hessianMatrix (cubicRegModel f x S α) sHat).toEuclideanLin y⟫_ℝ

@[simp, grind =]
theorem isRARCSecondOrderStep_iff {l d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {S : Matrix (Fin l) (Fin d) ℝ} {α κT κS : ℝ}
    {sHat : EuclideanSpace ℝ (Fin l)} :
    IsRARCSecondOrderStep f x S α κT κS sHat ↔
      IsRARCFirstOrderStep f x S α κT sHat ∧
        ∀ y : EuclideanSpace ℝ (Fin l),
          -κS * ‖Sᵀ.toEuclideanLin sHat‖ * ‖y‖ ^ 2 ≤
            ⟪y, (hessianMatrix (cubicRegModel f x S α) sHat).toEuclideanLin y⟫_ℝ := by
  unfold IsRARCSecondOrderStep
  rfl

/-- Sufficient-decrease condition in Step 2 of
`\label{alg:R-ARC}`:
`f(x_k) - f(x_k + S_kᵀ \hat{s}_k) ≥ θ (\hat{q}_k(0) - \hat{q}_k(\hat{s}_k))`. -/
def IsRARCSuccessful {l d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (θ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin l) (Fin d) ℝ)
    (sHat : EuclideanSpace ℝ (Fin l)) : Prop :=
  θ * (cubicTaylorModel f x S 0 - cubicTaylorModel f x S sHat) ≤
    f x - f (x + Sᵀ.toEuclideanLin sHat)

@[simp, grind =]
theorem isRARCSuccessful_iff {l d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {θ : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {S : Matrix (Fin l) (Fin d) ℝ}
    {sHat : EuclideanSpace ℝ (Fin l)} :
    IsRARCSuccessful f θ x S sHat ↔
      θ * (cubicTaylorModel f x S 0 - cubicTaylorModel f x S sHat) ≤
        f x - f (x + Sᵀ.toEuclideanLin sHat) := by
  unfold IsRARCSuccessful
  rfl

/-- Stochastic execution of fixed-dimension R-ARC on `(Ω, P)` with filtration
`ℱ`, sketch sequence `S : ℕ → Ω → Matrix (Fin l) (Fin d) ℝ`, reduced steps `sHat`, and prolonged
steps `s k ω = (S k ω)ᵀ sHat k ω`. At each iteration `k`, `S k` is drawn from `μ` independently of
`ℱ k`, and `sHat k ω` satisfies `IsRARCFirstOrderStep`. -/
structure IsRARCExecution {Ω : Type*} [mΩ : MeasurableSpace Ω] {l d : ℕ}
    (P : Measure Ω) (cfg : GenericAlgConfig d) (κT : ℝ)
    (μ : Measure (Matrix (Fin l) (Fin d) ℝ))
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (ℱ : ℕ → MeasurableSpace Ω)
    (S : ℕ → Ω → Matrix (Fin l) (Fin d) ℝ)
    (sHat : ℕ → Ω → EuclideanSpace ℝ (Fin l))
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (α : ℕ → Ω → ℝ) : Prop where
  hκT_nonneg : 0 ≤ κT
  hS_meas : ∀ k, Measurable[ℱ (k + 1)] (S k)
  hsHat_meas : ∀ k, Measurable[ℱ (k + 1)] (sHat k)
  hS_law : ∀ k, HasLaw (S k) μ P
  hS_indep : ∀ k, Indep (ℱ k) (MeasurableSpace.comap (S k) inferInstance) P
  hstep : ∀ k ω, IsRARCFirstOrderStep f (x k ω) (S k ω) (α k ω) κT (sHat k ω)
  hgen : IsGenericExecution cfg ℱ x (fun k ω ↦ (S k ω)ᵀ.toEuclideanLin (sHat k ω)) α
    (fun k ω ↦ IsRARCSuccessful f cfg.θ (x k ω) (S k ω) (sHat k ω))

/-- Augmented `d × (d + 1)` gradient-Hessian matrix `M_k = [∇f(x)  ∇²f(x)]` from
`\label{def:true:CBGN}` (indexed by `Fin (d + 1)`, with column `0` equal to `∇f(x)` and column
`Fin.succ j` equal to column `j` of `hessianMatrix f x`). -/
def gradHessAugMatrix {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin (d + 1)) ℝ :=
  Matrix.of fun i ↦ Fin.cases (gradient f x i) (fun j ↦ hessianMatrix f x i j)

theorem gradHessAugMatrix_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gradHessAugMatrix f x =
      Matrix.of fun i ↦ Fin.cases (gradient f x i) (fun j ↦ hessianMatrix f x i j) := by
  unfold gradHessAugMatrix
  rfl

@[simp, grind =]
theorem gradHessAugMatrix_zero {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    gradHessAugMatrix f x i 0 = gradient f x i := by
  unfold gradHessAugMatrix
  rfl

@[simp, grind =]
theorem gradHessAugMatrix_succ {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) (j : Fin d) :
    gradHessAugMatrix f x i j.succ = hessianMatrix f x i j := by
  unfold gradHessAugMatrix
  rfl

/-- First-order `(ε_S^{(2)}, S_max)`-true iteration predicate:
`‖S_k M_k z‖₂² ≥ (1 - ε_S^{(2)}) ‖M_k z‖₂²` for all `z ∈ ℝ^{d+1}` and `‖S_k‖₂ ≤ S_max`. -/
def IsFirstOrderTrueIter {l d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin l) (Fin d) ℝ)
    (εS₂ sMax : ℝ) : Prop :=
  (∀ z : EuclideanSpace ℝ (Fin (d + 1)),
    (1 - εS₂) * ‖(gradHessAugMatrix f x).toEuclideanLin z‖ ^ 2 ≤
      ‖(S * gradHessAugMatrix f x).toEuclideanLin z‖ ^ 2) ∧
    ‖S‖ ≤ sMax

@[simp, grind =]
theorem isFirstOrderTrueIter_iff {l d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {S : Matrix (Fin l) (Fin d) ℝ}
    {εS₂ sMax : ℝ} :
    IsFirstOrderTrueIter f x S εS₂ sMax ↔
      (∀ z : EuclideanSpace ℝ (Fin (d + 1)),
        (1 - εS₂) * ‖(gradHessAugMatrix f x).toEuclideanLin z‖ ^ 2 ≤
          ‖(S * gradHessAugMatrix f x).toEuclideanLin z‖ ^ 2) ∧
        ‖S‖ ≤ sMax := by
  unfold IsFirstOrderTrueIter
  rfl

/-- First-order criticality sequence `k ↦ ‖∇f(x_{k+1})‖₂` (`main.tex:424`). -/
def firstOrderCrit {Ω : Type*} {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (k : ℕ) (ω : Ω) : ℝ :=
  ‖gradient f (x (k + 1) ω)‖

@[simp, grind =]
theorem firstOrderCrit_apply {Ω : Type*} {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (k : ℕ) (ω : Ω) :
    firstOrderCrit f x k ω = ‖gradient f (x (k + 1) ω)‖ := by
  unfold firstOrderCrit
  rfl

/-- Step-size threshold `α_low = 2 (1 - θ) / L_H`. -/
def rarcAlphaLow (θ LH : ℝ) : ℝ :=
  2 * (1 - θ) / LH

theorem rarcAlphaLow_def (θ LH : ℝ) : rarcAlphaLow θ LH = 2 * (1 - θ) / LH := by
  unfold rarcAlphaLow
  rfl

/-- First-order model-decrease function `h(ε, α_k)`. -/
def firstOrderDecreaseFn (θ αMax LH εS₂ sMax κT ε α : ℝ) : ℝ :=
  (θ / (3 * αMax)) * (ε / 2) ^ ((3 : ℝ) / 2) *
    min ((2 : ℝ) ^ ((3 : ℝ) / 2) / LH ^ ((3 : ℝ) / 2))
      ((Real.sqrt (1 - εS₂) / ((1 / α) * sMax + κT)) ^ ((3 : ℝ) / 2))

theorem firstOrderDecreaseFn_def (θ αMax LH εS₂ sMax κT ε α : ℝ) :
    firstOrderDecreaseFn θ αMax LH εS₂ sMax κT ε α =
      (θ / (3 * αMax)) * (ε / 2) ^ ((3 : ℝ) / 2) *
        min ((2 : ℝ) ^ ((3 : ℝ) / 2) / LH ^ ((3 : ℝ) / 2))
          ((Real.sqrt (1 - εS₂) / ((1 / α) * sMax + κT)) ^ ((3 : ℝ) / 2)) := by
  unfold firstOrderDecreaseFn
  rfl

end Papers.arxiv_2501_09734
