module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishan Kumar, Ashutosh Sharma, Gauransh
   Dingwani, Nikhil Gupta, Vaishnavi Gupta, Ishan Bajaj, "INTHOP: A Second-Order Globally
   Convergent Method for Nonconvex Optimization", arXiv:2510.22342 (v4),
   https://arxiv.org/abs/2510.22342. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.ENNReal.Basic
public import Papers.arxiv_2510_22342.IntervalHessian
public import Papers.arxiv_2510_22342.LineSearch

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.ProperSpace
import TauCeti.Analysis.Calculus.Gradient

/-!
# Fixed and Adaptive INTHOP Algorithms, Box Reuse, and Benchmark Fraction

Formalization of the interval-Hessian approximation subroutine on symmetric hyperboxes, the
gradient-moment (`INTHOP:A1`) and trust-region-ratio (`INTHOP:A2`) adaptive interval-scaling
rules, concrete infinite iterate sequences for `INTHOP:F`, `INTHOP:A1`, and `INTHOP:A2` with lazy
Hessian reuse inside active boxes, bridges to `IsInthopTrajectory` (including strict step-wise
objective decrease prior to stationarity), compact-level-set bounds on the convexification shift
`α` across all three variants, and the benchmark solved-problem fraction. All results rely only
on standard Lean axioms.

## Main declarations

* **Symmetric-box Hessian subroutine**: `Papers.arxiv_2510_22342.symIntervalAlphaWith`,
  `symIntervalAlphaWith_nonneg`, `convexOn_alphaBBUniform_symIntervalAlphaWith`,
  `posSemidef_hessian_add_symIntervalAlphaWith`,
  `posSemidef_hessian_center_symIntervalAlphaWith`,
  `posDef_inthopRegHessian_symIntervalAlphaWith`, `IsBoundedOnCompactBoxes`,
  `isBoundedOnCompactBoxes_def`, `isBoundedOnCompactBoxes_iff`,
  `isBoundedOnCompactBoxes_unitedIntervalHessian`,
  `exists_symIntervalAlphaWith_bound_of_isCompact`, `symIntervalAlpha`,
  `symIntervalAlpha_nonneg`, `convexOn_alphaBBUniform_symIntervalAlpha`,
  `posSemidef_hessian_add_symIntervalAlpha`, `posSemidef_hessian_center_symIntervalAlpha`,
  `posDef_inthopRegHessian_symIntervalAlpha`, `exists_symIntervalAlpha_bound_of_isCompact`.
* **Adaptive interval scaling rules**: `Papers.arxiv_2510_22342.inthopA1Ratio`,
  `inthopA1Ratio_bounds`, `inthopA1Ratio_pos`, `inthopA1Ratio_lt`, `inthopA1Ratio_le`,
  `tendsto_inthopA1Ratio_const_vec`, `inthopA2Ratio`, `inthopA2Ratio_eq_alphaBBUniform`,
  `inthopA2UpdateDelta`, `inthopA2UpdateDelta_mem_Icc`.
* **Concrete INTHOP algorithms & trajectory bridges**: `Papers.arxiv_2510_22342.InthopIterate`,
  `inthopStepSeq`, `inthopShouldStop`, `IsInthopTrajectory.objective_lt_succ`,
  `inthopFixedIterates`, `inthopA1Iterates`, `inthopA2Iterates`,
  `isInthopTrajectory_inthopFixedIterates`, `isInthopTrajectory_inthopA1Iterates`,
  `isInthopTrajectory_inthopA2Iterates`, `exists_alpha_bound_inthopFixedIterates`,
  `exists_delta_bound_inthopA1Iterates`, `exists_alpha_bound_inthopA1Iterates`,
  `exists_alpha_bound_inthopA2Iterates`.
* **Benchmark solved-problem fraction**: `Papers.arxiv_2510_22342.solvedProblemFraction`,
  `solvedProblemFraction_nonneg`, `solvedProblemFraction_le_one`, `solvedProblemFraction_mono`,
  `solvedProblemFraction_eq_zero_of_forall_top`, `solvedProblemFraction_eq_one_iff`.

## Source correspondence

Anchored to `Version1.tex` (`arXiv:2510.22342v4`):
- `Algorithm 3` (`L471–492`): interval-Hessian `α` and positive-definite regularized
  Hessian construction on `symBox` (`symIntervalAlphaWith`, `symIntervalAlpha`,
  `posDef_inthopRegHessian_symIntervalAlphaWith`).
- `Algorithm 1` and `Eq. (3.24)` (`L396–444`): fixed-width `INTHOP:F`, strict
  objective reduction before termination, and lazy Hessian reuse inside `symBox`
  (`inthopFixedIterates`, `inthopShouldStop`, `IsInthopTrajectory.objective_lt_succ`).
- `Section 3.4.2` and `Algorithm 5` (`L510–591`):
  adaptive direction-ratio scaling (`inthopA1Ratio`, `inthopA1Ratio_bounds`,
  `tendsto_inthopA1Ratio_const_vec`, `inthopA1Iterates`).
- `Eq. (3.32)` and `Algorithm 6` (`L592–649`): trust-region-inspired
  actual-to-predicted reduction ratio and clamped width update (`inthopA2Ratio`,
  `inthopA2Ratio_eq_alphaBBUniform`, `inthopA2UpdateDelta`, `inthopA2UpdateDelta_mem_Icc`,
  `inthopA2Iterates`).
- `Eq. (5.1)` (`L927–936`): benchmark solved-problem proportion
  (`solvedProblemFraction`).

## Formalization Notes

None.
-/

public section

open Filter InnerProductSpace Matrix NumericalAnalysis Optimization Set Topology
open PaperLib.Optimization
open scoped ContDiff Pointwise RealInnerProductSpace

namespace Papers.arxiv_2510_22342

noncomputable section

/-! ### 1. Hessian Approximation Subroutine on Symmetric Hyperboxes -/

section HessianSubroutine

variable {n : ℕ}

/-- An interval-Hessian oracle `intHess` is bounded on compact boxes if on every compact set `K`,
all enclosure matrices for sub-boxes `closedBox l u ⊆ K` have uniformly bounded entries. -/
@[nolint defsWithUnderscore]
def IsBoundedOnCompactBoxes (intHess : (l u : Fin n → ℝ) → (∀ i, l i ≤ u i) →
    IntervalMatrix (Fin n) (Fin n)) : Prop :=
  ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K →
    ∃ M ≥ 0, ∀ (l u : Fin n → ℝ) (hlu : ∀ i, l i ≤ u i),
      closedBox l u ⊆ K → ∀ i j, -M ≤ (intHess l u hlu).lo i j ∧ (intHess l u hlu).hi i j ≤ M

/-- Definitional expansion of `IsBoundedOnCompactBoxes`. -/
theorem isBoundedOnCompactBoxes_def
    (intHess : (l u : Fin n → ℝ) → (∀ i, l i ≤ u i) → IntervalMatrix (Fin n) (Fin n)) :
    IsBoundedOnCompactBoxes intHess =
      (∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K →
        ∃ M ≥ 0, ∀ (l u : Fin n → ℝ) (hlu : ∀ i, l i ≤ u i),
          closedBox l u ⊆ K →
            ∀ i j, -M ≤ (intHess l u hlu).lo i j ∧ (intHess l u hlu).hi i j ≤ M) := by rfl

/-- Pointwise characterization of `IsBoundedOnCompactBoxes`. -/
@[simp, grind =]
theorem isBoundedOnCompactBoxes_iff
    {intHess : (l u : Fin n → ℝ) → (∀ i, l i ≤ u i) → IntervalMatrix (Fin n) (Fin n)} :
    IsBoundedOnCompactBoxes intHess ↔
      ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K →
        ∃ M ≥ 0, ∀ (l u : Fin n → ℝ) (hlu : ∀ i, l i ≤ u i),
          closedBox l u ⊆ K →
            ∀ i j, -M ≤ (intHess l u hlu).lo i j ∧ (intHess l u hlu).hi i j ≤ M := Iff.rfl

/-- The exact `unitedIntervalHessian` oracle is bounded on compact boxes for every `C²` objective.
-/
theorem isBoundedOnCompactBoxes_unitedIntervalHessian (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : ContDiff ℝ 2 f) :
    IsBoundedOnCompactBoxes (fun l u hlu ↦ unitedIntervalHessian f l u hlu hf) :=
  fun _ hK ↦ exists_entry_bound_unitedIntervalHessian_of_isCompact hK hf

section SymWithExplicit

variable [NeZero n] (m : AlphaMethod)
  (intHess : (l u : Fin n → ℝ) → (∀ i, l i ≤ u i) → IntervalMatrix (Fin n) (Fin n))
  (hsym : ∀ (l u : Fin n → ℝ) (hlu : ∀ i, l i ≤ u i), (intHess l u hlu).IsSymmetric)
  (xt : EuclideanSpace ℝ (Fin n)) (δ : ℝ) (hδ : 0 ≤ δ)

/-- Computes the `αBB` convexification shift on the symmetric box `symBox xt δ` of width `δ ≥ 0`
around `xt` by applying `m : AlphaMethod` to an arbitrary symmetric interval-Hessian enclosure
oracle `intHess`. -/
@[nolint defsWithUnderscore]
def symIntervalAlphaWith : ℝ :=
  computeIntervalAlpha m
    (intHess (symBoxLower xt δ) (symBoxUpper xt δ) (symBoxLower_le_symBoxUpper xt hδ))
    (hsym (symBoxLower xt δ) (symBoxUpper xt δ) (symBoxLower_le_symBoxUpper xt hδ))

/-- Definitional expansion of `symIntervalAlphaWith`. -/
theorem symIntervalAlphaWith_def :
    symIntervalAlphaWith m intHess hsym xt δ hδ =
      computeIntervalAlpha m
        (intHess (symBoxLower xt δ) (symBoxUpper xt δ) (symBoxLower_le_symBoxUpper xt hδ))
        (hsym (symBoxLower xt δ) (symBoxUpper xt δ) (symBoxLower_le_symBoxUpper xt hδ)) := by rfl

/-- Nonnegativity of `symIntervalAlphaWith`. -/
theorem symIntervalAlphaWith_nonneg :
    0 ≤ symIntervalAlphaWith m intHess hsym xt δ hδ :=
  computeIntervalAlpha_nonneg _ _ _

end SymWithExplicit

section SymWithProps

variable [NeZero n] (m : AlphaMethod)
  {intHess : (l u : Fin n → ℝ) → (∀ i, l i ≤ u i) → IntervalMatrix (Fin n) (Fin n)}
  (hsym : ∀ (l u : Fin n → ℝ) (hlu : ∀ i, l i ≤ u i), (intHess l u hlu).IsSymmetric)

section Enc

variable {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
  (hEnc : ∀ (l u : Fin n → ℝ) (hlu : ∀ i, l i ≤ u i), IsIntervalHessianOn (intHess l u hlu) f l u)
  (xt : EuclideanSpace ℝ (Fin n)) (δ : ℝ) (hδ : 0 ≤ δ)

include hf hEnc

/-- Convexity of the uniform `αBB` underestimator on `symBox xt δ` with shift
`symIntervalAlphaWith`. -/
theorem convexOn_alphaBBUniform_symIntervalAlphaWith :
    ConvexOn ℝ (symBox xt δ)
      (alphaBBUniform f (symBoxLower xt δ) (symBoxUpper xt δ)
        (symIntervalAlphaWith m intHess hsym xt δ hδ)) := by
  rw [symBox_def, symIntervalAlphaWith_def]
  exact (convexOn_alphaBBUniform_of_computeIntervalAlpha m _ hf
    (hEnc (symBoxLower xt δ) (symBoxUpper xt δ) (symBoxLower_le_symBoxUpper xt hδ)) le_rfl).1

/-- Positive semidefiniteness of `∇²f(x) + 2α I` at every point `x ∈ symBox xt δ` when `α` is
computed via `symIntervalAlphaWith` from any valid enclosure oracle `intHess`. -/
theorem posSemidef_hessian_add_symIntervalAlphaWith :
    ∀ x ∈ symBox xt δ,
      (hessianMatrix f x +
        (2 * symIntervalAlphaWith m intHess hsym xt δ hδ) •
          (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
  intro x hx
  rw [symBox_def] at hx; rw [symIntervalAlphaWith_def]
  exact (convexOn_alphaBBUniform_of_computeIntervalAlpha m _ hf
    (hEnc (symBoxLower xt δ) (symBoxUpper xt δ) (symBoxLower_le_symBoxUpper xt hδ)) le_rfl).2 x hx

/-- Positive semidefiniteness of `∇²f(xt) + 2α I` at the box center `xt` for
`α = symIntervalAlphaWith`. -/
theorem posSemidef_hessian_center_symIntervalAlphaWith :
    (hessianMatrix f xt +
      (2 * symIntervalAlphaWith m intHess hsym xt δ hδ) •
        (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
  posSemidef_hessian_add_symIntervalAlphaWith m hsym hf hEnc xt δ hδ xt (self_mem_symBox xt hδ)

/-- Positive definiteness of `inthopRegHessian f x (symIntervalAlphaWith ...) c₁ gTilde`
throughout `symBox xt δ` whenever `c₁ > 0` and `gTilde > 0`. -/
theorem posDef_inthopRegHessian_symIntervalAlphaWith {c₁ gTilde : ℝ}
    (hc₁ : 0 < c₁) (hgT : 0 < gTilde) :
    ∀ x ∈ symBox xt δ,
      (inthopRegHessian f x (symIntervalAlphaWith m intHess hsym xt δ hδ) c₁ gTilde).PosDef :=
  fun x hx ↦ posDef_inthopRegHessian
    (posSemidef_hessian_add_symIntervalAlphaWith m hsym hf hEnc xt δ hδ x hx) hc₁ hgT

end Enc

/-- Uniform upper bound on `symIntervalAlphaWith` over all centers `xt ∈ S` and widths
`0 ≤ δ ≤ δMax` when `intHess` is bounded on compact boxes. -/
theorem exists_symIntervalAlphaWith_bound_of_isCompact
    (hBdd : IsBoundedOnCompactBoxes intHess)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsCompact S) (δMax : ℝ) :
    ∃ αMax ≥ 0, ∀ xt ∈ S, ∀ (δ : ℝ) (hδ : 0 ≤ δ), δ ≤ δMax →
      symIntervalAlphaWith m intHess hsym xt δ hδ ≤ αMax := by
  let K := S + Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (Real.sqrt n * (δMax / 2))
  obtain ⟨M, hM0, hM⟩ := hBdd K (hS.add (isCompact_closedBall 0 _))
  refine ⟨2 * (n : ℝ) * M, by positivity, fun xt hxt δ hδ hle ↦ ?_⟩
  have hsub : closedBox (symBoxLower xt δ) (symBoxUpper xt δ) ⊆ K := by
    rw [← symBox_def]; exact symBox_subset_add_closedBall hxt hδ hle
  rw [symIntervalAlphaWith_def]
  exact computeIntervalAlpha_le_of_entry_bound m _ hM0
    (hM (symBoxLower xt δ) (symBoxUpper xt δ) (symBoxLower_le_symBoxUpper xt hδ) hsub)

end SymWithProps

section SymExact

variable [NeZero n] (m : AlphaMethod) (f : EuclideanSpace ℝ (Fin n) → ℝ)
  (xt : EuclideanSpace ℝ (Fin n)) (δ : ℝ) (hδ : 0 ≤ δ) (hf : ContDiff ℝ 2 f)

/-- Computes the `αBB` convexification shift on the symmetric box `symBox xt δ` of width `δ ≥ 0`
around `xt` by applying `m : AlphaMethod` to the united interval Hessian of `f`. -/
@[nolint defsWithUnderscore]
def symIntervalAlpha : ℝ :=
  symIntervalAlphaWith m (fun l u hlu ↦ unitedIntervalHessian f l u hlu hf)
    (fun l u hlu ↦ unitedIntervalHessian_isSymmetric f l u hlu hf) xt δ hδ

/-- Definitional expansion of `symIntervalAlpha`. -/
theorem symIntervalAlpha_def :
    symIntervalAlpha m f xt δ hδ hf =
      computeIntervalAlpha m
        (unitedIntervalHessian f (symBoxLower xt δ) (symBoxUpper xt δ)
          (symBoxLower_le_symBoxUpper xt hδ) hf)
        (unitedIntervalHessian_isSymmetric f (symBoxLower xt δ) (symBoxUpper xt δ)
          (symBoxLower_le_symBoxUpper xt hδ) hf) := by rfl

/-- Nonnegativity of `symIntervalAlpha`. -/
theorem symIntervalAlpha_nonneg : 0 ≤ symIntervalAlpha m f xt δ hδ hf :=
  computeIntervalAlpha_nonneg _ _ _

/-- Convexity of the uniform `αBB` underestimator on `symBox xt δ` with shift
`symIntervalAlpha m f xt δ hδ hf`. -/
theorem convexOn_alphaBBUniform_symIntervalAlpha :
    ConvexOn ℝ (symBox xt δ)
      (alphaBBUniform f (symBoxLower xt δ) (symBoxUpper xt δ)
        (symIntervalAlpha m f xt δ hδ hf)) :=
  convexOn_alphaBBUniform_symIntervalAlphaWith m
    (fun l u hlu ↦ unitedIntervalHessian_isSymmetric f l u hlu hf) hf
    (fun l u hlu ↦ unitedIntervalHessian_isIntervalHessianOn f l u hlu hf) xt δ hδ

/-- Positive semidefiniteness of `∇²f(x) + 2α I` at every point `x ∈ symBox xt δ` when `α` is
computed via `symIntervalAlpha`. -/
theorem posSemidef_hessian_add_symIntervalAlpha :
    ∀ x ∈ symBox xt δ,
      (hessianMatrix f x +
        (2 * symIntervalAlpha m f xt δ hδ hf) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
  posSemidef_hessian_add_symIntervalAlphaWith m
    (fun l u hlu ↦ unitedIntervalHessian_isSymmetric f l u hlu hf) hf
    (fun l u hlu ↦ unitedIntervalHessian_isIntervalHessianOn f l u hlu hf) xt δ hδ

/-- Positive semidefiniteness of `∇²f(xt) + 2α I` at the box center `xt` for
`α = symIntervalAlpha`. -/
theorem posSemidef_hessian_center_symIntervalAlpha :
    (hessianMatrix f xt +
      (2 * symIntervalAlpha m f xt δ hδ hf) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
  posSemidef_hessian_add_symIntervalAlpha m f xt δ hδ hf xt (self_mem_symBox xt hδ)

/-- Positive definiteness of `inthopRegHessian f x (symIntervalAlpha m f xt δ hδ hf) c₁ gTilde`
throughout `symBox xt δ` whenever `c₁ > 0` and `gTilde > 0`. -/
theorem posDef_inthopRegHessian_symIntervalAlpha {c₁ gTilde : ℝ} (hc₁ : 0 < c₁) (hgT : 0 < gTilde) :
    ∀ x ∈ symBox xt δ,
      (inthopRegHessian f x (symIntervalAlpha m f xt δ hδ hf) c₁ gTilde).PosDef :=
  fun x hx ↦ posDef_inthopRegHessian
    (posSemidef_hessian_add_symIntervalAlpha m f xt δ hδ hf x hx) hc₁ hgT

end SymExact

/-- Uniform upper bound on `symIntervalAlpha m f xt δ hδ hf` over all centers `xt` in a compact
set `S` and all box widths `0 ≤ δ ≤ δMax`. -/
theorem exists_symIntervalAlpha_bound_of_isCompact [NeZero n] (m : AlphaMethod)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsCompact S) (δMax : ℝ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f) :
    ∃ αMax ≥ 0, ∀ xt ∈ S, ∀ (δ : ℝ) (hδ : 0 ≤ δ), δ ≤ δMax →
      symIntervalAlpha m f xt δ hδ hf ≤ αMax :=
  exists_symIntervalAlphaWith_bound_of_isCompact m
    (fun l u hlu ↦ unitedIntervalHessian_isSymmetric f l u hlu hf)
    (isBoundedOnCompactBoxes_unitedIntervalHessian f hf) hS δMax

end HessianSubroutine

/-! ### 2. Adaptive Interval Scaling Ratios (`INTHOP:A1` and `INTHOP:A2`) -/

section AdaptiveRatios

variable {n : ℕ}

private lemma norm_sq_eq_sum_sq (p : EuclideanSpace ℝ (Fin n)) :
    ‖p‖ ^ 2 = ∑ i : Fin n, |p i| ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg ‖p i‖)]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs]

private lemma abs_apply_le_norm (p : EuclideanSpace ℝ (Fin n)) (i : Fin n) : |p i| ≤ ‖p‖ := by
  have hle : |p i| ^ 2 ≤ ‖p‖ ^ 2 := by
    rw [norm_sq_eq_sum_sq]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg |p j|) (Finset.mem_univ i)
  exact (Real.sqrt_sq (abs_nonneg _)).symm.trans_le
    ((Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (norm_nonneg p)))

private lemma one_le_sqrt_dim [NeZero n] : (1 : ℝ) ≤ Real.sqrt n := by
  have hn : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  simpa using Real.sqrt_le_sqrt hn

private lemma euclidean_inner_eq_dot (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, v⟫ = u.ofLp ⬝ᵥ v.ofLp := by
  rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Adaptive interval-width scaling ratio `(r / √n) * (‖p‖₁ / √(‖p‖₂² + β))` used by
`INTHOP:A1`. -/
@[nolint defsWithUnderscore]
def inthopA1Ratio (r β : ℝ) (p : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (r / Real.sqrt n) * ((∑ i : Fin n, |p i|) / Real.sqrt (‖p‖ ^ 2 + β))

/-- Definitional expansion of `inthopA1Ratio`. -/
theorem inthopA1Ratio_def (r β : ℝ) (p : EuclideanSpace ℝ (Fin n)) :
    inthopA1Ratio r β p =
      (r / Real.sqrt n) * ((∑ i : Fin n, |p i|) / Real.sqrt (‖p‖ ^ 2 + β)) := by rfl

/-- At the zero direction `p = 0`, `inthopA1Ratio r β 0 = 0`. -/
@[simp, grind =]
theorem inthopA1Ratio_zero (r β : ℝ) :
    inthopA1Ratio r β (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  rw [inthopA1Ratio_def]; simp

/-- Nonnegativity of `inthopA1Ratio r β p` for `r ≥ 0` and positive damping `β > 0`. -/
theorem inthopA1Ratio_nonneg {r β : ℝ} (hr : 0 ≤ r) (hβ : 0 < β)
    (p : EuclideanSpace ℝ (Fin n)) : 0 ≤ inthopA1Ratio r β p := by
  rw [inthopA1Ratio_def]
  have hden : 0 < Real.sqrt (‖p‖ ^ 2 + β) := Real.sqrt_pos.mpr (by positivity)
  exact mul_nonneg (div_nonneg hr (Real.sqrt_nonneg n))
    (div_nonneg (Finset.sum_nonneg fun i _ ↦ abs_nonneg (p i)) hden.le)

/-- Two-sided inequality `0 ≤ τ_t ≤ r * (‖p‖₁ / √(‖p‖₂² + β))` for `inthopA1Ratio`. -/
theorem inthopA1Ratio_bounds [NeZero n] {r β : ℝ} (hr : 0 ≤ r) (hβ : 0 < β)
    (p : EuclideanSpace ℝ (Fin n)) :
    0 ≤ inthopA1Ratio r β p ∧
      inthopA1Ratio r β p ≤ r * ((∑ i : Fin n, |p i|) / Real.sqrt (‖p‖ ^ 2 + β)) := by
  refine ⟨inthopA1Ratio_nonneg hr hβ p, ?_⟩
  rw [inthopA1Ratio_def]
  have hden : 0 < Real.sqrt (‖p‖ ^ 2 + β) := Real.sqrt_pos.mpr (by positivity)
  exact mul_le_mul_of_nonneg_right (div_le_self hr one_le_sqrt_dim)
    (div_nonneg (Finset.sum_nonneg fun i _ ↦ abs_nonneg (p i)) hden.le)

/-- Strict positivity `0 < inthopA1Ratio r β p` for any nonzero direction `p ≠ 0` when `r > 0`
and `β > 0`. -/
theorem inthopA1Ratio_pos [NeZero n] {r β : ℝ} (hr : 0 < r) (hβ : 0 < β)
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ≠ 0) : 0 < inthopA1Ratio r β p := by
  rw [inthopA1Ratio_def]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  obtain ⟨i, hi⟩ : ∃ i : Fin n, p i ≠ 0 := by
    by_contra h; push Not at h; exact hp (by ext i; exact h i)
  have hsum_pos : 0 < ∑ j : Fin n, |p j| := lt_of_lt_of_le (abs_pos.mpr hi)
    (Finset.single_le_sum (fun j _ ↦ abs_nonneg (p j)) (Finset.mem_univ i))
  exact mul_pos (div_pos hr (Real.sqrt_pos.mpr hn_pos))
    (div_pos hsum_pos (Real.sqrt_pos.mpr (by positivity)))

/-- Strict upper bound `inthopA1Ratio r β p < r` for `r > 0` and `β > 0` via Cauchy–Schwarz on
`Fin n` and positive damping `β > 0`. -/
theorem inthopA1Ratio_lt [NeZero n] {r β : ℝ} (hr : 0 < r) (hβ : 0 < β)
    (p : EuclideanSpace ℝ (Fin n)) : inthopA1Ratio r β p < r := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
    (fun _ ↦ (1 : ℝ)) (fun i ↦ |p i|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
    ← norm_sq_eq_sum_sq] at hcs
  have hsq_lt : (∑ i : Fin n, |p i|) ^ 2 < (n : ℝ) * (‖p‖ ^ 2 + β) :=
    lt_of_le_of_lt hcs (mul_lt_mul_of_pos_left (lt_add_of_pos_right _ hβ) hn_pos)
  have hsqrt_lt : ∑ i : Fin n, |p i| < Real.sqrt n * Real.sqrt (‖p‖ ^ 2 + β) := by
    calc ∑ i : Fin n, |p i|
        = Real.sqrt ((∑ i : Fin n, |p i|) ^ 2) :=
          (Real.sqrt_sq (Finset.sum_nonneg fun i _ ↦ abs_nonneg (p i))).symm
      _ < Real.sqrt ((n : ℝ) * (‖p‖ ^ 2 + β)) := Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
      _ = Real.sqrt n * Real.sqrt (‖p‖ ^ 2 + β) := Real.sqrt_mul hn_pos.le _
  have hprod_pos : 0 < Real.sqrt n * Real.sqrt (‖p‖ ^ 2 + β) :=
    mul_pos (Real.sqrt_pos.mpr hn_pos) (Real.sqrt_pos.mpr (by positivity))
  rw [inthopA1Ratio_def, div_mul_div_comm]
  exact (div_lt_iff₀ hprod_pos).mpr (by nlinarith)

/-- Non-strict upper bound `inthopA1Ratio r β p ≤ r` for `r ≥ 0` and `β > 0`. -/
theorem inthopA1Ratio_le [NeZero n] {r β : ℝ} (hr : 0 ≤ r) (hβ : 0 < β)
    (p : EuclideanSpace ℝ (Fin n)) : inthopA1Ratio r β p ≤ r := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp [inthopA1Ratio_def]
  · exact (inthopA1Ratio_lt hr_pos hβ p).le

/-- Along positive constant-coordinate directions `(t, …, t)` as `t → +∞` (`‖p‖₂² ≫ β`),
`inthopA1Ratio r β (t, …, t)` converges asymptotically to `r`. -/
theorem tendsto_inthopA1Ratio_const_vec [NeZero n] (r : ℝ) {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun t : ℝ ↦ inthopA1Ratio r β (WithLp.toLp 2 (fun _ : Fin n ↦ t)))
      atTop (𝓝 r) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hsn_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  let g : ℝ → ℝ := fun t ↦ (r / Real.sqrt n) * ((n : ℝ) / Real.sqrt ((n : ℝ) + β / t ^ 2))
  have hev : g =ᶠ[atTop] fun t : ℝ ↦
      inthopA1Ratio r β (WithLp.toLp 2 (fun _ : Fin n ↦ t)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ : Fin n ↦ t)
    have hsum : (∑ i : Fin n, |v i|) = (n : ℝ) * t := by simp [v, abs_of_pos ht]
    have hnorm : ‖v‖ ^ 2 = (n : ℝ) * t ^ 2 := by rw [norm_sq_eq_sum_sq]; simp [v]
    have hrad : (n : ℝ) * t ^ 2 + β = t ^ 2 * ((n : ℝ) + β / t ^ 2) := by field_simp
    have hsqrt : Real.sqrt ((n : ℝ) * t ^ 2 + β) = t * Real.sqrt ((n : ℝ) + β / t ^ 2) := by
      rw [hrad, Real.sqrt_mul' _ (by positivity), Real.sqrt_sq ht.le]
    dsimp [g]; rw [inthopA1Ratio_def]
    change (r / Real.sqrt n) * ((n : ℝ) / Real.sqrt ((n : ℝ) + β / t ^ 2)) =
      (r / Real.sqrt n) * ((∑ i : Fin n, |v i|) / Real.sqrt (‖v‖ ^ 2 + β))
    rw [hsum, hnorm, hsqrt, mul_comm t _, mul_div_mul_right _ _ ht.ne']
  have ht_div : Tendsto (fun t : ℝ ↦ β / t ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
  have ht_inner : Tendsto (fun t : ℝ ↦ (n : ℝ) + β / t ^ 2) atTop (𝓝 (n : ℝ)) := by
    simpa using tendsto_const_nhds.add ht_div
  have ht_g : Tendsto g atTop (𝓝 ((r / Real.sqrt n) * ((n : ℝ) / Real.sqrt n))) :=
    tendsto_const_nhds.mul
      (tendsto_const_nhds.div ((Real.continuous_sqrt.tendsto (n : ℝ)).comp ht_inner) hsn_ne)
  have hlim : (r / Real.sqrt n) * ((n : ℝ) / Real.sqrt n) = r := by
    rw [div_mul_div_comm, Real.mul_self_sqrt hn_pos.le, mul_div_cancel_right₀ r hn_pos.ne']
  rw [hlim] at ht_g; exact ht_g.congr' hev

/-- Trust-region-inspired actual-to-model reduction ratio between consecutive interval centers
`xPrev` and `xCurr` under convexification shift `αPrev` in `INTHOP:A2`. -/
@[nolint defsWithUnderscore]
def inthopA2Ratio (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (xPrev xCurr : EuclideanSpace ℝ (Fin n)) (αPrev : ℝ) : ℝ :=
  (f xPrev - f xCurr) /
    -((gradient f xPrev).ofLp ⬝ᵥ (xCurr - xPrev).ofLp + (xCurr - xPrev).ofLp ⬝ᵥ
      ((hessianMatrix f xPrev + (2 * αPrev) • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ
        (xCurr - xPrev).ofLp))

/-- Definitional expansion of `inthopA2Ratio`. -/
theorem inthopA2Ratio_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (xPrev xCurr : EuclideanSpace ℝ (Fin n)) (αPrev : ℝ) :
    inthopA2Ratio f xPrev xCurr αPrev =
      (f xPrev - f xCurr) /
        -((gradient f xPrev).ofLp ⬝ᵥ (xCurr - xPrev).ofLp + (xCurr - xPrev).ofLp ⬝ᵥ
          ((hessianMatrix f xPrev + (2 * αPrev) • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ
            (xCurr - xPrev).ofLp)) := by rfl

/-- At `xCurr = xPrev`, `inthopA2Ratio f xPrev xPrev αPrev = 0`. -/
@[simp, grind =]
theorem inthopA2Ratio_self (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (xPrev : EuclideanSpace ℝ (Fin n)) (αPrev : ℝ) :
    inthopA2Ratio f xPrev xPrev αPrev = 0 := by
  rw [inthopA2Ratio_def]; simp

/-- Rewrites `inthopA2Ratio` in terms of the inner product `⟪gradient f xPrev, xCurr - xPrev⟫`
and the exact Hessian `∇²L(xPrev)` of `Optimization.alphaBBUniform f l u αPrev` for `C²` `f`. -/
theorem inthopA2Ratio_eq_alphaBBUniform {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (l u : Fin n → ℝ) (xPrev xCurr : EuclideanSpace ℝ (Fin n)) (αPrev : ℝ) :
    inthopA2Ratio f xPrev xCurr αPrev =
      (f xPrev - f xCurr) /
        -(⟪gradient f xPrev, xCurr - xPrev⟫ + (xCurr - xPrev).ofLp ⬝ᵥ
          (hessianMatrix (alphaBBUniform f l u αPrev) xPrev *ᵥ (xCurr - xPrev).ofLp)) := by
  rw [inthopA2Ratio_def, euclidean_inner_eq_dot,
    hessianMatrix_alphaBBUniform_of_contDiff l u αPrev hf xPrev]

/-- Interval-width update rule for `INTHOP:A2`, shrinking toward `δMin` when `ξ < 1 / 4`,
expanding toward `δMax` when `3 / 4 < ξ`, and retaining `δPrev` when `1 / 4 ≤ ξ ≤ 3 / 4`. -/
@[nolint defsWithUnderscore]
def inthopA2UpdateDelta (δPrev ξ δMin δMax : ℝ) : ℝ :=
  if ξ < 1 / 4 then max (δPrev / 2) δMin
  else if 3 / 4 < ξ then min (4 * δPrev) δMax else δPrev

/-- Definitional expansion of `inthopA2UpdateDelta`. -/
theorem inthopA2UpdateDelta_def (δPrev ξ δMin δMax : ℝ) :
    inthopA2UpdateDelta δPrev ξ δMin δMax =
      (if ξ < 1 / 4 then max (δPrev / 2) δMin
       else if 3 / 4 < ξ then min (4 * δPrev) δMax else δPrev) := by rfl

/-- Contraction branch of `inthopA2UpdateDelta` when `ξ < 1 / 4`. -/
theorem inthopA2UpdateDelta_of_lt {δPrev ξ δMin δMax : ℝ} (hξ : ξ < 1 / 4) :
    inthopA2UpdateDelta δPrev ξ δMin δMax = max (δPrev / 2) δMin := by
  rw [inthopA2UpdateDelta_def]; exact ite_eq_left_iff.mpr fun hnot ↦ absurd hξ hnot

/-- Expansion branch of `inthopA2UpdateDelta` when `3 / 4 < ξ`. -/
theorem inthopA2UpdateDelta_of_gt {δPrev ξ δMin δMax : ℝ} (hξ : 3 / 4 < ξ) :
    inthopA2UpdateDelta δPrev ξ δMin δMax = min (4 * δPrev) δMax := by
  rw [inthopA2UpdateDelta_def]; split_ifs <;> linarith

/-- Retention branch of `inthopA2UpdateDelta` when `1 / 4 ≤ ξ ≤ 3 / 4`. -/
theorem inthopA2UpdateDelta_of_mem_Icc {δPrev ξ δMin δMax : ℝ} (hlo : 1 / 4 ≤ ξ)
    (hhi : ξ ≤ 3 / 4) : inthopA2UpdateDelta δPrev ξ δMin δMax = δPrev := by
  rw [inthopA2UpdateDelta_def]; split_ifs <;> linarith

/-- Nonnegativity preservation for `inthopA2UpdateDelta`. -/
theorem inthopA2UpdateDelta_nonneg {δPrev ξ δMin δMax : ℝ} (hδ : 0 ≤ δPrev)
    (hMin : 0 ≤ δMin) (hMax : 0 ≤ δMax) : 0 ≤ inthopA2UpdateDelta δPrev ξ δMin δMax := by
  rw [inthopA2UpdateDelta_def]
  split_ifs
  · exact hMin.trans (le_max_right _ _)
  · exact le_min (by positivity) hMax
  · exact hδ

/-- `inthopA2UpdateDelta` preserves membership in `[δMin, δMax]` for nonnegative widths. -/
theorem inthopA2UpdateDelta_mem_Icc {δPrev ξ δMin δMax : ℝ} (h0 : 0 ≤ δPrev)
    (hlo : δMin ≤ δPrev) (hhi : δPrev ≤ δMax) :
    inthopA2UpdateDelta δPrev ξ δMin δMax ∈ Set.Icc δMin δMax := by
  rw [inthopA2UpdateDelta_def]
  split_ifs
  · exact ⟨le_max_right _ _, max_le (by linarith) (hlo.trans hhi)⟩
  · exact ⟨le_min (by linarith) (hlo.trans hhi), min_le_right _ _⟩
  · exact ⟨hlo, hhi⟩

end AdaptiveRatios

/-! ### 3. Concrete `INTHOP:F`, `INTHOP:A1`, and `INTHOP:A2` Algorithms -/

section ConcreteAlgorithms

variable {n : ℕ}

/-- Snapshot of an INTHOP algorithm at inner iteration `k`: current iterate `x`, active symmetric
box center `center` and width `δ ≥ 0`, active regularization gradient scale `gTilde`, active `αBB`
shift `α`, cumulative Hessian-update count `outerCount`, and preceding search direction
`prevDir`. -/
structure InthopIterate (n : ℕ) where
  /-- Current inner iterate `x_k`. -/
  x : EuclideanSpace ℝ (Fin n)
  /-- Center `x_t` of the currently active symmetric interval box. -/
  center : EuclideanSpace ℝ (Fin n)
  /-- Width `δ_t` of the currently active symmetric interval box. -/
  δ : ℝ
  /-- Nonnegativity proof `0 ≤ δ_t` for the active box width. -/
  hδ : 0 ≤ δ
  /-- Active regularization gradient scale `g̃_t` chosen when entering the active box. -/
  gTilde : ℝ
  /-- Active convexification shift `α_t` computed for `symBox center δ`. -/
  α : ℝ
  /-- Cumulative count `t` of interval-Hessian evaluations performed up to iteration `k`. -/
  outerCount : ℕ
  /-- Preceding search direction `p_{k-1}` (`0` at `k = 0`). -/
  prevDir : EuclideanSpace ℝ (Fin n)

attribute [nolint defsWithUnderscore]
  InthopIterate.x InthopIterate.center InthopIterate.δ
  InthopIterate.gTilde InthopIterate.α InthopIterate.outerCount
  InthopIterate.prevDir

/-- Termination criterion `‖∇f(x_k)‖ < εg ∨ iterMax < k` shared by `INTHOP:F`, `INTHOP:A1`, and
`INTHOP:A2`. -/
@[nolint defsWithUnderscore]
def inthopShouldStop (f : EuclideanSpace ℝ (Fin n) → ℝ) (εg : ℝ) (iterMax : ℕ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) : Prop :=
  ‖gradient f (x k)‖ < εg ∨ iterMax < k

/-- Definitional expansion of `inthopShouldStop`. -/
theorem inthopShouldStop_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (εg : ℝ) (iterMax : ℕ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    inthopShouldStop f εg iterMax x k = (‖gradient f (x k)‖ < εg ∨ iterMax < k) := by rfl

/-- Equivalence form of `inthopShouldStop`. -/
@[simp, grind =]
theorem inthopShouldStop_iff {f : EuclideanSpace ℝ (Fin n) → ℝ} {εg : ℝ} {iterMax : ℕ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {k : ℕ} :
    inthopShouldStop f εg iterMax x k ↔ ‖gradient f (x k)‖ < εg ∨ iterMax < k := Iff.rfl

/-- `inthopShouldStop` is guaranteed to hold at some step `k ≤ iterMax + 1`. -/
theorem exists_inthopShouldStop_le (f : EuclideanSpace ℝ (Fin n) → ℝ) (εg : ℝ) (iterMax : ℕ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) :
    ∃ k ≤ iterMax + 1, inthopShouldStop f εg iterMax x k :=
  ⟨iterMax + 1, le_rfl, Or.inr (Nat.lt_succ_self iterMax)⟩

/-- Whenever `inthopShouldStop` holds within the iteration budget `k ≤ iterMax`, the iterate
`x k` satisfies the gradient-norm stationarity tolerance `‖gradient f (x k)‖ < εg`. -/
theorem norm_gradient_lt_of_inthopShouldStop {f : EuclideanSpace ℝ (Fin n) → ℝ} {εg : ℝ}
    {iterMax : ℕ} {x : ℕ → EuclideanSpace ℝ (Fin n)} {k : ℕ} (hk : k ≤ iterMax)
    (hstop : inthopShouldStop f εg iterMax x k) :
    ‖gradient f (x k)‖ < εg :=
  hstop.resolve_right (Nat.not_lt.mpr hk)

/-- Strict objective reduction `f (x (k + 1)) < f (x k)` at any nonstationary iterate
`gradient f (x k) ≠ 0` along a differentiable `IsInthopTrajectory`. -/
theorem IsInthopTrajectory.objective_lt_succ {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {c₁ θ₀ η ν : ℝ} {x center : ℕ → EuclideanSpace ℝ (Fin n)} {gTilde α θ : ℕ → ℝ}
    (h : IsInthopTrajectory f c₁ θ₀ η ν x center gTilde α θ) (hf : Differentiable ℝ f)
    {k : ℕ} (hg : gradient f (x k) ≠ 0) :
    f (x (k + 1)) < f (x k) := by
  rw [h.iterate_succ k, h.step_eq k]
  exact backtrackingStep_strict_decrease (hf (x k)) h.θ₀_pos h.η_pos h.η_lt_one h.ν_pos
    h.ν_lt_one
    (inner_gradient_inthopDirection_inthopRegHessian_lt_zero (h.hessian_posSemidef k)
      h.c₁_pos (h.gTilde_pos k) hg)

/-- Companion Armijo backtracking step-length sequence `θ_k` starting from `θ₀` associated with
an `InthopIterate` sequence `seq`. -/
@[nolint defsWithUnderscore]
def inthopStepSeq (f : EuclideanSpace ℝ (Fin n) → ℝ) (c₁ θ₀ η ν : ℝ)
    (seq : ℕ → InthopIterate n) (k : ℕ) : ℝ :=
  backtrackingStep f θ₀ η ν (seq k).x
    (inthopDirection f (seq k).x
      (inthopRegHessian f (seq k).center (seq k).α c₁ (seq k).gTilde))

/-- Unapplied definitional expansion of `inthopStepSeq`. -/
theorem inthopStepSeq_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (c₁ θ₀ η ν : ℝ)
    (seq : ℕ → InthopIterate n) :
    inthopStepSeq f c₁ θ₀ η ν seq = fun k ↦
      backtrackingStep f θ₀ η ν (seq k).x
        (inthopDirection f (seq k).x
          (inthopRegHessian f (seq k).center (seq k).α c₁ (seq k).gTilde)) := by rfl

/-- Pointwise evaluation of `inthopStepSeq`. -/
@[simp, grind =]
theorem inthopStepSeq_apply (f : EuclideanSpace ℝ (Fin n) → ℝ) (c₁ θ₀ η ν : ℝ)
    (seq : ℕ → InthopIterate n) (k : ℕ) :
    inthopStepSeq f c₁ θ₀ η ν seq k =
      backtrackingStep f θ₀ η ν (seq k).x
        (inthopDirection f (seq k).x
          (inthopRegHessian f (seq k).center (seq k).α c₁ (seq k).gTilde)) := by rfl

section Aux

variable [NeZero n] (m : AlphaMethod)
  (intHess : (l u : Fin n → ℝ) → (∀ i, l i ≤ u i) → IntervalMatrix (Fin n) (Fin n))
  (hsym : ∀ (l u : Fin n → ℝ) (hlu : ∀ i, l i ≤ u i), (intHess l u hlu).IsSymmetric)
  (f : EuclideanSpace ℝ (Fin n) → ℝ)
  (c₁ : ℝ) (chooseGTilde : EuclideanSpace ℝ (Fin n) → ℝ) (θ₀ η ν δ₀ : ℝ) (hδ₀ : 0 ≤ δ₀)
  (updateDelta : InthopIterate n → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
  (hUpdateNonneg : ∀ st p xNext, 0 ≤ updateDelta st p xNext)
  (x₀ : EuclideanSpace ℝ (Fin n))

private def inthopInitIterate : InthopIterate n :=
  ⟨x₀, x₀, δ₀, hδ₀, chooseGTilde x₀, symIntervalAlphaWith m intHess hsym x₀ δ₀ hδ₀, 1, 0⟩

private def inthopNextIterate (st : InthopIterate n) : InthopIterate n := by
  classical
  let p := inthopDirection f st.x (inthopRegHessian f st.center st.α c₁ st.gTilde)
  let θ := backtrackingStep f θ₀ η ν st.x p
  let xNext := st.x + θ • p
  exact if xNext ∈ symBox st.center st.δ then
    ⟨xNext, st.center, st.δ, st.hδ, st.gTilde, st.α, st.outerCount, p⟩
  else
    let δNew := updateDelta st p xNext
    let hδNew := hUpdateNonneg st p xNext
    ⟨xNext, xNext, δNew, hδNew, chooseGTilde xNext,
      symIntervalAlphaWith m intHess hsym xNext δNew hδNew, st.outerCount + 1, p⟩

private lemma inthopNextIterate_x (st : InthopIterate n) :
    (inthopNextIterate m intHess hsym f c₁ chooseGTilde θ₀ η ν
        updateDelta hUpdateNonneg st).x =
      st.x + backtrackingStep f θ₀ η ν st.x
        (inthopDirection f st.x (inthopRegHessian f st.center st.α c₁ st.gTilde)) •
        inthopDirection f st.x (inthopRegHessian f st.center st.α c₁ st.gTilde) := by
  classical
  dsimp [inthopNextIterate]; split_ifs <;> rfl

private lemma inthopNextIterate_of_mem {st : InthopIterate n}
    (hmem : (inthopNextIterate m intHess hsym f c₁ chooseGTilde θ₀ η ν
        updateDelta hUpdateNonneg st).x ∈
      symBox st.center st.δ) :
    let st' := inthopNextIterate m intHess hsym f c₁ chooseGTilde θ₀ η ν
      updateDelta hUpdateNonneg st
    st'.center = st.center ∧ st'.δ = st.δ ∧ st'.gTilde = st.gTilde ∧
      st'.α = st.α ∧ st'.outerCount = st.outerCount := by
  classical
  rw [inthopNextIterate_x] at hmem; dsimp [inthopNextIterate]
  rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hmem hnot]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private lemma inthopNextIterate_of_not_mem {st : InthopIterate n}
    (hnot : (inthopNextIterate m intHess hsym f c₁ chooseGTilde θ₀ η ν
        updateDelta hUpdateNonneg st).x ∉
      symBox st.center st.δ) :
    let st' := inthopNextIterate m intHess hsym f c₁ chooseGTilde θ₀ η ν
      updateDelta hUpdateNonneg st
    st'.center = st'.x ∧
      st'.δ = updateDelta st
        (inthopDirection f st.x (inthopRegHessian f st.center st.α c₁ st.gTilde)) st'.x ∧
      st'.gTilde = chooseGTilde st'.x ∧
      st'.outerCount = st.outerCount + 1 := by
  classical
  have hx := inthopNextIterate_x m intHess hsym f c₁ chooseGTilde θ₀ η ν
    updateDelta hUpdateNonneg st
  have hnot' : st.x + backtrackingStep f θ₀ η ν st.x
        (inthopDirection f st.x (inthopRegHessian f st.center st.α c₁ st.gTilde)) •
        inthopDirection f st.x (inthopRegHessian f st.center st.α c₁ st.gTilde) ∉
      symBox st.center st.δ := by rwa [← hx]
  dsimp only; rw [hx]; dsimp [inthopNextIterate]
  rw [ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hnot']; exact ⟨rfl, rfl, rfl, rfl⟩

private def inthopIteratesAux : ℕ → InthopIterate n
  | 0 => inthopInitIterate m intHess hsym chooseGTilde δ₀ hδ₀ x₀
  | k + 1 => inthopNextIterate m intHess hsym f c₁ chooseGTilde θ₀ η ν updateDelta hUpdateNonneg
      (inthopIteratesAux k)

private lemma inthopIteratesAux_x_succ (k : ℕ) :
    let seq := inthopIteratesAux m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ hδ₀
      updateDelta hUpdateNonneg x₀
    (seq (k + 1)).x = (seq k).x + inthopStepSeq f c₁ θ₀ η ν seq k •
      inthopDirection f (seq k).x
        (inthopRegHessian f (seq k).center (seq k).α c₁ (seq k).gTilde) :=
  inthopNextIterate_x m intHess hsym f c₁ chooseGTilde θ₀ η ν updateDelta hUpdateNonneg _

private lemma inthopIteratesAux_x_mem_symBox (k : ℕ) :
    let seq := inthopIteratesAux m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ hδ₀
      updateDelta hUpdateNonneg x₀
    (seq k).x ∈ symBox (seq k).center (seq k).δ := by
  classical
  induction k with
  | zero => exact self_mem_symBox x₀ hδ₀
  | succ k _ =>
    dsimp [inthopIteratesAux, inthopNextIterate]
    split_ifs with hmem <;> [exact hmem; exact self_mem_symBox _ (hUpdateNonneg _ _ _)]

private lemma inthopIteratesAux_α_eq (k : ℕ) :
    let seq := inthopIteratesAux m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ hδ₀
      updateDelta hUpdateNonneg x₀
    (seq k).α = symIntervalAlphaWith m intHess hsym (seq k).center (seq k).δ (seq k).hδ := by
  classical
  induction k with
  | zero => rfl
  | succ k ih => dsimp [inthopIteratesAux, inthopNextIterate]; split_ifs <;> [exact ih; rfl]

private lemma inthopIteratesAux_gTilde_eq (k : ℕ) :
    let seq := inthopIteratesAux m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ hδ₀
      updateDelta hUpdateNonneg x₀
    (seq k).gTilde = chooseGTilde (seq k).center := by
  classical
  induction k with
  | zero => rfl
  | succ k ih => dsimp [inthopIteratesAux, inthopNextIterate]; split_ifs <;> [exact ih; rfl]

private lemma inthopIteratesAux_center_mem_prefix (k : ℕ) :
    let seq := inthopIteratesAux m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ hδ₀
      updateDelta hUpdateNonneg x₀
    ∃ j ≤ k, (seq k).center = (seq j).x := by
  classical
  induction k with
  | zero => exact ⟨0, le_rfl, rfl⟩
  | succ k ih =>
    let seq := inthopIteratesAux m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ hδ₀
      updateDelta hUpdateNonneg x₀
    by_cases hmem : (seq (k + 1)).x ∈ symBox (seq k).center (seq k).δ
    · obtain ⟨j, hjk, hj⟩ := ih
      have hc := (inthopNextIterate_of_mem m intHess hsym f c₁ chooseGTilde θ₀ η ν
        updateDelta hUpdateNonneg hmem).1
      exact ⟨j, Nat.le_succ_of_le hjk, hc.trans hj⟩
    · have hc := (inthopNextIterate_of_not_mem m intHess hsym f c₁ chooseGTilde θ₀ η ν
        updateDelta hUpdateNonneg hmem).1
      exact ⟨k + 1, le_rfl, hc⟩

private lemma inthopIteratesAux_outerCount_bounds (k : ℕ) :
    let seq := inthopIteratesAux m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ hδ₀
      updateDelta hUpdateNonneg x₀
    1 ≤ (seq k).outerCount ∧ (seq k).outerCount ≤ k + 1 := by
  classical
  induction k with
  | zero => exact ⟨le_rfl, le_rfl⟩
  | succ k ih =>
    dsimp [inthopIteratesAux, inthopNextIterate]
    split_ifs <;> · dsimp only; exact ⟨by omega, by omega⟩

private lemma isInthopTrajectory_inthopIteratesAux (hf : ContDiff ℝ 2 f)
    (hEnc : ∀ (l u : Fin n → ℝ) (hlu : ∀ i, l i ≤ u i),
      IsIntervalHessianOn (intHess l u hlu) f l u)
    (hc₁ : 0 < c₁)
    (hgT_pos : ∀ k, 0 < chooseGTilde
      (inthopIteratesAux m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ hδ₀
        updateDelta hUpdateNonneg x₀ k).center)
    (hθ₀ : 0 < θ₀) (hη0 : 0 < η) (hη1 : η < 1) (hν0 : 0 < ν) (hν1 : ν < 1) :
    let seq := inthopIteratesAux m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ hδ₀
      updateDelta hUpdateNonneg x₀
    IsInthopTrajectory f c₁ θ₀ η ν (fun k ↦ (seq k).x) (fun k ↦ (seq k).center)
      (fun k ↦ (seq k).gTilde) (fun k ↦ (seq k).α) (inthopStepSeq f c₁ θ₀ η ν seq) :=
  { c₁_pos := hc₁
    gTilde_pos := fun k ↦ by rw [inthopIteratesAux_gTilde_eq]; exact hgT_pos k
    θ₀_pos := hθ₀, η_pos := hη0, η_lt_one := hη1, ν_pos := hν0, ν_lt_one := hν1
    α_nonneg := fun k ↦ by
      rw [inthopIteratesAux_α_eq]; exact symIntervalAlphaWith_nonneg m intHess hsym _ _ _
    hessian_posSemidef := fun k ↦ by
      rw [inthopIteratesAux_α_eq]
      exact posSemidef_hessian_center_symIntervalAlphaWith m hsym hf hEnc _ _ _
    center_mem_prefix := inthopIteratesAux_center_mem_prefix m intHess hsym f c₁ chooseGTilde
      θ₀ η ν δ₀ hδ₀ updateDelta hUpdateNonneg x₀
    step_eq := fun _ ↦ rfl
    iterate_succ := inthopIteratesAux_x_succ m intHess hsym f c₁ chooseGTilde
      θ₀ η ν δ₀ hδ₀ updateDelta hUpdateNonneg x₀ }

private lemma inthopIteratesAux_gTilde_bounds {S : Set (EuclideanSpace ℝ (Fin n))}
    (hxS : ∀ k,
      (inthopIteratesAux m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ hδ₀
        updateDelta hUpdateNonneg x₀ k).x ∈ S)
    {gMin gMax : ℝ} (hgT : ∀ x ∈ S, gMin ≤ chooseGTilde x ∧ chooseGTilde x ≤ gMax) (k : ℕ) :
    let seq := inthopIteratesAux m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ hδ₀
      updateDelta hUpdateNonneg x₀
    gMin ≤ (seq k).gTilde ∧ (seq k).gTilde ≤ gMax := by
  dsimp only; rw [inthopIteratesAux_gTilde_eq]
  obtain ⟨j, _, hj⟩ := inthopIteratesAux_center_mem_prefix m intHess hsym f c₁ chooseGTilde
    θ₀ η ν δ₀ hδ₀ updateDelta hUpdateNonneg x₀ k
  exact hj ▸ hgT _ (hxS j)

private lemma exists_alpha_bound_inthopIteratesAux (hBdd : IsBoundedOnCompactBoxes intHess)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsCompact S)
    (hxS : ∀ k,
      (inthopIteratesAux m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ hδ₀
        updateDelta hUpdateNonneg x₀ k).x ∈ S)
    {δMax : ℝ}
    (hδMax : ∀ k,
      (inthopIteratesAux m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ hδ₀
        updateDelta hUpdateNonneg x₀ k).δ ≤ δMax) :
    let seq := inthopIteratesAux m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ hδ₀
      updateDelta hUpdateNonneg x₀
    ∃ αMax ≥ 0, ∀ k, (seq k).α ≤ αMax := by
  obtain ⟨αMax, hα0, hα⟩ := exists_symIntervalAlphaWith_bound_of_isCompact m hsym hBdd hS δMax
  refine ⟨αMax, hα0, fun k ↦ ?_⟩
  obtain ⟨j, _, hj⟩ := inthopIteratesAux_center_mem_prefix m intHess hsym f c₁ chooseGTilde
    θ₀ η ν δ₀ hδ₀ updateDelta hUpdateNonneg x₀ k
  rw [inthopIteratesAux_α_eq]; exact hα _ (hj ▸ hxS j) _ _ (hδMax k)

end Aux

section FixedBasic

variable [NeZero n] (m : AlphaMethod)
  (intHess : (l u : Fin n → ℝ) → (∀ i, l i ≤ u i) → IntervalMatrix (Fin n) (Fin n))
  (hsym : ∀ (l u : Fin n → ℝ) (hlu : ∀ i, l i ≤ u i), (intHess l u hlu).IsSymmetric)
  (f : EuclideanSpace ℝ (Fin n) → ℝ)
  (c₁ : ℝ) (chooseGTilde : EuclideanSpace ℝ (Fin n) → ℝ) (θ₀ η ν δ₀ : ℝ) (hδ₀ : 0 ≤ δ₀)
  (x₀ : EuclideanSpace ℝ (Fin n))

/-- Concrete infinite iterate sequence of `INTHOP:F` with fixed symmetric box width `δ₀ ≥ 0`,
arbitrary symmetric interval-Hessian oracle `intHess`, dynamic per-outer-step regularization
scale `chooseGTilde`, and initial Armijo trial step `θ₀`, reusing the active interval Hessian and
`gTilde` while iterates remain inside `symBox center δ₀`. -/
@[nolint defsWithUnderscore]
def inthopFixedIterates : ℕ → InthopIterate n :=
  inthopIteratesAux m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ hδ₀
    (fun _ _ _ ↦ δ₀) (fun _ _ _ ↦ hδ₀) x₀

/-- Initial iterate `(inthopFixedIterates ... 0).x = x₀`. -/
@[simp, grind =]
theorem inthopFixedIterates_zero_x :
    (inthopFixedIterates m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ hδ₀ x₀ 0).x = x₀ := by rfl

/-- Initial box center `(inthopFixedIterates ... 0).center = x₀`. -/
@[simp, grind =]
theorem inthopFixedIterates_zero_center :
    (inthopFixedIterates m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ hδ₀ x₀ 0).center = x₀ := by
  rfl

/-- Initial regularization gradient scale `(inthopFixedIterates ... 0).gTilde = chooseGTilde x₀`.
-/
@[simp, grind =]
theorem inthopFixedIterates_zero_gTilde :
    (inthopFixedIterates m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ hδ₀ x₀ 0).gTilde =
      chooseGTilde x₀ := by rfl

/-- Initial shift `(inthopFixedIterates ... 0).α = symIntervalAlphaWith m intHess hsym x₀ δ₀ hδ₀`.
-/
@[simp, grind =]
theorem inthopFixedIterates_zero_α :
    (inthopFixedIterates m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ hδ₀ x₀ 0).α =
      symIntervalAlphaWith m intHess hsym x₀ δ₀ hδ₀ := by rfl

/-- Active gradient scale `(seq k).gTilde = chooseGTilde (seq k).center` for `INTHOP:F`. -/
theorem inthopFixedIterates_gTilde_eq (k : ℕ) :
    let seq := inthopFixedIterates m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ hδ₀ x₀
    (seq k).gTilde = chooseGTilde (seq k).center :=
  inthopIteratesAux_gTilde_eq m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ hδ₀ _ _ x₀ k

/-- Stepwise iterate update `x_{k+1} = x_k + θ_k • p_k` for `INTHOP:F`. -/
theorem inthopFixedIterates_x_succ (k : ℕ) :
    let seq := inthopFixedIterates m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ hδ₀ x₀
    (seq (k + 1)).x = (seq k).x + inthopStepSeq f c₁ θ₀ η ν seq k •
      inthopDirection f (seq k).x
        (inthopRegHessian f (seq k).center (seq k).α c₁ (seq k).gTilde) :=
  inthopIteratesAux_x_succ m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ hδ₀ _ _ x₀ k

/-- Constant interval width `(inthopFixedIterates ... k).δ = δ₀` at every iteration `k`. -/
@[simp, grind =]
theorem inthopFixedIterates_δ (k : ℕ) :
    (inthopFixedIterates m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ hδ₀ x₀ k).δ = δ₀ := by
  classical
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp [inthopFixedIterates, inthopIteratesAux, inthopNextIterate]
    split_ifs
    · exact ih
    · rfl

/-- Every `INTHOP:F` iterate belongs to its active symmetric box `symBox center δ`. -/
theorem inthopFixedIterates_x_mem_symBox (k : ℕ) :
    let seq := inthopFixedIterates m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ hδ₀ x₀
    (seq k).x ∈ symBox (seq k).center (seq k).δ :=
  inthopIteratesAux_x_mem_symBox m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ hδ₀ _ _ x₀ k

/-- Lazy Hessian and `gTilde` reuse in `INTHOP:F`: when
`(seq (k + 1)).x ∈ symBox (seq k).center (seq k).δ`, the active center, width, `gTilde`, `α` shift,
and Hessian evaluation counter `outerCount` are unchanged. -/
theorem inthopFixedIterates_reuse_of_mem {k : ℕ}
    (hmem :
      (inthopFixedIterates m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ hδ₀ x₀ (k + 1)).x ∈
      symBox
        (inthopFixedIterates m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ hδ₀ x₀ k).center
        (inthopFixedIterates m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ hδ₀ x₀ k).δ) :
    let seq := inthopFixedIterates m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ hδ₀ x₀
    (seq (k + 1)).center = (seq k).center ∧ (seq (k + 1)).δ = (seq k).δ ∧
      (seq (k + 1)).gTilde = (seq k).gTilde ∧ (seq (k + 1)).α = (seq k).α ∧
      (seq (k + 1)).outerCount = (seq k).outerCount :=
  inthopNextIterate_of_mem m intHess hsym f c₁ chooseGTilde θ₀ η ν _ _ hmem

/-- Box-exit update in `INTHOP:F`: when `(seq (k + 1)).x ∉ symBox (seq k).center (seq k).δ`,
the active center resets to `(seq (k + 1)).x`, width stays `δ₀`, `gTilde` re-evaluates
`chooseGTilde (seq (k + 1)).x`, and `outerCount` increments. -/
theorem inthopFixedIterates_update_of_not_mem {k : ℕ}
    (hnot :
      (inthopFixedIterates m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ hδ₀ x₀ (k + 1)).x ∉
      symBox
        (inthopFixedIterates m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ hδ₀ x₀ k).center
        (inthopFixedIterates m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ hδ₀ x₀ k).δ) :
    let seq := inthopFixedIterates m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ hδ₀ x₀
    (seq (k + 1)).center = (seq (k + 1)).x ∧ (seq (k + 1)).δ = δ₀ ∧
      (seq (k + 1)).gTilde = chooseGTilde (seq (k + 1)).x ∧
      (seq (k + 1)).outerCount = (seq k).outerCount + 1 :=
  inthopNextIterate_of_not_mem m intHess hsym f c₁ chooseGTilde θ₀ η ν _ _ hnot

/-- Outer Hessian-evaluation counter bound `1 ≤ outerCount ≤ k + 1` for `INTHOP:F`. -/
theorem inthopFixedIterates_outerCount_bounds (k : ℕ) :
    let seq := inthopFixedIterates m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ hδ₀ x₀
    1 ≤ (seq k).outerCount ∧ (seq k).outerCount ≤ k + 1 :=
  inthopIteratesAux_outerCount_bounds m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ hδ₀ _ _ x₀ k

/-- Boundedness of `(inthopFixedIterates ... k).gTilde` when `chooseGTilde` is bounded on a set
`S` containing all iterates. -/
theorem inthopFixedIterates_gTilde_bounds {S : Set (EuclideanSpace ℝ (Fin n))}
    (hxS : ∀ k, (inthopFixedIterates m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ hδ₀ x₀ k).x ∈ S)
    {gMin gMax : ℝ} (hgT : ∀ x ∈ S, gMin ≤ chooseGTilde x ∧ chooseGTilde x ≤ gMax) (k : ℕ) :
    let seq := inthopFixedIterates m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ hδ₀ x₀
    gMin ≤ (seq k).gTilde ∧ (seq k).gTilde ≤ gMax :=
  inthopIteratesAux_gTilde_bounds m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ hδ₀ _ _ x₀ hxS hgT k

end FixedBasic

section FixedTraj

variable [NeZero n] (m : AlphaMethod)
  {intHess : (l u : Fin n → ℝ) → (∀ i, l i ≤ u i) → IntervalMatrix (Fin n) (Fin n)}
  (hsym : ∀ (l u : Fin n → ℝ) (hlu : ∀ i, l i ≤ u i), (intHess l u hlu).IsSymmetric)

/-- `inthopFixedIterates` forms a valid `IsInthopTrajectory` whenever `chooseGTilde` is positive
throughout an invariant set `S` containing all iterates. -/
theorem isInthopTrajectory_inthopFixedIterates_on {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f)
    (hEnc : ∀ (l u : Fin n → ℝ) (hlu : ∀ i, l i ≤ u i),
      IsIntervalHessianOn (intHess l u hlu) f l u)
    {c₁ θ₀ η ν : ℝ} (hc₁ : 0 < c₁) {chooseGTilde : EuclideanSpace ℝ (Fin n) → ℝ}
    (hθ₀ : 0 < θ₀) (hη0 : 0 < η) (hη1 : η < 1) (hν0 : 0 < ν) (hν1 : ν < 1)
    (δ₀ : ℝ) (hδ₀ : 0 ≤ δ₀) (x₀ : EuclideanSpace ℝ (Fin n))
    {S : Set (EuclideanSpace ℝ (Fin n))}
    (hxS : ∀ k, (inthopFixedIterates m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ hδ₀ x₀ k).x ∈ S)
    (hchoose_pos : ∀ x ∈ S, 0 < chooseGTilde x) :
    let seq := inthopFixedIterates m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ hδ₀ x₀
    IsInthopTrajectory f c₁ θ₀ η ν (fun k ↦ (seq k).x) (fun k ↦ (seq k).center)
      (fun k ↦ (seq k).gTilde) (fun k ↦ (seq k).α) (inthopStepSeq f c₁ θ₀ η ν seq) :=
  isInthopTrajectory_inthopIteratesAux m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ hδ₀ _ _ x₀
    hf hEnc hc₁ (fun k ↦ by
      obtain ⟨j, _, hj⟩ := inthopIteratesAux_center_mem_prefix m intHess hsym f c₁ chooseGTilde
        θ₀ η ν δ₀ hδ₀ _ _ x₀ k
      exact hj ▸ hchoose_pos _ (hxS j))
    hθ₀ hη0 hη1 hν0 hν1

/-- `inthopFixedIterates` forms a valid `IsInthopTrajectory` whenever `chooseGTilde` is globally
positive. -/
theorem isInthopTrajectory_inthopFixedIterates {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f)
    (hEnc : ∀ (l u : Fin n → ℝ) (hlu : ∀ i, l i ≤ u i),
      IsIntervalHessianOn (intHess l u hlu) f l u)
    {c₁ θ₀ η ν : ℝ} (hc₁ : 0 < c₁)
    {chooseGTilde : EuclideanSpace ℝ (Fin n) → ℝ} (hchoose_pos : ∀ x, 0 < chooseGTilde x)
    (hθ₀ : 0 < θ₀) (hη0 : 0 < η) (hη1 : η < 1) (hν0 : 0 < ν) (hν1 : ν < 1)
    (δ₀ : ℝ) (hδ₀ : 0 ≤ δ₀) (x₀ : EuclideanSpace ℝ (Fin n)) :
    let seq := inthopFixedIterates m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ hδ₀ x₀
    IsInthopTrajectory f c₁ θ₀ η ν (fun k ↦ (seq k).x) (fun k ↦ (seq k).center)
      (fun k ↦ (seq k).gTilde) (fun k ↦ (seq k).α) (inthopStepSeq f c₁ θ₀ η ν seq) :=
  isInthopTrajectory_inthopFixedIterates_on m hsym hf hEnc hc₁ hθ₀ hη0 hη1 hν0 hν1 δ₀ hδ₀ x₀
    (fun _ ↦ Set.mem_univ _) (fun x _ ↦ hchoose_pos x)

/-- Compact-set boundedness of `(inthopFixedIterates ... k).α` when `intHess` is bounded on
compact boxes and all iterates lie in a compact set `S`. -/
theorem exists_alpha_bound_inthopFixedIterates (hBdd : IsBoundedOnCompactBoxes intHess)
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c₁ : ℝ) (chooseGTilde : EuclideanSpace ℝ (Fin n) → ℝ) (θ₀ η ν δ₀ : ℝ) (hδ₀ : 0 ≤ δ₀)
    (x₀ : EuclideanSpace ℝ (Fin n)) {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsCompact S)
    (hxS : ∀ k, (inthopFixedIterates m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ hδ₀ x₀ k).x ∈ S) :
    ∃ αMax ≥ 0, ∀ k,
      (inthopFixedIterates m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ hδ₀ x₀ k).α ≤ αMax :=
  exists_alpha_bound_inthopIteratesAux m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ hδ₀ _ _ x₀
    hBdd hS hxS fun k ↦
    (inthopFixedIterates_δ m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ hδ₀ x₀ k).le

end FixedTraj

section A1Basic

variable [NeZero n] (m : AlphaMethod)
  (intHess : (l u : Fin n → ℝ) → (∀ i, l i ≤ u i) → IntervalMatrix (Fin n) (Fin n))
  (hsym : ∀ (l u : Fin n → ℝ) (hlu : ∀ i, l i ≤ u i), (intHess l u hlu).IsSymmetric)
  (f : EuclideanSpace ℝ (Fin n) → ℝ)
  (c₁ : ℝ) (chooseGTilde : EuclideanSpace ℝ (Fin n) → ℝ) (θ₀ η ν δ₀ : ℝ) (hδ₀ : 0 ≤ δ₀)
  (r : ℝ) (hr : 0 ≤ r) (β : ℝ) (hβ : 0 < β) (x₀ : EuclideanSpace ℝ (Fin n))

/-- Concrete infinite iterate sequence of `INTHOP:A1` with adaptive direction-ratio scaling
`δ_new = δ_prev * inthopA1Ratio r β p` on box exit (`0 ≤ r`, `0 < β`), arbitrary symmetric
interval-Hessian oracle `intHess`, dynamic per-outer-step `chooseGTilde`, and initial Armijo trial
step `θ₀`. -/
@[nolint defsWithUnderscore]
def inthopA1Iterates : ℕ → InthopIterate n :=
  inthopIteratesAux m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ hδ₀
    (fun st p _ ↦ st.δ * inthopA1Ratio r β p)
    (fun st p _ ↦ mul_nonneg st.hδ (inthopA1Ratio_nonneg hr hβ p)) x₀

/-- Initial iterate `(inthopA1Iterates ... 0).x = x₀`. -/
@[simp, grind =]
theorem inthopA1Iterates_zero_x :
    (inthopA1Iterates m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ hδ₀ r hr β hβ x₀ 0).x =
      x₀ := by rfl

/-- Active gradient scale `(seq k).gTilde = chooseGTilde (seq k).center` for `INTHOP:A1`. -/
theorem inthopA1Iterates_gTilde_eq (k : ℕ) :
    let seq := inthopA1Iterates m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ hδ₀ r hr β hβ x₀
    (seq k).gTilde = chooseGTilde (seq k).center :=
  inthopIteratesAux_gTilde_eq m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ hδ₀ _ _ x₀ k

/-- Stepwise iterate update `x_{k+1} = x_k + θ_k • p_k` for `INTHOP:A1`. -/
theorem inthopA1Iterates_x_succ (k : ℕ) :
    let seq := inthopA1Iterates m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ hδ₀ r hr β hβ x₀
    (seq (k + 1)).x = (seq k).x + inthopStepSeq f c₁ θ₀ η ν seq k •
      inthopDirection f (seq k).x
        (inthopRegHessian f (seq k).center (seq k).α c₁ (seq k).gTilde) :=
  inthopIteratesAux_x_succ m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ hδ₀ _ _ x₀ k

/-- Every `INTHOP:A1` iterate belongs to its active symmetric box `symBox center δ`. -/
theorem inthopA1Iterates_x_mem_symBox (k : ℕ) :
    let seq := inthopA1Iterates m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ hδ₀ r hr β hβ x₀
    (seq k).x ∈ symBox (seq k).center (seq k).δ :=
  inthopIteratesAux_x_mem_symBox m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ hδ₀ _ _ x₀ k

/-- Lazy Hessian and `gTilde` reuse in `INTHOP:A1`: when
`(seq (k + 1)).x ∈ symBox (seq k).center (seq k).δ`, the active center, width, `gTilde`, `α` shift,
and Hessian evaluation counter `outerCount` are unchanged. -/
theorem inthopA1Iterates_reuse_of_mem {k : ℕ}
    (hmem :
      (inthopA1Iterates m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ hδ₀ r hr β hβ x₀ (k + 1)).x ∈
      symBox
        (inthopA1Iterates m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ hδ₀ r hr β hβ x₀ k).center
        (inthopA1Iterates m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ hδ₀ r hr β hβ x₀ k).δ) :
    let seq := inthopA1Iterates m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ hδ₀ r hr β hβ x₀
    (seq (k + 1)).center = (seq k).center ∧ (seq (k + 1)).δ = (seq k).δ ∧
      (seq (k + 1)).gTilde = (seq k).gTilde ∧ (seq (k + 1)).α = (seq k).α ∧
      (seq (k + 1)).outerCount = (seq k).outerCount :=
  inthopNextIterate_of_mem m intHess hsym f c₁ chooseGTilde θ₀ η ν _ _ hmem

/-- Box-exit update in `INTHOP:A1`: when `(seq (k + 1)).x ∉ symBox (seq k).center (seq k).δ`,
the active center resets to `(seq (k + 1)).x`, width scales by `inthopA1Ratio r β p_k`, `gTilde`
re-evaluates `chooseGTilde (seq (k + 1)).x`, and `outerCount` increments. -/
theorem inthopA1Iterates_update_of_not_mem {k : ℕ}
    (hnot :
      (inthopA1Iterates m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ hδ₀ r hr β hβ x₀ (k + 1)).x ∉
      symBox
        (inthopA1Iterates m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ hδ₀ r hr β hβ x₀ k).center
        (inthopA1Iterates m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ hδ₀ r hr β hβ x₀ k).δ) :
    let seq := inthopA1Iterates m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ hδ₀ r hr β hβ x₀
    (seq (k + 1)).center = (seq (k + 1)).x ∧
      (seq (k + 1)).δ = (seq k).δ * inthopA1Ratio r β (inthopDirection f (seq k).x
        (inthopRegHessian f (seq k).center (seq k).α c₁ (seq k).gTilde)) ∧
      (seq (k + 1)).gTilde = chooseGTilde (seq (k + 1)).x ∧
      (seq (k + 1)).outerCount = (seq k).outerCount + 1 :=
  inthopNextIterate_of_not_mem m intHess hsym f c₁ chooseGTilde θ₀ η ν _ _ hnot

/-- Outer Hessian-evaluation counter bound `1 ≤ outerCount ≤ k + 1` for `INTHOP:A1`. -/
theorem inthopA1Iterates_outerCount_bounds (k : ℕ) :
    let seq := inthopA1Iterates m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ hδ₀ r hr β hβ x₀
    1 ≤ (seq k).outerCount ∧ (seq k).outerCount ≤ k + 1 :=
  inthopIteratesAux_outerCount_bounds m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ hδ₀ _ _ x₀ k

/-- Boundedness of `(inthopA1Iterates ... k).gTilde` when `chooseGTilde` is bounded on a set `S`
containing all iterates. -/
theorem inthopA1Iterates_gTilde_bounds {S : Set (EuclideanSpace ℝ (Fin n))}
    (hxS : ∀ k,
      (inthopA1Iterates m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ hδ₀ r hr β hβ x₀ k).x ∈ S)
    {gMin gMax : ℝ} (hgT : ∀ x ∈ S, gMin ≤ chooseGTilde x ∧ chooseGTilde x ≤ gMax) (k : ℕ) :
    let seq := inthopA1Iterates m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ hδ₀ r hr β hβ x₀
    gMin ≤ (seq k).gTilde ∧ (seq k).gTilde ≤ gMax :=
  inthopIteratesAux_gTilde_bounds m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ hδ₀ _ _ x₀ hxS hgT k

/-- Self-bounding property of unclamped `INTHOP:A1` interval widths on any compact set `S`
containing all iterates: because `δ` only updates when an iterate exits `symBox center δ`
(forcing `δ < 4 R` for a coordinate bound `R` on `S`), `(seq k).δ` is uniformly bounded. -/
theorem exists_delta_bound_inthopA1Iterates {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsCompact S)
    (hxS : ∀ k,
      (inthopA1Iterates m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ hδ₀ r hr β hβ x₀ k).x ∈ S) :
    ∃ δMax ≥ 0, ∀ k,
      (inthopA1Iterates m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ hδ₀ r hr β hβ x₀ k).δ ≤
        δMax := by
  classical
  let seq := inthopA1Iterates m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ hδ₀ r hr β hβ x₀
  obtain ⟨C, hC⟩ := hS.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  let R := max C 1
  have hcoord : ∀ z ∈ S, ∀ i : Fin n, |z i| ≤ R := fun z hz i ↦ by
    have hnorm : ‖z‖ ≤ C := by simpa [Metric.mem_closedBall, dist_zero_right] using hC hz
    exact (abs_apply_le_norm z i).trans (hnorm.trans (le_max_left C 1))
  refine ⟨max δ₀ (4 * max r 1 * R), hδ₀.trans (le_max_left _ _), fun k ↦ ?_⟩
  induction k with
  | zero => exact le_max_left _ _
  | succ k ih =>
    by_cases hmem : (seq (k + 1)).x ∈ symBox (seq k).center (seq k).δ
    · rw [(inthopA1Iterates_reuse_of_mem m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ hδ₀ r hr β hβ
        x₀ hmem).2.1]; exact ih
    · have hupd := (inthopA1Iterates_update_of_not_mem m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀
        hδ₀ r hr β hβ x₀ hmem).2.1
      change (seq (k + 1)).δ ≤ max δ₀ (4 * max r 1 * R)
      rw [hupd]
      obtain ⟨j, _, hj⟩ := inthopIteratesAux_center_mem_prefix m intHess hsym f c₁ chooseGTilde
        θ₀ η ν δ₀ hδ₀ (fun st p _ ↦ st.δ * inthopA1Ratio r β p)
        (fun st p _ ↦ mul_nonneg st.hδ (inthopA1Ratio_nonneg hr hβ p)) x₀ k
      have hcS : (seq k).center ∈ S := hj ▸ hxS j
      rw [mem_symBox_iff] at hmem; push Not at hmem
      obtain ⟨i, hi⟩ := hmem
      have hdiff : (seq k).δ / 2 < |(seq (k + 1)).x i - (seq k).center i| := by
        by_cases hleft : (seq k).center i - (seq k).δ / 2 ≤ (seq (k + 1)).x i
        · have := hi hleft; rw [abs_of_nonneg (by linarith [(seq k).hδ])]; linarith
        · push Not at hleft; rw [abs_of_nonpos (by linarith [(seq k).hδ])]; linarith
      have habs_le : |(seq (k + 1)).x i - (seq k).center i| ≤ 2 * R :=
        (abs_sub _ _).trans (by linarith [hcoord _ (hxS (k + 1)) i, hcoord _ hcS i])
      have hδ_le : (seq k).δ ≤ 4 * R := by linarith
      let p := inthopDirection f (seq k).x
        (inthopRegHessian f (seq k).center (seq k).α c₁ (seq k).gTilde)
      have hmul : (seq k).δ * inthopA1Ratio r β p ≤ 4 * max r 1 * R :=
        (mul_le_mul hδ_le ((inthopA1Ratio_le hr hβ p).trans (le_max_left r 1))
          (inthopA1Ratio_nonneg hr hβ p) (by positivity)).trans_eq (by ring)
      exact hmul.trans (le_max_right _ _)

end A1Basic

section A1Traj

variable [NeZero n] (m : AlphaMethod)
  {intHess : (l u : Fin n → ℝ) → (∀ i, l i ≤ u i) → IntervalMatrix (Fin n) (Fin n)}
  (hsym : ∀ (l u : Fin n → ℝ) (hlu : ∀ i, l i ≤ u i), (intHess l u hlu).IsSymmetric)

/-- `inthopA1Iterates` forms a valid `IsInthopTrajectory` whenever `chooseGTilde` is positive
throughout an invariant set `S` containing all iterates. -/
theorem isInthopTrajectory_inthopA1Iterates_on {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f)
    (hEnc : ∀ (l u : Fin n → ℝ) (hlu : ∀ i, l i ≤ u i),
      IsIntervalHessianOn (intHess l u hlu) f l u)
    {c₁ θ₀ η ν : ℝ} (hc₁ : 0 < c₁) {chooseGTilde : EuclideanSpace ℝ (Fin n) → ℝ}
    (hθ₀ : 0 < θ₀) (hη0 : 0 < η) (hη1 : η < 1) (hν0 : 0 < ν) (hν1 : ν < 1)
    (δ₀ : ℝ) (hδ₀ : 0 ≤ δ₀) (r : ℝ) (hr : 0 ≤ r) (β : ℝ) (hβ : 0 < β)
    (x₀ : EuclideanSpace ℝ (Fin n)) {S : Set (EuclideanSpace ℝ (Fin n))}
    (hxS : ∀ k,
      (inthopA1Iterates m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ hδ₀ r hr β hβ x₀ k).x ∈ S)
    (hchoose_pos : ∀ x ∈ S, 0 < chooseGTilde x) :
    let seq := inthopA1Iterates m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ hδ₀ r hr β hβ x₀
    IsInthopTrajectory f c₁ θ₀ η ν (fun k ↦ (seq k).x) (fun k ↦ (seq k).center)
      (fun k ↦ (seq k).gTilde) (fun k ↦ (seq k).α) (inthopStepSeq f c₁ θ₀ η ν seq) :=
  isInthopTrajectory_inthopIteratesAux m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ hδ₀ _ _ x₀
    hf hEnc hc₁ (fun k ↦ by
      obtain ⟨j, _, hj⟩ := inthopIteratesAux_center_mem_prefix m intHess hsym f c₁ chooseGTilde
        θ₀ η ν δ₀ hδ₀ _ _ x₀ k
      exact hj ▸ hchoose_pos _ (hxS j))
    hθ₀ hη0 hη1 hν0 hν1

/-- `inthopA1Iterates` forms a valid `IsInthopTrajectory` whenever `chooseGTilde` is globally
positive. -/
theorem isInthopTrajectory_inthopA1Iterates {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f)
    (hEnc : ∀ (l u : Fin n → ℝ) (hlu : ∀ i, l i ≤ u i),
      IsIntervalHessianOn (intHess l u hlu) f l u)
    {c₁ θ₀ η ν : ℝ} (hc₁ : 0 < c₁)
    {chooseGTilde : EuclideanSpace ℝ (Fin n) → ℝ} (hchoose_pos : ∀ x, 0 < chooseGTilde x)
    (hθ₀ : 0 < θ₀) (hη0 : 0 < η) (hη1 : η < 1) (hν0 : 0 < ν) (hν1 : ν < 1)
    (δ₀ : ℝ) (hδ₀ : 0 ≤ δ₀) (r : ℝ) (hr : 0 ≤ r) (β : ℝ) (hβ : 0 < β)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    let seq := inthopA1Iterates m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ hδ₀ r hr β hβ x₀
    IsInthopTrajectory f c₁ θ₀ η ν (fun k ↦ (seq k).x) (fun k ↦ (seq k).center)
      (fun k ↦ (seq k).gTilde) (fun k ↦ (seq k).α) (inthopStepSeq f c₁ θ₀ η ν seq) :=
  isInthopTrajectory_inthopA1Iterates_on m hsym hf hEnc hc₁ hθ₀ hη0 hη1 hν0 hν1 δ₀ hδ₀ r hr β hβ
    x₀ (fun _ ↦ Set.mem_univ _) (fun x _ ↦ hchoose_pos x)

/-- Compact-set boundedness of `(inthopA1Iterates ... k).α` when `intHess` is bounded on compact
boxes and all iterates lie in a compact set `S`. -/
theorem exists_alpha_bound_inthopA1Iterates (hBdd : IsBoundedOnCompactBoxes intHess)
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c₁ : ℝ) (chooseGTilde : EuclideanSpace ℝ (Fin n) → ℝ) (θ₀ η ν δ₀ : ℝ) (hδ₀ : 0 ≤ δ₀)
    (r : ℝ) (hr : 0 ≤ r) (β : ℝ) (hβ : 0 < β)
    (x₀ : EuclideanSpace ℝ (Fin n)) {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsCompact S)
    (hxS : ∀ k,
      (inthopA1Iterates m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ hδ₀ r hr β hβ x₀ k).x ∈ S) :
    ∃ αMax ≥ 0, ∀ k,
      (inthopA1Iterates m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ hδ₀ r hr β hβ x₀ k).α ≤
        αMax := by
  obtain ⟨δMax, _, hδMax⟩ := exists_delta_bound_inthopA1Iterates m intHess hsym f c₁ chooseGTilde
    θ₀ η ν δ₀ hδ₀ r hr β hβ x₀ hS hxS
  exact exists_alpha_bound_inthopIteratesAux m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ hδ₀ _ _
    x₀ hBdd hS hxS hδMax

end A1Traj

section A2Basic

variable [NeZero n] (m : AlphaMethod)
  (intHess : (l u : Fin n → ℝ) → (∀ i, l i ≤ u i) → IntervalMatrix (Fin n) (Fin n))
  (hsym : ∀ (l u : Fin n → ℝ) (hlu : ∀ i, l i ≤ u i), (intHess l u hlu).IsSymmetric)
  (f : EuclideanSpace ℝ (Fin n) → ℝ)
  (c₁ : ℝ) (chooseGTilde : EuclideanSpace ℝ (Fin n) → ℝ) (θ₀ η ν δ₀ δMin δMax : ℝ)
  (hδMin : 0 ≤ δMin) (hδ₀_lo : δMin ≤ δ₀) (hδ₀_hi : δ₀ ≤ δMax)
  (x₀ : EuclideanSpace ℝ (Fin n))

/-- Concrete infinite iterate sequence of `INTHOP:A2` with trust-region-ratio adaptive width
updates clamped to `[δMin, δMax]` (`0 ≤ δMin ≤ δ₀ ≤ δMax`), arbitrary symmetric interval-Hessian
oracle `intHess`, dynamic per-outer-step `chooseGTilde`, and initial Armijo trial step `θ₀`. -/
@[nolint defsWithUnderscore]
def inthopA2Iterates : ℕ → InthopIterate n :=
  inthopIteratesAux m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ (hδMin.trans hδ₀_lo)
    (fun st _ xNext ↦
      inthopA2UpdateDelta st.δ (inthopA2Ratio f st.center xNext st.α) δMin δMax)
    (fun st _ _ ↦
      inthopA2UpdateDelta_nonneg st.hδ hδMin (hδMin.trans (hδ₀_lo.trans hδ₀_hi))) x₀

/-- Initial iterate `(inthopA2Iterates ... 0).x = x₀`. -/
@[simp, grind =]
theorem inthopA2Iterates_zero_x :
    (inthopA2Iterates m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ δMin δMax hδMin hδ₀_lo hδ₀_hi
      x₀ 0).x = x₀ := by rfl

/-- Active gradient scale `(seq k).gTilde = chooseGTilde (seq k).center` for `INTHOP:A2`. -/
theorem inthopA2Iterates_gTilde_eq (k : ℕ) :
    let seq := inthopA2Iterates m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ δMin δMax hδMin
      hδ₀_lo hδ₀_hi x₀
    (seq k).gTilde = chooseGTilde (seq k).center :=
  inthopIteratesAux_gTilde_eq m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ _ _ _ x₀ k

/-- Stepwise iterate update `x_{k+1} = x_k + θ_k • p_k` for `INTHOP:A2`. -/
theorem inthopA2Iterates_x_succ (k : ℕ) :
    let seq := inthopA2Iterates m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ δMin δMax hδMin
      hδ₀_lo hδ₀_hi x₀
    (seq (k + 1)).x = (seq k).x + inthopStepSeq f c₁ θ₀ η ν seq k •
      inthopDirection f (seq k).x
        (inthopRegHessian f (seq k).center (seq k).α c₁ (seq k).gTilde) :=
  inthopIteratesAux_x_succ m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ _ _ _ x₀ k

/-- Every `INTHOP:A2` iterate belongs to its active symmetric box `symBox center δ`. -/
theorem inthopA2Iterates_x_mem_symBox (k : ℕ) :
    let seq := inthopA2Iterates m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ δMin δMax hδMin
      hδ₀_lo hδ₀_hi x₀
    (seq k).x ∈ symBox (seq k).center (seq k).δ :=
  inthopIteratesAux_x_mem_symBox m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ _ _ _ x₀ k

/-- Interval-width invariant `(seq k).δ ∈ Set.Icc δMin δMax` for `INTHOP:A2` across all `k`. -/
theorem inthopA2Iterates_δ_mem_Icc (k : ℕ) :
    (inthopA2Iterates m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ δMin δMax hδMin hδ₀_lo hδ₀_hi
      x₀ k).δ ∈ Set.Icc δMin δMax := by
  classical
  induction k with
  | zero => exact ⟨hδ₀_lo, hδ₀_hi⟩
  | succ k ih =>
    dsimp [inthopA2Iterates, inthopIteratesAux, inthopNextIterate]
    split_ifs <;> [exact ih; exact inthopA2UpdateDelta_mem_Icc (hδMin.trans ih.1) ih.1 ih.2]

/-- Lazy Hessian and `gTilde` reuse in `INTHOP:A2`: when
`(seq (k + 1)).x ∈ symBox (seq k).center (seq k).δ`, the active center, width, `gTilde`, `α` shift,
and Hessian evaluation counter `outerCount` are unchanged. -/
theorem inthopA2Iterates_reuse_of_mem {k : ℕ}
    (hmem :
      (inthopA2Iterates m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ δMin δMax hδMin hδ₀_lo hδ₀_hi
          x₀ (k + 1)).x ∈ symBox
        (inthopA2Iterates m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ δMin δMax hδMin hδ₀_lo hδ₀_hi
          x₀ k).center
        (inthopA2Iterates m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ δMin δMax hδMin hδ₀_lo hδ₀_hi
          x₀ k).δ) :
    let seq := inthopA2Iterates m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ δMin δMax hδMin
      hδ₀_lo hδ₀_hi x₀
    (seq (k + 1)).center = (seq k).center ∧ (seq (k + 1)).δ = (seq k).δ ∧
      (seq (k + 1)).gTilde = (seq k).gTilde ∧ (seq (k + 1)).α = (seq k).α ∧
      (seq (k + 1)).outerCount = (seq k).outerCount :=
  inthopNextIterate_of_mem m intHess hsym f c₁ chooseGTilde θ₀ η ν _ _ hmem

/-- Box-exit update in `INTHOP:A2`: when `(seq (k + 1)).x ∉ symBox (seq k).center (seq k).δ`,
the active center resets to `(seq (k + 1)).x`, width updates via `inthopA2UpdateDelta` and
`inthopA2Ratio`, `gTilde` re-evaluates `chooseGTilde (seq (k + 1)).x`, and `outerCount`
increments. -/
theorem inthopA2Iterates_update_of_not_mem {k : ℕ}
    (hnot :
      (inthopA2Iterates m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ δMin δMax hδMin hδ₀_lo hδ₀_hi
          x₀ (k + 1)).x ∉ symBox
        (inthopA2Iterates m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ δMin δMax hδMin hδ₀_lo hδ₀_hi
          x₀ k).center
        (inthopA2Iterates m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ δMin δMax hδMin hδ₀_lo hδ₀_hi
          x₀ k).δ) :
    let seq := inthopA2Iterates m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ δMin δMax hδMin
      hδ₀_lo hδ₀_hi x₀
    (seq (k + 1)).center = (seq (k + 1)).x ∧
      (seq (k + 1)).δ = inthopA2UpdateDelta (seq k).δ
        (inthopA2Ratio f (seq k).center (seq (k + 1)).x (seq k).α) δMin δMax ∧
      (seq (k + 1)).gTilde = chooseGTilde (seq (k + 1)).x ∧
      (seq (k + 1)).outerCount = (seq k).outerCount + 1 :=
  inthopNextIterate_of_not_mem m intHess hsym f c₁ chooseGTilde θ₀ η ν _ _ hnot

/-- Outer Hessian-evaluation counter bound `1 ≤ outerCount ≤ k + 1` for `INTHOP:A2`. -/
theorem inthopA2Iterates_outerCount_bounds (k : ℕ) :
    let seq := inthopA2Iterates m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ δMin δMax hδMin
      hδ₀_lo hδ₀_hi x₀
    1 ≤ (seq k).outerCount ∧ (seq k).outerCount ≤ k + 1 :=
  inthopIteratesAux_outerCount_bounds m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ _ _ _ x₀ k

/-- Boundedness of `(inthopA2Iterates ... k).gTilde` when `chooseGTilde` is bounded on a set `S`
containing all iterates. -/
theorem inthopA2Iterates_gTilde_bounds {S : Set (EuclideanSpace ℝ (Fin n))}
    (hxS : ∀ k,
      (inthopA2Iterates m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ δMin δMax hδMin hδ₀_lo hδ₀_hi
        x₀ k).x ∈ S)
    {gMin gMax : ℝ} (hgT : ∀ x ∈ S, gMin ≤ chooseGTilde x ∧ chooseGTilde x ≤ gMax) (k : ℕ) :
    let seq := inthopA2Iterates m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ δMin δMax hδMin
      hδ₀_lo hδ₀_hi x₀
    gMin ≤ (seq k).gTilde ∧ (seq k).gTilde ≤ gMax :=
  inthopIteratesAux_gTilde_bounds m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ _ _ _ x₀ hxS hgT k

end A2Basic

section A2Traj

variable [NeZero n] (m : AlphaMethod)
  {intHess : (l u : Fin n → ℝ) → (∀ i, l i ≤ u i) → IntervalMatrix (Fin n) (Fin n)}
  (hsym : ∀ (l u : Fin n → ℝ) (hlu : ∀ i, l i ≤ u i), (intHess l u hlu).IsSymmetric)

/-- `inthopA2Iterates` forms a valid `IsInthopTrajectory` whenever `chooseGTilde` is positive
throughout an invariant set `S` containing all iterates. -/
theorem isInthopTrajectory_inthopA2Iterates_on {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f)
    (hEnc : ∀ (l u : Fin n → ℝ) (hlu : ∀ i, l i ≤ u i),
      IsIntervalHessianOn (intHess l u hlu) f l u)
    {c₁ θ₀ η ν : ℝ} (hc₁ : 0 < c₁) {chooseGTilde : EuclideanSpace ℝ (Fin n) → ℝ}
    (hθ₀ : 0 < θ₀) (hη0 : 0 < η) (hη1 : η < 1) (hν0 : 0 < ν) (hν1 : ν < 1)
    (δ₀ δMin δMax : ℝ) (hδMin : 0 ≤ δMin) (hδ₀_lo : δMin ≤ δ₀) (hδ₀_hi : δ₀ ≤ δMax)
    (x₀ : EuclideanSpace ℝ (Fin n)) {S : Set (EuclideanSpace ℝ (Fin n))}
    (hxS : ∀ k,
      (inthopA2Iterates m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ δMin δMax hδMin hδ₀_lo hδ₀_hi
        x₀ k).x ∈ S)
    (hchoose_pos : ∀ x ∈ S, 0 < chooseGTilde x) :
    let seq := inthopA2Iterates m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ δMin δMax hδMin
      hδ₀_lo hδ₀_hi x₀
    IsInthopTrajectory f c₁ θ₀ η ν (fun k ↦ (seq k).x) (fun k ↦ (seq k).center)
      (fun k ↦ (seq k).gTilde) (fun k ↦ (seq k).α) (inthopStepSeq f c₁ θ₀ η ν seq) :=
  isInthopTrajectory_inthopIteratesAux m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ _ _ _ x₀
    hf hEnc hc₁ (fun k ↦ by
      obtain ⟨j, _, hj⟩ := inthopIteratesAux_center_mem_prefix m intHess hsym f c₁ chooseGTilde
        θ₀ η ν δ₀ _ _ _ x₀ k
      exact hj ▸ hchoose_pos _ (hxS j))
    hθ₀ hη0 hη1 hν0 hν1

/-- `inthopA2Iterates` forms a valid `IsInthopTrajectory` whenever `chooseGTilde` is globally
positive. -/
theorem isInthopTrajectory_inthopA2Iterates {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f)
    (hEnc : ∀ (l u : Fin n → ℝ) (hlu : ∀ i, l i ≤ u i),
      IsIntervalHessianOn (intHess l u hlu) f l u)
    {c₁ θ₀ η ν : ℝ} (hc₁ : 0 < c₁)
    {chooseGTilde : EuclideanSpace ℝ (Fin n) → ℝ} (hchoose_pos : ∀ x, 0 < chooseGTilde x)
    (hθ₀ : 0 < θ₀) (hη0 : 0 < η) (hη1 : η < 1) (hν0 : 0 < ν) (hν1 : ν < 1)
    (δ₀ δMin δMax : ℝ) (hδMin : 0 ≤ δMin) (hδ₀_lo : δMin ≤ δ₀) (hδ₀_hi : δ₀ ≤ δMax)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    let seq := inthopA2Iterates m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ δMin δMax hδMin
      hδ₀_lo hδ₀_hi x₀
    IsInthopTrajectory f c₁ θ₀ η ν (fun k ↦ (seq k).x) (fun k ↦ (seq k).center)
      (fun k ↦ (seq k).gTilde) (fun k ↦ (seq k).α) (inthopStepSeq f c₁ θ₀ η ν seq) :=
  isInthopTrajectory_inthopA2Iterates_on m hsym hf hEnc hc₁ hθ₀ hη0 hη1 hν0 hν1 δ₀ δMin δMax
    hδMin hδ₀_lo hδ₀_hi x₀ (fun _ ↦ Set.mem_univ _) (fun x _ ↦ hchoose_pos x)

/-- Compact-set boundedness of `(inthopA2Iterates ... k).α` when `intHess` is bounded on compact
boxes and all iterates lie in a compact set `S`. -/
theorem exists_alpha_bound_inthopA2Iterates (hBdd : IsBoundedOnCompactBoxes intHess)
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c₁ : ℝ) (chooseGTilde : EuclideanSpace ℝ (Fin n) → ℝ) (θ₀ η ν δ₀ δMin δMax : ℝ)
    (hδMin : 0 ≤ δMin) (hδ₀_lo : δMin ≤ δ₀) (hδ₀_hi : δ₀ ≤ δMax)
    (x₀ : EuclideanSpace ℝ (Fin n)) {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsCompact S)
    (hxS : ∀ k,
      (inthopA2Iterates m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ δMin δMax hδMin hδ₀_lo hδ₀_hi
        x₀ k).x ∈ S) :
    ∃ αMax ≥ 0, ∀ k,
      (inthopA2Iterates m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ δMin δMax hδMin hδ₀_lo hδ₀_hi
        x₀ k).α ≤ αMax :=
  exists_alpha_bound_inthopIteratesAux m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ _ _ _ x₀
    hBdd hS hxS fun k ↦
    (inthopA2Iterates_δ_mem_Icc m intHess hsym f c₁ chooseGTilde θ₀ η ν δ₀ δMin δMax hδMin
      hδ₀_lo hδ₀_hi x₀ k).2

end A2Traj

end ConcreteAlgorithms

/-! ### 4. Benchmark Solved-Problem Fraction -/

section BenchmarkFraction

/-- Proportion `|{s ∈ S : metric s ≤ ofReal ζ}| / |S|` of benchmark problems solved within a
computational threshold `ζ`, where unsolved instances carry `metric s = ⊤`. -/
@[nolint defsWithUnderscore]
def solvedProblemFraction {S : Type*} [Fintype S] (metric : S → ENNReal) (ζ : ℝ) : ℝ := by
  classical
  exact ((Finset.univ.filter fun s ↦ metric s ≤ ENNReal.ofReal ζ).card : ℝ) /
    (Fintype.card S : ℝ)

/-- Definitional expansion of `solvedProblemFraction`. -/
theorem solvedProblemFraction_def {S : Type*} [Fintype S] (metric : S → ENNReal) (ζ : ℝ) :
    solvedProblemFraction metric ζ = (by
      classical
      exact ((Finset.univ.filter fun s ↦ metric s ≤ ENNReal.ofReal ζ).card : ℝ) /
        (Fintype.card S : ℝ)) := by rfl

/-- Nonnegativity `0 ≤ solvedProblemFraction metric ζ`. -/
theorem solvedProblemFraction_nonneg {S : Type*} [Fintype S] (metric : S → ENNReal) (ζ : ℝ) :
    0 ≤ solvedProblemFraction metric ζ := by
  classical
  rw [solvedProblemFraction_def]
  positivity

/-- Upper bound `solvedProblemFraction metric ζ ≤ 1`. -/
theorem solvedProblemFraction_le_one {S : Type*} [Fintype S] [Nonempty S]
    (metric : S → ENNReal) (ζ : ℝ) :
    solvedProblemFraction metric ζ ≤ 1 := by
  classical
  rw [solvedProblemFraction_def, div_le_one (Nat.cast_pos.mpr Fintype.card_pos)]
  exact_mod_cast Finset.card_filter_le (Finset.univ : Finset S) _

/-- Monotonicity of `solvedProblemFraction metric` with respect to the threshold `ζ`. -/
theorem solvedProblemFraction_mono {S : Type*} [Fintype S]
    (metric : S → ENNReal) {ζ₁ ζ₂ : ℝ} (hζ : ζ₁ ≤ ζ₂) :
    solvedProblemFraction metric ζ₁ ≤ solvedProblemFraction metric ζ₂ := by
  classical
  rw [solvedProblemFraction_def, solvedProblemFraction_def]
  have hsub : (Finset.univ.filter fun s ↦ metric s ≤ ENNReal.ofReal ζ₁) ⊆
      Finset.univ.filter fun s ↦ metric s ≤ ENNReal.ofReal ζ₂ := by
    intro s hs; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    exact hs.trans (ENNReal.ofReal_le_ofReal hζ)
  exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (Nat.cast_nonneg _)

/-- If every problem is unsolved (`metric s = ⊤`), `solvedProblemFraction metric ζ = 0` at every
finite budget `ζ`. -/
theorem solvedProblemFraction_eq_zero_of_forall_top {S : Type*} [Fintype S]
    {metric : S → ENNReal} (htop : ∀ s, metric s = ⊤) (ζ : ℝ) :
    solvedProblemFraction metric ζ = 0 := by
  classical
  rw [solvedProblemFraction_def]
  have hemp : (Finset.univ.filter fun s : S ↦ metric s ≤ ENNReal.ofReal ζ) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro s _; rw [htop s, top_le_iff]; exact ENNReal.ofReal_ne_top
  rw [hemp]; simp

/-- `solvedProblemFraction metric ζ = 1` if and only if every problem `s : S` satisfies
`metric s ≤ ENNReal.ofReal ζ`. -/
theorem solvedProblemFraction_eq_one_iff {S : Type*} [Fintype S] [Nonempty S]
    (metric : S → ENNReal) (ζ : ℝ) :
    solvedProblemFraction metric ζ = 1 ↔ ∀ s, metric s ≤ ENNReal.ofReal ζ := by
  classical
  rw [solvedProblemFraction_def]
  have hpos : (0 : ℝ) < (Fintype.card S : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_eq_one_iff_eq hpos.ne', Nat.cast_inj, ← Finset.card_univ, Finset.card_filter_eq_iff]
  simp

end BenchmarkFraction

end

end Papers.arxiv_2510_22342
