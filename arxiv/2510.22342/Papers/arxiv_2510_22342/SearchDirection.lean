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

public import PaperLib.Optimization.NonlinearProgramming.AlphaBB.Convexity
public import PaperLib.Optimization.NonlinearProgramming.AlphaBB.RegularizedNewton

import PaperLib.Optimization.FirstOrder.QuasiNewton
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import TauCeti.Analysis.Calculus.Gradient

/-!
# Interval-Hessian Quadratic Models, Search Direction Descent, and Approximation Bounds

Formalization of the unconstrained problem setup, interval vector width, classical Newton versus
interval-Hessian quadratic models and search directions, regularized `αBB` Hessian positive
definiteness, function/gradient/Hessian approximation bounds on Euclidean hyperboxes, genuine
counterexamples to unguarded source inequalities, and the univariate nonconvex quartic comparison
example, verified under standard Lean axioms.

## Main declarations

* **Interval vector width**: `Papers.arxiv_2510_22342.boxMaxWidth`, `boxMaxWidth_def`,
  `boxMaxWidth_le_iff`, `le_boxMaxWidth`, `boxMaxWidth_nonneg`, `boxMaxWidth_eq_of_uniform`,
  `diam_closedBox_eq_of_uniform`.
* **Quadratic models and search directions**: `Papers.arxiv_2510_22342.newtonQuadModel`,
  `newtonDirection`, `inthopQuadModel`, `inthopDirection`, `inthopQuadModel_sub_inthopDirection`,
  `inthopQuadModel_inthopDirection_lt`, `inner_gradient_inthopDirection_lt_zero`.
* **Underestimator & regularized Hessian API**: `Papers.arxiv_2510_22342.inthopRegHessian`,
  `posDef_inthopRegHessian`, `posDef_inthopRegHessian_of_minEigenvalue`,
  `inner_gradient_inthopDirection_inthopRegHessian_lt_zero`,
  `norm_inthopDirection_inthopRegHessian_le`, `hessianMatrix_alphaBBUnderestimator_two_smul`,
  `hessianMatrix_alphaBBUniform_of_contDiff`, `maranas_floudas_alpha_iff`.
* **Approximation bounds**: `Papers.arxiv_2510_22342.alphaBBUniform_approx_bounds_centered`,
  `alphaBBUniform_approx_bounds_centered_sqrt`, `alphaBBUniform_approx_bounds_centered_sInf`,
  `alphaBBUniform_approx_bounds_of_mem`, `inthopRegHessian_sub_hessianMatrix_le_centered`,
  `inthopRegHessian_sub_hessianMatrix_le_centered_sqrt`,
  `inthopRegHessian_sub_hessianMatrix_le_of_mem`.
* **Counterexamples & quartic witness**:
  `Papers.arxiv_2510_22342.counterexample_boundlx_missing_two`,
  `counterexample_boundhx_missing_two`, `counterexample_theo1_uncentered`, `quarticExample`,
  `contDiff_quarticExample`, `not_convexOn_quarticExample`,
  `inner_gradient_newtonDirection_quarticExample_zero`,
  `quarticExample_strict_ascent_along_newton`, `convexOn_alphaBBUniform_quarticExample`,
  `posDef_and_descent_quarticExample`.

## Source correspondence

Anchored to `Version1.tex` (`arXiv:2510.22342v4`):
- `Eq. (1.1)` (`L100–131`): unconstrained `C²` optimization setup
  (`gradient_eq_zero_of_isLocalMin`).
- `L132–136`: interval vector maximum coordinate width (`boxMaxWidth`).
- `Section 3.1` (`L199–242`): classical Newton model and step
  (`newtonQuadModel`, `newtonDirection`), modified quadratic model `Eq. (3.3)`
  (`inthopQuadModel`), modified search direction `Eq. (3.4)`
  (`inthopDirection`), underestimator `Eq. (3.5)`, diagonal shift
  `Eq. (3.6)`, uniform shift `Eq. (3.7)`, and Maranas–Floudas threshold
  `Eq. (3.8)`.
- `Theorem 1`,
  `Eq. (3.14)` (`L244–264`, `Appendix A` `L1368–1431`): centered and uncentered
  approximation bounds (`alphaBBUniform_approx_bounds_centered`,
  `alphaBBUniform_approx_bounds_of_mem`).
- `L267` and `Remark 1` / `Eq. (3.15)` (`L271–276`): regularized Hessian `inthopRegHessian` and
  spectral deviation bounds (`inthopRegHessian_sub_hessianMatrix_le_centered`,
  `inthopRegHessian_sub_hessianMatrix_le_of_mem`).
- `Figure 1` (`L278–289`): univariate nonconvex quartic comparison
  (`quarticExample`).

## Formalization Notes

1. **Missing factor of `2` in `Eq. (3.14)` and `Eq. (3.15)` (`arXiv:2510.22342v4`,
   `L259`, `L274`, `L1425`)**: From `Eq. (3.7)` (`∇²L(x) = ∇²f(x) + 2αI`), the
   Hessian difference equals `∇²f(x_t) - ∇²f(x_k) + 2αI` rather than `+ αI`, so `2α ≤ |λ_min|`
   replaces `|λ_min| / 2`. Moreover, under the `ℓ₂` spectral operator norm, `‖I‖ = 1` (for
   `n ≥ 1`), giving `+ |λ_min|` (and hence `≤ ... + |λ_min| * √n` for `n ≥ 1`). Counterexamples
   on `Fin 1` at the box midpoint are proved in `counterexample_boundlx_missing_two` and
   `counterexample_boundhx_missing_two`.
2. **Implicit midpoint hypothesis on `x_t` in `Theorem 1` (`L245` vs `L1404`)**: The
   statement writes `x_t, x_k ∈ [x^L, x^U]`, while the proof uses `‖x_t - x_k‖ ≤ √n δ / 2`, which
   holds when `x_t` is the box midpoint (as produced by the symmetric interval generation scheme)
   and becomes `‖x_t - x_k‖ ≤ √n δ` for arbitrary `x_t, x_k ∈ [x^L, x^U]`. Both forms are proved,
   and `counterexample_theo1_uncentered` refutes the factor `1 / 2` for uncentered `x_t`.
-/

public section

open Filter InnerProductSpace Matrix Set Topology
open scoped ContDiff Matrix.Norms.L2Operator RealInnerProductSpace

namespace Papers.arxiv_2510_22342

/-! ### 1. Unconstrained Problem Stationarity and Interval Vector Width -/

section WidthAndStationarity

variable {n : ℕ}

/-- First-order stationarity at any unconstrained local minimizer of a differentiable objective on
`EuclideanSpace ℝ (Fin n)`. -/
theorem gradient_eq_zero_of_isLocalMin {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hmin : IsLocalMin f x) (hf : DifferentiableAt ℝ f x) :
    gradient f x = 0 := by
  have hg : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (gradient f x) = 0 := by
    rw [← (hasGradientAt_iff_hasFDerivAt.mp hf.hasGradientAt).fderiv,
      IsLocalMin.fderiv_eq_zero hmin]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).map_eq_zero_iff.mp hg

/-- Maximum coordinate width `max_i (u i - l i)` of a nonempty interval vector `[l, u]`. -/
@[nolint defsWithUnderscore]
def boxMaxWidth [NeZero n] (l u : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ u i - l i)

/-- Definitional formula for `boxMaxWidth`. -/
theorem boxMaxWidth_def [NeZero n] (l u : Fin n → ℝ) :
    boxMaxWidth l u = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ u i - l i) := by rfl

/-- Upper-bound characterization of `boxMaxWidth`. -/
@[simp, grind =]
theorem boxMaxWidth_le_iff [NeZero n] {l u : Fin n → ℝ} {c : ℝ} :
    boxMaxWidth l u ≤ c ↔ ∀ i, u i - l i ≤ c := by
  simp [boxMaxWidth_def]

/-- Every coordinate width `u i - l i` is bounded above by `boxMaxWidth l u`. -/
theorem le_boxMaxWidth [NeZero n] (l u : Fin n → ℝ) (i : Fin n) :
    u i - l i ≤ boxMaxWidth l u :=
  Finset.le_sup' (fun j ↦ u j - l j) (Finset.mem_univ i)

/-- Nonnegativity of `boxMaxWidth l u` whenever `∀ i, l i ≤ u i`. -/
theorem boxMaxWidth_nonneg [NeZero n] {l u : Fin n → ℝ} (hlu : ∀ i, l i ≤ u i) :
    0 ≤ boxMaxWidth l u :=
  (sub_nonneg.mpr (hlu 0)).trans (le_boxMaxWidth l u 0)

/-- When every coordinate interval `[l i, u i]` has uniform width `δ`, `boxMaxWidth l u = δ`. -/
theorem boxMaxWidth_eq_of_uniform [NeZero n] {l u : Fin n → ℝ} {δ : ℝ}
    (hu : ∀ i, u i - l i = δ) : boxMaxWidth l u = δ :=
  le_antisymm (boxMaxWidth_le_iff.mpr fun i ↦ (hu i).le)
    ((hu 0).symm.trans_le (le_boxMaxWidth l u 0))

/-- Exact Euclidean diameter `√n * δ` of a closed hyperbox of uniform coordinate width `δ ≥ 0`. -/
theorem diam_closedBox_eq_of_uniform {l u : Fin n → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hu : ∀ i, u i - l i = δ) :
    Metric.diam (Optimization.closedBox l u) = Real.sqrt n * δ := by
  have hlu : ∀ i, l i ≤ u i := fun i ↦ by linarith [hu i]
  rw [Optimization.diam_closedBox_eq_sqrt hlu]
  have hsum : ∑ _i : Fin n, δ ^ 2 = (n : ℝ) * δ ^ 2 := by simp
  simp_rw [hu]
  rw [hsum, Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq hδ]

end WidthAndStationarity

/-! ### 2. Classical Newton and Modified Interval-Hessian Quadratic Models & Directions -/

section ModelsAndDirections

variable {n : ℕ}

/-- Second-order Taylor quadratic model of `f` around `x` in step `p`. -/
@[nolint defsWithUnderscore]
noncomputable def newtonQuadModel (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x p : EuclideanSpace ℝ (Fin n)) : ℝ :=
  f x + ⟪gradient f x, p⟫_ℝ +
    (1 / 2 : ℝ) * (p.ofLp ⬝ᵥ (Optimization.hessianMatrix f x *ᵥ p.ofLp))

/-- Unapplied definitional equation for `newtonQuadModel`. -/
theorem newtonQuadModel_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    newtonQuadModel f x = fun p ↦
      f x + ⟪gradient f x, p⟫_ℝ +
        (1 / 2 : ℝ) * (p.ofLp ⬝ᵥ (Optimization.hessianMatrix f x *ᵥ p.ofLp)) := by rfl

/-- Evaluation formula for `newtonQuadModel`. -/
@[simp, grind =]
theorem newtonQuadModel_apply (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x p : EuclideanSpace ℝ (Fin n)) :
    newtonQuadModel f x p =
      f x + ⟪gradient f x, p⟫_ℝ +
        (1 / 2 : ℝ) * (p.ofLp ⬝ᵥ (Optimization.hessianMatrix f x *ᵥ p.ofLp)) := by rfl

/-- At zero step `p = 0`, `newtonQuadModel f x 0 = f x`. -/
theorem newtonQuadModel_zero (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    newtonQuadModel f x 0 = f x := by
  simp

/-- Classical Newton search direction `-(∇²f(x))⁻¹ ∇f(x)`. -/
@[nolint defsWithUnderscore]
noncomputable def newtonDirection (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (-((Optimization.hessianMatrix f x)⁻¹ *ᵥ (gradient f x).ofLp))

/-- Definitional formula for `newtonDirection`. -/
theorem newtonDirection_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    newtonDirection f x =
      WithLp.toLp 2 (-((Optimization.hessianMatrix f x)⁻¹ *ᵥ (gradient f x).ofLp)) := by rfl

/-- Coordinate-tuple representation of `newtonDirection`. -/
@[simp, grind =]
theorem newtonDirection_ofLp (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (newtonDirection f x).ofLp =
      -((Optimization.hessianMatrix f x)⁻¹ *ᵥ (gradient f x).ofLp) := by rfl

/-- Modified quadratic model around `x` using an approximate Hessian matrix `H`. -/
@[nolint defsWithUnderscore]
noncomputable def inthopQuadModel (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (H : Matrix (Fin n) (Fin n) ℝ)
    (p : EuclideanSpace ℝ (Fin n)) : ℝ :=
  f x + ⟪gradient f x, p⟫_ℝ + (1 / 2 : ℝ) * (p.ofLp ⬝ᵥ (H *ᵥ p.ofLp))

/-- Unapplied definitional equation for `inthopQuadModel`. -/
theorem inthopQuadModel_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (H : Matrix (Fin n) (Fin n) ℝ) :
    inthopQuadModel f x H = fun p ↦
      f x + ⟪gradient f x, p⟫_ℝ + (1 / 2 : ℝ) * (p.ofLp ⬝ᵥ (H *ᵥ p.ofLp)) := by rfl

/-- Evaluation formula for `inthopQuadModel`. -/
@[simp, grind =]
theorem inthopQuadModel_apply (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (H : Matrix (Fin n) (Fin n) ℝ)
    (p : EuclideanSpace ℝ (Fin n)) :
    inthopQuadModel f x H p =
      f x + ⟪gradient f x, p⟫_ℝ + (1 / 2 : ℝ) * (p.ofLp ⬝ᵥ (H *ᵥ p.ofLp)) := by rfl

/-- At zero step `p = 0`, `inthopQuadModel f x H 0 = f x`. -/
theorem inthopQuadModel_zero (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (H : Matrix (Fin n) (Fin n) ℝ) :
    inthopQuadModel f x H 0 = f x := by
  simp

/-- Specializing `inthopQuadModel` to `Optimization.hessianMatrix f x` recovers
`newtonQuadModel`. -/
theorem inthopQuadModel_hessianMatrix (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    inthopQuadModel f x (Optimization.hessianMatrix f x) = newtonQuadModel f x := by rfl

/-- Modified interval-Hessian search direction `-H⁻¹ ∇f(x)`. -/
@[nolint defsWithUnderscore]
noncomputable def inthopDirection (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (H : Matrix (Fin n) (Fin n) ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (-(H⁻¹ *ᵥ (gradient f x).ofLp))

/-- Definitional formula for `inthopDirection`. -/
theorem inthopDirection_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (H : Matrix (Fin n) (Fin n) ℝ) :
    inthopDirection f x H = WithLp.toLp 2 (-(H⁻¹ *ᵥ (gradient f x).ofLp)) := by rfl

/-- Coordinate-tuple representation of `inthopDirection`. -/
@[simp, grind =]
theorem inthopDirection_ofLp (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (H : Matrix (Fin n) (Fin n) ℝ) :
    (inthopDirection f x H).ofLp = -(H⁻¹ *ᵥ (gradient f x).ofLp) := by rfl

/-- Specializing `inthopDirection` to `Optimization.hessianMatrix f x` recovers
`newtonDirection`. -/
theorem inthopDirection_hessianMatrix (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    inthopDirection f x (Optimization.hessianMatrix f x) = newtonDirection f x := by rfl

private lemma euclidean_inner_eq_dotProduct (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, v⟫_ℝ = u.ofLp ⬝ᵥ v.ofLp := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Exact Newton linear system `H *ᵥ (inthopDirection f x H).ofLp = -(gradient f x).ofLp` when `H`
has invertible determinant. -/
theorem mulVec_inthopDirection {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {H : Matrix (Fin n) (Fin n) ℝ} (hdet : IsUnit H.det) :
    H *ᵥ (inthopDirection f x H).ofLp = -(gradient f x).ofLp := by
  rw [inthopDirection_ofLp, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv H hdet, Matrix.one_mulVec]

/-- Completing-the-square identity for `inthopQuadModel` around `inthopDirection` when `H` is
symmetric with invertible determinant. -/
theorem inthopQuadModel_sub_inthopDirection {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {H : Matrix (Fin n) (Fin n) ℝ} (hSymm : H.IsSymm)
    (hdet : IsUnit H.det) (p : EuclideanSpace ℝ (Fin n)) :
    inthopQuadModel f x H p - inthopQuadModel f x H (inthopDirection f x H) =
      (1 / 2 : ℝ) *
        ((p - inthopDirection f x H).ofLp ⬝ᵥ (H *ᵥ (p - inthopDirection f x H).ofLp)) := by
  set pStar := inthopDirection f x H
  set d : Fin n → ℝ := p.ofLp - pStar.ofLp
  have hp : p.ofLp = pStar.ofLp + d := (add_sub_cancel pStar.ofLp p.ofLp).symm
  have hHp : H *ᵥ pStar.ofLp = -(gradient f x).ofLp := mulVec_inthopDirection hdet
  have hcross : pStar.ofLp ⬝ᵥ (H *ᵥ d) = d ⬝ᵥ (H *ᵥ pStar.ofLp) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hSymm.eq, dotProduct_comm]
  rw [inthopQuadModel_apply, inthopQuadModel_apply, euclidean_inner_eq_dotProduct,
    euclidean_inner_eq_dotProduct]
  change (f x + (gradient f x).ofLp ⬝ᵥ p.ofLp + (1 / 2 : ℝ) * (p.ofLp ⬝ᵥ (H *ᵥ p.ofLp))) -
      (f x + (gradient f x).ofLp ⬝ᵥ pStar.ofLp +
        (1 / 2 : ℝ) * (pStar.ofLp ⬝ᵥ (H *ᵥ pStar.ofLp))) =
    (1 / 2 : ℝ) * (d ⬝ᵥ (H *ᵥ d))
  rw [hp, dotProduct_add, Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct,
    hcross, hHp, dotProduct_comm (gradient f x).ofLp d]
  simp only [dotProduct_neg]
  ring

/-- When `H` is positive definite, `inthopDirection f x H` is the strict unique global minimizer
of `inthopQuadModel f x H`. -/
theorem inthopQuadModel_inthopDirection_lt {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef)
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ≠ inthopDirection f x H) :
    inthopQuadModel f x H (inthopDirection f x H) < inthopQuadModel f x H p := by
  have hne : (p - inthopDirection f x H).ofLp ≠ 0 := by
    intro h0
    apply hp
    exact sub_eq_zero.mp (WithLp.ofLp_injective 2 h0)
  have hpos : 0 < (p - inthopDirection f x H).ofLp ⬝ᵥ
      (H *ᵥ (p - inthopDirection f x H).ofLp) := by
    simpa [star_trivial] using hH.dotProduct_mulVec_pos hne
  have hid := inthopQuadModel_sub_inthopDirection (f := f) (x := x) hH.isHermitian.isSymm
    (isUnit_iff_ne_zero.mpr hH.det_pos.ne') p
  linarith

/-- Global optimality of `inthopDirection f x H` for `inthopQuadModel f x H` when `H.PosDef`. -/
theorem inthopQuadModel_inthopDirection_le {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef)
    (p : EuclideanSpace ℝ (Fin n)) :
    inthopQuadModel f x H (inthopDirection f x H) ≤ inthopQuadModel f x H p := by
  by_cases hp : p = inthopDirection f x H
  · rw [hp]
  · exact (inthopQuadModel_inthopDirection_lt hH hp).le

/-- Strict descent of `inthopDirection f x H` whenever `H.PosDef` and `gradient f x ≠ 0`. -/
theorem inner_gradient_inthopDirection_lt_zero {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef)
    (hg : gradient f x ≠ 0) :
    ⟪gradient f x, inthopDirection f x H⟫_ℝ < 0 := by
  have hg_ofLp : (gradient f x).ofLp ≠ 0 := fun h0 ↦ hg (WithLp.ofLp_injective 2 h0)
  rw [euclidean_inner_eq_dotProduct, inthopDirection_ofLp]
  exact Optimization.dotProduct_neg_inv_mulVec_lt_zero hH hg_ofLp

/-! ### 3. Underestimator Identities and Regularized Interval-Hessian Matrix -/

private lemma contDiffAt_two_diff {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f x) :
    (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) ∧ DifferentiableAt ℝ (gradient f) x :=
  ⟨((hf.of_le one_le_two).eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt one_ne_zero,
    (hf.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero⟩

/-- Underestimator inequality `L(x) ≤ f(x)` across `Optimization.closedBox l u` for nonnegative
coordinatewise curvature shifts. -/
theorem alphaBBUnderestimator_le_on_closedBox {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {l u α : Fin n → ℝ} (hα : ∀ i, 0 ≤ α i) :
    ∀ x ∈ Optimization.closedBox l u, Optimization.alphaBBUnderestimator f l u α x ≤ f x :=
  fun _ hx ↦ Optimization.alphaBBUnderestimator_le hα hx

/-- Coordinatewise `αBB` Hessian shift `∇²L(x) = ∇²f(x) + 2 • diagonal α` for `C²` objectives. -/
theorem hessianMatrix_alphaBBUnderestimator_two_smul {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (l u α : Fin n → ℝ) (hf : ContDiff ℝ 2 f) (x : EuclideanSpace ℝ (Fin n)) :
    Optimization.hessianMatrix (Optimization.alphaBBUnderestimator f l u α) x =
      Optimization.hessianMatrix f x + (2 : ℝ) • Matrix.diagonal α := by
  have hd := contDiffAt_two_diff (hf.contDiffAt (x := x))
  rw [Optimization.hessianMatrix_alphaBBUnderestimator l u α hd.1 hd.2]
  congr 1
  ext i j
  simp [Matrix.diagonal_apply]

/-- Uniform `αBB` Hessian shift `∇²L(x) = ∇²f(x) + (2 * α) • 1` for `C²` objectives. -/
theorem hessianMatrix_alphaBBUniform_of_contDiff {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (l u : Fin n → ℝ) (α : ℝ) (hf : ContDiff ℝ 2 f) (x : EuclideanSpace ℝ (Fin n)) :
    Optimization.hessianMatrix (Optimization.alphaBBUniform f l u α) x =
      Optimization.hessianMatrix f x + (2 * α) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rw [Optimization.alphaBBUniform_def,
    hessianMatrix_alphaBBUnderestimator_two_smul l u (fun _ ↦ α) hf x]
  congr 1
  ext i j
  simp [Matrix.diagonal_apply, Matrix.one_apply]

/-- Maranas–Floudas convex underestimator threshold characterization for `C²` objectives on strict
hyperboxes in positive dimension. -/
theorem maranas_floudas_alpha_iff [NeZero n] {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {l u : Fin n → ℝ} {α : ℝ} (hlu : ∀ i, l i < u i) (hf : ContDiff ℝ 2 f) :
    (0 ≤ α ∧ ConvexOn ℝ (Optimization.closedBox l u) (Optimization.alphaBBUniform f l u α)) ↔
      max 0
        (-(sInf ((fun x ↦ Matrix.minEigenvalue (Optimization.hessianMatrix f x)) ''
          Optimization.closedBox l u)) / 2) ≤ α :=
  Optimization.nonneg_and_convexOn_alphaBBUniform_iff_sInf hlu fun _ _ ↦ hf.contDiffAt

/-- Regularized `αBB` Hessian `∇²H(x) = ∇²f(x) + (2α + c₁ g̃) I` at reference point `x`. -/
@[nolint defsWithUnderscore]
noncomputable def inthopRegHessian (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (α c₁ gTilde : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Optimization.alphaBBRegHessian (Optimization.hessianMatrix f x) α (c₁ * gTilde)

/-- Definitional identification of `inthopRegHessian` via `Optimization.alphaBBRegHessian`. -/
theorem inthopRegHessian_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (α c₁ gTilde : ℝ) :
    inthopRegHessian f x α c₁ gTilde =
      Optimization.alphaBBRegHessian (Optimization.hessianMatrix f x) α (c₁ * gTilde) := by rfl

/-- Entrywise evaluation of `inthopRegHessian`. -/
@[simp, grind =]
theorem inthopRegHessian_apply (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (α c₁ gTilde : ℝ) (i j : Fin n) :
    inthopRegHessian f x α c₁ gTilde i j =
      Optimization.hessianMatrix f x i j + if i = j then 2 * α + c₁ * gTilde else 0 := by
  rw [inthopRegHessian_def, Optimization.alphaBBRegHessian_apply]

/-- Matrix-sum formula `inthopRegHessian f x α c₁ gTilde = ∇²f(x) + (2α + c₁ g̃) • 1`. -/
theorem inthopRegHessian_eq_add_smul_one (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (α c₁ gTilde : ℝ) :
    inthopRegHessian f x α c₁ gTilde =
      Optimization.hessianMatrix f x +
        (2 * α + c₁ * gTilde) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rw [inthopRegHessian_def, Optimization.alphaBBRegHessian_def]

/-- Relation `∇²H(x) = ∇²L(x) + (c₁ * gTilde) • 1` for `C²` objectives. -/
theorem inthopRegHessian_eq_hessian_alphaBBUniform_add {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (l u : Fin n → ℝ) (hf : ContDiff ℝ 2 f) (x : EuclideanSpace ℝ (Fin n))
    (α c₁ gTilde : ℝ) :
    inthopRegHessian f x α c₁ gTilde =
      Optimization.hessianMatrix (Optimization.alphaBBUniform f l u α) x +
        (c₁ * gTilde) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rw [inthopRegHessian_eq_add_smul_one, hessianMatrix_alphaBBUniform_of_contDiff l u α hf x,
    add_smul, add_assoc]

/-- Positive definiteness of `inthopRegHessian f x α c₁ gTilde` when `∇²f(x) + 2α I` is positive
semidefinite and `c₁, gTilde > 0`. -/
theorem posDef_inthopRegHessian {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {α c₁ gTilde : ℝ}
    (hpsd : (Optimization.hessianMatrix f x +
      (2 * α) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef)
    (hc₁ : 0 < c₁) (hgT : 0 < gTilde) :
    (inthopRegHessian f x α c₁ gTilde).PosDef :=
  Optimization.posDef_alphaBBRegHessian hpsd (mul_pos hc₁ hgT)

/-- Eigenvalue criterion for positive definiteness of `inthopRegHessian` at a `C²` point in
positive dimension. -/
theorem posDef_inthopRegHessian_of_minEigenvalue [NeZero n] {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {α c₁ gTilde : ℝ} (hf : ContDiffAt ℝ 2 f x)
    (hα : -Matrix.minEigenvalue (Optimization.hessianMatrix f x) / 2 ≤ α)
    (hc₁ : 0 < c₁) (hgT : 0 < gTilde) :
    (inthopRegHessian f x α c₁ gTilde).PosDef := by
  have hH := Optimization.isHermitian_hessianMatrix hf
  rw [Matrix.minEigenvalue_eq_isHermitian_minEigenvalue hH] at hα
  exact Optimization.posDef_alphaBBRegHessian_of_minEigenvalue hH hα (mul_pos hc₁ hgT)

/-- Strict descent of `inthopDirection f xk (inthopRegHessian f xt α c₁ gTilde)` whenever
`∇²f(xt) + 2α I` is positive semidefinite, `c₁, gTilde > 0`, and `gradient f xk ≠ 0`. -/
theorem inner_gradient_inthopDirection_inthopRegHessian_lt_zero
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {xk xt : EuclideanSpace ℝ (Fin n)} {α c₁ gTilde : ℝ}
    (hpsd : (Optimization.hessianMatrix f xt +
      (2 * α) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef)
    (hc₁ : 0 < c₁) (hgT : 0 < gTilde) (hg : gradient f xk ≠ 0) :
    ⟪gradient f xk, inthopDirection f xk (inthopRegHessian f xt α c₁ gTilde)⟫_ℝ < 0 :=
  inner_gradient_inthopDirection_lt_zero (posDef_inthopRegHessian hpsd hc₁ hgT) hg

/-- Step-norm bound `‖inthopDirection f xk (inthopRegHessian f xt α c₁ gTilde)‖ ≤
‖gradient f xk‖ / (c₁ * gTilde)` in positive dimension. -/
theorem norm_inthopDirection_inthopRegHessian_le [NeZero n] {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (xk : EuclideanSpace ℝ (Fin n)) {xt : EuclideanSpace ℝ (Fin n)} {α c₁ gTilde : ℝ}
    (hpsd : (Optimization.hessianMatrix f xt +
      (2 * α) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef)
    (hc₁ : 0 < c₁) (hgT : 0 < gTilde) :
    ‖inthopDirection f xk (inthopRegHessian f xt α c₁ gTilde)‖ ≤
      ‖gradient f xk‖ / (c₁ * gTilde) := by
  rw [inthopDirection_def, inthopRegHessian_def]
  exact Optimization.norm_alphaBBRegHessian_neg_inv_mulVec_le hpsd (mul_pos hc₁ hgT)
    (gradient f xk).ofLp

end ModelsAndDirections

/-! ### 4. Underestimator and Regularized Hessian Approximation Bounds -/

section ApproximationBounds

variable {n : ℕ}

private lemma l2_opNorm_smul_one_le (c : ℝ) :
    ‖c • (1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ |c| := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  have hid : Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (c • (1 : Matrix (Fin n) (Fin n) ℝ)) =
      c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
    ext v i
    simp
  rw [hid, norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg c) ContinuousLinearMap.norm_id_le

private lemma l2_opNorm_smul_one_eq [NeZero n] (c : ℝ) :
    ‖c • (1 : Matrix (Fin n) (Fin n) ℝ)‖ = |c| := by
  refine le_antisymm (l2_opNorm_smul_one_le c) ?_
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have happ : Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
      (c • (1 : Matrix (Fin n) (Fin n) ℝ)) e₀ = c • e₀ := by
    ext i; simp [e₀]
  have hle := (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
    (c • (1 : Matrix (Fin n) (Fin n) ℝ))).le_opNorm e₀
  rw [happ, norm_smul, Real.norm_eq_abs, he₀, mul_one, mul_one] at hle
  exact hle

private lemma one_le_sqrt_nat [NeZero n] : (1 : ℝ) ≤ Real.sqrt n := by
  have hn : (1 : ℕ) ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have hcast : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  simpa using Real.sqrt_le_sqrt hcast

private lemma alphaBB_func_penalty_bound {f : EuclideanSpace ℝ (Fin n) → ℝ} {l u : Fin n → ℝ}
    {δ α lamMin : ℝ} (hδ : 0 ≤ δ) (hu : ∀ i, u i - l i = δ) (hα0 : 0 ≤ α)
    (hα_le : α ≤ |lamMin| / 2) {xt : EuclideanSpace ℝ (Fin n)}
    (hxt : xt ∈ Optimization.closedBox l u) :
    |Optimization.alphaBBUniform f l u α xt - f xt| ≤ |lamMin| / 8 * n * δ ^ 2 := by
  have hlu : ∀ i, l i ≤ u i := fun i ↦ by linarith [hu i]
  have hle : Optimization.alphaBBUniform f l u α xt ≤ f xt :=
    Optimization.alphaBBUniform_le hα0 hxt
  have hgap : f xt - Optimization.alphaBBUniform f l u α xt ≤
      α * Metric.diam (Optimization.closedBox l u) ^ 2 / 4 :=
    Optimization.sub_alphaBBUniform_le_diam_sq hα0 hlu xt
  rw [diam_closedBox_eq_of_uniform hδ hu] at hgap
  have hsq : (Real.sqrt n * δ) ^ 2 = (n : ℝ) * δ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  rw [hsq] at hgap
  have habs : |Optimization.alphaBBUniform f l u α xt - f xt| =
      f xt - Optimization.alphaBBUniform f l u α xt := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
  have hmul : α * ((n : ℝ) * δ ^ 2) / 4 ≤ |lamMin| / 8 * n * δ ^ 2 := by
    have hnn : 0 ≤ (n : ℝ) * δ ^ 2 := mul_nonneg (Nat.cast_nonneg n) (sq_nonneg δ)
    have h1 := mul_le_mul_of_nonneg_right hα_le hnn
    linarith
  exact habs.trans_le (hgap.trans hmul)

private lemma alphaBB_grad_penalty_bound {l u : Fin n → ℝ} {δ α lamMin : ℝ} (hδ : 0 ≤ δ)
    (hu : ∀ i, u i - l i = δ) (hα0 : 0 ≤ α) (hα_le : α ≤ |lamMin| / 2)
    {xt : EuclideanSpace ℝ (Fin n)} (hxt : xt ∈ Optimization.closedBox l u) :
    ‖α • (2 • xt - WithLp.toLp 2 (l + u))‖ ≤ |lamMin| / 2 * Real.sqrt n * δ := by
  have hnorm_vec : ‖2 • xt - WithLp.toLp 2 (l + u)‖ ≤ Real.sqrt n * δ := by
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin n, ‖(2 • xt - WithLp.toLp 2 (l + u)) i‖ ^ 2 ≤
        ∑ _i : Fin n, δ ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hxti := hxt i
      have hcoord : |2 * xt i - (l i + u i)| ≤ δ := by
        rw [abs_le]
        exact ⟨by linarith [hxti.1, hu i], by linarith [hxti.2, hu i]⟩
      have heq : ‖(2 • xt - WithLp.toLp 2 (l + u)) i‖ = |2 * xt i - (l i + u i)| := by
        simp [PiLp.sub_apply, PiLp.smul_apply, Real.norm_eq_abs, nsmul_eq_mul]
      rw [heq]
      exact sq_le_sq' (by linarith [abs_nonneg (2 * xt i - (l i + u i))]) hcoord
    have hrhs : Real.sqrt (∑ _i : Fin n, δ ^ 2) = Real.sqrt n * δ := by
      have hs : ∑ _i : Fin n, δ ^ 2 = (n : ℝ) * δ ^ 2 := by simp
      rw [hs, Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq hδ]
    exact (Real.sqrt_le_sqrt hsum).trans_eq hrhs
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hα0]
  have h1 : α * ‖2 • xt - WithLp.toLp 2 (l + u)‖ ≤ α * (Real.sqrt n * δ) :=
    mul_le_mul_of_nonneg_left hnorm_vec hα0
  have h2 : α * (Real.sqrt n * δ) ≤ (|lamMin| / 2) * (Real.sqrt n * δ) :=
    mul_le_mul_of_nonneg_right hα_le (mul_nonneg (Real.sqrt_nonneg n) hδ)
  exact h1.trans (h2.trans_eq (by ring))

/-- General uncentered approximation bounds for `Optimization.alphaBBUniform` across arbitrary
points `xt, xk ∈ Optimization.closedBox l u` of uniform coordinate width `δ`. -/
theorem alphaBBUniform_approx_bounds_of_mem {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {l u : Fin n → ℝ} {δ Lf Lg LH α lamMin : ℝ}
    (hf : ContDiff ℝ 2 f) (hδ : 0 ≤ δ) (hu : ∀ i, u i - l i = δ)
    (hΩ : Optimization.closedBox l u ⊆ Ω) (hLf0 : 0 ≤ Lf) (hLg0 : 0 ≤ Lg) (hLH0 : 0 ≤ LH)
    (hLip_f : ∀ x ∈ Ω, ∀ y ∈ Ω, |f x - f y| ≤ Lf * ‖x - y‖)
    (hLip_g : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖gradient f x - gradient f y‖ ≤ Lg * ‖x - y‖)
    (hLip_H : ∀ x ∈ Ω, ∀ y ∈ Ω,
      ‖Optimization.hessianMatrix f x - Optimization.hessianMatrix f y‖ ≤ LH * ‖x - y‖)
    (hα0 : 0 ≤ α) (hα_le : α ≤ |lamMin| / 2) {xt xk : EuclideanSpace ℝ (Fin n)}
    (hxt : xt ∈ Optimization.closedBox l u) (hxk : xk ∈ Optimization.closedBox l u) :
    |Optimization.alphaBBUniform f l u α xt - f xk| ≤
        Lf * Real.sqrt n * δ + |lamMin| / 8 * n * δ ^ 2 ∧
      ‖gradient (Optimization.alphaBBUniform f l u α) xt - gradient f xk‖ ≤
        Lg * Real.sqrt n * δ + |lamMin| / 2 * Real.sqrt n * δ ∧
      ‖Optimization.hessianMatrix (Optimization.alphaBBUniform f l u α) xt -
          Optimization.hessianMatrix f xk‖ ≤
        LH * Real.sqrt n * δ + |lamMin| := by
  have hdist : ‖xt - xk‖ ≤ Real.sqrt n * δ := by
    rw [← dist_eq_norm, ← diam_closedBox_eq_of_uniform hδ hu]
    exact Metric.dist_le_diam_of_mem (Optimization.isBounded_closedBox l u) hxt hxk
  refine ⟨?_, ?_, ?_⟩
  · have hsplit : Optimization.alphaBBUniform f l u α xt - f xk =
        (f xt - f xk) + (Optimization.alphaBBUniform f l u α xt - f xt) := by ring
    rw [hsplit]
    have h1 : |f xt - f xk| ≤ Lf * Real.sqrt n * δ :=
      (hLip_f xt (hΩ hxt) xk (hΩ hxk)).trans
        ((mul_le_mul_of_nonneg_left hdist hLf0).trans_eq (by ring))
    have h2 := alphaBB_func_penalty_bound (f := f) hδ hu hα0 hα_le hxt
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  · have hdiff : DifferentiableAt ℝ f xt := (hf.differentiable (by decide)).differentiableAt
    rw [Optimization.gradient_alphaBBUniform l u α hdiff]
    have hsplit : gradient f xt + α • (2 • xt - WithLp.toLp 2 (l + u)) - gradient f xk =
        (gradient f xt - gradient f xk) + α • (2 • xt - WithLp.toLp 2 (l + u)) := by abel
    rw [hsplit]
    have h1 : ‖gradient f xt - gradient f xk‖ ≤ Lg * Real.sqrt n * δ :=
      (hLip_g xt (hΩ hxt) xk (hΩ hxk)).trans
        ((mul_le_mul_of_nonneg_left hdist hLg0).trans_eq (by ring))
    have h2 := alphaBB_grad_penalty_bound hδ hu hα0 hα_le hxt
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  · rw [hessianMatrix_alphaBBUniform_of_contDiff l u α hf xt]
    have hsplit : Optimization.hessianMatrix f xt +
          (2 * α) • (1 : Matrix (Fin n) (Fin n) ℝ) - Optimization.hessianMatrix f xk =
        (Optimization.hessianMatrix f xt - Optimization.hessianMatrix f xk) +
          (2 * α) • (1 : Matrix (Fin n) (Fin n) ℝ) := by abel
    rw [hsplit]
    have h1 : ‖Optimization.hessianMatrix f xt - Optimization.hessianMatrix f xk‖ ≤
        LH * Real.sqrt n * δ :=
      (hLip_H xt (hΩ hxt) xk (hΩ hxk)).trans
        ((mul_le_mul_of_nonneg_left hdist hLH0).trans_eq (by ring))
    have h2 : ‖(2 * α) • (1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ |lamMin| := by
      refine (l2_opNorm_smul_one_le (2 * α)).trans ?_
      rw [abs_of_nonneg (by linarith)]
      linarith
    exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-- Centered-box approximation bounds for `Optimization.alphaBBUniform` when `xt` is the midpoint
of `Optimization.closedBox l u` and `xk ∈ Optimization.closedBox l u`. -/
theorem alphaBBUniform_approx_bounds_centered {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {l u : Fin n → ℝ} {δ Lf Lg LH α lamMin : ℝ}
    (hf : ContDiff ℝ 2 f) (hδ : 0 ≤ δ) (hu : ∀ i, u i - l i = δ)
    (hΩ : Optimization.closedBox l u ⊆ Ω) (hLf0 : 0 ≤ Lf) (hLg0 : 0 ≤ Lg) (hLH0 : 0 ≤ LH)
    (hLip_f : ∀ x ∈ Ω, ∀ y ∈ Ω, |f x - f y| ≤ Lf * ‖x - y‖)
    (hLip_g : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖gradient f x - gradient f y‖ ≤ Lg * ‖x - y‖)
    (hLip_H : ∀ x ∈ Ω, ∀ y ∈ Ω,
      ‖Optimization.hessianMatrix f x - Optimization.hessianMatrix f y‖ ≤ LH * ‖x - y‖)
    (hα0 : 0 ≤ α) (hα_le : α ≤ |lamMin| / 2) {xt xk : EuclideanSpace ℝ (Fin n)}
    (hxt : xt = WithLp.toLp 2 (fun i ↦ (l i + u i) / 2))
    (hxk : xk ∈ Optimization.closedBox l u) :
    |Optimization.alphaBBUniform f l u α xt - f xk| ≤
        Lf / 2 * Real.sqrt n * δ + |lamMin| / 8 * n * δ ^ 2 ∧
      ‖gradient (Optimization.alphaBBUniform f l u α) xt - gradient f xk‖ ≤
        Lg / 2 * Real.sqrt n * δ + |lamMin| / 2 * Real.sqrt n * δ ∧
      ‖Optimization.hessianMatrix (Optimization.alphaBBUniform f l u α) xt -
          Optimization.hessianMatrix f xk‖ ≤
        LH / 2 * Real.sqrt n * δ + |lamMin| := by
  have hlu : ∀ i, l i ≤ u i := fun i ↦ by linarith [hu i]
  have hxt_mem : xt ∈ Optimization.closedBox l u :=
    hxt ▸ Optimization.midpoint_mem_closedBox hlu
  have hdist : ‖xt - xk‖ ≤ Real.sqrt n * δ / 2 := by
    rw [norm_sub_rev, hxt]
    exact (Optimization.norm_sub_midpoint_le_half_diam hlu hxk).trans_eq
      (by rw [diam_closedBox_eq_of_uniform hδ hu])
  refine ⟨?_, ?_, ?_⟩
  · have hsplit : Optimization.alphaBBUniform f l u α xt - f xk =
        (f xt - f xk) + (Optimization.alphaBBUniform f l u α xt - f xt) := by ring
    rw [hsplit]
    have h1 : |f xt - f xk| ≤ Lf / 2 * Real.sqrt n * δ :=
      (hLip_f xt (hΩ hxt_mem) xk (hΩ hxk)).trans
        ((mul_le_mul_of_nonneg_left hdist hLf0).trans_eq (by ring))
    have h2 := alphaBB_func_penalty_bound (f := f) hδ hu hα0 hα_le hxt_mem
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  · have hdiff : DifferentiableAt ℝ f xt := (hf.differentiable (by decide)).differentiableAt
    rw [Optimization.gradient_alphaBBUniform l u α hdiff]
    have hsplit : gradient f xt + α • (2 • xt - WithLp.toLp 2 (l + u)) - gradient f xk =
        (gradient f xt - gradient f xk) + α • (2 • xt - WithLp.toLp 2 (l + u)) := by abel
    rw [hsplit]
    have h1 : ‖gradient f xt - gradient f xk‖ ≤ Lg / 2 * Real.sqrt n * δ :=
      (hLip_g xt (hΩ hxt_mem) xk (hΩ hxk)).trans
        ((mul_le_mul_of_nonneg_left hdist hLg0).trans_eq (by ring))
    have h2 := alphaBB_grad_penalty_bound hδ hu hα0 hα_le hxt_mem
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  · rw [hessianMatrix_alphaBBUniform_of_contDiff l u α hf xt]
    have hsplit : Optimization.hessianMatrix f xt +
          (2 * α) • (1 : Matrix (Fin n) (Fin n) ℝ) - Optimization.hessianMatrix f xk =
        (Optimization.hessianMatrix f xt - Optimization.hessianMatrix f xk) +
          (2 * α) • (1 : Matrix (Fin n) (Fin n) ℝ) := by abel
    rw [hsplit]
    have h1 : ‖Optimization.hessianMatrix f xt - Optimization.hessianMatrix f xk‖ ≤
        LH / 2 * Real.sqrt n * δ :=
      (hLip_H xt (hΩ hxt_mem) xk (hΩ hxk)).trans
        ((mul_le_mul_of_nonneg_left hdist hLH0).trans_eq (by ring))
    have h2 : ‖(2 * α) • (1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ |lamMin| := by
      refine (l2_opNorm_smul_one_le (2 * α)).trans ?_
      rw [abs_of_nonneg (by linarith)]
      linarith
    exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-- Positive-dimension centered-box Hessian bound with factor `|lamMin| * √n` (`1 ≤ √n`). -/
theorem alphaBBUniform_approx_bounds_centered_sqrt [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {l u : Fin n → ℝ} {δ Lf Lg LH α lamMin : ℝ} (hf : ContDiff ℝ 2 f) (hδ : 0 ≤ δ)
    (hu : ∀ i, u i - l i = δ) (hΩ : Optimization.closedBox l u ⊆ Ω)
    (hLf0 : 0 ≤ Lf) (hLg0 : 0 ≤ Lg) (hLH0 : 0 ≤ LH)
    (hLip_f : ∀ x ∈ Ω, ∀ y ∈ Ω, |f x - f y| ≤ Lf * ‖x - y‖)
    (hLip_g : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖gradient f x - gradient f y‖ ≤ Lg * ‖x - y‖)
    (hLip_H : ∀ x ∈ Ω, ∀ y ∈ Ω,
      ‖Optimization.hessianMatrix f x - Optimization.hessianMatrix f y‖ ≤ LH * ‖x - y‖)
    (hα0 : 0 ≤ α) (hα_le : α ≤ |lamMin| / 2) {xt xk : EuclideanSpace ℝ (Fin n)}
    (hxt : xt = WithLp.toLp 2 (fun i ↦ (l i + u i) / 2))
    (hxk : xk ∈ Optimization.closedBox l u) :
    ‖Optimization.hessianMatrix (Optimization.alphaBBUniform f l u α) xt -
        Optimization.hessianMatrix f xk‖ ≤
      LH / 2 * Real.sqrt n * δ + |lamMin| * Real.sqrt n := by
  have h := (alphaBBUniform_approx_bounds_centered hf hδ hu hΩ hLf0 hLg0 hLH0 hLip_f hLip_g
    hLip_H hα0 hα_le hxt hxk).2.2
  have hle : |lamMin| ≤ |lamMin| * Real.sqrt n :=
    le_mul_of_one_le_right (abs_nonneg lamMin) one_le_sqrt_nat
  linarith

/-- Specialization of the centered-box approximation bounds to the exact box minimum eigenvalue
`lamMin = sInf ((fun x ↦ Matrix.minEigenvalue (Optimization.hessianMatrix f x)) '' closedBox l u)`
and canonical Maranas–Floudas parameter `α = max 0 (-lamMin / 2)`, simultaneously certifying
convexity of `Optimization.alphaBBUniform f l u α` on `Optimization.closedBox l u`. -/
theorem alphaBBUniform_approx_bounds_centered_sInf [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {l u : Fin n → ℝ} {δ Lf Lg LH : ℝ} (hf : ContDiff ℝ 2 f) (hδ : 0 ≤ δ)
    (hu : ∀ i, u i - l i = δ) (hΩ : Optimization.closedBox l u ⊆ Ω)
    (hLf0 : 0 ≤ Lf) (hLg0 : 0 ≤ Lg) (hLH0 : 0 ≤ LH)
    (hLip_f : ∀ x ∈ Ω, ∀ y ∈ Ω, |f x - f y| ≤ Lf * ‖x - y‖)
    (hLip_g : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖gradient f x - gradient f y‖ ≤ Lg * ‖x - y‖)
    (hLip_H : ∀ x ∈ Ω, ∀ y ∈ Ω,
      ‖Optimization.hessianMatrix f x - Optimization.hessianMatrix f y‖ ≤ LH * ‖x - y‖)
    {xt xk : EuclideanSpace ℝ (Fin n)}
    (hxt : xt = WithLp.toLp 2 (fun i ↦ (l i + u i) / 2))
    (hxk : xk ∈ Optimization.closedBox l u) :
    let lamMin : ℝ :=
      sInf ((fun x ↦ Matrix.minEigenvalue (Optimization.hessianMatrix f x)) ''
        Optimization.closedBox l u)
    let α : ℝ := max 0 (-lamMin / 2)
    ConvexOn ℝ (Optimization.closedBox l u) (Optimization.alphaBBUniform f l u α) ∧
      |Optimization.alphaBBUniform f l u α xt - f xk| ≤
        Lf / 2 * Real.sqrt n * δ + |lamMin| / 8 * n * δ ^ 2 ∧
      ‖gradient (Optimization.alphaBBUniform f l u α) xt - gradient f xk‖ ≤
        Lg / 2 * Real.sqrt n * δ + |lamMin| / 2 * Real.sqrt n * δ ∧
      ‖Optimization.hessianMatrix (Optimization.alphaBBUniform f l u α) xt -
          Optimization.hessianMatrix f xk‖ ≤
        LH / 2 * Real.sqrt n * δ + |lamMin| := by
  intro lamMin α
  have hα0 : 0 ≤ α := le_max_left 0 (-lamMin / 2)
  have hα_le : α ≤ |lamMin| / 2 :=
    max_le (div_nonneg (abs_nonneg lamMin) (by norm_num)) (by linarith [neg_le_abs lamMin])
  have hconv : ConvexOn ℝ (Optimization.closedBox l u)
      (Optimization.alphaBBUniform f l u α) := by
    have hcont : ContinuousOn (fun x ↦ Matrix.minEigenvalue (Optimization.hessianMatrix f x))
        (Optimization.closedBox l u) := fun x _ ↦
      (Matrix.continuous_minEigenvalue.continuousAt.comp
        (Optimization.continuousAt_hessianMatrix hf.contDiffAt)).continuousWithinAt
    have hbdd : BddBelow ((fun x ↦ Matrix.minEigenvalue (Optimization.hessianMatrix f x)) ''
        Optimization.closedBox l u) :=
      ((Optimization.isCompact_closedBox l u).image_of_continuousOn hcont).bddBelow
    refine Optimization.convexOn_alphaBBUniform_of_minEigenvalue
      (fun x _ ↦ contDiffAt_two_diff (hf.contDiffAt (x := x)))
      fun x hx ↦ ?_
    have hle : lamMin ≤ Matrix.minEigenvalue (Optimization.hessianMatrix f x) :=
      csInf_le hbdd ⟨x, hx, rfl⟩
    exact (show -Matrix.minEigenvalue (Optimization.hessianMatrix f x) / 2 ≤ -lamMin / 2 by
      linarith).trans (le_max_right 0 _)
  exact ⟨hconv, alphaBBUniform_approx_bounds_centered hf hδ hu hΩ hLf0 hLg0 hLH0 hLip_f hLip_g
    hLip_H hα0 hα_le hxt hxk⟩

/-- Centered-box spectral approximation bound for the regularized Hessian `inthopRegHessian`. -/
theorem inthopRegHessian_sub_hessianMatrix_le_centered {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {l u : Fin n → ℝ} {δ LH α lamMin c₁ gTilde : ℝ}
    (hδ : 0 ≤ δ) (hu : ∀ i, u i - l i = δ)
    (hΩ : Optimization.closedBox l u ⊆ Ω) (hLH0 : 0 ≤ LH)
    (hLip_H : ∀ x ∈ Ω, ∀ y ∈ Ω,
      ‖Optimization.hessianMatrix f x - Optimization.hessianMatrix f y‖ ≤ LH * ‖x - y‖)
    (hα0 : 0 ≤ α) (hα_le : α ≤ |lamMin| / 2) (hc₁ : 0 ≤ c₁) (hgT : 0 ≤ gTilde)
    {xt xk : EuclideanSpace ℝ (Fin n)}
    (hxt : xt = WithLp.toLp 2 (fun i ↦ (l i + u i) / 2))
    (hxk : xk ∈ Optimization.closedBox l u) :
    ‖inthopRegHessian f xt α c₁ gTilde - Optimization.hessianMatrix f xk‖ ≤
      LH / 2 * Real.sqrt n * δ + |lamMin| + c₁ * gTilde := by
  have hlu : ∀ i, l i ≤ u i := fun i ↦ by linarith [hu i]
  have hxt_mem : xt ∈ Optimization.closedBox l u :=
    hxt ▸ Optimization.midpoint_mem_closedBox hlu
  have hdist : ‖xt - xk‖ ≤ Real.sqrt n * δ / 2 := by
    rw [norm_sub_rev, hxt]
    exact (Optimization.norm_sub_midpoint_le_half_diam hlu hxk).trans_eq
      (by rw [diam_closedBox_eq_of_uniform hδ hu])
  rw [inthopRegHessian_eq_add_smul_one]
  have hsplit : Optimization.hessianMatrix f xt +
        (2 * α + c₁ * gTilde) • (1 : Matrix (Fin n) (Fin n) ℝ) -
        Optimization.hessianMatrix f xk =
      (Optimization.hessianMatrix f xt - Optimization.hessianMatrix f xk) +
        (2 * α + c₁ * gTilde) • (1 : Matrix (Fin n) (Fin n) ℝ) := by abel
  rw [hsplit]
  have h1 : ‖Optimization.hessianMatrix f xt - Optimization.hessianMatrix f xk‖ ≤
      LH / 2 * Real.sqrt n * δ :=
    (hLip_H xt (hΩ hxt_mem) xk (hΩ hxk)).trans
      ((mul_le_mul_of_nonneg_left hdist hLH0).trans_eq (by ring))
  have hprod : 0 ≤ c₁ * gTilde := mul_nonneg hc₁ hgT
  have h2 : ‖(2 * α + c₁ * gTilde) • (1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤
      |lamMin| + c₁ * gTilde := by
    refine (l2_opNorm_smul_one_le (2 * α + c₁ * gTilde)).trans ?_
    rw [abs_of_nonneg (by linarith)]
    linarith
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

/-- Positive-dimension centered-box regularized Hessian bound with `√n` factors. -/
theorem inthopRegHessian_sub_hessianMatrix_le_centered_sqrt [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {l u : Fin n → ℝ} {δ LH α lamMin c₁ gTilde : ℝ} (hδ : 0 ≤ δ)
    (hu : ∀ i, u i - l i = δ) (hΩ : Optimization.closedBox l u ⊆ Ω) (hLH0 : 0 ≤ LH)
    (hLip_H : ∀ x ∈ Ω, ∀ y ∈ Ω,
      ‖Optimization.hessianMatrix f x - Optimization.hessianMatrix f y‖ ≤ LH * ‖x - y‖)
    (hα0 : 0 ≤ α) (hα_le : α ≤ |lamMin| / 2) (hc₁ : 0 ≤ c₁) (hgT : 0 ≤ gTilde)
    {xt xk : EuclideanSpace ℝ (Fin n)}
    (hxt : xt = WithLp.toLp 2 (fun i ↦ (l i + u i) / 2))
    (hxk : xk ∈ Optimization.closedBox l u) :
    ‖inthopRegHessian f xt α c₁ gTilde - Optimization.hessianMatrix f xk‖ ≤
      LH / 2 * Real.sqrt n * δ + |lamMin| * Real.sqrt n + c₁ * gTilde * Real.sqrt n := by
  have h := inthopRegHessian_sub_hessianMatrix_le_centered hδ hu hΩ hLH0 hLip_H hα0 hα_le
    hc₁ hgT hxt hxk
  have h1 : |lamMin| ≤ |lamMin| * Real.sqrt n :=
    le_mul_of_one_le_right (abs_nonneg lamMin) one_le_sqrt_nat
  have h2 : c₁ * gTilde ≤ c₁ * gTilde * Real.sqrt n :=
    le_mul_of_one_le_right (mul_nonneg hc₁ hgT) one_le_sqrt_nat
  linarith

/-- General uncentered spectral approximation bound for `inthopRegHessian` across arbitrary
`xt, xk ∈ Optimization.closedBox l u`. -/
theorem inthopRegHessian_sub_hessianMatrix_le_of_mem {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {l u : Fin n → ℝ} {δ LH α lamMin c₁ gTilde : ℝ}
    (hδ : 0 ≤ δ) (hu : ∀ i, u i - l i = δ)
    (hΩ : Optimization.closedBox l u ⊆ Ω) (hLH0 : 0 ≤ LH)
    (hLip_H : ∀ x ∈ Ω, ∀ y ∈ Ω,
      ‖Optimization.hessianMatrix f x - Optimization.hessianMatrix f y‖ ≤ LH * ‖x - y‖)
    (hα0 : 0 ≤ α) (hα_le : α ≤ |lamMin| / 2) (hc₁ : 0 ≤ c₁) (hgT : 0 ≤ gTilde)
    {xt xk : EuclideanSpace ℝ (Fin n)} (hxt : xt ∈ Optimization.closedBox l u)
    (hxk : xk ∈ Optimization.closedBox l u) :
    ‖inthopRegHessian f xt α c₁ gTilde - Optimization.hessianMatrix f xk‖ ≤
      LH * Real.sqrt n * δ + |lamMin| + c₁ * gTilde := by
  have hdist : ‖xt - xk‖ ≤ Real.sqrt n * δ := by
    rw [← dist_eq_norm, ← diam_closedBox_eq_of_uniform hδ hu]
    exact Metric.dist_le_diam_of_mem (Optimization.isBounded_closedBox l u) hxt hxk
  rw [inthopRegHessian_eq_add_smul_one]
  have hsplit : Optimization.hessianMatrix f xt +
        (2 * α + c₁ * gTilde) • (1 : Matrix (Fin n) (Fin n) ℝ) -
        Optimization.hessianMatrix f xk =
      (Optimization.hessianMatrix f xt - Optimization.hessianMatrix f xk) +
        (2 * α + c₁ * gTilde) • (1 : Matrix (Fin n) (Fin n) ℝ) := by abel
  rw [hsplit]
  have h1 : ‖Optimization.hessianMatrix f xt - Optimization.hessianMatrix f xk‖ ≤
      LH * Real.sqrt n * δ :=
    (hLip_H xt (hΩ hxt) xk (hΩ hxk)).trans
      ((mul_le_mul_of_nonneg_left hdist hLH0).trans_eq (by ring))
  have hprod : 0 ≤ c₁ * gTilde := mul_nonneg hc₁ hgT
  have h2 : ‖(2 * α + c₁ * gTilde) • (1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤
      |lamMin| + c₁ * gTilde := by
    refine (l2_opNorm_smul_one_le (2 * α + c₁ * gTilde)).trans ?_
    rw [abs_of_nonneg (by linarith)]
    linarith
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

end ApproximationBounds

/-! ### 5. Genuine-Carrier Counterexamples and Univariate Quartic Witness -/

section CounterexamplesAndQuartic

private lemma norm_fin_one_eq_abs (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq (abs_nonneg _)]

private lemma hasGradientAt_fin_one_comp {φ : ℝ → ℝ} {d : ℝ} {x : EuclideanSpace ℝ (Fin 1)}
    (hφ : HasDerivAt φ d (x 0)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ φ (y 0)) (WithLp.toLp 2 ![d]) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hφ.comp_hasFDerivAt x
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt).congr_fderiv ?_
  ext v
  simp [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, mul_comm]

private lemma gradient_fin_one_comp {φ : ℝ → ℝ} {d : ℝ} {x : EuclideanSpace ℝ (Fin 1)}
    (hφ : HasDerivAt φ d (x 0)) :
    gradient (fun y : EuclideanSpace ℝ (Fin 1) ↦ φ (y 0)) x = WithLp.toLp 2 ![d] :=
  (hasGradientAt_fin_one_comp hφ).gradient

private lemma hessianMatrix_fin_one_comp {φ φ' : ℝ → ℝ} {d₂ : ℝ}
    {x : EuclideanSpace ℝ (Fin 1)} (hφ : ∀ t, HasDerivAt φ (φ' t) t)
    (hφ' : HasDerivAt φ' d₂ (x 0)) :
    Optimization.hessianMatrix (fun y : EuclideanSpace ℝ (Fin 1) ↦ φ (y 0)) x =
      Matrix.diagonal (fun _ : Fin 1 ↦ d₂) := by
  let F : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ φ (y 0)
  have hgrad_eq : gradient F =
      fun y : EuclideanSpace ℝ (Fin 1) ↦ φ' (y 0) • EuclideanSpace.single 0 (1 : ℝ) := by
    ext y i
    rw [Fin.eq_zero i, gradient_fin_one_comp (hφ (y 0))]
    simp
  have hfd_grad : HasFDerivAt (gradient F)
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).smulRight
        (d₂ • EuclideanSpace.single 0 (1 : ℝ))) x := by
    rw [hgrad_eq]
    have hcomp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ φ' (y 0))
        (d₂ • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) x :=
      hφ'.comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
    convert hcomp.smul_const (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) using 1
    ext v i
    simp [mul_comm]
  have hf_diff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ F y :=
    Filter.Eventually.of_forall fun y ↦ (hasGradientAt_fin_one_comp (hφ (y 0))).differentiableAt
  ext i j
  rw [Fin.eq_zero i, Fin.eq_zero j,
    Optimization.hessianMatrix_eq_inner_hessianOperator hf_diff hfd_grad.differentiableAt 0 0,
    ← TauCeti.fderiv_gradient, hfd_grad.fderiv]
  simp [real_inner_smul_left]

/-- Counterexample on `EuclideanSpace ℝ (Fin 1)` at the exact box midpoint showing that the
printed factor `|lamMin| / 2 * √n` in the unregularized Hessian bound fails for every `α` making
`Optimization.alphaBBUniform` convex on `Optimization.closedBox l u` (including
`α = max 0 (-lamMin / 2)`). -/
theorem counterexample_boundlx_missing_two :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ -(x 0) ^ 2
    let l : Fin 1 → ℝ := ![-1 / 2]
    let u : Fin 1 → ℝ := ![1 / 2]
    let δ : ℝ := 1
    let xt : EuclideanSpace ℝ (Fin 1) := 0
    let xk : EuclideanSpace ℝ (Fin 1) := 0
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := Optimization.closedBox l u
    let Lf : ℝ := 1
    let Lg : ℝ := 2
    let LH : ℝ := 0
    let lamMin : ℝ := -2
    ContDiff ℝ 2 f ∧
      (∀ i, u i - l i = δ) ∧
      xt = WithLp.toLp 2 (fun i ↦ (l i + u i) / 2) ∧
      xk ∈ Optimization.closedBox l u ∧
      (∀ x ∈ Ω, ∀ y ∈ Ω, |f x - f y| ≤ Lf * ‖x - y‖) ∧
      (∀ x ∈ Ω, ∀ y ∈ Ω, ‖gradient f x - gradient f y‖ ≤ Lg * ‖x - y‖) ∧
      (∀ x ∈ Ω, ∀ y ∈ Ω,
        ‖Optimization.hessianMatrix f x - Optimization.hessianMatrix f y‖ ≤ LH * ‖x - y‖) ∧
      (∀ x ∈ Optimization.closedBox l u,
        Matrix.minEigenvalue (Optimization.hessianMatrix f x) = lamMin) ∧
      ConvexOn ℝ (Optimization.closedBox l u)
        (Optimization.alphaBBUniform f l u (max 0 (-lamMin / 2))) ∧
      ∀ α : ℝ, ConvexOn ℝ (Optimization.closedBox l u) (Optimization.alphaBBUniform f l u α) →
        ¬ (‖Optimization.hessianMatrix (Optimization.alphaBBUniform f l u α) xt -
            Optimization.hessianMatrix f xk‖ ≤
          LH / 2 * Real.sqrt 1 * δ + |lamMin| / 2 * Real.sqrt 1) := by
  intro f l u δ xt xk Ω Lf Lg LH lamMin
  have hf_cd : ContDiff ℝ 2 f :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.pow 2).neg
  have hφ : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ -s ^ 2) (-2 * t) t := fun t ↦ by
    convert (hasDerivAt_pow 2 t).fun_neg using 1; ring
  have hφ' : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ -2 * s) (-2) t := fun t ↦ by
    simpa using (hasDerivAt_id t).const_mul (-2 : ℝ)
  have hH : ∀ x : EuclideanSpace ℝ (Fin 1),
      Optimization.hessianMatrix f x = Matrix.diagonal (fun _ : Fin 1 ↦ (-2 : ℝ)) :=
    fun x ↦ hessianMatrix_fin_one_comp hφ (hφ' (x 0))
  have hlu_lt : ∀ i : Fin 1, l i < u i := fun i ↦ by rw [Fin.eq_zero i]; norm_num [l, u]
  refine ⟨hf_cd, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; rw [Fin.eq_zero i]; norm_num [l, u, δ]
  · ext i; rw [Fin.eq_zero i]; norm_num [xt, l, u]
  · intro i; rw [Fin.eq_zero i]; simp [xk, l, u]; norm_num
  · intro x hx y hy
    have hx0 := hx 0; have hy0 := hy 0
    have hsum : |x 0 + y 0| ≤ 1 := abs_le.mpr
      ⟨by simp [l] at hx0 hy0; linarith, by simp [u] at hx0 hy0; linarith⟩
    have hsub : f x - f y = -(x 0 + y 0) * (x 0 - y 0) := by simp [f]; ring
    rw [hsub, abs_mul, abs_neg, norm_fin_one_eq_abs]
    calc |x 0 + y 0| * |x 0 - y 0| ≤ 1 * |x 0 - y 0| :=
          mul_le_mul_of_nonneg_right hsum (abs_nonneg _)
      _ = Lf * |(x - y) 0| := by simp [Lf]
  · intro x _ y _
    rw [gradient_fin_one_comp (hφ (x 0)), gradient_fin_one_comp (hφ (y 0)),
      norm_fin_one_eq_abs, norm_fin_one_eq_abs]
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, Lg]
    rw [show -2 * x 0 - -2 * y 0 = -2 * (x 0 - y 0) by ring, abs_mul]
    norm_num
  · intro x _ y _
    rw [hH x, hH y, sub_self, norm_zero]
    simp [LH]
  · intro x _
    rw [hH x, Matrix.minEigenvalue_diagonal]
    simp [lamMin]
  · refine (Optimization.convexOn_alphaBBUniform_iff_minEigenvalue hlu_lt
      (fun _ _ ↦ hf_cd.contDiffAt)).mpr fun x _ ↦ ?_
    rw [hH x, Matrix.minEigenvalue_diagonal]
    norm_num [lamMin]
  · intro α hconv hbound
    have hα1 : 1 ≤ α := by
      have h := (Optimization.convexOn_alphaBBUniform_iff_minEigenvalue hlu_lt
        (fun _ _ ↦ hf_cd.contDiffAt)).mp hconv 0 (by intro i; rw [Fin.eq_zero i]; norm_num [l, u])
      rw [hH 0, Matrix.minEigenvalue_diagonal] at h
      simp at h
      linarith
    rw [hessianMatrix_alphaBBUniform_of_contDiff l u α hf_cd xt] at hbound
    have hdiff_eq : Optimization.hessianMatrix f xt +
          (2 * α) • (1 : Matrix (Fin 1) (Fin 1) ℝ) - Optimization.hessianMatrix f xk =
        (2 * α) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by simp [xt, xk]
    rw [hdiff_eq, l2_opNorm_smul_one_eq (2 * α), abs_of_nonneg (by linarith)] at hbound
    norm_num [LH, δ, lamMin] at hbound
    linarith

/-- Counterexample on `EuclideanSpace ℝ (Fin 1)` at the exact box midpoint refuting the factor
`|lamMin| / 2 * √n` in the regularized Hessian bound. -/
theorem counterexample_boundhx_missing_two :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ -(x 0) ^ 2
    let l : Fin 1 → ℝ := ![-1 / 2]
    let u : Fin 1 → ℝ := ![1 / 2]
    let δ : ℝ := 1
    let xt : EuclideanSpace ℝ (Fin 1) := 0
    let xk : EuclideanSpace ℝ (Fin 1) := 0
    let LH : ℝ := 0
    let lamMin : ℝ := -2
    let c₁ : ℝ := 1
    let gTilde : ℝ := 1 / 2
    0 < c₁ ∧ 0 < gTilde ∧
      ∀ α : ℝ, ConvexOn ℝ (Optimization.closedBox l u) (Optimization.alphaBBUniform f l u α) →
        ¬ (‖inthopRegHessian f xt α c₁ gTilde - Optimization.hessianMatrix f xk‖ ≤
          LH / 2 * Real.sqrt 1 * δ + |lamMin| / 2 * Real.sqrt 1 +
            c₁ * gTilde * Real.sqrt 1) := by
  intro f l u δ xt xk LH lamMin c₁ gTilde
  have hf_cd : ContDiff ℝ 2 f :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.pow 2).neg
  have hφ : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ -s ^ 2) (-2 * t) t := fun t ↦ by
    convert (hasDerivAt_pow 2 t).fun_neg using 1; ring
  have hφ' : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ -2 * s) (-2) t := fun t ↦ by
    simpa using (hasDerivAt_id t).const_mul (-2 : ℝ)
  have hH0 : Optimization.hessianMatrix f 0 = Matrix.diagonal (fun _ : Fin 1 ↦ (-2 : ℝ)) :=
    hessianMatrix_fin_one_comp hφ (hφ' 0)
  have hlu_lt : ∀ i : Fin 1, l i < u i := fun i ↦ by rw [Fin.eq_zero i]; norm_num [l, u]
  refine ⟨by norm_num [c₁], by norm_num [gTilde], fun α hconv hbound ↦ ?_⟩
  have hα1 : 1 ≤ α := by
    have h := (Optimization.convexOn_alphaBBUniform_iff_minEigenvalue hlu_lt
      (fun _ _ ↦ hf_cd.contDiffAt)).mp hconv 0 (by intro i; rw [Fin.eq_zero i]; norm_num [l, u])
    rw [hH0, Matrix.minEigenvalue_diagonal] at h
    simp at h
    linarith
  rw [inthopRegHessian_eq_add_smul_one] at hbound
  have hdiff_eq : Optimization.hessianMatrix f xt +
        (2 * α + c₁ * gTilde) • (1 : Matrix (Fin 1) (Fin 1) ℝ) -
        Optimization.hessianMatrix f xk =
      (2 * α + c₁ * gTilde) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by simp [xt, xk]
  rw [hdiff_eq, l2_opNorm_smul_one_eq, abs_of_nonneg (by norm_num [c₁, gTilde]; linarith)]
    at hbound
  norm_num [LH, δ, lamMin, c₁, gTilde] at hbound
  linarith

/-- Counterexample on `EuclideanSpace ℝ (Fin 1)` showing that if `xt` is an arbitrary point of
`Optimization.closedBox l u` rather than its midpoint, the factor `1 / 2` on `Lf * √n * δ` fails.
-/
theorem counterexample_theo1_uncentered :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0
    let l : Fin 1 → ℝ := ![0]
    let u : Fin 1 → ℝ := ![1]
    let δ : ℝ := 1
    let xt : EuclideanSpace ℝ (Fin 1) := 0
    let xk : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := Optimization.closedBox l u
    let Lf : ℝ := 1
    let Lg : ℝ := 0
    let LH : ℝ := 0
    let lamMin : ℝ := 0
    ContDiff ℝ 2 f ∧
      (∀ i, u i - l i = δ) ∧
      xt ∈ Optimization.closedBox l u ∧
      xk ∈ Optimization.closedBox l u ∧
      (∀ x ∈ Ω, ∀ y ∈ Ω, |f x - f y| ≤ Lf * ‖x - y‖) ∧
      (∀ x ∈ Ω, ∀ y ∈ Ω, ‖gradient f x - gradient f y‖ ≤ Lg * ‖x - y‖) ∧
      (∀ x ∈ Ω, ∀ y ∈ Ω,
        ‖Optimization.hessianMatrix f x - Optimization.hessianMatrix f y‖ ≤ LH * ‖x - y‖) ∧
      (∀ x ∈ Optimization.closedBox l u,
        Matrix.minEigenvalue (Optimization.hessianMatrix f x) = lamMin) ∧
      Lf / 2 * Real.sqrt 1 * δ + |lamMin| / 8 * 1 * δ ^ 2 <
        |Optimization.alphaBBUniform f l u 0 xt - f xk| := by
  intro f l u δ xt xk Ω Lf Lg LH lamMin
  have hφ : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id
  have hφ' : ∀ t : ℝ, HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) 0 t := fun t ↦ hasDerivAt_const t (1 : ℝ)
  have hH : ∀ x : EuclideanSpace ℝ (Fin 1),
      Optimization.hessianMatrix f x = Matrix.diagonal (fun _ : Fin 1 ↦ (0 : ℝ)) :=
    fun x ↦ hessianMatrix_fin_one_comp hφ (hφ' (x 0))
  refine ⟨(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; rw [Fin.eq_zero i]; norm_num [l, u, δ]
  · intro i; rw [Fin.eq_zero i]; simp [xt, l, u]
  · intro i; rw [Fin.eq_zero i]; simp [xk, l, u]
  · intro x _ y _
    rw [norm_fin_one_eq_abs]
    simp [f, Lf]
  · intro x _ y _
    rw [gradient_fin_one_comp (hφ (x 0)), gradient_fin_one_comp (hφ (y 0)), sub_self, norm_zero]
    simp [Lg]
  · intro x _ y _
    rw [hH x, hH y, sub_self, norm_zero]
    simp [LH]
  · intro x _
    rw [hH x, Matrix.minEigenvalue_diagonal]
    simp [lamMin]
  · rw [Optimization.alphaBBUniform_zero]
    simp only [f, xt, xk, PiLp.zero_apply, Matrix.cons_val_zero]
    norm_num [Lf, δ, lamMin]

/-- Univariate nonconvex quartic benchmark objective `x₀⁴ - 3 x₀³ - (3 / 2) x₀² + 10 x₀` comparing
classical Newton and regularized interval-Hessian quadratic models at an indefinite point. -/
@[nolint defsWithUnderscore]
noncomputable def quarticExample (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (x 0) ^ 4 - 3 * (x 0) ^ 3 - (3 / 2 : ℝ) * (x 0) ^ 2 + 10 * (x 0)

/-- Unapplied definitional equation for `quarticExample`. -/
theorem quarticExample_def :
    quarticExample = fun x : EuclideanSpace ℝ (Fin 1) ↦
      (x 0) ^ 4 - 3 * (x 0) ^ 3 - (3 / 2 : ℝ) * (x 0) ^ 2 + 10 * (x 0) := by rfl

/-- Evaluation formula for `quarticExample`. -/
@[simp, grind =]
theorem quarticExample_apply (x : EuclideanSpace ℝ (Fin 1)) :
    quarticExample x =
      (x 0) ^ 4 - 3 * (x 0) ^ 3 - (3 / 2 : ℝ) * (x 0) ^ 2 + 10 * (x 0) := by rfl

/-- `quarticExample` is `C²` on `EuclideanSpace ℝ (Fin 1)`. -/
theorem contDiff_quarticExample : ContDiff ℝ 2 quarticExample := by
  rw [quarticExample_def]
  have hp : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
  exact (((hp.pow 4).sub ((contDiff_const.mul (hp.pow 3)))).sub
    (contDiff_const.mul (hp.pow 2))).add (contDiff_const.mul hp)

/-- Global nonconvexity of `quarticExample` on `EuclideanSpace ℝ (Fin 1)`. -/
theorem not_convexOn_quarticExample : ¬ ConvexOn ℝ Set.univ quarticExample := by
  intro hconv
  let a : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-1]
  let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  have hmid := hconv.2 (Set.mem_univ a) (Set.mem_univ b)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have hab : (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b = 0 := by
    ext i; rw [Fin.eq_zero i]; simp [a, b]
  rw [hab] at hmid
  simp only [quarticExample_apply, PiLp.zero_apply, smul_eq_mul, a, b, Matrix.cons_val_zero]
    at hmid
  norm_num at hmid

private lemma quartic_deriv1 (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ s ^ 4 - 3 * s ^ 3 - (3 / 2 : ℝ) * s ^ 2 + 10 * s)
      (4 * t ^ 3 - 9 * t ^ 2 - 3 * t + 10) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 4) (4 * t ^ 3) t := by
    simpa using hasDerivAt_pow 4 t
  have h2 : HasDerivAt (fun s : ℝ ↦ 3 * s ^ 3) (9 * t ^ 2) t := by
    convert (hasDerivAt_pow 3 t).const_mul (3 : ℝ) using 1; ring
  have h3 : HasDerivAt (fun s : ℝ ↦ (3 / 2 : ℝ) * s ^ 2) (3 * t) t := by
    convert (hasDerivAt_pow 2 t).const_mul (3 / 2 : ℝ) using 1; ring
  have h4 : HasDerivAt (fun s : ℝ ↦ 10 * s) 10 t := by
    simpa using (hasDerivAt_id t).const_mul (10 : ℝ)
  exact ((h1.fun_sub h2).fun_sub h3).fun_add h4

private lemma quartic_deriv2 (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ 4 * s ^ 3 - 9 * s ^ 2 - 3 * s + 10)
      (12 * t ^ 2 - 18 * t - 3) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ 4 * s ^ 3) (12 * t ^ 2) t := by
    convert (hasDerivAt_pow 3 t).const_mul (4 : ℝ) using 1; ring
  have h2 : HasDerivAt (fun s : ℝ ↦ 9 * s ^ 2) (18 * t) t := by
    convert (hasDerivAt_pow 2 t).const_mul (9 : ℝ) using 1; ring
  have h3 : HasDerivAt (fun s : ℝ ↦ 3 * s) 3 t := by
    simpa using (hasDerivAt_id t).const_mul (3 : ℝ)
  have h4 : HasDerivAt (fun _ : ℝ ↦ (10 : ℝ)) 0 t := hasDerivAt_const t (10 : ℝ)
  convert ((h1.fun_sub h2).fun_sub h3).fun_add h4 using 1
  ring

/-- Explicit coordinate Hessian formula `12 x₀² - 18 x₀ - 3` for `quarticExample`. -/
theorem hessianMatrix_quarticExample (x : EuclideanSpace ℝ (Fin 1)) :
    Optimization.hessianMatrix quarticExample x =
      Matrix.diagonal (fun _ : Fin 1 ↦ 12 * (x 0) ^ 2 - 18 * (x 0) - 3) := by
  rw [quarticExample_def]
  exact hessianMatrix_fin_one_comp quartic_deriv1 (quartic_deriv2 (x 0))

/-- At `x₀ = 0`, `quarticExample` has negative Hessian entry `-3`. -/
theorem hessianMatrix_quarticExample_zero :
    Optimization.hessianMatrix quarticExample 0 0 0 = -3 := by
  rw [hessianMatrix_quarticExample]
  norm_num

/-- At `x₀ = 0`, `gradient quarticExample 0 = ![10]`. -/
theorem gradient_quarticExample_zero :
    gradient quarticExample 0 = WithLp.toLp 2 ![10] := by
  have h := gradient_fin_one_comp (x := (0 : EuclideanSpace ℝ (Fin 1))) (quartic_deriv1 0)
  rw [quarticExample_def]
  convert h using 2
  ext i
  rw [Fin.eq_zero i]
  norm_num

private lemma inv_hessianMatrix_quarticExample_zero :
    (Optimization.hessianMatrix quarticExample 0)⁻¹ =
      Matrix.diagonal (fun _ : Fin 1 ↦ (-1 / 3 : ℝ)) := by
  have hH : Optimization.hessianMatrix quarticExample 0 =
      Matrix.diagonal (fun _ : Fin 1 ↦ (-3 : ℝ)) := by
    rw [hessianMatrix_quarticExample]; congr 1; funext _; norm_num
  rw [hH]
  refine Matrix.inv_eq_left_inv ?_
  ext i j
  rw [Fin.eq_zero i, Fin.eq_zero j]
  simp

/-- At `x₀ = 0`, the classical Newton step `newtonDirection quarticExample 0` has positive inner
product `100 / 3 > 0` with `gradient quarticExample 0` (strict ascent direction). -/
theorem inner_gradient_newtonDirection_quarticExample_zero :
    ⟪gradient quarticExample 0, newtonDirection quarticExample 0⟫_ℝ = 100 / 3 := by
  rw [euclidean_inner_eq_dotProduct, newtonDirection_ofLp, gradient_quarticExample_zero,
    inv_hessianMatrix_quarticExample_zero]
  simp [dotProduct]
  norm_num

/-- Moving from `0` along `newtonDirection quarticExample 0` strictly increases `quarticExample`
for every step size `θ ∈ (0, 1 / 4)`. -/
theorem quarticExample_strict_ascent_along_newton {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1 / 4) :
    quarticExample 0 < quarticExample (0 + θ • newtonDirection quarticExample 0) := by
  have hp0 : (newtonDirection quarticExample 0) 0 = 10 / 3 := by
    rw [newtonDirection_ofLp, gradient_quarticExample_zero, inv_hessianMatrix_quarticExample_zero]
    simp
    norm_num
  simp only [zero_add, quarticExample_apply, PiLp.zero_apply, PiLp.smul_apply, smul_eq_mul, hp0]
  set t : ℝ := θ * (10 / 3)
  have ht0 : 0 < t := by positivity
  have ht1 : t < 5 / 6 := by dsimp [t]; linarith
  have hfac : 0 < t ^ 3 - 3 * t ^ 2 - (3 / 2 : ℝ) * t + 10 := by nlinarith [sq_nonneg t]
  nlinarith [mul_pos ht0 hfac]

/-- Tight Hessian lower bound `-9` for `quarticExample` on
`Optimization.closedBox ![-1/2] ![1/2]`, attained at `x = ![1/2]`, certifying convexity of
`Optimization.alphaBBUniform` for `α = 9 / 2`. -/
theorem convexOn_alphaBBUniform_quarticExample :
    (∀ x ∈ Optimization.closedBox ![-1 / 2] ![1 / 2],
      -9 ≤ Optimization.hessianMatrix quarticExample x 0 0) ∧
    Optimization.hessianMatrix quarticExample (WithLp.toLp 2 ![1 / 2]) 0 0 = -9 ∧
    ConvexOn ℝ (Optimization.closedBox ![-1 / 2] ![1 / 2])
      (Optimization.alphaBBUniform quarticExample ![-1 / 2] ![1 / 2] (9 / 2)) := by
  have hlow : ∀ x ∈ Optimization.closedBox ![-1 / 2] ![1 / 2],
      -9 ≤ Optimization.hessianMatrix quarticExample x 0 0 := by
    intro x hx
    have hx0 := hx 0
    simp only [Set.mem_Icc, Matrix.cons_val_zero] at hx0
    rw [hessianMatrix_quarticExample, Matrix.diagonal_apply_eq]
    have hfac : 12 * (x 0) ^ 2 - 18 * (x 0) - 3 - (-9) =
        6 * (1 - 2 * x 0) * (1 - x 0) := by ring
    have hnonneg : 0 ≤ 6 * (1 - 2 * x 0) * (1 - x 0) :=
      mul_nonneg (mul_nonneg (by norm_num) (by linarith [hx0.2])) (by linarith [hx0.2])
    linarith
  refine ⟨hlow, ?_, ?_⟩
  · rw [hessianMatrix_quarticExample, Matrix.diagonal_apply_eq]
    simp; norm_num
  · refine Optimization.convexOn_alphaBBUniform_of_minEigenvalue
      (fun x _ ↦ contDiffAt_two_diff (contDiff_quarticExample.contDiffAt (x := x)))
      fun x hx ↦ ?_
    have h := hlow x hx
    rw [hessianMatrix_quarticExample, Matrix.minEigenvalue_diagonal]
    have hinf : Finset.inf' Finset.univ Finset.univ_nonempty
        (fun _ : Fin 1 ↦ 12 * (x 0) ^ 2 - 18 * (x 0) - 3) =
        12 * (x 0) ^ 2 - 18 * (x 0) - 3 := by simp
    rw [hinf]
    rw [hessianMatrix_quarticExample, Matrix.diagonal_apply_eq] at h
    linarith

/-- Positive definiteness of `inthopRegHessian quarticExample 0 (9 / 2) c₁ gTilde` and strict
descent of the resulting `inthopDirection` at `x₀ = 0` for all `c₁, gTilde > 0`. -/
theorem posDef_and_descent_quarticExample {c₁ gTilde : ℝ} (hc₁ : 0 < c₁) (hgT : 0 < gTilde) :
    (inthopRegHessian quarticExample 0 (9 / 2) c₁ gTilde).PosDef ∧
      ⟪gradient quarticExample 0,
        inthopDirection quarticExample 0
          (inthopRegHessian quarticExample 0 (9 / 2) c₁ gTilde)⟫_ℝ < 0 := by
  have hpd : (inthopRegHessian quarticExample 0 (9 / 2) c₁ gTilde).PosDef := by
    refine posDef_inthopRegHessian_of_minEigenvalue contDiff_quarticExample.contDiffAt ?_ hc₁ hgT
    rw [hessianMatrix_quarticExample, Matrix.minEigenvalue_diagonal]
    simp; norm_num
  refine ⟨hpd, inner_gradient_inthopDirection_lt_zero hpd ?_⟩
  rw [gradient_quarticExample_zero]
  intro h0
  have h10 : (WithLp.toLp 2 ![(10 : ℝ)] : EuclideanSpace ℝ (Fin 1)) 0 = 0 := by rw [h0]; simp
  norm_num at h10

end CounterexamplesAndQuartic

end Papers.arxiv_2510_22342
