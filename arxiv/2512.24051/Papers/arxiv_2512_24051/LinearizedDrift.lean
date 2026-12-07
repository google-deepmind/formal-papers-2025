module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessio Basti, Fabio Camilli, "$$L^p$$
   error estimates for numerical approximation of convex Hamilton–Jacobi equations",
   arXiv:2512.24051, https://arxiv.org/abs/2512.24051, DOI:
   https://doi.org/10.1007/s00211-026-01569-9. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.PeriodicHamiltonJacobi.PeriodicParabolic
public import PaperLib.Optimization.Conic.SymmFrobenius
public import Papers.arxiv_2512_24051.Mollification

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Convex.Hessian

/-!
# Hessian Matrices, Linearized Hamilton–Jacobi Drift, and One-Sided Divergence Bounds

Coordinate Hessian positive-semidefiniteness, segment-averaged linearized Hamilton–Jacobi drift
$b(x, t) = \int_0^1 \nabla H(s \nabla_x u_1(x, t) + (1 - s) \nabla_x u_2(x, t))\,ds$, and
smoothing-independent one-sided spatial divergence bounds for
Alessio Basti and Fabio Camilli, *"$L^p$ error estimates for numerical approximation of convex
Hamilton–Jacobi equations"* (`arXiv:2512.24051v2`, Sections 4 and 5).

## Main declarations

- **Coordinate Hessian and Frobenius trace inequalities**:
  - `Papers.«arxiv-2512.24051».hessianMatrix`, `posSemidef_hessianMatrix_of_convexOn`,
    `posSemidef_sub_hessianMatrix_of_isPeriodicSemiConcaveDiff`,
    `posSemidef_hessianMatrix_mollifyHamiltonian`, `trace_mul_le_of_posSemidef`.
- **Linearized drift and smoothing-independent divergence bound**:
  - `Papers.«arxiv-2512.24051».linearizedDrift`, `inner_linearizedDrift_grad_sub`,
    `contDiff_spatialGradient`, `contDiff_linearizedDrift`, `isLatticePeriodic_linearizedDrift`,
    `pointwiseDiv_linearizedDrift_le`, `hessianBallBound`, `transportDivConst`,
    `pointwiseDiv_linearizedDrift_mollify_le`.

## Source correspondence

- `error_et_adjoint_6.tex` (`arXiv:2512.24051v2`):
  - Section 4 (`\label{thm:stima_L1_finitediff}`, lines 406–420): linearized transport drift
    $b(x, t) = \int_0^1 D_p H(s D u^\varepsilon + (1 - s) D u)\,ds$ and one-sided divergence
    control $\mathrm{div}_x\,b \le C_{\mathrm{div}}$ from convexity of $H$ and spatial
    semiconcavity of $u^\varepsilon, u$.
  - Section 5 (`\label{thm:stima_L1_semilag}`, lines 746–760): linearized drift
    $b(x, t) = \int_0^1 D_p H_0(s D u^{\Delta t} + (1 - s) D u)\,ds$ for the semi-Lagrangian
    scheme.

## Formalization notes

None in this module. (Under the factor-of-`2` second-difference normalization
`IsPeriodicSemiConcaveInterp C ↔ IsPeriodicSemiConcaveDiff (2 * C)`, `D² u ≤ Csc I` corresponds
to `Csc • 1 - hessianMatrix u x` being positive semidefinite and divergence constant
`max Csc 0 * d * M₂`; see `README.md#formalization-notes`.)
-/

public section

noncomputable section

namespace Papers.arxiv_2512_24051

open ContinuousLinearMap Filter MeasureTheory Metric Set Topology
open TauCeti TauCeti.PDE
open scoped ContDiff ENNReal Gradient Matrix NNReal RealInnerProductSpace

section HessianAndLinearizedDrift

variable {d : ℕ}

/-- Coordinate Hessian matrix `H_ij(x) = ∂_{e_j} (∂_{e_i} u)(x)` of a scalar function
`u : EuclideanSpace ℝ (Fin d) → ℝ`. -/
def hessianMatrix (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single i 1)) x (EuclideanSpace.single j 1)

lemma hessianMatrix_def (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    hessianMatrix u x =
      Matrix.of fun i j ↦
        fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single i 1)) x
          (EuclideanSpace.single j 1) := by rfl

@[simp, grind =]
lemma hessianMatrix_apply (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    hessianMatrix u x i j =
      fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single i 1)) x
        (EuclideanSpace.single j 1) := by rfl

private lemma hessianMatrix_eq_inner_fderiv_gradient {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ 2 u) (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    hessianMatrix u x i j =
      ⟪EuclideanSpace.single i (1 : ℝ),
        fderiv ℝ (gradient u) x (EuclideanSpace.single j 1)⟫ := by
  let ei := EuclideanSpace.single i (1 : ℝ)
  have hcomp : (fun y ↦ fderiv ℝ u y ei) = (innerSL ℝ ei) ∘ (gradient u) := funext fun y ↦ by
    simp only [Function.comp_apply, innerSL_apply_apply]
    rw [← toDual_gradient (𝕜 := ℝ) (f := u) (x := y), InnerProductSpace.toDual_apply_apply,
      real_inner_comm]
  have hu1 : ContDiff ℝ 1 (gradient u) := hu.gradient_right (m := 1) (by norm_num)
  rw [hessianMatrix_apply, hcomp, ((innerSL ℝ ei).hasFDerivAt.comp x
    (hu1.differentiable one_ne_zero x).hasFDerivAt).fderiv]
  rfl

private lemma isSymm_hessianMatrix {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u)
    (x : EuclideanSpace ℝ (Fin d)) : (hessianMatrix u x).IsSymm := by
  have hu1 : ContDiff ℝ 1 (gradient u) := hu.gradient_right (m := 1) (by norm_num)
  have hsym := TauCeti.isSymmetric_of_hasFDerivAt_gradient
    (Eventually.of_forall fun y ↦ hu.differentiable (by norm_num) y)
    (hu1.differentiable one_ne_zero x).hasFDerivAt
  ext i j
  have h12 : ⟪fderiv ℝ (gradient u) x (EuclideanSpace.single i 1),
      EuclideanSpace.single j 1⟫ =
    ⟪EuclideanSpace.single i 1,
      fderiv ℝ (gradient u) x (EuclideanSpace.single j 1)⟫ :=
    hsym (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  rw [Matrix.transpose_apply, hessianMatrix_eq_inner_fderiv_gradient hu x j i,
    hessianMatrix_eq_inner_fderiv_gradient hu x i j, real_inner_comm, h12, real_inner_comm]

private lemma dotProduct_mulVec_hessianMatrix {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ 2 u) (x : EuclideanSpace ℝ (Fin d)) (v : Fin d → ℝ) :
    v ⬝ᵥ (hessianMatrix u x *ᵥ v) =
      ⟪WithLp.toLp 2 v, fderiv ℝ (gradient u) x (WithLp.toLp 2 v)⟫ := by
  let w : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 v
  have hw : w = ∑ j : Fin d, v j • EuclideanSpace.single j (1 : ℝ) := by
    ext i; simp [w, EuclideanSpace.single, Pi.single_apply]
  have hinner_basis : ∀ y : EuclideanSpace ℝ (Fin d),
      ∑ i : Fin d, v i * ⟪EuclideanSpace.single i (1 : ℝ), y⟫ = ⟪w, y⟫ := fun y ↦ by
    conv_rhs => rw [hw, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_smul_left]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [← hinner_basis (fderiv ℝ (gradient u) x w)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.mul_sum]
  congr 1
  conv_rhs => rw [hw, map_sum, inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hessianMatrix_eq_inner_fderiv_gradient hu x i j, map_smul, inner_smul_right, mul_comm]

/-- For a `C²` convex function `H`, `hessianMatrix H p` is positive semidefinite at every `p`. -/
theorem posSemidef_hessianMatrix_of_convexOn {H : EuclideanSpace ℝ (Fin d) → ℝ}
    (hH_cd : ContDiff ℝ 2 H) (hH_conv : ConvexOn ℝ Set.univ H)
    (p : EuclideanSpace ℝ (Fin d)) : (hessianMatrix H p).PosSemidef := by
  have hH1 : ContDiff ℝ 1 (gradient H) := hH_cd.gradient_right (m := 1) (by norm_num)
  have hpos := hH_conv.isPositive_of_hasFDerivAt_gradient Filter.univ_mem
    (Eventually.of_forall fun y ↦ hH_cd.differentiable (by norm_num) y)
    (hH1.differentiable one_ne_zero p).hasFDerivAt
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_hessianMatrix hH_cd p)) fun v ↦ ?_
  rw [star_trivial, dotProduct_mulVec_hessianMatrix hH_cd p v, real_inner_comm]
  exact hpos.inner_nonneg_left (WithLp.toLp 2 v)

/-- For a `C²` function `u` satisfying `IsPeriodicSemiConcaveDiff C u` (`D² u ≤ C I`), the
matrix `C • 1 - hessianMatrix u x` is positive semidefinite at every `x`. -/
theorem posSemidef_sub_hessianMatrix_of_isPeriodicSemiConcaveDiff {C : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu_cd : ContDiff ℝ 2 u)
    (hu_sc : Dynamics.IsPeriodicSemiConcaveDiff C u) (x : EuclideanSpace ℝ (Fin d)) :
    (C • (1 : Matrix (Fin d) (Fin d) ℝ) - hessianMatrix u x).PosSemidef := by
  let F : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ (C / 2) * ‖y‖ ^ 2 - u y
  have hF_conv : ConvexOn ℝ Set.univ F :=
    ((Dynamics.isPeriodicSemiConcaveDiff_iff_convexOn hu_cd.continuous).mp hu_sc).2
  have hu1 : ContDiff ℝ 1 (gradient u) := hu_cd.gradient_right (m := 1) (by norm_num)
  have hgradF : ∇ F = fun y ↦ C • y - ∇ u y := funext fun y ↦ by
    have hq := TauCeti.hasGradientAt_mul_norm_sq_add C 0 y
    have hF_eq : F = (fun z ↦ C / 2 * ‖z‖ ^ 2 + 0) - u := funext fun z ↦ by simp [F]
    rw [hF_eq, TauCeti.gradient_sub hq.differentiableAt (hu_cd.differentiable (by norm_num) y),
      TauCeti.gradient_mul_norm_sq_add]
  have hder : HasFDerivAt (∇ F) (C • ContinuousLinearMap.id ℝ _ - fderiv ℝ (∇ u) x) x := by
    rw [hgradF]
    exact ((hasFDerivAt_id x).const_smul C).sub (hu1.differentiable one_ne_zero x).hasFDerivAt
  have hpos := hF_conv.isPositive_of_hasFDerivAt_gradient Filter.univ_mem
    (Eventually.of_forall fun y ↦ by
      have hF_eq : F = (fun z ↦ C / 2 * ‖z‖ ^ 2 + 0) - u := funext fun z ↦ by simp [F]
      rw [hF_eq]
      exact (TauCeti.hasGradientAt_mul_norm_sq_add C 0 y).differentiableAt.sub
        (hu_cd.differentiable (by norm_num) y)) hder
  have hsym : (C • (1 : Matrix (Fin d) (Fin d) ℝ) - hessianMatrix u x).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr
      ((Matrix.isSymm_one.smul C).sub (isSymm_hessianMatrix hu_cd x))
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsym fun v ↦ ?_
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
    Matrix.one_mulVec, dotProduct_mulVec_hessianMatrix hu_cd x v]
  have hv_sq : v ⬝ᵥ v = ‖WithLp.toLp 2 v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [dotProduct, sq, Real.norm_eq_abs]
  rw [hv_sq, smul_eq_mul, ← real_inner_self_eq_norm_sq]
  have hinner := hpos.inner_nonneg_right (WithLp.toLp 2 v)
  simp only [ContinuousLinearMap.coe_coe, _root_.sub_apply, _root_.smul_apply,
    ContinuousLinearMap.id_apply, inner_sub_right, real_inner_smul_right] at hinner
  exact hinner

/-- For convex `H`, `hessianMatrix (mollifyHamiltonian H n) p` is positive semidefinite at every
point `p`. -/
theorem posSemidef_hessianMatrix_mollifyHamiltonian {H : EuclideanSpace ℝ (Fin d) → ℝ}
    (hH_conv : ConvexOn ℝ Set.univ H) (n : ℕ) (p : EuclideanSpace ℝ (Fin d)) :
    (hessianMatrix (mollifyHamiltonian H n) p).PosSemidef :=
  posSemidef_hessianMatrix_of_convexOn
    ((contDiff_mollifyHamiltonian (continuousOn_univ.mp (hH_conv.continuousOn isOpen_univ))
      n).of_le (by simp))
    (convexOn_mollifyHamiltonian hH_conv n) p

/-- One-sided Frobenius trace bound: if `A` and `c • 1 - B` are positive semidefinite, then
`∑ i, ∑ j, A i j * B i j ≤ c * A.trace`. -/
theorem trace_mul_le_of_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} {c : ℝ}
    (hA : A.PosSemidef) (hB : (c • (1 : Matrix n n ℝ) - B).PosSemidef) :
    ∑ i : n, ∑ j : n, A i j * B i j ≤ c * A.trace := by
  have htr : 0 ≤ (A * (c • (1 : Matrix n n ℝ) - B)).trace := hA.trace_mul_nonneg hB
  have hsym : B.IsSymm := by
    have hH : (c • (1 : Matrix n n ℝ) - B).IsSymm :=
      Matrix.isHermitian_iff_isSymm.mp hB.isHermitian
    simpa using (Matrix.isSymm_one.smul c).sub hH
  rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul,
    smul_eq_mul] at htr
  have hAB : (A * B).trace = ∑ i : n, ∑ j : n, A i j * B i j := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show B j i = B i j from congrFun (congrFun hsym i) j]
  linarith

/-- Smooth linearized drift
`b(x, t) = ∫ s in 0..1, ∇ H (s • ∇_x u₁(x, t) + (1 - s) • ∇_x u₂(x, t))`. -/
def linearizedDrift (H : EuclideanSpace ℝ (Fin d) → ℝ)
    (u₁ u₂ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ) (p : EuclideanSpace ℝ (Fin d) × ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  ∫ s in (0 : ℝ)..1,
    gradient H (s • gradient (fun y ↦ u₁ (y, p.2)) p.1 +
      (1 - s) • gradient (fun y ↦ u₂ (y, p.2)) p.1)

lemma linearizedDrift_def (H : EuclideanSpace ℝ (Fin d) → ℝ)
    (u₁ u₂ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ) (p : EuclideanSpace ℝ (Fin d) × ℝ) :
    linearizedDrift H u₁ u₂ p =
      ∫ s in (0 : ℝ)..1,
        gradient H (s • gradient (fun y ↦ u₁ (y, p.2)) p.1 +
          (1 - s) • gradient (fun y ↦ u₂ (y, p.2)) p.1) := by rfl

/-- Fundamental linearization identity:
`⟪linearizedDrift H u₁ u₂ p, ∇_x u₁(p) - ∇_x u₂(p)⟫ = H(∇_x u₁(p)) - H(∇_x u₂(p))`. -/
theorem inner_linearizedDrift_grad_sub {H : EuclideanSpace ℝ (Fin d) → ℝ}
    (hH : ContDiff ℝ 1 H) (u₁ u₂ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ)
    (p : EuclideanSpace ℝ (Fin d) × ℝ) :
    ⟪linearizedDrift H u₁ u₂ p,
        gradient (fun y ↦ u₁ (y, p.2)) p.1 - gradient (fun y ↦ u₂ (y, p.2)) p.1⟫ =
      H (gradient (fun y ↦ u₁ (y, p.2)) p.1) - H (gradient (fun y ↦ u₂ (y, p.2)) p.1) := by
  let q₁ := gradient (fun y ↦ u₁ (y, p.2)) p.1
  let q₂ := gradient (fun y ↦ u₂ (y, p.2)) p.1
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ s • q₁ + (1 - s) • q₂
  have hγ (s : ℝ) : HasDerivAt γ (q₁ - q₂) s := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t • q₁) ((1 : ℝ) • q₁) s := (hasDerivAt_id s).smul_const q₁
    have h2 : HasDerivAt (fun t : ℝ ↦ (1 - t) • q₂) ((-1 : ℝ) • q₂) s :=
      ((hasDerivAt_id s).const_sub 1).smul_const q₂
    have h12 : HasDerivAt γ ((1 : ℝ) • q₁ + (-1 : ℝ) • q₂) s := h1.add h2
    have hderiv_eq : (1 : ℝ) • q₁ + (-1 : ℝ) • q₂ = q₁ - q₂ := by simp [sub_eq_add_neg]
    exact hderiv_eq ▸ h12
  have hφ (s : ℝ) : HasDerivAt (fun t ↦ H (γ t)) ⟪gradient H (γ s), q₁ - q₂⟫ s := by
    have hd := ((hH.differentiable one_ne_zero (γ s)).hasGradientAt.hasFDerivAt).comp_hasDerivAt s
      (hγ s)
    have hinner : ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))) (gradient H (γ s)))
        (q₁ - q₂) = ⟪gradient H (γ s), q₁ - q₂⟫ :=
      InnerProductSpace.toDual_apply_apply
    exact hinner ▸ hd
  have hcont_g : Continuous (fun s ↦ gradient H (γ s)) :=
    (hH.continuous_gradient one_ne_zero).comp
      ((continuous_id.smul continuous_const).add ((continuous_const.sub continuous_id).smul
        continuous_const))
  have hcont_i : Continuous (fun s ↦ ⟪gradient H (γ s), q₁ - q₂⟫) :=
    hcont_g.inner continuous_const
  have hftc : H (γ 1) - H (γ 0) = ∫ s in (0 : ℝ)..1, ⟪gradient H (γ s), q₁ - q₂⟫ :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hφ s)
      (hcont_i.intervalIntegrable 0 1)).symm
  have hcomm : ⟪∫ s in (0 : ℝ)..1, gradient H (γ s), q₁ - q₂⟫ =
      ∫ s in (0 : ℝ)..1, ⟪gradient H (γ s), q₁ - q₂⟫ := by
    have hi := (innerSL ℝ (q₁ - q₂)).intervalIntegral_comp_comm
      (hcont_g.intervalIntegrable (μ := volume) 0 1)
    rw [real_inner_comm]
    refine hi.symm.trans ?_
    exact intervalIntegral.integral_congr fun s _ ↦ real_inner_comm (gradient H (γ s)) (q₁ - q₂)
  rw [linearizedDrift_def,
    show (fun s ↦ gradient H (s • q₁ + (1 - s) • q₂)) = fun s ↦ gradient H (γ s) from rfl,
    hcomm, ← hftc]
  simp [γ, q₁, q₂]

private lemma spatialGradient_eq_toDual_fderiv {u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (hu : ContDiff ℝ 1 u) (p : EuclideanSpace ℝ (Fin d) × ℝ) :
    gradient (fun y ↦ u (y, p.2)) p.1 =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
        ((fderiv ℝ u p).comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) ℝ)) := by
  have hslice : HasFDerivAt (fun y ↦ u (y, p.2))
      ((fderiv ℝ u p).comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) ℝ)) p.1 :=
    (hu.differentiable one_ne_zero p).hasFDerivAt.comp p.1
      ((hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1))
  rw [gradient, hslice.fderiv]

/-- Joint `Cⁿ` smoothness of the spatial gradient `p ↦ ∇_x u(p.1, p.2)` when `u` is `C^{n+1}`. -/
theorem contDiff_spatialGradient {n : ℕ∞} {u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (hu : ContDiff ℝ (n + 1) u) :
    ContDiff ℝ n (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ gradient (fun y ↦ u (y, p.2)) p.1) := by
  have hu1 : ContDiff ℝ 1 u := hu.of_le le_add_self
  have heq : (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ gradient (fun y ↦ u (y, p.2)) p.1) =
      fun p ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
        ((fderiv ℝ u p).comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) ℝ)) :=
    funext (spatialGradient_eq_toDual_fderiv hu1)
  rw [heq]
  have hcomp : ContDiff ℝ n (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      (fderiv ℝ u p).comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) ℝ)) :=
    (hu.fderiv_right le_rfl).clm_comp contDiff_const
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.contDiff.comp hcomp

/-- Smoothness of `linearizedDrift`: if `H, u₁, u₂` are `C^{n+1}`, then `linearizedDrift H u₁ u₂`
is `Cⁿ` (in particular `C^∞` when all three are `C^∞`). -/
theorem contDiff_linearizedDrift {n : ℕ∞} {H : EuclideanSpace ℝ (Fin d) → ℝ}
    {u₁ u₂ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (hH : ContDiff ℝ (n + 1) H) (hu₁ : ContDiff ℝ (n + 1) u₁) (hu₂ : ContDiff ℝ (n + 1) u₂) :
    ContDiff ℝ n (linearizedDrift H u₁ u₂) := by
  let G : (EuclideanSpace ℝ (Fin d) × ℝ) × ℝ → EuclideanSpace ℝ (Fin d) :=
    fun q ↦ gradient H (q.2 • gradient (fun y ↦ u₁ (y, q.1.2)) q.1.1 +
      (1 - q.2) • gradient (fun y ↦ u₂ (y, q.1.2)) q.1.1)
  have hG : ContDiff ℝ n G := by
    have hHg : ContDiff ℝ n (gradient H) := hH.gradient_right le_rfl
    have hg₁ : ContDiff ℝ n (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × ℝ ↦
        gradient (fun y ↦ u₁ (y, q.1.2)) q.1.1) :=
      (contDiff_spatialGradient hu₁).comp contDiff_fst
    have hg₂ : ContDiff ℝ n (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × ℝ ↦
        gradient (fun y ↦ u₂ (y, q.1.2)) q.1.1) :=
      (contDiff_spatialGradient hu₂).comp contDiff_fst
    exact hHg.comp ((contDiff_snd.smul hg₁).add ((contDiff_const.sub contDiff_snd).smul hg₂))
  have heq : linearizedDrift H u₁ u₂ = fun p ↦ ∫ s in (0 : ℝ)..1, G (p, s) :=
    funext fun p ↦ linearizedDrift_def H u₁ u₂ p
  rw [heq]
  exact hG.parametric_intervalIntegral

/-- Spatial lattice periodicity of `linearizedDrift H u₁ u₂` when `u₁, u₂` are spatially
lattice-periodic on every time slice. -/
theorem isLatticePeriodic_linearizedDrift (H : EuclideanSpace ℝ (Fin d) → ℝ)
    {u₁ u₂ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (hu₁ : ∀ t : ℝ, Dynamics.IsLatticePeriodic (fun x ↦ u₁ (x, t)))
    (hu₂ : ∀ t : ℝ, Dynamics.IsLatticePeriodic (fun x ↦ u₂ (x, t))) (t : ℝ) :
    Dynamics.IsLatticePeriodic (fun x ↦ linearizedDrift H u₁ u₂ (x, t)) := fun x m ↦ by
  have hgrad_shift (u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ)
      (hu : Dynamics.IsLatticePeriodic (fun y ↦ u (y, t))) :
      gradient (fun y ↦ u (y, t)) (Dynamics.intShift m x) = gradient (fun y ↦ u (y, t)) x := by
    rw [Dynamics.intShift_def]
    have heq : (fun y ↦ u (y + Dynamics.intLatticeVec m, t)) = fun y ↦ u (y, t) :=
      funext fun y ↦ hu y m
    have hd : fderiv ℝ (fun y ↦ u (y, t)) (x + Dynamics.intLatticeVec m) =
        fderiv ℝ (fun y ↦ u (y, t)) x := by
      rw [← fderiv_comp_add_right (Dynamics.intLatticeVec m)]
      simp only [heq]
    simp only [gradient, hd]
  simp only [linearizedDrift_def]
  rw [hgrad_shift u₁ (hu₁ t), hgrad_shift u₂ (hu₂ t)]

/-- **Smoothing-independent one-sided divergence bound for `linearizedDrift`**. -/
theorem pointwiseDiv_linearizedDrift_le {H : EuclideanSpace ℝ (Fin d) → ℝ}
    {u₁ u₂ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (hH_cd : ContDiff ℝ 2 H) (hH_conv : ConvexOn ℝ Set.univ H)
    (hu₁_cd : ContDiff ℝ 2 u₁) (hu₂_cd : ContDiff ℝ 2 u₂)
    {Csc R M₂ : ℝ}
    (hu₁_sc : ∀ t : ℝ, Dynamics.IsPeriodicSemiConcaveDiff Csc (fun y ↦ u₁ (y, t)))
    (hu₂_sc : ∀ t : ℝ, Dynamics.IsPeriodicSemiConcaveDiff Csc (fun y ↦ u₂ (y, t)))
    (hu₁_grad : ∀ y t, ‖gradient (fun z ↦ u₁ (z, t)) y‖ ≤ R)
    (hu₂_grad : ∀ y t, ‖gradient (fun z ↦ u₂ (z, t)) y‖ ≤ R)
    (hM₂ : ∀ q ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
      ∀ v : EuclideanSpace ℝ (Fin d), ‖iteratedFDeriv ℝ 2 H q ![v, v]‖ ≤ M₂ * ‖v‖ ^ 2)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    TauCeti.PDE.pointwiseDiv (fun y ↦ linearizedDrift H u₁ u₂ (y, t)) x ≤
      max Csc 0 * (d : ℝ) * M₂ := by
  let g₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun y ↦ gradient (fun z ↦ u₁ (z, t)) y
  let g₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun y ↦ gradient (fun z ↦ u₂ (z, t)) y
  have hg₁_cd : ContDiff ℝ 1 g₁ :=
    (contDiff_spatialGradient (n := 1) hu₁_cd).comp (contDiff_id.prodMk contDiff_const)
  have hg₂_cd : ContDiff ℝ 1 g₂ :=
    (contDiff_spatialGradient (n := 1) hu₂_cd).comp (contDiff_id.prodMk contDiff_const)
  have hHg_cd : ContDiff ℝ 1 (gradient H) := hH_cd.gradient_right (m := 1) (by norm_num)
  let F : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) :=
    fun y s ↦ gradient H (s • g₁ y + (1 - s) • g₂ y)
  have hF_cd : ContDiff ℝ 1 F.uncurry := by
    have heq : F.uncurry = fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
        gradient H (q.2 • g₁ q.1 + (1 - q.2) • g₂ q.1) := rfl
    rw [heq]
    exact hHg_cd.comp ((contDiff_snd.smul (hg₁_cd.comp contDiff_fst)).add
      ((contDiff_const.sub contDiff_snd).smul (hg₂_cd.comp contDiff_fst)))
  have hfd := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume) (f := F)
    (x₀ := x) (u := univ) Filter.univ_mem (a := (0 : ℝ)) (b := 1) hF_cd.contDiffOn
  have hdrift_eq : (fun y ↦ linearizedDrift H u₁ u₂ (y, t)) = fun y ↦ ∫ s in (0 : ℝ)..1, F y s :=
    funext fun y ↦ linearizedDrift_def H u₁ u₂ (y, t)
  rw [hdrift_eq, TauCeti.PDE.pointwiseDiv_eq_sum hfd.differentiableAt]
  let e : Fin d → EuclideanSpace ℝ (Fin d) := fun i ↦ EuclideanSpace.single i 1
  have hslice_fderiv (s : ℝ) :
      fderiv ℝ (fun y ↦ F y s) x =
        (fderiv ℝ F.uncurry (x, s)).comp
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) ℝ) := by
    have h1 := ((hF_cd.differentiable one_ne_zero (x, s)).hasFDerivAt).comp x
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) x s)
    exact h1.fderiv
  have hcomp_deriv (i : Fin d) :
      fderiv ℝ (fun y ↦ (∫ s in (0 : ℝ)..1, F y s) i) x (e i) =
        ∫ s in (0 : ℝ)..1, (fderiv ℝ (fun y ↦ F y s) x (e i)) i := by
    have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hfd).fderiv
    change fderiv ℝ (fun y ↦ (∫ s in (0 : ℝ)..1, F y s) i) x =
      (EuclideanSpace.proj (𝕜 := ℝ) i).comp (∫ s in (0 : ℝ)..1, fderiv ℝ (fun y ↦ F y s) x) at h1
    rw [h1, ContinuousLinearMap.comp_apply]
    have hcont_fderiv : Continuous (fun s : ℝ ↦ fderiv ℝ (fun y ↦ F y s) x) := by
      rw [show (fun s : ℝ ↦ fderiv ℝ (fun y ↦ F y s) x) = fun s ↦
        (fderiv ℝ F.uncurry (x, s)).comp
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) ℝ) from funext hslice_fderiv]
      exact ((hF_cd.continuous_fderiv one_ne_zero).comp
        (continuous_const.prodMk continuous_id)).clm_comp continuous_const
    have hi1 : IntervalIntegrable (fun s ↦ fderiv ℝ (fun y ↦ F y s) x) volume 0 1 :=
      hcont_fderiv.intervalIntegrable 0 1
    exact (((EuclideanSpace.proj (𝕜 := ℝ) i).comp
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) (e i))).intervalIntegral_comp_comm
      hi1).symm
  rw [Finset.sum_congr rfl fun i _ ↦ hcomp_deriv i]
  have hi_int (i : Fin d) :
      IntervalIntegrable (fun s ↦ (fderiv ℝ (fun y ↦ F y s) x (e i)) i) volume 0 1 := by
    have heq' : (fun s : ℝ ↦ (fderiv ℝ (fun y ↦ F y s) x (e i)) i) =
        fun s ↦ ((fderiv ℝ F.uncurry (x, s)) (e i, 0)) i := funext fun s ↦ by
      rw [hslice_fderiv s]; rfl
    rw [heq']
    exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
      (((hF_cd.continuous_fderiv one_ne_zero).comp
        (continuous_const.prodMk continuous_id)).clm_apply continuous_const)).intervalIntegrable
      0 1
  rw [← intervalIntegral.integral_finsetSum (fun i _ ↦ hi_int i)]
  have heq_sum : (∫ s in (0 : ℝ)..1, ∑ i : Fin d, (fderiv ℝ (fun y ↦ F y s) x (e i)) i) =
      ∫ s in (0 : ℝ)..1, (∑ i : Fin d, fun r ↦ (fderiv ℝ (fun y ↦ F y r) x (e i)) i) s :=
    intervalIntegral.integral_congr fun s _ ↦
      (Finset.sum_apply s Finset.univ
        (fun i r ↦ (fderiv ℝ (fun y ↦ F y r) x (e i)) i)).symm
  rw [heq_sum]
  refine (intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := 1) zero_le_one
    (IntervalIntegrable.sum Finset.univ fun i _ ↦ hi_int i)
    (intervalIntegrable_const (c := max Csc 0 * (d : ℝ) * M₂))
    fun s hs ↦ ?_).trans_eq (by
      change (∫ _x in (0 : ℝ)..1, max Csc 0 * (d : ℝ) * M₂) = max Csc 0 * (d : ℝ) * M₂
      simp)
  simp only [Finset.sum_apply]
  let q_s : EuclideanSpace ℝ (Fin d) := s • g₁ x + (1 - s) • g₂ x
  have hqs_mem : q_s ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R := by
    rw [mem_closedBall_zero_iff]
    calc
      ‖q_s‖ ≤ ‖s • g₁ x‖ + ‖(1 - s) • g₂ x‖ := norm_add_le _ _
      _ = s * ‖g₁ x‖ + (1 - s) * ‖g₂ x‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hs.1,
            Real.norm_of_nonneg (sub_nonneg.mpr hs.2)]
      _ ≤ s * R + (1 - s) * R :=
          add_le_add (mul_le_mul_of_nonneg_left (hu₁_grad x t) hs.1)
            (mul_le_mul_of_nonneg_left (hu₂_grad x t) (sub_nonneg.mpr hs.2))
      _ = R := by ring
  let A : Matrix (Fin d) (Fin d) ℝ := hessianMatrix H q_s
  let B₁ : Matrix (Fin d) (Fin d) ℝ := hessianMatrix (fun y ↦ u₁ (y, t)) x
  let B₂ : Matrix (Fin d) (Fin d) ℝ := hessianMatrix (fun y ↦ u₂ (y, t)) x
  have hu₁_slice : ContDiff ℝ 2 (fun y ↦ u₁ (y, t)) :=
    hu₁_cd.comp (contDiff_id.prodMk contDiff_const)
  have hu₂_slice : ContDiff ℝ 2 (fun y ↦ u₂ (y, t)) :=
    hu₂_cd.comp (contDiff_id.prodMk contDiff_const)
  have hsum_eq : ∑ i : Fin d, (fderiv ℝ (fun y ↦ F y s) x (e i)) i =
      s * (∑ i : Fin d, ∑ j : Fin d, A i j * B₁ i j) +
        (1 - s) * (∑ i : Fin d, ∑ j : Fin d, A i j * B₂ i j) := by
    have hterm (i : Fin d) : (fderiv ℝ (fun y ↦ F y s) x (e i)) i =
        s * (∑ j : Fin d, A i j * B₁ i j) + (1 - s) * (∑ j : Fin d, A i j * B₂ i j) := by
      have hg_s : HasFDerivAt (fun y ↦ s • g₁ y + (1 - s) • g₂ y)
          (s • fderiv ℝ g₁ x + (1 - s) • fderiv ℝ g₂ x) x :=
        ((hg₁_cd.differentiable one_ne_zero x).hasFDerivAt.const_smul s).add
          ((hg₂_cd.differentiable one_ne_zero x).hasFDerivAt.const_smul (1 - s))
      have hchain := ((hHg_cd.differentiable one_ne_zero q_s).hasFDerivAt).comp x hg_s
      change HasFDerivAt (fun y ↦ F y s) _ x at hchain
      rw [hchain.fderiv, ContinuousLinearMap.comp_apply]
      set v := (s • fderiv ℝ g₁ x + (1 - s) • fderiv ℝ g₂ x) (e i)
      have hv_repr : v = ∑ j : Fin d, ⟪e j, v⟫ • e j := by
        simpa [e, EuclideanSpace.basisFun_apply] using
          ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr' v).symm
      have hcomp_i : (fderiv ℝ (gradient H) q_s v) i = ⟪e i, fderiv ℝ (gradient H) q_s v⟫ := by
        rw [real_inner_comm]
        simp [e, EuclideanSpace.inner_single_right]
      rw [hcomp_i]
      conv_lhs => rw [hv_repr, map_sum, inner_sum]
      have hcoord_sum : ∑ j : Fin d, ⟪e i, fderiv ℝ (gradient H) q_s (⟪e j, v⟫ • e j)⟫ =
          ∑ j : Fin d, A i j * (s * B₁ i j + (1 - s) * B₂ i j) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, inner_smul_right, ← hessianMatrix_eq_inner_fderiv_gradient hH_cd q_s i j]
        have hvj : ⟪e j, v⟫ = s * B₁ i j + (1 - s) * B₂ i j := by
          simp only [v, _root_.add_apply, _root_.smul_apply, inner_add_right,
            real_inner_smul_right]
          have hb1 : ⟪e j, fderiv ℝ g₁ x (e i)⟫ = B₁ i j := by
            rw [← hessianMatrix_eq_inner_fderiv_gradient hu₁_slice x j i]
            exact congrFun (congrFun (isSymm_hessianMatrix hu₁_slice x) i) j
          have hb2 : ⟪e j, fderiv ℝ g₂ x (e i)⟫ = B₂ i j := by
            rw [← hessianMatrix_eq_inner_fderiv_gradient hu₂_slice x j i]
            exact congrFun (congrFun (isSymm_hessianMatrix hu₂_slice x) i) j
          rw [hb1, hb2]
        rw [hvj, mul_comm]
      rw [hcoord_sum]
      simp_rw [mul_add, ← mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsum_eq]
  have hA_psd : A.PosSemidef := posSemidef_hessianMatrix_of_convexOn hH_cd hH_conv q_s
  have hB₁_psd : (max Csc 0 • (1 : Matrix (Fin d) (Fin d) ℝ) - B₁).PosSemidef :=
    posSemidef_sub_hessianMatrix_of_isPeriodicSemiConcaveDiff hu₁_slice
      ((hu₁_sc t).mono (le_max_left Csc 0)) x
  have hB₂_psd : (max Csc 0 • (1 : Matrix (Fin d) (Fin d) ℝ) - B₂).PosSemidef :=
    posSemidef_sub_hessianMatrix_of_isPeriodicSemiConcaveDiff hu₂_slice
      ((hu₂_sc t).mono (le_max_left Csc 0)) x
  have htr_le : A.trace ≤ (d : ℝ) * M₂ := by
    simp only [Matrix.trace, Matrix.diag_apply]
    calc
      ∑ i : Fin d, A i i ≤ ∑ _i : Fin d, M₂ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hdiag : A i i = iteratedFDeriv ℝ 2 H q_s ![e i, e i] := by
          have hd1 := (ContinuousLinearMap.apply ℝ ℝ (e i)).hasFDerivAt.comp q_s
            ((hH_cd.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero q_s).hasFDerivAt
          have hd2 : fderiv ℝ (fun y ↦ fderiv ℝ H y (e i)) q_s (e i) =
              fderiv ℝ (fderiv ℝ H) q_s (e i) (e i) := by
            change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ (e i)) ∘ (fderiv ℝ H)) q_s (e i) = _
            rw [hd1.fderiv]; rfl
          simpa [A, hessianMatrix_apply, e, _root_.iteratedFDeriv_two_apply] using hd2
        have hnorm_e : ‖e i‖ = 1 := by simp [e, PiLp.norm_single]
        rw [hdiag]
        exact (le_abs_self _).trans <|
          by simpa [Real.norm_eq_abs, hnorm_e] using hM₂ q_s hqs_mem (e i)
      _ = (d : ℝ) * M₂ := by simp
  have h1 := (trace_mul_le_of_posSemidef hA_psd hB₁_psd).trans
    (mul_le_mul_of_nonneg_left htr_le (le_max_right Csc 0))
  have h2 := (trace_mul_le_of_posSemidef hA_psd hB₂_psd).trans
    (mul_le_mul_of_nonneg_left htr_le (le_max_right Csc 0))
  calc
    s * (∑ i : Fin d, ∑ j : Fin d, A i j * B₁ i j) +
        (1 - s) * (∑ i : Fin d, ∑ j : Fin d, A i j * B₂ i j)
      ≤ s * (max Csc 0 * ((d : ℝ) * M₂)) + (1 - s) * (max Csc 0 * ((d : ℝ) * M₂)) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 hs.1)
          (mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hs.2))
    _ = max Csc 0 * (d : ℝ) * M₂ := by ring

/-- Supremum of the operator norm `‖iteratedFDeriv ℝ 2 H q‖` over `closedBall 0 R`. -/
def hessianBallBound (H : EuclideanSpace ℝ (Fin d) → ℝ) (R : ℝ) : ℝ :=
  sSup ((fun q ↦ ‖iteratedFDeriv ℝ 2 H q‖) '' closedBall (0 : EuclideanSpace ℝ (Fin d)) R)

lemma hessianBallBound_def (H : EuclideanSpace ℝ (Fin d) → ℝ) (R : ℝ) :
    hessianBallBound H R =
      sSup ((fun q ↦ ‖iteratedFDeriv ℝ 2 H q‖) '' closedBall (0 : EuclideanSpace ℝ (Fin d)) R) := by
  rfl

/-- `hessianBallBound H R` is nonnegative whenever `H` is `C²` and `0 ≤ R`. -/
theorem hessianBallBound_nonneg {H : EuclideanSpace ℝ (Fin d) → ℝ} (hH : ContDiff ℝ 2 H)
    {R : ℝ} (hR : 0 ≤ R) : 0 ≤ hessianBallBound H R := by
  rw [hessianBallBound_def]
  have hbdd : BddAbove ((fun q ↦ ‖iteratedFDeriv ℝ 2 H q‖) ''
      closedBall (0 : EuclideanSpace ℝ (Fin d)) R) :=
    ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).image
      ((hH.continuous_iteratedFDeriv (m := 2) le_rfl).norm)).bddAbove
  have hmem : (0 : EuclideanSpace ℝ (Fin d)) ∈ closedBall 0 R := by
    rwa [mem_closedBall_zero_iff, norm_zero]
  exact (norm_nonneg (iteratedFDeriv ℝ 2 H 0)).trans (le_csSup hbdd ⟨0, hmem, rfl⟩)

/-- Pointwise operator-norm upper bound `‖iteratedFDeriv ℝ 2 H q‖ ≤ hessianBallBound H R` on
`closedBall 0 R`. -/
theorem norm_iteratedFDeriv_two_le_hessianBallBound {H : EuclideanSpace ℝ (Fin d) → ℝ}
    (hH : ContDiff ℝ 2 H) {R : ℝ} {q : EuclideanSpace ℝ (Fin d)}
    (hq : q ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R) :
    ‖iteratedFDeriv ℝ 2 H q‖ ≤ hessianBallBound H R := by
  rw [hessianBallBound_def]
  have hbdd : BddAbove ((fun p ↦ ‖iteratedFDeriv ℝ 2 H p‖) ''
      closedBall (0 : EuclideanSpace ℝ (Fin d)) R) :=
    ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).image
      ((hH.continuous_iteratedFDeriv (m := 2) le_rfl).norm)).bddAbove
  exact le_csSup hbdd ⟨q, hq, rfl⟩

/-- Explicit smoothing-independent divergence constant `max Csc 0 * d * hessianBallBound H (Kx + 1)`
for the linearized Hamilton–Jacobi drift on spatial gradient ball `closedBall 0 Kx`. -/
def transportDivConst (H : EuclideanSpace ℝ (Fin d) → ℝ) (Csc Kx : ℝ) : ℝ :=
  max Csc 0 * (d : ℝ) * hessianBallBound H (Kx + 1)

lemma transportDivConst_def (H : EuclideanSpace ℝ (Fin d) → ℝ) (Csc Kx : ℝ) :
    transportDivConst H Csc Kx = max Csc 0 * (d : ℝ) * hessianBallBound H (Kx + 1) := by rfl

/-- `transportDivConst H Csc Kx` is nonnegative whenever `H` is `C²` and `0 ≤ Kx`. -/
theorem transportDivConst_nonneg {H : EuclideanSpace ℝ (Fin d) → ℝ} (hH : ContDiff ℝ 2 H)
    (Csc : ℝ) {Kx : ℝ} (hKx : 0 ≤ Kx) : 0 ≤ transportDivConst H Csc Kx := by
  rw [transportDivConst_def]
  exact mul_nonneg (mul_nonneg (le_max_right Csc 0) (Nat.cast_nonneg d))
    (hessianBallBound_nonneg hH (by linarith))

/-- Uniform one-sided spatial divergence bound `div_x b_k ≤ transportDivConst H Csc Kx` for the
mollified linearized drift associated with `mollifyHamiltonian H k` and `spaceTimeMollify uᵢ`. -/
theorem pointwiseDiv_linearizedDrift_mollify_le {H : EuclideanSpace ℝ (Fin d) → ℝ}
    (hH_cd : ContDiff ℝ 2 H) (hH_conv : ConvexOn ℝ Set.univ H)
    {u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    {Kx Kt Csc : ℝ} (hKx : 0 ≤ Kx) (hKt : 0 ≤ Kt)
    (hu₁_lip : ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc t₀ t₁, ∀ x y : EuclideanSpace ℝ (Fin d),
      |u₁ t x - u₁ s y| ≤ Kx * ‖x - y‖ + Kt * |t - s|)
    (hu₂_lip : ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc t₀ t₁, ∀ x y : EuclideanSpace ℝ (Fin d),
      |u₂ t x - u₂ s y| ≤ Kx * ‖x - y‖ + Kt * |t - s|)
    (hu₁_sc : ∀ t ∈ Icc t₀ t₁, Dynamics.IsPeriodicSemiConcaveDiff Csc (u₁ t))
    (hu₂_sc : ∀ t ∈ Icc t₀ t₁, Dynamics.IsPeriodicSemiConcaveDiff Csc (u₂ t))
    (k : ℕ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    TauCeti.PDE.pointwiseDiv (fun y ↦
        linearizedDrift (mollifyHamiltonian H k) (spaceTimeMollify u₁ t₀ t₁ k)
          (spaceTimeMollify u₂ t₀ t₁ k) (y, t)) x ≤
      transportDivConst H Csc Kx := by
  rw [transportDivConst_def]
  refine pointwiseDiv_linearizedDrift_le
    ((contDiff_mollifyHamiltonian hH_cd.continuous k).of_le (by simp))
    (convexOn_mollifyHamiltonian hH_conv k)
    ((contDiff_spaceTimeMollify ht (continuousOn_of_spaceTimeLip hKx hKt hu₁_lip) k).of_le
      (by simp))
    ((contDiff_spaceTimeMollify ht (continuousOn_of_spaceTimeLip hKx hKt hu₂_lip) k).of_le
      (by simp))
    (isPeriodicSemiConcaveDiff_spaceTimeMollify ht
      (continuousOn_of_spaceTimeLip hKx hKt hu₁_lip) hu₁_sc k)
    (isPeriodicSemiConcaveDiff_spaceTimeMollify ht
      (continuousOn_of_spaceTimeLip hKx hKt hu₂_lip) hu₂_sc k)
    (fun y s ↦ norm_gradient_spaceTimeMollify_le ht hKx hKt hu₁_lip k y s)
    (fun y s ↦ norm_gradient_spaceTimeMollify_le ht hKx hKt hu₂_lip k y s)
    (fun q hq v ↦ ?_) x t
  have hnorm_le : ‖iteratedFDeriv ℝ 2 (mollifyHamiltonian H k) q‖ ≤
      hessianBallBound H (Kx + 1) :=
    norm_iteratedFDeriv_two_mollifyHamiltonian_le hH_cd
      (fun p hp ↦ norm_iteratedFDeriv_two_le_hessianBallBound hH_cd hp) k hq
  have h1 := (iteratedFDeriv ℝ 2 (mollifyHamiltonian H k) q).le_opNorm ![v, v]
  have hprod : (∏ i : Fin 2, ‖(![v, v] : Fin 2 → EuclideanSpace ℝ (Fin d)) i‖) = ‖v‖ ^ 2 := by
    simp [Fin.prod_univ_two, sq]
  rw [hprod] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right hnorm_le (sq_nonneg _))

end HessianAndLinearizedDrift

end Papers.arxiv_2512_24051
