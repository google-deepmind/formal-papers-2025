/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ilnura Usmanova and Kfir Yehuda Levy, "Safe Primal-Dual Optimization with a Single Smooth
Constraint", arXiv:2505.09349v1, https://arxiv.org/abs/2505.09349. Original paper copyright
(c) 2025 Ilnura Usmanova and Kfir Yehuda Levy, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2505_09349.Defs
public import Papers.arxiv_2505_09349.DualProperties
public import Papers.arxiv_2505_09349.SafetySet

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Regularized Subproblems and Warm-Start Safety for Non-Convex Optimization

Moving-anchor proximal regularization and warm-start feasibility theory for non-convex smooth
single-constraint optimization on arbitrary real inner product spaces `E`:

1. **Regularized subproblem definitions, smoothness, and strong convexity**:
   moving-anchor objective/constraint `regFun`, regularized gradient `regGrad`, and regularized
   Lagrangian `regLagrangian`, together with Fréchet differentiation, `(M + ρ)`-smoothness,
   `(ρ - M)`-strong convexity, and original feasibility of subproblem-feasible points.
2. **Outer approximate-KKT stopping criterion**:
   transfer of `(ε_p, ε_c)`-approximate KKT stationarity of a regularized subproblem to
   `(2 * ε_p, 2 * ε_c)`-approximate KKT stationarity of the original non-convex problem once the
   anchor step `‖x - xPrev‖` satisfies the stopping bound.
3. **Subproblem Slater margin and extended MFCQ lower bound**:
   canonical subproblem constraint minimizer `regConstrMin` and Slater margin `regSlaterMargin`,
   together with the gap-free lower bound `min θ ((ρ_g - M_g) * l^2 / (2 * ρ_g^2))` under
   extended MFCQ via the smoothness gradient inequality at the anchor point.
4. **Subproblem feasible diameter and dual strong concavity**:
   quadratic radius bound around `regConstrMin`, subproblem feasible-set diameter bound
   `8 * regSlaterMargin / (ρ_g - M_g)`, and local dual strong concavity with both the sharp `8`
   and `32` constants (using the regularized smoothness constants `M_f + ρ_f` and `M_g + ρ_g`).
5. **Repaired warm-start safety lemmas**:
   multiplier update rules guaranteeing original feasibility along any descent sequence of the
   next regularized Lagrangian (`mem_feasibleSet_of_regLagrangian_descent`), and strict
   regularized feasibility `regFun g ρ_g xPrev xCheck < 0` for both exact and approximate
   regularized Lagrangian minimizers (`regFun_neg_of_exact_min`, `regFun_neg_of_approx_min`).
6. **Non-vacuity witness**:
   `nonconvex_regularized_planar_witness` instantiating the framework on a genuinely non-convex
   indefinite quadratic-hyperbolic problem in `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `Papers.arxiv_2505_09349.regFun`, `Papers.arxiv_2505_09349.regGrad`,
  `Papers.arxiv_2505_09349.regLagrangian`,
  `Papers.arxiv_2505_09349.hasFDerivAt_regFun`,
  `Papers.arxiv_2505_09349.hasLipschitzGrad_regFun`,
  `Papers.arxiv_2505_09349.strongConvexOn_regFun`,
  `Papers.arxiv_2505_09349.strongConvexOn_regLagrangian`,
  `Papers.arxiv_2505_09349.hasLipschitzGrad_regLagrangian`,
  `Papers.arxiv_2505_09349.feasible_of_regFun_nonpos`: regularized subproblem API.
* `Papers.arxiv_2505_09349.isApproxKKT_of_reg_isApproxKKT_of_bounds`,
  `Papers.arxiv_2505_09349.isApproxKKT_of_reg_isApproxKKT`: outer KKT transfer.
* `Papers.arxiv_2505_09349.regConstrMin`, `Papers.arxiv_2505_09349.regSlaterMargin`,
  `Papers.arxiv_2505_09349.isMinOn_regConstrMin`,
  `Papers.arxiv_2505_09349.regSlaterMargin_ge_of_hasExtendedMFCQ`: Slater margin lower bound.
* `Papers.arxiv_2505_09349.norm_sub_regConstrMin_sq_le`,
  `Papers.arxiv_2505_09349.diam_regFeasibleSet_sq_le`,
  `Papers.arxiv_2505_09349.strongConvexOn_neg_dualFun_reg_Icc_sharp`,
  `Papers.arxiv_2505_09349.strongConvexOn_neg_dualFun_reg_Icc`: diameter and dual strong
  concavity bounds.
* `Papers.arxiv_2505_09349.mem_feasibleSet_of_regLagrangian_descent`,
  `Papers.arxiv_2505_09349.mem_feasibleSet_of_regLagrangian_descent_of_ne`,
  `Papers.arxiv_2505_09349.regFun_neg_of_exact_min`,
  `Papers.arxiv_2505_09349.regFun_neg_of_approx_min`,
  `Papers.arxiv_2505_09349.regFun_nonpos_of_approx_min`: repaired non-convex safety lemmas.
* `Papers.arxiv_2505_09349.nonconvex_regularized_planar_witness`: planar non-vacuity witness.

## Source correspondence

From `Ilnura Usmanova and Kfir Yehuda Levy, Safe Primal-Dual Optimization with a Single Smooth`
`Constraint, arXiv:2505.09349v1`:

* Problem ($\mathcal{P}_{x_{k-1}}$) (`main.tex:1348`, regularized subproblem & Lagrangian):
  `Papers.arxiv_2505_09349.regFun`, `Papers.arxiv_2505_09349.regGrad`,
  `Papers.arxiv_2505_09349.regLagrangian`, `Papers.arxiv_2505_09349.strongConvexOn_regFun`,
  `Papers.arxiv_2505_09349.strongConvexOn_regLagrangian`,
  `Papers.arxiv_2505_09349.hasLipschitzGrad_regLagrangian`.
* Lemma 25 (`main.tex:2289-2301`):
  `Papers.arxiv_2505_09349.isApproxKKT_of_reg_isApproxKKT_of_bounds`,
  `Papers.arxiv_2505_09349.isApproxKKT_of_reg_isApproxKKT`.
* Lemma 28 (`main.tex:2454-2478`):
  `Papers.arxiv_2505_09349.regConstrMin`, `Papers.arxiv_2505_09349.regSlaterMargin`,
  `Papers.arxiv_2505_09349.regSlaterMargin_ge_of_hasExtendedMFCQ`.
* Lemma 27 (`main.tex:2430-2439`):
  `Papers.arxiv_2505_09349.norm_sub_regConstrMin_sq_le`,
  `Papers.arxiv_2505_09349.diam_regFeasibleSet_sq_le`,
  `Papers.arxiv_2505_09349.strongConvexOn_neg_dualFun_reg_Icc`.
* Section 5 & Appendix Safety (Lemmas 30–31, `main.tex:2525-2690`):
  `Papers.arxiv_2505_09349.mem_feasibleSet_of_regLagrangian_descent`,
  `Papers.arxiv_2505_09349.mem_feasibleSet_of_regLagrangian_descent_of_ne`,
  `Papers.arxiv_2505_09349.regFun_neg_of_exact_min`,
  `Papers.arxiv_2505_09349.regFun_neg_of_approx_min`.
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2505_09349

/-! ### Regularized subproblem definitions, convexity, and smoothness -/

section RegDefs

variable {E : Type*}

/-- Proximal regularization `h x + (ρ / 2) * ‖x - z‖ ^ 2` of `h` anchored at `z`. -/
@[expose]
def regFun [SeminormedAddCommGroup E] (h : E → ℝ) (ρ : ℝ) (z x : E) : ℝ :=
  h x + (ρ / 2) * ‖x - z‖ ^ 2

/-- Definitional formula for `Papers.arxiv_2505_09349.regFun`. -/
theorem regFun_def [SeminormedAddCommGroup E] (h : E → ℝ) (ρ : ℝ) (z x : E) :
    regFun h ρ z x = h x + (ρ / 2) * ‖x - z‖ ^ 2 := rfl

/-- Evaluation simplification for `Papers.arxiv_2505_09349.regFun`. -/
@[simp, grind =]
theorem regFun_apply [SeminormedAddCommGroup E] (h : E → ℝ) (ρ : ℝ) (z x : E) :
    regFun h ρ z x = h x + (ρ / 2) * ‖x - z‖ ^ 2 := rfl

/-- At the anchor point `z`, the regularized function `regFun h ρ z z` equals `h z`. -/
theorem regFun_self [SeminormedAddCommGroup E] (h : E → ℝ) (ρ : ℝ) (z : E) :
    regFun h ρ z z = h z := by
  simp

/-- Regularized gradient field `gh x + ρ • (x - z)` corresponding to `regFun h ρ z`. -/
@[expose]
def regGrad [AddGroup E] [SMul ℝ E] (gh : E → E) (ρ : ℝ) (z x : E) : E :=
  gh x + ρ • (x - z)

/-- Definitional formula for `Papers.arxiv_2505_09349.regGrad`. -/
theorem regGrad_def [AddGroup E] [SMul ℝ E] (gh : E → E) (ρ : ℝ) (z x : E) :
    regGrad gh ρ z x = gh x + ρ • (x - z) := rfl

/-- Evaluation simplification for `Papers.arxiv_2505_09349.regGrad`. -/
@[simp, grind =]
theorem regGrad_apply [AddGroup E] [SMul ℝ E] (gh : E → E) (ρ : ℝ) (z x : E) :
    regGrad gh ρ z x = gh x + ρ • (x - z) := rfl

/-- At the anchor point `z`, the regularized gradient `regGrad gh ρ z z` equals `gh z`. -/
theorem regGrad_self [AddCommGroup E] [Module ℝ E] (gh : E → E) (ρ : ℝ) (z : E) :
    regGrad gh ρ z z = gh z := by
  simp

/-- Regularized subproblem Lagrangian `lagrangian (regFun f ρ_f z) (regFun g ρ_g z) x lam`. -/
@[expose]
def regLagrangian [SeminormedAddCommGroup E] (f g : E → ℝ) (ρ_f ρ_g : ℝ) (z x : E)
    (lam : ℝ) : ℝ :=
  lagrangian (regFun f ρ_f z) (regFun g ρ_g z) x lam

/-- Definitional formula for `Papers.arxiv_2505_09349.regLagrangian`. -/
theorem regLagrangian_def [SeminormedAddCommGroup E] (f g : E → ℝ) (ρ_f ρ_g : ℝ) (z x : E)
    (lam : ℝ) :
    regLagrangian f g ρ_f ρ_g z x lam = lagrangian (regFun f ρ_f z) (regFun g ρ_g z) x lam :=
  rfl

/-- Evaluation simplification for `Papers.arxiv_2505_09349.regLagrangian`. -/
@[simp, grind =]
theorem regLagrangian_apply [SeminormedAddCommGroup E] (f g : E → ℝ) (ρ_f ρ_g : ℝ) (z x : E)
    (lam : ℝ) :
    regLagrangian f g ρ_f ρ_g z x lam =
      (f x + (ρ_f / 2) * ‖x - z‖ ^ 2) + lam * (g x + (ρ_g / 2) * ‖x - z‖ ^ 2) :=
  rfl

/-- At the anchor point `z`, `regLagrangian f g ρ_f ρ_g z z lam` equals `lagrangian f g z lam`. -/
theorem regLagrangian_self [SeminormedAddCommGroup E] (f g : E → ℝ) (ρ_f ρ_g : ℝ) (z : E)
    (lam : ℝ) :
    regLagrangian f g ρ_f ρ_g z z lam = lagrangian f g z lam := by
  simp

/-- Feasibility for the regularized constraint `regFun g ρ_g z x ≤ 0` with `0 ≤ ρ_g` implies
feasibility `g x ≤ 0` together with `(ρ_g / 2) * ‖x - z‖ ^ 2 ≤ -g x`. -/
theorem feasible_of_regFun_nonpos [SeminormedAddCommGroup E] {g : E → ℝ} {ρ_g : ℝ} {z x : E}
    (hρ : 0 ≤ ρ_g) (hreg : regFun g ρ_g z x ≤ 0) :
    g x ≤ 0 ∧ (ρ_g / 2) * ‖x - z‖ ^ 2 ≤ -g x := by
  rw [regFun_apply] at hreg
  have hquad : 0 ≤ (ρ_g / 2) * ‖x - z‖ ^ 2 := by positivity
  exact ⟨by linarith, by linarith⟩

end RegDefs

section RegCalculus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Fréchet derivative of `regFun h ρ z` at `x` is `innerSL ℝ (regGrad gh ρ z x)`. -/
theorem hasFDerivAt_regFun {h : E → ℝ} {gh : E → E} {ρ : ℝ} {z x : E}
    (hd : HasFDerivAt h (innerSL ℝ (gh x)) x) :
    HasFDerivAt (regFun h ρ z) (innerSL ℝ (regGrad gh ρ z x)) x := by
  have htrans : HasFDerivAt (fun y : E ↦ y - z) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).sub_const z
  have hsq : HasFDerivAt (fun y : E ↦ ‖y - z‖ ^ 2) (2 • innerSL ℝ (x - z)) x := by
    refine ((hasStrictFDerivAt_norm_sq (x - z)).hasFDerivAt.comp x htrans).congr_fderiv ?_
    ext v
    simp
  have hquad : HasFDerivAt (fun y : E ↦ (ρ / 2) * ‖y - z‖ ^ 2)
      ((ρ / 2) • (2 • innerSL ℝ (x - z))) x :=
    hsq.const_smul (ρ / 2)
  have heq : innerSL ℝ (gh x) + (ρ / 2) • (2 • innerSL ℝ (x - z)) =
      innerSL ℝ (regGrad gh ρ z x) := by
    ext v
    simp only [add_apply, smul_apply, innerSL_apply_apply, regGrad_apply, inner_add_left,
      real_inner_smul_left, nsmul_eq_mul, smul_eq_mul]
    ring
  exact (hd.add hquad).congr_fderiv heq

/-- If `0 ≤ ρ` and `h` has `M`-Lipschitz gradient `gh`, then `regFun h ρ z` has
`(M + ρ)`-Lipschitz gradient `regGrad gh ρ z`. -/
theorem hasLipschitzGrad_regFun {M ρ : ℝ} {h : E → ℝ} {gh : E → E} (z : E) (hρ : 0 ≤ ρ)
    (hh : TauCeti.HasLipschitzGrad M h gh) :
    TauCeti.HasLipschitzGrad (M + ρ) (regFun h ρ z) (regGrad gh ρ z) := by
  refine ⟨add_nonneg hh.nonneg hρ, fun x ↦ hasFDerivAt_regFun (hh.hasFDerivAt x), fun x y ↦ ?_⟩
  have hdiff : regGrad gh ρ z x - regGrad gh ρ z y = (gh x - gh y) + ρ • (x - y) := by
    simp only [regGrad_apply]
    module
  rw [hdiff]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg hρ]
  have h1 := hh.lipschitz x y
  linarith

/-- Weak-convexity/strong-convexity bridge: if `h` has `M`-Lipschitz gradient `gh`, then for
every `ρ : ℝ`, `regFun h ρ z` is `(ρ - M)`-strongly convex on `Set.univ`. -/
theorem strongConvexOn_regFun {M ρ : ℝ} {h : E → ℝ} {gh : E → E} (z : E)
    (hh : TauCeti.HasLipschitzGrad M h gh) :
    StrongConvexOn univ (ρ - M) (regFun h ρ z) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  set w : E := a • x + b • y
  have hxw : x - w = b • (x - y) := by
    calc x - (a • x + b • y) = (a + b) • x - (a • x + b • y) := by rw [hab, one_smul]
      _ = b • (x - y) := by module
  have hyw : y - w = (-a) • (x - y) := by
    calc y - (a • x + b • y) = (a + b) • y - (a • x + b • y) := by rw [hab, one_smul]
      _ = (-a) • (x - y) := by module
  have hbx := (abs_le.1 (hh.abs_sub_sub_inner_le w x)).1
  have hby := (abs_le.1 (hh.abs_sub_sub_inner_le w y)).1
  rw [hxw, norm_smul, Real.norm_of_nonneg hb, mul_pow, real_inner_smul_right] at hbx
  rw [hyw, norm_smul, norm_neg, Real.norm_of_nonneg ha, mul_pow, real_inner_smul_right] at hby
  have hmulx := mul_le_mul_of_nonneg_left hbx ha
  have hmuly := mul_le_mul_of_nonneg_left hby hb
  have hw_h : h w ≤ a * h x + b * h y + a * b * (M / 2 * ‖x - y‖ ^ 2) := by
    have hhw : a * h w + b * h w = h w := by rw [← add_mul, hab, one_mul]
    have hsum_ab : a * b ^ 2 + b * a ^ 2 = a * b := by
      calc a * b ^ 2 + b * a ^ 2 = a * b * (a + b) := by ring
        _ = a * b := by rw [hab, mul_one]
    have hadd := add_le_add hmulx hmuly
    have hM_eq : a * -(M / 2 * (b ^ 2 * ‖x - y‖ ^ 2)) +
          b * -(M / 2 * (a ^ 2 * ‖x - y‖ ^ 2)) =
        -(a * b * (M / 2 * ‖x - y‖ ^ 2)) := by
      linear_combination -(M / 2 * ‖x - y‖ ^ 2) * hsum_ab
    have h_lin : a * (h x - h w - b * ⟪gh w, x - y⟫) +
          b * (h y - h w - -a * ⟪gh w, x - y⟫) =
        a * h x + b * h y - h w := by
      linear_combination -hhw
    rw [hM_eq, h_lin] at hadd
    linarith
  have hquad_id : ‖w - z‖ ^ 2 =
      a * ‖x - z‖ ^ 2 + b * ‖y - z‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by
    have hwz : w - z = a • (x - z) + b • (y - z) := by
      calc a • x + b • y - z = a • x + b • y - (a + b) • z := by rw [hab, one_smul]
        _ = a • (x - z) + b • (y - z) := by module
    have hxy_sq : ‖x - y‖ ^ 2 = ‖x - z‖ ^ 2 - 2 * ⟪x - z, y - z⟫ + ‖y - z‖ ^ 2 := by
      rw [show x - y = (x - z) - (y - z) by abel, norm_sub_sq_real]
    rw [hwz, hxy_sq, norm_add_sq_real, norm_smul, norm_smul,
      Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, real_inner_smul_left,
      real_inner_smul_right, mul_pow, mul_pow]
    have ha2 : a ^ 2 = a - a * b := by
      calc a ^ 2 = a * (a + b) - a * b := by ring
        _ = a - a * b := by rw [hab, mul_one]
    have hb2 : b ^ 2 = b - a * b := by
      calc b ^ 2 = b * (a + b) - a * b := by ring
        _ = b - a * b := by rw [hab, mul_one]
    rw [ha2, hb2]
    ring
  simp only [smul_eq_mul, regFun_apply]
  rw [hquad_id]
  have hcomb : h w + ρ / 2 * (a * ‖x - z‖ ^ 2 + b * ‖y - z‖ ^ 2 - a * b * ‖x - y‖ ^ 2) ≤
      (a * h x + b * h y + a * b * (M / 2 * ‖x - y‖ ^ 2)) +
        ρ / 2 * (a * ‖x - z‖ ^ 2 + b * ‖y - z‖ ^ 2 - a * b * ‖x - y‖ ^ 2) :=
    add_le_add hw_h le_rfl
  refine hcomb.trans_eq ?_
  ring

/-- Strong convexity of `x ↦ regLagrangian f g ρ_f ρ_g z x lam` with modulus
`(ρ_f - M_f) + lam * (ρ_g - M_g)` for `0 ≤ lam`. -/
theorem strongConvexOn_regLagrangian {M_f M_g ρ_f ρ_g lam : ℝ} {f g : E → ℝ} {gf gg : E → E}
    (z : E) (hlam : 0 ≤ lam) (hf : TauCeti.HasLipschitzGrad M_f f gf)
    (hg : TauCeti.HasLipschitzGrad M_g g gg) :
    StrongConvexOn univ ((ρ_f - M_f) + lam * (ρ_g - M_g))
      (fun x ↦ regLagrangian f g ρ_f ρ_g z x lam) :=
  strongConvexOn_lagrangian hlam (strongConvexOn_regFun z hf) (strongConvexOn_regFun z hg)

/-- Smoothness of `x ↦ regLagrangian f g ρ_f ρ_g z x lam` with gradient Lipschitz constant
`(M_f + ρ_f) + lam * (M_g + ρ_g)` for `0 ≤ lam`, `0 ≤ ρ_f`, `0 ≤ ρ_g`. -/
theorem hasLipschitzGrad_regLagrangian {M_f M_g ρ_f ρ_g lam : ℝ} {f g : E → ℝ} {gf gg : E → E}
    (z : E) (hlam : 0 ≤ lam) (hρf : 0 ≤ ρ_f) (hρg : 0 ≤ ρ_g)
    (hf : TauCeti.HasLipschitzGrad M_f f gf) (hg : TauCeti.HasLipschitzGrad M_g g gg) :
    TauCeti.HasLipschitzGrad ((M_f + ρ_f) + lam * (M_g + ρ_g))
      (fun x ↦ regLagrangian f g ρ_f ρ_g z x lam)
      (fun x ↦ regGrad gf ρ_f z x + lam • regGrad gg ρ_g z x) :=
  hasLipschitzGrad_lagrangian hlam (hasLipschitzGrad_regFun z hρf hf)
    (hasLipschitzGrad_regFun z hρg hg)

end RegCalculus

/-! ### Stopping criterion for approximate KKT stationarity -/

section KKTTransfer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Transfer of `(ε_p, ε_c)`-approximate KKT stationarity from a regularized subproblem to
`(ε_p + ε_p, ε_c + ε_c)`-approximate KKT stationarity for the original problem under direct
step-size bounds (valid even when `checkLam = 0`). -/
theorem isApproxKKT_of_reg_isApproxKKT_of_bounds {gf gg : E → E} {g : E → ℝ}
    {xPrev x : E} {ρ_f ρ_g lam checkLam ε_p ε_c : ℝ}
    (hρf : 0 ≤ ρ_f) (hρg : 0 ≤ ρ_g) (hlam_le : lam ≤ checkLam)
    (hkkt : IsApproxKKT (regGrad gf ρ_f xPrev) (regGrad gg ρ_g xPrev)
      (regFun g ρ_g xPrev) x lam ε_p ε_c)
    (hp : (ρ_f + checkLam * ρ_g) * ‖x - xPrev‖ ≤ ε_p)
    (hc : (checkLam * ρ_g / 2) * ‖x - xPrev‖ ^ 2 ≤ ε_c) :
    IsApproxKKT gf gg g x lam (ε_p + ε_p) (ε_c + ε_c) := by
  have hlam : 0 ≤ lam := hkkt.lam_nonneg
  have hfeas := feasible_of_regFun_nonpos hρg (mem_feasibleSet_iff.1 hkkt.feasible)
  refine ⟨?_, ?_, hlam, by linarith [hfeas.1]⟩
  · have hsplit : gf x + lam • gg x =
        (regGrad gf ρ_f xPrev x + lam • regGrad gg ρ_g xPrev x) -
          (ρ_f + lam * ρ_g) • (x - xPrev) := by
      simp only [regGrad_apply]
      module
    rw [hsplit]
    have htri := norm_sub_le (regGrad gf ρ_f xPrev x + lam • regGrad gg ρ_g xPrev x)
      ((ρ_f + lam * ρ_g) • (x - xPrev))
    rw [norm_smul, Real.norm_of_nonneg (by positivity)] at htri
    have hcoef : (ρ_f + lam * ρ_g) * ‖x - xPrev‖ ≤ (ρ_f + checkLam * ρ_g) * ‖x - xPrev‖ :=
      mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _)
    linarith [hkkt.grad_norm_le]
  · have hcompl := hkkt.compl_le
    rw [regFun_apply] at hcompl
    have hid : -g x * lam =
        -(g x + (ρ_g / 2) * ‖x - xPrev‖ ^ 2) * lam + (lam * ρ_g / 2) * ‖x - xPrev‖ ^ 2 := by
      ring
    have hquad : (lam * ρ_g / 2) * ‖x - xPrev‖ ^ 2 ≤
        (checkLam * ρ_g / 2) * ‖x - xPrev‖ ^ 2 := by
      have hsq : 0 ≤ (ρ_g / 2) * ‖x - xPrev‖ ^ 2 := by positivity
      nlinarith
    linarith

/-- Stopping criterion for approximate KKT stationarity: once the anchor step satisfies
`‖x - xPrev‖ ≤ min (ε_p / (ρ_f + checkLam * ρ_g)) (Real.sqrt (2 * ε_c / (checkLam * ρ_g)))`,
any `(ε_p, ε_c)`-KKT point `(x, lam)` for the regularized subproblem with `lam ≤ checkLam`
is `(ε_p + ε_p, ε_c + ε_c)`-KKT for the original problem. -/
theorem isApproxKKT_of_reg_isApproxKKT {gf gg : E → E} {g : E → ℝ}
    {xPrev x : E} {ρ_f ρ_g lam checkLam ε_p ε_c : ℝ}
    (hρf : 0 < ρ_f) (hρg : 0 < ρ_g) (hcheck : 0 < checkLam) (hlam_le : lam ≤ checkLam)
    (hkkt : IsApproxKKT (regGrad gf ρ_f xPrev) (regGrad gg ρ_g xPrev)
      (regFun g ρ_g xPrev) x lam ε_p ε_c)
    (hstep : ‖x - xPrev‖ ≤
      min (ε_p / (ρ_f + checkLam * ρ_g)) (Real.sqrt (2 * ε_c / (checkLam * ρ_g)))) :
    IsApproxKKT gf gg g x lam (ε_p + ε_p) (ε_c + ε_c) := by
  have hden_p : 0 < ρ_f + checkLam * ρ_g := by positivity
  have hp : (ρ_f + checkLam * ρ_g) * ‖x - xPrev‖ ≤ ε_p := by
    have h1 := hstep.trans (min_le_left _ _)
    have h2 := mul_le_mul_of_nonneg_left h1 hden_p.le
    rwa [mul_div_cancel₀ _ hden_p.ne'] at h2
  have hεc_nn : 0 ≤ ε_c := by
    have hprod : 0 ≤ -regFun g ρ_g xPrev x * lam :=
      mul_nonneg (by linarith [hkkt.feasible]) hkkt.lam_nonneg
    exact hprod.trans hkkt.compl_le
  have hden_c : 0 < checkLam * ρ_g := mul_pos hcheck hρg
  have hc : (checkLam * ρ_g / 2) * ‖x - xPrev‖ ^ 2 ≤ ε_c := by
    have h1 := hstep.trans (min_le_right _ _)
    have hsq : ‖x - xPrev‖ ^ 2 ≤ (Real.sqrt (2 * ε_c / (checkLam * ρ_g))) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [Real.sq_sqrt (div_nonneg (mul_nonneg zero_le_two hεc_nn) hden_c.le)] at hsq
    have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ checkLam * ρ_g / 2)
    have hid : (checkLam * ρ_g / 2) * (2 * ε_c / (checkLam * ρ_g)) = ε_c := by
      field_simp [hden_c.ne']
    linarith
  exact isApproxKKT_of_reg_isApproxKKT_of_bounds hρf.le hρg.le hlam_le hkkt hp hc

end KKTTransfer

/-! ### Subproblem Slater margin and extended MFCQ lower bound -/

section RegSlater

section Defs

variable {E : Type*} [NormedAddCommGroup E]

/-- Canonical global minimizer of the regularized constraint `regFun g ρ_g z`. -/
@[expose]
def regConstrMin (g : E → ℝ) (ρ_g : ℝ) (z : E) : E :=
  Classical.epsilon (fun x : E ↦ IsMinOn (regFun g ρ_g z) univ x)

/-- Definitional formula for `Papers.arxiv_2505_09349.regConstrMin`. -/
theorem regConstrMin_def (g : E → ℝ) (ρ_g : ℝ) (z : E) :
    regConstrMin g ρ_g z =
      Classical.epsilon (fun x : E ↦ IsMinOn (regFun g ρ_g z) univ x) := rfl

/-- Regularized subproblem Slater margin `-min_x (g x + (ρ_g / 2) * ‖x - z‖ ^ 2)`. -/
@[expose]
def regSlaterMargin (g : E → ℝ) (ρ_g : ℝ) (z : E) : ℝ :=
  -regFun g ρ_g z (regConstrMin g ρ_g z)

/-- Definitional formula for `Papers.arxiv_2505_09349.regSlaterMargin`. -/
theorem regSlaterMargin_def (g : E → ℝ) (ρ_g : ℝ) (z : E) :
    regSlaterMargin g ρ_g z = -regFun g ρ_g z (regConstrMin g ρ_g z) := rfl

end Defs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- When `regFun g ρ_g z` is `μ`-strongly convex (`0 < μ`) and continuous, `regConstrMin g ρ_g z`
is its global minimizer. -/
theorem isMinOn_regConstrMin_of_strongConvexOn {μ ρ_g : ℝ} {g : E → ℝ} (z : E)
    (hμ : 0 < μ) (hconv : StrongConvexOn univ μ (regFun g ρ_g z))
    (hcont : Continuous (regFun g ρ_g z)) :
    IsMinOn (regFun g ρ_g z) univ (regConstrMin g ρ_g z) := by
  obtain ⟨xStar, hxStar, _⟩ := existsUnique_isMinOn_univ_of_strongConvexOn hμ hconv hcont
  simpa [regConstrMin_def] using Classical.epsilon_spec (p := fun x : E ↦
    IsMinOn (regFun g ρ_g z) univ x) ⟨xStar, hxStar⟩

/-- When `M_g < ρ_g` and `g` has `M_g`-Lipschitz gradient `gg`, `regConstrMin g ρ_g z` globally
minimizes `regFun g ρ_g z`. -/
theorem isMinOn_regConstrMin {M_g ρ_g : ℝ} {g : E → ℝ} {gg : E → E} (z : E)
    (hρ : M_g < ρ_g) (hg : TauCeti.HasLipschitzGrad M_g g gg) :
    IsMinOn (regFun g ρ_g z) univ (regConstrMin g ρ_g z) := by
  have hcont : Continuous (regFun g ρ_g z) := by
    rw [show regFun g ρ_g z = fun x ↦ g x + (ρ_g / 2) * ‖x - z‖ ^ 2 from rfl]
    exact hg.continuous.add (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2))
  exact isMinOn_regConstrMin_of_strongConvexOn z (sub_pos.2 hρ) (strongConvexOn_regFun z hg) hcont

/-- Every point `x : E` satisfies `regFun g ρ_g z (regConstrMin g ρ_g z) ≤ regFun g ρ_g z x`
whenever `M_g < ρ_g` and `g` has `M_g`-Lipschitz gradient `gg`. -/
theorem regFun_le_of_regConstrMin {M_g ρ_g : ℝ} {g : E → ℝ} {gg : E → E} (z : E)
    (hρ : M_g < ρ_g) (hg : TauCeti.HasLipschitzGrad M_g g gg) (x : E) :
    regFun g ρ_g z (regConstrMin g ρ_g z) ≤ regFun g ρ_g z x :=
  isMinOn_regConstrMin z hρ hg (mem_univ x)

/-- Lower bound `-g z ≤ regSlaterMargin g ρ_g z` from evaluating `regFun g ρ_g z` at `z`. -/
theorem regSlaterMargin_ge_neg_g {M_g ρ_g : ℝ} {g : E → ℝ} {gg : E → E} (z : E)
    (hρ : M_g < ρ_g) (hg : TauCeti.HasLipschitzGrad M_g g gg) :
    -g z ≤ regSlaterMargin g ρ_g z := by
  have hle := regFun_le_of_regConstrMin z hρ hg z
  rw [regFun_self] at hle
  rw [regSlaterMargin_def]
  linarith

/-- Nonnegativity of `regSlaterMargin g ρ_g z` whenever `g z ≤ 0`, `M_g < ρ_g`, and `g` is
`M_g`-smooth. -/
theorem regSlaterMargin_nonneg {M_g ρ_g : ℝ} {g : E → ℝ} {gg : E → E} (z : E)
    (hρ : M_g < ρ_g) (hg : TauCeti.HasLipschitzGrad M_g g gg) (hz : g z ≤ 0) :
    0 ≤ regSlaterMargin g ρ_g z := by
  linarith [regSlaterMargin_ge_neg_g z hρ hg]

/-- **Lower bound on the regularized Slater margin under extended MFCQ**:
if `M_g < ρ_g`, `g` has `M_g`-Lipschitz gradient `gg`, `HasExtendedMFCQ g gg θ l`, and `g z ≤ 0`,
then `min θ ((ρ_g - M_g) * l ^ 2 / (2 * ρ_g ^ 2)) ≤ regSlaterMargin g ρ_g z`. -/
theorem regSlaterMargin_ge_of_hasExtendedMFCQ {M_g ρ_g θ l : ℝ} {g : E → ℝ} {gg : E → E} {z : E}
    (hρ : M_g < ρ_g) (hg : TauCeti.HasLipschitzGrad M_g g gg)
    (hmfcq : HasExtendedMFCQ g gg θ l) (hz : g z ≤ 0) :
    min θ ((ρ_g - M_g) * l ^ 2 / (2 * ρ_g ^ 2)) ≤ regSlaterMargin g ρ_g z := by
  by_cases hθ : θ ≤ -g z
  · exact (min_le_left _ _).trans (hθ.trans (regSlaterMargin_ge_neg_g z hρ hg))
  · push Not at hθ
    have hmfcq_z : l ≤ ‖gg z‖ := hmfcq.2.2 z hz (by linarith)
    have hρ_nn : 0 ≤ ρ_g := hg.nonneg.trans hρ.le
    have hρ_pos : 0 < ρ_g := hg.nonneg.trans_lt hρ
    have hreg_sm := hasLipschitzGrad_regFun z hρ_nn hg
    have hmin := isMinOn_regConstrMin z hρ hg
    have hgrad_sq := hreg_sm.norm_grad_sq_le_two_mul_sub_of_isMin hmin z
    rw [regGrad_self, regFun_self] at hgrad_sq
    have hl_sq : l ^ 2 ≤ ‖gg z‖ ^ 2 := by
      gcongr
      exact hmfcq.2.1.le
    have hsum_pos : 0 < M_g + ρ_g := by linarith [hg.nonneg]
    have hsub_le : regFun g ρ_g z (regConstrMin g ρ_g z) ≤ 0 :=
      (regFun_le_of_regConstrMin z hρ hg z).trans (by rw [regFun_self]; exact hz)
    have hdiff_le : g z - regFun g ρ_g z (regConstrMin g ρ_g z) ≤ regSlaterMargin g ρ_g z := by
      rw [regSlaterMargin_def]
      linarith
    have hl_margin : l ^ 2 ≤ 2 * (M_g + ρ_g) * regSlaterMargin g ρ_g z := by
      have hmul := mul_le_mul_of_nonneg_left hdiff_le (by positivity : 0 ≤ 2 * (M_g + ρ_g))
      linarith
    have hdiv_margin : l ^ 2 / (2 * (M_g + ρ_g)) ≤ regSlaterMargin g ρ_g z :=
      (div_le_iff₀ (by positivity)).2 (by linarith)
    have hcoef_le : (ρ_g - M_g) * l ^ 2 / (2 * ρ_g ^ 2) ≤ l ^ 2 / (2 * (M_g + ρ_g)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hsq_diff : (ρ_g - M_g) * (M_g + ρ_g) ≤ ρ_g ^ 2 := by
        nlinarith [sq_nonneg M_g]
      have hmul := mul_le_mul_of_nonneg_right hsq_diff (sq_nonneg l)
      linarith
    exact (min_le_right _ _).trans (hcoef_le.trans hdiv_margin)

end RegSlater

/-! ### Subproblem feasible diameter and dual strong concavity -/

section SubproblemDiameterAndDual

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private lemma strongConvexOn_mono {s : Set E} {μ₁ μ₂ : ℝ} {φ : E → ℝ} (hμ : μ₂ ≤ μ₁)
    (hφ : StrongConvexOn s μ₁ φ) : StrongConvexOn s μ₂ φ := by
  refine ⟨hφ.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h1 := hφ.2 hx hy ha hb hab
  have hnn : 0 ≤ a * b * ‖x - y‖ ^ 2 := by positivity
  simp only [smul_eq_mul] at h1 ⊢
  nlinarith

private lemma strongConvexOn_mono_real {s : Set ℝ} {μ₁ μ₂ : ℝ} {φ : ℝ → ℝ} (hμ : μ₂ ≤ μ₁)
    (hφ : StrongConvexOn s μ₁ φ) : StrongConvexOn s μ₂ φ := by
  refine ⟨hφ.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h1 := hφ.2 hx hy ha hb hab
  have hnn : 0 ≤ a * b * ‖x - y‖ ^ 2 := by positivity
  simp only [smul_eq_mul] at h1 ⊢
  nlinarith

/-- Quadratic distance bound from any regularized-feasible point `y` to `regConstrMin g ρ_g z`:
`‖y - regConstrMin g ρ_g z‖ ^ 2 ≤ 2 * regSlaterMargin g ρ_g z / (ρ_g - M_g)`. -/
theorem norm_sub_regConstrMin_sq_le {M_g ρ_g : ℝ} {g : E → ℝ} {gg : E → E} {z y : E}
    (hρ : M_g < ρ_g) (hg : TauCeti.HasLipschitzGrad M_g g gg) (hy : regFun g ρ_g z y ≤ 0) :
    ‖y - regConstrMin g ρ_g z‖ ^ 2 ≤ 2 * regSlaterMargin g ρ_g z / (ρ_g - M_g) := by
  have hsc := strongConvexOn_regFun z (ρ := ρ_g) hg
  have hmin := isMinOn_regConstrMin z hρ hg
  have hq := hsc.half_mul_norm_sub_sq_le_of_isMin hmin y
  have hμ : 0 < ρ_g - M_g := sub_pos.2 hρ
  rw [le_div_iff₀ hμ, regSlaterMargin_def]
  linarith

/-- Squared diameter bound for the regularized feasible set: if `regFun g ρ_g z y ≤ 0` and
`regFun g ρ_g z w ≤ 0`, then `‖y - w‖ ^ 2 ≤ 8 * regSlaterMargin g ρ_g z / (ρ_g - M_g)`. -/
theorem diam_regFeasibleSet_sq_le {M_g ρ_g : ℝ} {g : E → ℝ} {gg : E → E} {z y w : E}
    (hρ : M_g < ρ_g) (hg : TauCeti.HasLipschitzGrad M_g g gg)
    (hy : regFun g ρ_g z y ≤ 0) (hw : regFun g ρ_g z w ≤ 0) :
    ‖y - w‖ ^ 2 ≤ 8 * regSlaterMargin g ρ_g z / (ρ_g - M_g) := by
  set xHat := regConstrMin g ρ_g z
  have h1 := norm_sub_regConstrMin_sq_le hρ hg hy
  have h2 := norm_sub_regConstrMin_sq_le hρ hg hw
  have htri : ‖y - w‖ ≤ ‖y - xHat‖ + ‖w - xHat‖ := by
    rw [show y - w = (y - xHat) - (w - xHat) by abel]
    exact norm_sub_le _ _
  have hsq : ‖y - w‖ ^ 2 ≤ 2 * ‖y - xHat‖ ^ 2 + 2 * ‖w - xHat‖ ^ 2 := by
    have hpow := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖y - xHat‖ - ‖w - xHat‖)]
  linarith [show 2 * (2 * regSlaterMargin g ρ_g z / (ρ_g - M_g)) +
    2 * (2 * regSlaterMargin g ρ_g z / (ρ_g - M_g)) =
    8 * regSlaterMargin g ρ_g z / (ρ_g - M_g) by ring]

/-- Sharp local dual strong concavity on `Icc lamLo lamHi` for the regularized subproblem,
yielding modulus
`regSlaterMargin g ρ_g z * (ρ_g - M_g) / (8 * ((M_f + ρ_f) + lamHi * (M_g + ρ_g)))`. -/
theorem strongConvexOn_neg_dualFun_reg_Icc_sharp {M_f M_g ρ_f ρ_g lamLo lamHi : ℝ}
    {f g : E → ℝ} {gf gg : E → E} {z : E}
    (hρf : M_f < ρ_f) (hρg : M_g < ρ_g)
    (hf : TauCeti.HasLipschitzGrad M_f f gf) (hg : TauCeti.HasLipschitzGrad M_g g gg)
    (hβ : 0 < regSlaterMargin g ρ_g z) (hlo : 0 ≤ lamLo) (hlohi : lamLo ≤ lamHi)
    (hband : ∀ lam ∈ Icc lamLo lamHi,
      -(regSlaterMargin g ρ_g z) / 2 ≤
        regFun g ρ_g z (primalOpt (regFun f ρ_f z) (regFun g ρ_g z) lam))
    (hfeas : ∀ lam ∈ Icc lamLo lamHi,
      primalOpt (regFun f ρ_f z) (regFun g ρ_g z) lam ∈ feasibleSet (regFun g ρ_g z)) :
    StrongConvexOn (Icc lamLo lamHi)
      (regSlaterMargin g ρ_g z * (ρ_g - M_g) / (8 * ((M_f + ρ_f) + lamHi * (M_g + ρ_g))))
      (fun lam ↦ -dualFun (regFun f ρ_f z) (regFun g ρ_g z) lam) := by
  have hρf_nn : 0 ≤ ρ_f := hf.nonneg.trans hρf.le
  have hρg_nn : 0 ≤ ρ_g := hg.nonneg.trans hρg.le
  have hlamHi : 0 ≤ lamHi := hlo.trans hlohi
  have hML : 0 < (M_f + ρ_f) + lamHi * (M_g + ρ_g) := by
    have h1 : 0 < M_f + ρ_f := by linarith [hf.nonneg]
    have h2 : 0 ≤ lamHi * (M_g + ρ_g) := mul_nonneg hlamHi (by linarith [hg.nonneg])
    linarith
  let β : ℝ := regSlaterMargin g ρ_g z
  let R : ℝ := Real.sqrt (2 * β / (ρ_g - M_g))
  have hμg : 0 < ρ_g - M_g := sub_pos.2 hρg
  have hR_pos : 0 < R := Real.sqrt_pos.2 (div_pos (mul_pos zero_lt_two hβ) hμg)
  have hf_sc := strongConvexOn_regFun z (ρ := ρ_f) hf
  have hf_sm := hasLipschitzGrad_regFun z hρf_nn hf
  have hg_conv : ConvexOn ℝ univ (regFun g ρ_g z) :=
    (strongConvexOn_regFun z (ρ := ρ_g) hg).convexOn fun _ ↦ by positivity
  have hg_sm := hasLipschitzGrad_regFun z hρg_nn hg
  have hsl : HasSlaterPoint (regFun g ρ_g z) (regConstrMin g ρ_g z) β :=
    ⟨hβ, by simp [β, regSlaterMargin_def]⟩
  have hdist : ∀ lam ∈ Icc lamLo lamHi,
      ‖primalOpt (regFun f ρ_f z) (regFun g ρ_g z) lam - regConstrMin g ρ_g z‖ ≤ R :=
    fun lam hlam ↦ by
      have hsq := norm_sub_regConstrMin_sq_le hρg hg (mem_feasibleSet_iff.1 (hfeas lam hlam))
      exact Real.le_sqrt_of_sq_le hsq
  have hsc := strongConvexOn_neg_dualFun_Icc_of_slater (sub_pos.2 hρf) hlo hR_pos hML
    hf_sc hf_sm hg_conv hg_sm hsl hband hdist
  have hR_sq : R ^ 2 = 2 * β / (ρ_g - M_g) :=
    Real.sq_sqrt (div_nonneg (mul_nonneg zero_le_two hβ.le) hμg.le)
  have heq : β ^ 2 / (4 * R ^ 2 * ((M_f + ρ_f) + lamHi * (M_g + ρ_g))) =
      β * (ρ_g - M_g) / (8 * ((M_f + ρ_f) + lamHi * (M_g + ρ_g))) := by
    rw [hR_sq]
    field_simp [hμg.ne', hML.ne']
    ring
  rwa [heq] at hsc

/-- Local dual strong concavity on `Icc lamLo lamHi` for the regularized subproblem, with
modulus `regSlaterMargin g ρ_g z * (ρ_g - M_g) / (32 * ((M_f + ρ_f) + lamHi * (M_g + ρ_g)))`. -/
theorem strongConvexOn_neg_dualFun_reg_Icc {M_f M_g ρ_f ρ_g lamLo lamHi : ℝ}
    {f g : E → ℝ} {gf gg : E → E} {z : E}
    (hρf : M_f < ρ_f) (hρg : M_g < ρ_g)
    (hf : TauCeti.HasLipschitzGrad M_f f gf) (hg : TauCeti.HasLipschitzGrad M_g g gg)
    (hβ : 0 < regSlaterMargin g ρ_g z) (hlo : 0 ≤ lamLo) (hlohi : lamLo ≤ lamHi)
    (hband : ∀ lam ∈ Icc lamLo lamHi,
      -(regSlaterMargin g ρ_g z) / 2 ≤
        regFun g ρ_g z (primalOpt (regFun f ρ_f z) (regFun g ρ_g z) lam))
    (hfeas : ∀ lam ∈ Icc lamLo lamHi,
      primalOpt (regFun f ρ_f z) (regFun g ρ_g z) lam ∈ feasibleSet (regFun g ρ_g z)) :
    StrongConvexOn (Icc lamLo lamHi)
      (regSlaterMargin g ρ_g z * (ρ_g - M_g) / (32 * ((M_f + ρ_f) + lamHi * (M_g + ρ_g))))
      (fun lam ↦ -dualFun (regFun f ρ_f z) (regFun g ρ_g z) lam) := by
  have hsharp := strongConvexOn_neg_dualFun_reg_Icc_sharp hρf hρg hf hg hβ hlo hlohi hband hfeas
  have hlamHi : 0 ≤ lamHi := hlo.trans hlohi
  have hML : 0 < (M_f + ρ_f) + lamHi * (M_g + ρ_g) := by
    have h1 : 0 < M_f + ρ_f := by linarith [hf.nonneg]
    have h2 : 0 ≤ lamHi * (M_g + ρ_g) := mul_nonneg hlamHi (by linarith [hg.nonneg])
    linarith
  have hnum : 0 ≤ regSlaterMargin g ρ_g z * (ρ_g - M_g) :=
    mul_nonneg hβ.le (sub_pos.2 hρg).le
  have hle : regSlaterMargin g ρ_g z * (ρ_g - M_g) /
        (32 * ((M_f + ρ_f) + lamHi * (M_g + ρ_g))) ≤
      regSlaterMargin g ρ_g z * (ρ_g - M_g) /
        (8 * ((M_f + ρ_f) + lamHi * (M_g + ρ_g))) :=
    div_le_div_of_nonneg_left hnum (by positivity) (by linarith)
  exact strongConvexOn_mono_real hle hsharp

end SubproblemDiameterAndDual

/-! ### Repaired warm-start safety lemmas -/

section SafetyNormed

variable {E : Type*} [NormedAddCommGroup E]

private lemma reg_prev_quad_le {g : E → ℝ} {ρ_f ρ_g lamPrev : ℝ} {xPrev2 xPrev : E}
    (hρg : 0 < ρ_g) (hlam : 0 ≤ lamPrev) (hρf_nn : 0 ≤ ρ_f)
    (hfeasPrev : regFun g ρ_g xPrev2 xPrev ≤ 0) :
    (ρ_f + lamPrev * ρ_g) / 2 * ‖xPrev - xPrev2‖ ^ 2 ≤ (ρ_f / ρ_g + lamPrev) * (-g xPrev) := by
  have hprev_quad := (feasible_of_regFun_nonpos hρg.le hfeasPrev).2
  have hmul := mul_le_mul_of_nonneg_left hprev_quad (by positivity : 0 ≤ ρ_f / ρ_g + lamPrev)
  have hid : (ρ_f / ρ_g + lamPrev) * ((ρ_g / 2) * ‖xPrev - xPrev2‖ ^ 2) =
      (ρ_f + lamPrev * ρ_g) / 2 * ‖xPrev - xPrev2‖ ^ 2 := by
    field_simp [hρg.ne']
  linarith

private lemma weighted_triangle_sq_le (u v w : E) :
    ‖u - w‖ ^ 2 ≤ 3 * ‖u - v‖ ^ 2 + (3 / 2 : ℝ) * ‖v - w‖ ^ 2 := by
  have htri : ‖u - w‖ ≤ ‖u - v‖ + ‖v - w‖ := norm_sub_le_norm_sub_add_norm_sub u v w
  have hpow := pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (2 * ‖u - v‖ - ‖v - w‖)]

private lemma norm_sub_sq_diff_le (u v w : E) :
    ‖u - w‖ ^ 2 - ‖v - w‖ ^ 2 - ‖u - v‖ ^ 2 ≤ ‖u - v‖ ^ 2 + ‖v - w‖ ^ 2 := by
  have htri : ‖u - w‖ ≤ ‖u - v‖ + ‖v - w‖ := norm_sub_le_norm_sub_add_norm_sub u v w
  have hpow := pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (‖u - v‖ - ‖v - w‖)]

/-- **Repaired first warm-start safety lemma**: if `xPrev` is an `ηPrev`-optimal point of the
previous regularized Lagrangian `regLagrangian f g ρ_f ρ_g xPrev2 · lamPrev` with
`regFun g ρ_g xPrev2 xPrev ≤ 0` and `g xPrev < 0`, and
`2 * lamPrev + ρ_f / ρ_g + ηPrev / (-g xPrev) ≤ checkLam`, then every point `x` achieving
descent `regLagrangian f g ρ_f ρ_g xPrev x checkLam ≤ regLagrangian f g ρ_f ρ_g xPrev xPrev
checkLam` is feasible for the original constraint (`x ∈ feasibleSet g`). -/
theorem mem_feasibleSet_of_regLagrangian_descent {f g : E → ℝ} {ρ_f ρ_g lamPrev ηPrev checkLam : ℝ}
    {xPrev2 xPrev x : E} (hρf : 0 < ρ_f) (hρg : 0 < ρ_g) (hlam : 0 ≤ lamPrev) (hη : 0 ≤ ηPrev)
    (hgPrev : g xPrev < 0) (hfeasPrev : regFun g ρ_g xPrev2 xPrev ≤ 0)
    (hopt : ∀ y : E,
      regLagrangian f g ρ_f ρ_g xPrev2 xPrev lamPrev ≤
        regLagrangian f g ρ_f ρ_g xPrev2 y lamPrev + ηPrev)
    (hcheckLam : 2 * lamPrev + ρ_f / ρ_g + ηPrev / (-g xPrev) ≤ checkLam)
    (hdesc : regLagrangian f g ρ_f ρ_g xPrev x checkLam ≤
      regLagrangian f g ρ_f ρ_g xPrev xPrev checkLam) :
    x ∈ feasibleSet g := by
  have hopt_x := hopt x
  simp only [regLagrangian_apply, mul_add] at hopt_x hdesc
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, add_zero] at hdesc
  have hnorm_u : ‖x - xPrev2‖ ^ 2 - ‖xPrev - xPrev2‖ ^ 2 ≤
      2 * ‖x - xPrev‖ ^ 2 + ‖xPrev - xPrev2‖ ^ 2 := by
    have htri : ‖x - xPrev2‖ ≤ ‖x - xPrev‖ + ‖xPrev - xPrev2‖ := by
      rw [show x - xPrev2 = (x - xPrev) + (xPrev - xPrev2) by abel]
      exact norm_add_le _ _
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖x - xPrev‖ - ‖xPrev - xPrev2‖)]
  have hcoef_nn : 0 ≤ (ρ_f + lamPrev * ρ_g) / 2 := by positivity
  have hnorm_scaled := mul_le_mul_of_nonneg_left hnorm_u hcoef_nn
  have hexp_norm : (ρ_f + lamPrev * ρ_g) / 2 * (‖x - xPrev2‖ ^ 2 - ‖xPrev - xPrev2‖ ^ 2) =
      (ρ_f / 2 * ‖x - xPrev2‖ ^ 2 + lamPrev * (ρ_g / 2 * ‖x - xPrev2‖ ^ 2)) -
        (ρ_f / 2 * ‖xPrev - xPrev2‖ ^ 2 + lamPrev * (ρ_g / 2 * ‖xPrev - xPrev2‖ ^ 2)) := by
    ring
  have hquad_rhs : (ρ_f + lamPrev * ρ_g) / 2 * (2 * ‖x - xPrev‖ ^ 2 + ‖xPrev - xPrev2‖ ^ 2) =
      (ρ_f + lamPrev * ρ_g) * ‖x - xPrev‖ ^ 2 +
        (ρ_f + lamPrev * ρ_g) / 2 * ‖xPrev - xPrev2‖ ^ 2 := by
    ring
  have hnegPrev : 0 < -g xPrev := neg_pos.2 hgPrev
  have hdiff_lam : 0 < checkLam - lamPrev := by
    have h1 : 0 ≤ ηPrev / (-g xPrev) := div_nonneg hη hnegPrev.le
    have h2 : 0 < ρ_f / ρ_g := div_pos hρf hρg
    linarith
  have hlam_base : 2 * lamPrev + ρ_f / ρ_g ≤ checkLam := by
    have h1 : 0 ≤ ηPrev / (-g xPrev) := div_nonneg hη hnegPrev.le
    linarith
  have hu_nonpos : (ρ_f + lamPrev * ρ_g) * ‖x - xPrev‖ ^ 2 -
      (ρ_f / 2 + checkLam * (ρ_g / 2)) * ‖x - xPrev‖ ^ 2 ≤ 0 := by
    have hle : ρ_f + lamPrev * ρ_g ≤ ρ_f / 2 + checkLam * (ρ_g / 2) := by
      have hmul := mul_le_mul_of_nonneg_right hlam_base hρg.le
      rw [add_mul, div_mul_cancel₀ _ hρg.ne'] at hmul
      linarith
    nlinarith [sq_nonneg ‖x - xPrev‖]
  have hv_le := reg_prev_quad_le hρg hlam hρf.le hfeasPrev
  have hη_le : (2 * lamPrev + ρ_f / ρ_g - checkLam) * (-g xPrev) + ηPrev ≤ 0 := by
    have hmul := mul_le_mul_of_nonneg_right hcheckLam hnegPrev.le
    rw [add_mul, div_mul_cancel₀ _ hnegPrev.ne'] at hmul
    linarith
  have hgx_prod : (checkLam - lamPrev) * g x ≤ 0 := by
    have hcomb : (checkLam - lamPrev) * g x =
        (checkLam * g x + checkLam * (ρ_g / 2 * ‖x - xPrev‖ ^ 2)) -
          (lamPrev * g x) - checkLam * (ρ_g / 2 * ‖x - xPrev‖ ^ 2) := by
      ring
    have hrhs_eq : (ρ_f / ρ_g + lamPrev) * (-g xPrev) + (checkLam - lamPrev) * g xPrev =
        (2 * lamPrev + ρ_f / ρ_g - checkLam) * (-g xPrev) := by
      ring
    linarith
  exact mem_feasibleSet_iff.2 (nonpos_of_mul_nonpos_right hgx_prod hdiff_lam)

/-- Corollary of `mem_feasibleSet_of_regLagrangian_descent` using the subproblem step norm
`2 * ηPrev / (ρ_g * ‖xPrev - xPrev2‖ ^ 2)` in place of `-g xPrev` whenever `xPrev ≠ xPrev2`. -/
theorem mem_feasibleSet_of_regLagrangian_descent_of_ne
    {f g : E → ℝ} {ρ_f ρ_g lamPrev ηPrev checkLam : ℝ} {xPrev2 xPrev x : E}
    (hρf : 0 < ρ_f) (hρg : 0 < ρ_g) (hlam : 0 ≤ lamPrev) (hη : 0 ≤ ηPrev)
    (hne : xPrev ≠ xPrev2) (hfeasPrev : regFun g ρ_g xPrev2 xPrev ≤ 0)
    (hopt : ∀ y : E,
      regLagrangian f g ρ_f ρ_g xPrev2 xPrev lamPrev ≤
        regLagrangian f g ρ_f ρ_g xPrev2 y lamPrev + ηPrev)
    (hcheckLam : 2 * lamPrev + ρ_f / ρ_g + 2 * ηPrev / (ρ_g * ‖xPrev - xPrev2‖ ^ 2) ≤ checkLam)
    (hdesc : regLagrangian f g ρ_f ρ_g xPrev x checkLam ≤
      regLagrangian f g ρ_f ρ_g xPrev xPrev checkLam) :
    x ∈ feasibleSet g := by
  have hnorm_pos : 0 < ‖xPrev - xPrev2‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.2 hne)
  have hprev_quad := (feasible_of_regFun_nonpos hρg.le hfeasPrev).2
  have hgPrev : g xPrev < 0 := by
    have hpos : 0 < (ρ_g / 2) * ‖xPrev - xPrev2‖ ^ 2 := by positivity
    linarith
  have hden_pos : 0 < ρ_g / 2 * ‖xPrev - xPrev2‖ ^ 2 := by positivity
  have hdiv : ηPrev / (-g xPrev) ≤ 2 * ηPrev / (ρ_g * ‖xPrev - xPrev2‖ ^ 2) := by
    have h1 := div_le_div_of_nonneg_left hη hden_pos hprev_quad
    have hid : ηPrev / (ρ_g / 2 * ‖xPrev - xPrev2‖ ^ 2) =
        2 * ηPrev / (ρ_g * ‖xPrev - xPrev2‖ ^ 2) := by
      field_simp [hρg.ne', hnorm_pos.ne']
    linarith
  exact mem_feasibleSet_of_regLagrangian_descent hρf hρg hlam hη hgPrev hfeasPrev hopt
    (by linarith) hdesc

end SafetyNormed

section SafetyInner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma regFun_safety_core {M_f M_g ρ_f ρ_g lamPrev ηPrev checkEta checkLam : ℝ}
    {f g : E → ℝ} {gf gg : E → E} {xPrev2 xPrev xStarPrev xStarCheck xCheck : E}
    (hρf : 0 < ρ_f) (hρg : 0 < ρ_g) (hμf : ρ_f / 2 ≤ ρ_f - M_f) (hμg : ρ_g / 2 ≤ ρ_g - M_g)
    (hf : TauCeti.HasLipschitzGrad M_f f gf) (hg : TauCeti.HasLipschitzGrad M_g g gg)
    (hlam : 0 ≤ lamPrev)
    (hfeasPrev : regFun g ρ_g xPrev2 xPrev ≤ 0)
    (hminPrev : IsMinOn (fun y ↦ regLagrangian f g ρ_f ρ_g xPrev2 y lamPrev) univ xStarPrev)
    (hsubPrev : regLagrangian f g ρ_f ρ_g xPrev2 xPrev lamPrev -
      regLagrangian f g ρ_f ρ_g xPrev2 xStarPrev lamPrev ≤ ηPrev)
    (hminCheck : IsMinOn (fun y ↦ regLagrangian f g ρ_f ρ_g xPrev y checkLam) univ xStarCheck)
    (hsubCheck : regLagrangian f g ρ_f ρ_g xPrev xCheck checkLam -
      regLagrangian f g ρ_f ρ_g xPrev xStarCheck checkLam ≤ checkEta)
    (hcheckLam_base : 2 * lamPrev + ρ_f / ρ_g ≤ checkLam) :
    (checkLam - lamPrev) * regFun g ρ_g xPrev xCheck ≤
      (2 * lamPrev + ρ_f / ρ_g - checkLam) * (-g xPrev) + 3 * (ηPrev + checkEta) := by
  have hcheck_nn : 0 ≤ checkLam := by
    have hdiv : 0 < ρ_f / ρ_g := div_pos hρf hρg
    linarith
  have hscPrev := strongConvexOn_regLagrangian (ρ_f := ρ_f) (ρ_g := ρ_g) xPrev2 hlam hf hg
  have hscCheck := strongConvexOn_regLagrangian (ρ_f := ρ_f) (ρ_g := ρ_g) xPrev hcheck_nn hf hg
  let μPrev : ℝ := (ρ_f - M_f) + lamPrev * (ρ_g - M_g)
  let μCheck : ℝ := (ρ_f - M_f) + checkLam * (ρ_g - M_g)
  have hμPrev_nn : 0 ≤ μPrev := by
    have h1 : 0 ≤ ρ_f - M_f := by linarith
    have h2 : 0 ≤ ρ_g - M_g := by linarith
    positivity
  have hμCheck_nn : 0 ≤ μCheck := by
    have h1 : 0 ≤ ρ_f - M_f := by linarith
    have h2 : 0 ≤ ρ_g - M_g := by linarith
    positivity
  have hq1 := hscPrev.half_mul_norm_sub_sq_le_of_isMin hminPrev xCheck
  have hq2 := hscPrev.half_mul_norm_sub_sq_le_of_isMin hminPrev xPrev
  have hq3 := hscCheck.half_mul_norm_sub_sq_le_of_isMin hminCheck xPrev
  have hq4 := hscCheck.half_mul_norm_sub_sq_le_of_isMin hminCheck xCheck
  have htriPrev := weighted_triangle_sq_le xPrev xStarPrev xCheck
  rw [norm_sub_rev xPrev xCheck, norm_sub_rev xStarPrev xCheck] at htriPrev
  have htriCheck := weighted_triangle_sq_le xCheck xStarCheck xPrev
  rw [norm_sub_rev xStarCheck xPrev] at htriCheck
  have hlbPrev : μPrev / 3 * ‖xCheck - xPrev‖ ^ 2 ≤
      regLagrangian f g ρ_f ρ_g xPrev2 xCheck lamPrev -
        regLagrangian f g ρ_f ρ_g xPrev2 xPrev lamPrev + 3 * ηPrev := by
    have hmul := mul_le_mul_of_nonneg_left htriPrev (by positivity : 0 ≤ μPrev / 3)
    linarith
  have hlbCheck : μCheck / 3 * ‖xCheck - xPrev‖ ^ 2 ≤
      regLagrangian f g ρ_f ρ_g xPrev xPrev checkLam -
        regLagrangian f g ρ_f ρ_g xPrev xCheck checkLam + 3 * checkEta := by
    have hmul := mul_le_mul_of_nonneg_left htriCheck (by positivity : 0 ≤ μCheck / 3)
    linarith
  have hμ_sum : (ρ_f + lamPrev * ρ_g) / 2 ≤ (μPrev + μCheck) / 3 := by
    have hcheck_mul : ρ_f + 2 * lamPrev * ρ_g ≤ checkLam * ρ_g := by
      have hmul := mul_le_mul_of_nonneg_right hcheckLam_base hρg.le
      rw [add_mul, div_mul_cancel₀ _ hρg.ne'] at hmul
      linarith
    have h1 : (ρ_f + lamPrev * ρ_g) / 2 ≤ μPrev := by
      have hmul : lamPrev * (ρ_g / 2) ≤ lamPrev * (ρ_g - M_g) :=
        mul_le_mul_of_nonneg_left hμg hlam
      dsimp only [μPrev]
      linarith
    have h2 : ρ_f + lamPrev * ρ_g ≤ μCheck := by
      have hmul : checkLam * (ρ_g / 2) ≤ checkLam * (ρ_g - M_g) :=
        mul_le_mul_of_nonneg_left hμg hcheck_nn
      dsimp only [μCheck]
      linarith
    linarith
  have hsum_lag := add_le_add hlbPrev hlbCheck
  simp only [regLagrangian_apply, mul_add] at hsum_lag
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, add_zero] at hsum_lag
  have hnorm_u := norm_sub_sq_diff_le xCheck xPrev xPrev2
  have hcoef_nn : 0 ≤ (ρ_f + lamPrev * ρ_g) / 2 := by positivity
  have hnorm_scaled := mul_le_mul_of_nonneg_left hnorm_u hcoef_nn
  have hexp_norm : (ρ_f + lamPrev * ρ_g) / 2 *
        (‖xCheck - xPrev2‖ ^ 2 - ‖xPrev - xPrev2‖ ^ 2 - ‖xCheck - xPrev‖ ^ 2) =
      (ρ_f / 2 * ‖xCheck - xPrev2‖ ^ 2 + lamPrev * (ρ_g / 2 * ‖xCheck - xPrev2‖ ^ 2)) -
        (ρ_f / 2 * ‖xPrev - xPrev2‖ ^ 2 + lamPrev * (ρ_g / 2 * ‖xPrev - xPrev2‖ ^ 2)) -
        (ρ_f / 2 * ‖xCheck - xPrev‖ ^ 2 + lamPrev * (ρ_g / 2 * ‖xCheck - xPrev‖ ^ 2)) := by
    ring
  have hv_le := reg_prev_quad_le hρg hlam hρf.le hfeasPrev
  have hb_nonpos : (ρ_f + lamPrev * ρ_g) / 2 * ‖xCheck - xPrev‖ ^ 2 ≤
      (μPrev + μCheck) / 3 * ‖xCheck - xPrev‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hμ_sum (sq_nonneg _)
  have hcomb_eq : (checkLam - lamPrev) * (g xCheck + ρ_g / 2 * ‖xCheck - xPrev‖ ^ 2) =
      ((checkLam * g xCheck + checkLam * (ρ_g / 2 * ‖xCheck - xPrev‖ ^ 2)) - checkLam * g xPrev) -
        (lamPrev * g xCheck - lamPrev * g xPrev) +
        (checkLam - lamPrev) * g xPrev - lamPrev * (ρ_g / 2 * ‖xCheck - xPrev‖ ^ 2) := by
    ring
  have hquad_rhs : (ρ_f + lamPrev * ρ_g) / 2 * (‖xCheck - xPrev‖ ^ 2 + ‖xPrev - xPrev2‖ ^ 2) =
      (ρ_f / 2 * ‖xCheck - xPrev‖ ^ 2 + lamPrev * (ρ_g / 2 * ‖xCheck - xPrev‖ ^ 2)) +
        (ρ_f + lamPrev * ρ_g) / 2 * ‖xPrev - xPrev2‖ ^ 2 := by
    ring
  have hrhs_eq : (ρ_f / ρ_g + lamPrev) * (-g xPrev) + (checkLam - lamPrev) * g xPrev =
      (2 * lamPrev + ρ_f / ρ_g - checkLam) * (-g xPrev) := by
    ring
  rw [regFun_apply]
  linarith

/-- **Repaired second safety lemma (exact minimizer form)**: if `ρ_f / 2 ≤ ρ_f - M_f`,
`ρ_g / 2 ≤ ρ_g - M_g`, `2 * lamPrev + ρ_f / ρ_g ≤ checkLam`, and `xPrev` and `xCheck` exactly
minimize the previous and current regularized Lagrangians, then `xCheck` is strictly feasible
for the regularized constraint (`regFun g ρ_g xPrev xCheck < 0`). -/
theorem regFun_neg_of_exact_min {M_f M_g ρ_f ρ_g lamPrev checkLam : ℝ}
    {f g : E → ℝ} {gf gg : E → E} {xPrev2 xPrev xCheck : E}
    (hρf : 0 < ρ_f) (hρg : 0 < ρ_g) (hμf : ρ_f / 2 ≤ ρ_f - M_f) (hμg : ρ_g / 2 ≤ ρ_g - M_g)
    (hf : TauCeti.HasLipschitzGrad M_f f gf) (hg : TauCeti.HasLipschitzGrad M_g g gg)
    (hlam : 0 ≤ lamPrev) (hgPrev : g xPrev < 0) (hfeasPrev : regFun g ρ_g xPrev2 xPrev ≤ 0)
    (hminPrev : IsMinOn (fun y ↦ regLagrangian f g ρ_f ρ_g xPrev2 y lamPrev) univ xPrev)
    (hcheckLam : 2 * lamPrev + ρ_f / ρ_g ≤ checkLam)
    (hminCheck : IsMinOn (fun y ↦ regLagrangian f g ρ_f ρ_g xPrev y checkLam) univ xCheck) :
    regFun g ρ_g xPrev xCheck < 0 := by
  by_cases hxeq : xCheck = xPrev
  · rw [hxeq, regFun_self]
    exact hgPrev
  · have hcheck_nn : 0 ≤ checkLam := by
      have hdiv : 0 < ρ_f / ρ_g := div_pos hρf hρg
      linarith
    have hdiff_lam : 0 < checkLam - lamPrev := by
      have hdiv : 0 < ρ_f / ρ_g := div_pos hρf hρg
      linarith
    have hscPrev := strongConvexOn_regLagrangian (ρ_f := ρ_f) (ρ_g := ρ_g) xPrev2 hlam hf hg
    have hscCheck := strongConvexOn_regLagrangian (ρ_f := ρ_f) (ρ_g := ρ_g) xPrev hcheck_nn hf hg
    let μPrev : ℝ := (ρ_f - M_f) + lamPrev * (ρ_g - M_g)
    let μCheck : ℝ := (ρ_f - M_f) + checkLam * (ρ_g - M_g)
    have hq1 := hscPrev.half_mul_norm_sub_sq_le_of_isMin hminPrev xCheck
    have hq2 := hscCheck.half_mul_norm_sub_sq_le_of_isMin hminCheck xPrev
    rw [norm_sub_rev xPrev xCheck] at hq2
    have hμ_sum : (3 / 2 : ℝ) * (ρ_f + lamPrev * ρ_g) ≤ μPrev + μCheck := by
      have hcheck_mul : ρ_f + 2 * lamPrev * ρ_g ≤ checkLam * ρ_g := by
        have hmul := mul_le_mul_of_nonneg_right hcheckLam hρg.le
        rw [add_mul, div_mul_cancel₀ _ hρg.ne'] at hmul
        linarith
      have h1 : (ρ_f + lamPrev * ρ_g) / 2 ≤ μPrev := by
        have hmul : lamPrev * (ρ_g / 2) ≤ lamPrev * (ρ_g - M_g) :=
          mul_le_mul_of_nonneg_left hμg hlam
        dsimp only [μPrev]
        linarith
      have h2 : ρ_f + lamPrev * ρ_g ≤ μCheck := by
        have hmul : checkLam * (ρ_g / 2) ≤ checkLam * (ρ_g - M_g) :=
          mul_le_mul_of_nonneg_left hμg hcheck_nn
        dsimp only [μCheck]
        linarith
      linarith
    have hsum_lag := add_le_add hq1 hq2
    simp only [regLagrangian_apply, mul_add] at hsum_lag
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, add_zero] at hsum_lag
    have hnorm_u := norm_sub_sq_diff_le xCheck xPrev xPrev2
    have hcoef_nn : 0 ≤ (ρ_f + lamPrev * ρ_g) / 2 := by positivity
    have hnorm_scaled := mul_le_mul_of_nonneg_left hnorm_u hcoef_nn
    have hexp_norm : (ρ_f + lamPrev * ρ_g) / 2 *
          (‖xCheck - xPrev2‖ ^ 2 - ‖xPrev - xPrev2‖ ^ 2 - ‖xCheck - xPrev‖ ^ 2) =
        (ρ_f / 2 * ‖xCheck - xPrev2‖ ^ 2 + lamPrev * (ρ_g / 2 * ‖xCheck - xPrev2‖ ^ 2)) -
          (ρ_f / 2 * ‖xPrev - xPrev2‖ ^ 2 + lamPrev * (ρ_g / 2 * ‖xPrev - xPrev2‖ ^ 2)) -
          (ρ_f / 2 * ‖xCheck - xPrev‖ ^ 2 + lamPrev * (ρ_g / 2 * ‖xCheck - xPrev‖ ^ 2)) := by
      ring
    have hv_le := reg_prev_quad_le hρg hlam hρf.le hfeasPrev
    have hgap_pos : 0 < (ρ_f + lamPrev * ρ_g) / 4 * ‖xCheck - xPrev‖ ^ 2 := by
      have hnorm_pos : 0 < ‖xCheck - xPrev‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.2 hxeq)
      positivity
    have hb_strict : (ρ_f + lamPrev * ρ_g) / 2 * ‖xCheck - xPrev‖ ^ 2 <
        (μPrev + μCheck) / 2 * ‖xCheck - xPrev‖ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right hμ_sum (sq_nonneg ‖xCheck - xPrev‖)
      linarith
    have hcomb_eq : (checkLam - lamPrev) * (g xCheck + ρ_g / 2 * ‖xCheck - xPrev‖ ^ 2) =
        ((checkLam * g xCheck + checkLam * (ρ_g / 2 * ‖xCheck - xPrev‖ ^ 2)) -
          checkLam * g xPrev) - (lamPrev * g xCheck - lamPrev * g xPrev) +
          (checkLam - lamPrev) * g xPrev - lamPrev * (ρ_g / 2 * ‖xCheck - xPrev‖ ^ 2) := by
      ring
    have hquad_rhs : (ρ_f + lamPrev * ρ_g) / 2 * (‖xCheck - xPrev‖ ^ 2 + ‖xPrev - xPrev2‖ ^ 2) =
        (ρ_f / 2 * ‖xCheck - xPrev‖ ^ 2 + lamPrev * (ρ_g / 2 * ‖xCheck - xPrev‖ ^ 2)) +
          (ρ_f + lamPrev * ρ_g) / 2 * ‖xPrev - xPrev2‖ ^ 2 := by
      ring
    have hrhs_eq : (ρ_f / ρ_g + lamPrev) * (-g xPrev) + (checkLam - lamPrev) * g xPrev =
        (2 * lamPrev + ρ_f / ρ_g - checkLam) * (-g xPrev) := by
      ring
    have hneg_prod : (checkLam - lamPrev) * regFun g ρ_g xPrev xCheck < 0 := by
      have hbase_le : (2 * lamPrev + ρ_f / ρ_g - checkLam) * (-g xPrev) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (neg_pos.2 hgPrev).le
      rw [regFun_apply]
      linarith
    exact neg_of_mul_neg_right hneg_prod hdiff_lam.le

/-- **Repaired second safety lemma (approximate minimizer form, strict)**: under
`ρ_f / 2 ≤ ρ_f - M_f`, `ρ_g / 2 ≤ ρ_g - M_g`, suboptimality gaps `ηPrev, checkEta ≥ 0`, and
`2 * lamPrev + ρ_f / ρ_g + 3 * (ηPrev + checkEta) / (-g xPrev) < checkLam`, the approximate
minimizer `xCheck` is strictly feasible for the regularized constraint
(`regFun g ρ_g xPrev xCheck < 0`). -/
theorem regFun_neg_of_approx_min {M_f M_g ρ_f ρ_g lamPrev ηPrev checkEta checkLam : ℝ}
    {f g : E → ℝ} {gf gg : E → E} {xPrev2 xPrev xStarPrev xStarCheck xCheck : E}
    (hρf : 0 < ρ_f) (hρg : 0 < ρ_g) (hμf : ρ_f / 2 ≤ ρ_f - M_f) (hμg : ρ_g / 2 ≤ ρ_g - M_g)
    (hf : TauCeti.HasLipschitzGrad M_f f gf) (hg : TauCeti.HasLipschitzGrad M_g g gg)
    (hlam : 0 ≤ lamPrev) (hη : 0 ≤ ηPrev) (hcheckEta : 0 ≤ checkEta)
    (hgPrev : g xPrev < 0) (hfeasPrev : regFun g ρ_g xPrev2 xPrev ≤ 0)
    (hminPrev : IsMinOn (fun y ↦ regLagrangian f g ρ_f ρ_g xPrev2 y lamPrev) univ xStarPrev)
    (hsubPrev : regLagrangian f g ρ_f ρ_g xPrev2 xPrev lamPrev -
      regLagrangian f g ρ_f ρ_g xPrev2 xStarPrev lamPrev ≤ ηPrev)
    (hminCheck : IsMinOn (fun y ↦ regLagrangian f g ρ_f ρ_g xPrev y checkLam) univ xStarCheck)
    (hsubCheck : regLagrangian f g ρ_f ρ_g xPrev xCheck checkLam -
      regLagrangian f g ρ_f ρ_g xPrev xStarCheck checkLam ≤ checkEta)
    (hcheckLam : 2 * lamPrev + ρ_f / ρ_g + 3 * (ηPrev + checkEta) / (-g xPrev) < checkLam) :
    regFun g ρ_g xPrev xCheck < 0 := by
  have hnegPrev : 0 < -g xPrev := neg_pos.2 hgPrev
  have hbase : 2 * lamPrev + ρ_f / ρ_g ≤ checkLam := by
    have h1 : 0 ≤ 3 * (ηPrev + checkEta) / (-g xPrev) := by positivity
    linarith
  have hcore := regFun_safety_core hρf hρg hμf hμg hf hg hlam hfeasPrev
    hminPrev hsubPrev hminCheck hsubCheck hbase
  have hrhs_neg :
      (2 * lamPrev + ρ_f / ρ_g - checkLam) * (-g xPrev) + 3 * (ηPrev + checkEta) < 0 := by
    have hmul := mul_lt_mul_of_pos_right hcheckLam hnegPrev
    rw [add_mul, div_mul_cancel₀ _ hnegPrev.ne'] at hmul
    linarith
  have hdiff_lam : 0 < checkLam - lamPrev := by
    have hdiv : 0 < ρ_f / ρ_g := div_pos hρf hρg
    linarith
  exact neg_of_mul_neg_right (hcore.trans_lt hrhs_neg) hdiff_lam.le

/-- Non-strict variant of `regFun_neg_of_approx_min` yielding `regFun g ρ_g xPrev xCheck ≤ 0` under
`2 * lamPrev + ρ_f / ρ_g + 3 * (ηPrev + checkEta) / (-g xPrev) ≤ checkLam`. -/
theorem regFun_nonpos_of_approx_min {M_f M_g ρ_f ρ_g lamPrev ηPrev checkEta checkLam : ℝ}
    {f g : E → ℝ} {gf gg : E → E} {xPrev2 xPrev xStarPrev xStarCheck xCheck : E}
    (hρf : 0 < ρ_f) (hρg : 0 < ρ_g) (hμf : ρ_f / 2 ≤ ρ_f - M_f) (hμg : ρ_g / 2 ≤ ρ_g - M_g)
    (hf : TauCeti.HasLipschitzGrad M_f f gf) (hg : TauCeti.HasLipschitzGrad M_g g gg)
    (hlam : 0 ≤ lamPrev) (hη : 0 ≤ ηPrev) (hcheckEta : 0 ≤ checkEta)
    (hgPrev : g xPrev < 0) (hfeasPrev : regFun g ρ_g xPrev2 xPrev ≤ 0)
    (hminPrev : IsMinOn (fun y ↦ regLagrangian f g ρ_f ρ_g xPrev2 y lamPrev) univ xStarPrev)
    (hsubPrev : regLagrangian f g ρ_f ρ_g xPrev2 xPrev lamPrev -
      regLagrangian f g ρ_f ρ_g xPrev2 xStarPrev lamPrev ≤ ηPrev)
    (hminCheck : IsMinOn (fun y ↦ regLagrangian f g ρ_f ρ_g xPrev y checkLam) univ xStarCheck)
    (hsubCheck : regLagrangian f g ρ_f ρ_g xPrev xCheck checkLam -
      regLagrangian f g ρ_f ρ_g xPrev xStarCheck checkLam ≤ checkEta)
    (hcheckLam : 2 * lamPrev + ρ_f / ρ_g + 3 * (ηPrev + checkEta) / (-g xPrev) ≤ checkLam) :
    regFun g ρ_g xPrev xCheck ≤ 0 := by
  have hnegPrev : 0 < -g xPrev := neg_pos.2 hgPrev
  have hbase : 2 * lamPrev + ρ_f / ρ_g ≤ checkLam := by
    have h1 : 0 ≤ 3 * (ηPrev + checkEta) / (-g xPrev) := by positivity
    linarith
  have hcore := regFun_safety_core hρf hρg hμf hμg hf hg hlam hfeasPrev
    hminPrev hsubPrev hminCheck hsubCheck hbase
  have hrhs_nonpos :
      (2 * lamPrev + ρ_f / ρ_g - checkLam) * (-g xPrev) + 3 * (ηPrev + checkEta) ≤ 0 := by
    have hmul := mul_le_mul_of_nonneg_right hcheckLam hnegPrev.le
    rw [add_mul, div_mul_cancel₀ _ hnegPrev.ne'] at hmul
    linarith
  have hdiff_lam : 0 < checkLam - lamPrev := by
    have hdiv : 0 < ρ_f / ρ_g := div_pos hρf hρg
    linarith
  exact nonpos_of_mul_nonpos_right (hcore.trans hrhs_nonpos) hdiff_lam

end SafetyInner

/-! ### Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` -/

section Witness

/-- Joint non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` for the genuinely non-convex
saddle-quadratic objective `f(x) = -x₀^2 + x₁^2` and hyperbolic constraint
`g(x) = x₀^2 - x₁^2 / 4 - 1`: instantiates `strongConvexOn_regFun`,
`regSlaterMargin_ge_of_hasExtendedMFCQ`, and `mem_feasibleSet_of_regLagrangian_descent` with
distinct iterates `xPrev ≠ xPrev2` and a strict descent point `x ≠ xPrev`. -/
theorem nonconvex_regularized_planar_witness :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ -(x 0) ^ 2 + (x 1) ^ 2
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (x 0) ^ 2 - (x 1) ^ 2 / 4 - 1
    let xPrev2 : EuclideanSpace ℝ (Fin 2) := 0
    let xPrev : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ) / 2, 0]
    let xCheck : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(3 : ℝ) / 8, 0]
    (¬ ConvexOn ℝ univ f) ∧ (¬ ConvexOn ℝ univ g) ∧
      StrongConvexOn univ 2 (regFun f 4 xPrev) ∧
      StrongConvexOn univ 2 (regFun g 4 xPrev) ∧
      1 / 16 ≤ regSlaterMargin g 4 xPrev ∧
      xPrev ≠ xPrev2 ∧ xCheck ≠ xPrev ∧
      regLagrangian f g 4 4 xPrev xCheck 5 ≤ regLagrangian f g 4 4 xPrev xPrev 5 ∧
      xCheck ∈ feasibleSet g := by
  intro f g xPrev2 xPrev xCheck
  let gf : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ WithLp.toLp 2 ![-2 * x 0, 2 * x 1]
  let gg : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ WithLp.toLp 2 ![2 * x 0, -(1 / 2) * x 1]
  have hf_nc : ¬ ConvexOn ℝ univ f := by
    intro hconv
    have hmid := hconv.2 (mem_univ (WithLp.toLp 2 ![(1 : ℝ), 0]))
      (mem_univ (WithLp.toLp 2 ![(-1 : ℝ), 0]))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [f, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply] at hmid
    norm_num at hmid
  have hg_nc : ¬ ConvexOn ℝ univ g := by
    intro hconv
    have hmid := hconv.2 (mem_univ (WithLp.toLp 2 ![(0 : ℝ), 2]))
      (mem_univ (WithLp.toLp 2 ![(0 : ℝ), -2]))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [g, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply] at hmid
    norm_num at hmid
  have hcoord0 : ∀ x : EuclideanSpace ℝ (Fin 2),
      HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0)
        (innerSL ℝ (WithLp.toLp 2 ![(1 : ℝ), 0])) x := fun x ↦
    ((innerSL ℝ (WithLp.toLp 2 ![(1 : ℝ), 0])).hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ by simp [PiLp.inner_apply, Fin.sum_univ_two])
  have hcoord1 : ∀ x : EuclideanSpace ℝ (Fin 2),
      HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1)
        (innerSL ℝ (WithLp.toLp 2 ![(0 : ℝ), 1])) x := fun x ↦
    ((innerSL ℝ (WithLp.toLp 2 ![(0 : ℝ), 1])).hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ by simp [PiLp.inner_apply, Fin.sum_univ_two])
  have hf_sm : TauCeti.HasLipschitzGrad 2 f gf := by
    refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
    · have h0 := ((hcoord0 x).fun_mul (hcoord0 x)).neg
      have h1 := (hcoord1 x).fun_mul (hcoord1 x)
      have hfd : HasFDerivAt f _ x :=
        (h0.fun_add h1).congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
          simp only [Pi.neg_apply]; dsimp only [f]; ring)
      refine hfd.congr_fderiv ?_
      ext v
      simp [gf, PiLp.inner_apply, Fin.sum_univ_two]
      ring
    · rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq]
      simp only [gf, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.norm_eq_abs, sq_abs, Fin.sum_univ_two]
      nlinarith
  have hg_sm : TauCeti.HasLipschitzGrad 2 g gg := by
    refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
    · have h0 := (hcoord0 x).fun_mul (hcoord0 x)
      have h1 := ((hcoord1 x).fun_mul (hcoord1 x)).const_smul (1 / 4 : ℝ)
      have hfd : HasFDerivAt g _ x :=
        ((h0.fun_sub h1).sub_const (1 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
          simp only [Pi.smul_apply, smul_eq_mul]; dsimp only [g]; ring)
      refine hfd.congr_fderiv ?_
      ext v
      simp [gg, PiLp.inner_apply, Fin.sum_univ_two]
      ring
    · rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq]
      simp only [gg, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.norm_eq_abs, sq_abs, Fin.sum_univ_two]
      nlinarith [sq_nonneg (x 1 - y 1)]
  have hmfcq : HasExtendedMFCQ g gg (1 / 2) 1 := by
    refine ⟨by norm_num, by norm_num, fun x _ hxlo ↦ ?_⟩
    have hx0_sq : 1 / 2 ≤ (x 0) ^ 2 := by
      dsimp only [g] at hxlo
      nlinarith [sq_nonneg (x 1)]
    have hnorm_sq : 1 ^ 2 ≤ ‖gg x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [gg, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs,
        Fin.sum_univ_two]
      nlinarith [sq_nonneg (x 1)]
    exact (sq_le_sq₀ zero_le_one (norm_nonneg _)).1 hnorm_sq
  have hsc_f : StrongConvexOn univ 2 (regFun f 4 xPrev) := by
    simpa only [show (4 : ℝ) - 2 = 2 by norm_num] using strongConvexOn_regFun (ρ := 4) xPrev hf_sm
  have hsc_g : StrongConvexOn univ 2 (regFun g 4 xPrev) := by
    simpa only [show (4 : ℝ) - 2 = 2 by norm_num] using strongConvexOn_regFun (ρ := 4) xPrev hg_sm
  have hxPrev_g : g xPrev = -3 / 4 := by
    have h0 : xPrev 0 = 1 / 2 := rfl
    have h1 : xPrev 1 = 0 := rfl
    simp only [g, h0, h1]
    norm_num
  have hmargin : 1 / 16 ≤ regSlaterMargin g 4 xPrev := by
    have hm := regSlaterMargin_ge_of_hasExtendedMFCQ (z := xPrev) (by norm_num : (2 : ℝ) < 4)
      hg_sm hmfcq (by linarith [hxPrev_g])
    norm_num at hm
    exact hm
  have hne1 : xPrev ≠ xPrev2 := by
    intro h
    have h0 : xPrev 0 = xPrev2 0 := congrArg (fun v ↦ v 0) h
    have hx0 : xPrev 0 = 1 / 2 := rfl
    have hz0 : xPrev2 0 = 0 := rfl
    linarith
  have hne2 : xCheck ≠ xPrev := by
    intro h
    have h0 : xCheck 0 = xPrev 0 := congrArg (fun v ↦ v 0) h
    have hc0 : xCheck 0 = 3 / 8 := rfl
    have hp0 : xPrev 0 = 1 / 2 := rfl
    linarith
  have hxPrev_norm2 : ‖xPrev - xPrev2‖ ^ 2 = 1 / 4 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [xPrev, xPrev2, Fin.sum_univ_two]
    norm_num
  have hxCheck_norm : ‖xCheck - xPrev‖ ^ 2 = 1 / 64 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [xCheck, xPrev, Fin.sum_univ_two]
    norm_num
  have hfeasPrev : regFun g 4 xPrev2 xPrev ≤ 0 := by
    rw [regFun_apply, hxPrev_g, hxPrev_norm2]
    norm_num
  have hoptPrev : ∀ y : EuclideanSpace ℝ (Fin 2),
      regLagrangian f g 4 4 xPrev2 xPrev 1 ≤ regLagrangian f g 4 4 xPrev2 y 1 + 1 := by
    intro y
    have hyn : ‖y - xPrev2‖ ^ 2 = (y 0) ^ 2 + (y 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [xPrev2, Fin.sum_univ_two]
    simp only [regLagrangian_apply, hxPrev_g, hxPrev_norm2, hyn]
    have hxPrev_f : f xPrev = -1 / 4 := by
      have h0 : xPrev 0 = 1 / 2 := rfl
      have h1 : xPrev 1 = 0 := rfl
      simp only [f, h0, h1]
      norm_num
    rw [hxPrev_f]
    dsimp only [f, g]
    nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
  have hdesc : regLagrangian f g 4 4 xPrev xCheck 5 ≤ regLagrangian f g 4 4 xPrev xPrev 5 := by
    have hcf : f xCheck = -9 / 64 := by
      have h0 : xCheck 0 = 3 / 8 := rfl
      have h1 : xCheck 1 = 0 := rfl
      simp only [f, h0, h1]
      norm_num
    have hcg : g xCheck = -55 / 64 := by
      have h0 : xCheck 0 = 3 / 8 := rfl
      have h1 : xCheck 1 = 0 := rfl
      simp only [g, h0, h1]
      norm_num
    have hpf : f xPrev = -1 / 4 := by
      have h0 : xPrev 0 = 1 / 2 := rfl
      have h1 : xPrev 1 = 0 := rfl
      simp only [f, h0, h1]
      norm_num
    simp only [regLagrangian_apply, hcf, hcg, hpf, hxPrev_g, hxCheck_norm, sub_self, norm_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
    norm_num
  have hcheck_feas : xCheck ∈ feasibleSet g :=
    mem_feasibleSet_of_regLagrangian_descent (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by linarith [hxPrev_g]) hfeasPrev hoptPrev
      (by rw [hxPrev_g]; norm_num) hdesc
  exact ⟨hf_nc, hg_nc, hsc_f, hsc_g, hmargin, hne1, hne2, hdesc, hcheck_feas⟩

end Witness

end Papers.arxiv_2505_09349

end
