module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yonathan Efroni, Ben Kretzu, Daniel Jiang,
   Jalaj Bhandari, Zheqing, Zhu, Karen Ullrich, "Aligned Multi Objective Optimization",
   arXiv:2502.14096 (v2), https://arxiv.org/abs/2502.14096v2. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.Conic.SelfConcordant
public import PaperLib.Optimization.SelfConcordant.LowerBound
public import Papers.arxiv_2502_14096.Defs

import PaperLib.Optimization.FirstOrder.SimplexMixture.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Preliminaries, Curvature Continuity, and Structural Propositions (`arXiv:2502.14096v2`)

Weighted objective calculus, smooth and self-concordant preliminary inequalities, restricted
simplex Hessian eigenvalue perturbation bounds, continuity and attainment of optimal curvature
weights, uniqueness of aligned minimizers, and diagonal/general Hessian approximation stability
from Yonathan Efroni, Ben Kretzu, Daniel Jiang, Jalaj Bhandari, Zheqing (Bill) Zhu, and
Karen Ullrich, *"Aligned Multi Objective Optimization"* (`arXiv:2502.14096v2`).

## Main declarations

* Preliminary bridges: `Papers.arxiv_2502_14096.smooth_quadratic_upper`,
  `Papers.arxiv_2502_14096.smooth_gradient_norm_le`,
  `Papers.arxiv_2502_14096.smooth_gradient_norm_le_of_le`,
  `Papers.arxiv_2502_14096.self_concordant_lower_bound`,
  `Papers.arxiv_2502_14096.sum_of_two_self_concordant`,
  `Papers.arxiv_2502_14096.sum_of_self_concordant`.
* Weighted calculus & preservation: `Papers.arxiv_2502_14096.optimality_of_x_star`,
  `Papers.arxiv_2502_14096.weightedObjective_contDiff`,
  `Papers.arxiv_2502_14096.weightedObjective_convexOn`,
  `Papers.arxiv_2502_14096.gradient_weightedObjective`,
  `Papers.arxiv_2502_14096.hessianMat_weightedObjective`,
  `Papers.arxiv_2502_14096.weightedObjective_hasLipschitzGrad`,
  `Papers.arxiv_2502_14096.weightedObjective_isSelfConcordant`.
* Eigenvalue continuity & restricted-simplex bounds:
  `Papers.arxiv_2502_14096.wmin_minimal_eigenvalue_mul`,
  `Papers.arxiv_2502_14096.wmin_minimal_eigenvalue`,
  `Papers.arxiv_2502_14096.wmin_minimal_eigenvalue_argmax`,
  `Papers.arxiv_2502_14096.exists_isCamooWeight`,
  `Papers.arxiv_2502_14096.exists_isProbDist_le_minEigenvalue`,
  `Papers.arxiv_2502_14096.continuous_pointMaxMinEigenvalue`.
* Structural propositions: `Papers.arxiv_2502_14096.unique_optimal_sol`,
  `Papers.arxiv_2502_14096.approx_hessian_eigenvalue`,
  `Papers.arxiv_2502_14096.approx_hessian_eigenvalue_diag`,
  `Papers.arxiv_2502_14096.globalAdaptiveStrongConvex_le_localStrongConvex`,
  `Papers.arxiv_2502_14096.localStrongConvex_le_epsLocalStrongConvex`,
  `Papers.arxiv_2502_14096.globalAdaptiveStrongConvex_le_epsLocalStrongConvex`.

## Source correspondence

Read against `main_paper.tex` and `appendix.tex`
(`arXiv:2502.14096v2`):

* `\label{ass:smooth}`: `smooth_quadratic_upper`.
* `\label{lemma:smooth-gradient-norm}`: `smooth_gradient_norm_le`, `smooth_gradient_norm_le_of_le`.
* `\label{lemma:self_con_consequences}`: `self_concordant_lower_bound`.
* `\label{lemma:sum_of_self_con}`: `sum_of_two_self_concordant`.
* `\label{prop:sun_of_self_con}`: `sum_of_self_concordant`.
* `\label{lemma:optimality_of_x_star}`: `optimality_of_x_star`.
* `\label{lemma:self_concordant}`: `weightedObjective_isSelfConcordant`.
* `\label{lemma:wmin_minimal_eigenvalue}`: `wmin_minimal_eigenvalue`, `wmin_minimal_eigenvalue_mul`,
  `wmin_minimal_eigenvalue_argmax`.
* `\label{prop:unique_optimal_sol}`: `unique_optimal_sol`.
* `\label{thm:app_hessian}`: `approx_hessian_eigenvalue`, `approx_hessian_eigenvalue_diag`.

## Formalization Notes

In `appendix.tex` line 223, the auxiliary function is
printed as `t - \ln(1 - t)` instead of Nesterov's `t - \ln(1 + t)`; `self_concordant_lower_bound`
uses `Conic.nesterovOmega` (`t - \ln(1 + t)`), and a counterexample to `t - \ln(1 - t)` is proved
in `Papers/arxiv_2502_14096/Errata.lean`.
-/

@[expose] public section

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace Topology

namespace Papers.arxiv_2502_14096

/-! ### 1. Preliminary smoothness and self-concordance results -/

section Prelims

variable {m n : ℕ}

/-- Quadratic descent upper bound for a `β`-smooth function on `ℝ^n`. -/
theorem smooth_quadratic_upper {f : EuclideanSpace ℝ (Fin n) → ℝ} {β : ℝ}
    (hf : TauCeti.HasLipschitzGrad β f (gradient f)) (x y : EuclideanSpace ℝ (Fin n)) :
    f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ + β / 2 * ‖y - x‖ ^ 2 :=
  hf.apply_le_add_inner_add_div_norm_sq x y

/-- Gradient-norm bound relative to any global lower bound `c ≤ f(z)` for a `β`-smooth function
with `0 < β`: `‖∇ f(x)‖ ^ 2 ≤ 2 * β * (f x - c)`. -/
theorem smooth_gradient_norm_le_of_le {f : EuclideanSpace ℝ (Fin n) → ℝ} {β c : ℝ}
    (hf : TauCeti.HasLipschitzGrad β f (gradient f)) (hβ : 0 < β)
    (hc : ∀ z : EuclideanSpace ℝ (Fin n), c ≤ f z) (x : EuclideanSpace ℝ (Fin n)) :
    ‖gradient f x‖ ^ 2 ≤ 2 * β * (f x - c) := by
  have hstep := hf.apply_le_add_inner_add_div_norm_sq x (x - β⁻¹ • gradient f x)
  have hsub : (x - β⁻¹ • gradient f x) - x = -(β⁻¹ • gradient f x) := by abel
  rw [hsub, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_neg, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hβ.le), mul_pow] at hstep
  have hsimp : f x + -(β⁻¹ * ‖gradient f x‖ ^ 2) + β / 2 * ((β⁻¹) ^ 2 * ‖gradient f x‖ ^ 2) =
      f x - ‖gradient f x‖ ^ 2 / (2 * β) := by
    field_simp [hβ.ne']; ring
  rw [hsimp] at hstep
  have hle : c ≤ f x - ‖gradient f x‖ ^ 2 / (2 * β) := (hc _).trans hstep
  have hdiv : ‖gradient f x‖ ^ 2 / (2 * β) ≤ f x - c := by linarith
  rwa [div_le_iff₀ (by positivity), mul_comm] at hdiv

/-- Standard smoothness gradient-norm bound at a global minimizer `xStar`:
`‖∇ f(x)‖ ^ 2 ≤ 2 * β * (f x - f xStar)`. -/
theorem smooth_gradient_norm_le {f : EuclideanSpace ℝ (Fin n) → ℝ} {β : ℝ}
    (hf : TauCeti.HasLipschitzGrad β f (gradient f)) {xStar : EuclideanSpace ℝ (Fin n)}
    (hmin : IsMinOn f Set.univ xStar) (x : EuclideanSpace ℝ (Fin n)) :
    ‖gradient f x‖ ^ 2 ≤ 2 * β * (f x - f xStar) :=
  hf.norm_grad_sq_le_two_mul_sub_of_isMin hmin x

/-- Nesterov global self-concordant lower bound using `ω(t) = t - log(1 + t)` together with the
rational inequality `t ^ 2 / (2 * (1 + t)) ≤ ω(t)` for `t ≥ 0`. -/
theorem self_concordant_lower_bound {f : EuclideanSpace ℝ (Fin n) → ℝ} {Msc : ℝ}
    (hf : Optimization.IsSelfConcordant f Msc) (hM : 0 < Msc) (x y : EuclideanSpace ℝ (Fin n)) :
    f x + ⟪gradient f x, y - x⟫_ℝ +
        (1 / Msc ^ 2) * Conic.nesterovOmega (Msc * Optimization.hessianLocalNorm f x (y - x)) ≤
      f y ∧
      ∀ t : ℝ, 0 ≤ t → t ^ 2 / (2 * (1 + t)) ≤ Conic.nesterovOmega t :=
  ⟨hf.le_apply_sub hM x y, fun _ ht ↦ Conic.sq_div_two_mul_one_add_le_nesterovOmega ht⟩

/-- Positive linear combination of two `Msc`-self-concordant functions is
`(max (1 / √w₁) (1 / √w₂) * Msc)`-self-concordant. -/
theorem sum_of_two_self_concordant {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ} {Msc w₁ w₂ : ℝ}
    (hf₁ : Optimization.IsSelfConcordant f₁ Msc) (hf₂ : Optimization.IsSelfConcordant f₂ Msc)
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) :
    Optimization.IsSelfConcordant (fun x ↦ w₁ * f₁ x + w₂ * f₂ x)
      (max (1 / Real.sqrt w₁) (1 / Real.sqrt w₂) * Msc) := by
  let f : Fin 2 → EuclideanSpace ℝ (Fin n) → ℝ := ![f₁, f₂]
  let w : Fin 2 → ℝ := ![w₁, w₂]
  have hfun : (fun x ↦ w₁ * f₁ x + w₂ * f₂ x) = fun x ↦ ∑ i : Fin 2, w i * f i x := by
    ext x; simp [Fin.sum_univ_two, f, w]
  rw [hfun]
  refine Optimization.IsSelfConcordant.sum Finset.univ
    (fun i _ ↦ by fin_cases i <;> assumption)
    (fun i _ ↦ by fin_cases i <;> assumption)
    (mul_nonneg (le_max_of_le_left (by positivity)) hf₁.nonneg) fun i _ ↦ ?_
  fin_cases i
  · calc Msc / Real.sqrt w₁ = (1 / Real.sqrt w₁) * Msc := by ring
      _ ≤ max (1 / Real.sqrt w₁) (1 / Real.sqrt w₂) * Msc :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hf₁.nonneg
  · calc Msc / Real.sqrt w₂ = (1 / Real.sqrt w₂) * Msc := by ring
      _ ≤ max (1 / Real.sqrt w₁) (1 / Real.sqrt w₂) * Msc :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hf₂.nonneg

/-- Positive weighted sum of `m` `Msc`-self-concordant functions (`[NeZero m]`) is
`(sup'_i (1 / √(w i)) * Msc)`-self-concordant. -/
theorem sum_of_self_concordant [NeZero m] {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {w : Fin m → ℝ} {Msc : ℝ}
    (hf : ∀ i : Fin m, Optimization.IsSelfConcordant (f i) Msc) (hw : ∀ i : Fin m, 0 < w i) :
    Optimization.IsSelfConcordant (weightedObjective f w)
      ((Finset.univ.sup' Finset.univ_nonempty fun i : Fin m ↦ 1 / Real.sqrt (w i)) * Msc) := by
  have hi₀ : Fin m := ⟨0, NeZero.pos m⟩
  refine Optimization.IsSelfConcordant.sum Finset.univ (fun i _ ↦ hf i) (fun i _ ↦ hw i)
    (mul_nonneg (le_trans (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt (w hi₀))
      (Finset.le_sup' (fun i : Fin m ↦ 1 / Real.sqrt (w i)) (Finset.mem_univ hi₀)))
      (hf hi₀).nonneg) fun i _ ↦ ?_
  calc Msc / Real.sqrt (w i) = (1 / Real.sqrt (w i)) * Msc := by ring
    _ ≤ (Finset.univ.sup' Finset.univ_nonempty fun j : Fin m ↦ 1 / Real.sqrt (w j)) * Msc :=
        mul_le_mul_of_nonneg_right
          (Finset.le_sup' (fun j : Fin m ↦ 1 / Real.sqrt (w j)) (Finset.mem_univ i))
          (hf i).nonneg

end Prelims

/-! ### 2. Weighted objective calculus and preservation -/

section WeightedCalculus

variable {m n : ℕ}

private lemma inner_toEuclideanLin_eq_dotProduct {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    ⟪v, A.toEuclideanLin v⟫_ℝ = v.ofLp ⬝ᵥ (A *ᵥ v.ofLp) := by
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

private lemma convexOn_univ_sum {κ : Type*} (s : Finset κ)
    {g : κ → EuclideanSpace ℝ (Fin n) → ℝ} (hg : ∀ i ∈ s, ConvexOn ℝ Set.univ (g i)) :
    ConvexOn ℝ Set.univ (fun x ↦ ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simpa using (convexOn_const (0 : ℝ) convex_univ :
      ConvexOn ℝ Set.univ (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ)))
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma fderiv_finset_sum_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {κ : Type*} (s : Finset κ)
    {g : κ → E → F} (hg : ∀ i ∈ s, Differentiable ℝ (g i)) :
    fderiv ℝ (fun y ↦ ∑ i ∈ s, g i y) = fun y ↦ ∑ i ∈ s, fderiv ℝ (g i) y := by
  have hfn : (fun y ↦ ∑ i ∈ s, g i y) = ∑ i ∈ s, g i :=
    funext fun y ↦ (Finset.sum_apply y s g).symm
  rw [hfn]
  exact funext fun y ↦ fderiv_sum fun i hi ↦ hg i hi y

private lemma fderiv_const_mul_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} (hg : Differentiable ℝ g) (c : ℝ) :
    fderiv ℝ (fun y ↦ c • g y) = fun y ↦ c • fderiv ℝ g y :=
  funext fun y ↦ fderiv_const_smul (hg y) c

private lemma isHermitian_sum_smul {n m : ℕ} {A : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i, (A i).IsHermitian) (w : Fin m → ℝ) :
    (∑ i : Fin m, w i • A i).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  ext a b
  simp only [Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(Matrix.isHermitian_iff_isSymm.mp (hA i)).apply a b]

/-- Any common minimizer `xStar` minimizes `weightedObjective f w` for every nonnegative weight
vector `w`. -/
theorem optimality_of_x_star {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} (hmin : IsCommonMinimizer f xStar)
    {w : Fin m → ℝ} (hw : ∀ i, 0 ≤ w i) (x : EuclideanSpace ℝ (Fin n)) :
    weightedObjective f w xStar ≤ weightedObjective f w x := by
  simp only [weightedObjective_apply]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_left (hmin i (mem_univ x)) (hw i)

/-- `C^k` regularity inheritance for `weightedObjective f w`. -/
theorem weightedObjective_contDiff {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {k : WithTop ℕ∞}
    (hf : ∀ i, ContDiff ℝ k (f i)) (w : Fin m → ℝ) :
    ContDiff ℝ k (weightedObjective f w) :=
  ContDiff.sum fun i _ ↦ contDiff_const.mul (hf i)

/-- Convexity inheritance for `weightedObjective f w` under nonnegative weights. -/
theorem weightedObjective_convexOn {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ∀ i, ConvexOn ℝ Set.univ (f i)) {w : Fin m → ℝ} (hw : ∀ i, 0 ≤ w i) :
    ConvexOn ℝ Set.univ (weightedObjective f w) :=
  convexOn_univ_sum Finset.univ fun i _ ↦ (hf i).smul (hw i)

/-- Gradient linearity `∇ f_w(x) = ∑ i, w i • ∇ f_i(x)`. -/
theorem gradient_weightedObjective {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ∀ i, Differentiable ℝ (f i)) (w : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    gradient (weightedObjective f w) x = ∑ i : Fin m, w i • gradient (f i) x := by
  have hfd : HasFDerivAt (weightedObjective f w)
      ((toDual ℝ (EuclideanSpace ℝ (Fin n))) (∑ i : Fin m, w i • gradient (f i) x)) x := by
    rw [map_sum]
    simp_rw [map_smul]
    convert HasFDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦
      ((hf i x).hasGradientAt.hasFDerivAt).const_smul (w i) using 1
    ext y
    simp [weightedObjective_apply]
  simpa only [LinearIsometryEquiv.symm_apply_apply] using hfd.hasGradientAt.gradient

/-- Hessian linearity `∇² f_w(x) = ∑ i, w i • ∇² f_i(x)`. -/
theorem hessianMat_weightedObjective {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ∀ i, ContDiff ℝ 2 (f i)) (w : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Optimization.hessianMat (weightedObjective f w) x =
      ∑ i : Fin m, w i • Optimization.hessianMat (f i) x := by
  ext a b
  simp only [Optimization.hessianMat_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hdf_i : ∀ i ∈ Finset.univ, Differentiable ℝ (fun z ↦ w i • f i z) :=
    fun i _ y ↦ ((hf i).differentiable (by norm_num) y).const_smul (w i)
  have hfun_eq : weightedObjective f w = fun y ↦ ∑ i ∈ Finset.univ, w i • f i y := by
    ext y; simp [weightedObjective_apply, smul_eq_mul]
  rw [hfun_eq, fderiv_finset_sum_eq Finset.univ hdf_i]
  have hcongr1 : (fun y ↦ ∑ i ∈ Finset.univ, fderiv ℝ (fun z ↦ w i • f i z) y) =
      fun y ↦ ∑ i ∈ Finset.univ, w i • fderiv ℝ (f i) y := by
    funext y; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdf1 : Differentiable ℝ (f i) := (hf i).differentiable (by norm_num)
    exact congrFun (fderiv_const_mul_eq (g := f i) hdf1 (w i)) y
  rw [hcongr1]
  have hdf2_i : ∀ i ∈ Finset.univ, Differentiable ℝ (fun y ↦ w i • fderiv ℝ (f i) y) :=
    fun i _ y ↦ ((hf i).fderiv_right (m := 1) (by norm_num)).differentiable
      (by norm_num) y |>.const_smul (w i)
  rw [fderiv_finset_sum_eq Finset.univ hdf2_i]
  have hsum2 : ((∑ i ∈ Finset.univ, fderiv ℝ (fun y ↦ w i • fderiv ℝ (f i) y) x)
      (EuclideanSpace.single b 1)) (EuclideanSpace.single a 1) =
      ∑ i ∈ Finset.univ, ((fderiv ℝ (fun y ↦ w i • fderiv ℝ (f i) y) x)
        (EuclideanSpace.single b 1)) (EuclideanSpace.single a 1) := by
    simp
  rw [hsum2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hdf2 : Differentiable ℝ (fderiv ℝ (f i)) :=
    (hf i).fderiv_right (m := 1) (by norm_num) |>.differentiable (by norm_num)
  rw [fderiv_const_mul_eq (g := fderiv ℝ (f i)) hdf2 (w i)]
  simp only [smul_apply, smul_eq_mul]

/-- Symmetry of the weighted Hessian matrix for `C²` objectives. -/
theorem isHermitian_hessianMat_weightedObjective {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ∀ i, ContDiff ℝ 2 (f i)) (w : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (∑ i : Fin m, w i • Optimization.hessianMat (f i) x).IsHermitian := by
  rw [← hessianMat_weightedObjective hf w x]
  exact Optimization.isHermitian_hessianMat ((weightedObjective_contDiff hf w).contDiffAt)

/-- Any convex combination `weightedObjective f w` (`w ∈ Δ_m`) of `β`-smooth objectives is
`β`-smooth. -/
theorem weightedObjective_hasLipschitzGrad {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {β : ℝ}
    (hf : ∀ i, TauCeti.HasLipschitzGrad β (f i) (gradient (f i)))
    {w : Fin m → ℝ} (hw_nonneg : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1) :
    TauCeti.HasLipschitzGrad β (weightedObjective f w) (gradient (weightedObjective f w)) := by
  have hβ_nonneg : 0 ≤ β := by
    by_cases hm : 0 < m
    · exact (hf ⟨0, hm⟩).nonneg
    · obtain rfl : m = 0 := Nat.eq_zero_of_not_pos hm
      simp at hw_sum
  have hdiff : ∀ i, Differentiable ℝ (f i) :=
    fun i x ↦ ((hf i).hasFDerivAt x).differentiableAt
  refine ⟨hβ_nonneg, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hfd : HasFDerivAt (weightedObjective f w)
        (∑ i : Fin m, w i • innerSL ℝ (gradient (f i) x)) x := by
      convert HasFDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦
        ((hf i).hasFDerivAt x).const_smul (w i) using 1
      ext y
      simp [weightedObjective_apply]
    refine hfd.congr_fderiv ?_
    ext z
    rw [gradient_weightedObjective hdiff]
    simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      innerSL_apply_apply, sum_inner, real_inner_smul_left]
  · rw [gradient_weightedObjective hdiff, gradient_weightedObjective hdiff,
      ← Finset.sum_sub_distrib]
    calc ‖∑ i : Fin m, (w i • gradient (f i) x - w i • gradient (f i) y)‖
        ≤ ∑ i : Fin m, ‖w i • gradient (f i) x - w i • gradient (f i) y‖ :=
          norm_sum_le _ _
      _ = ∑ i : Fin m, w i * ‖gradient (f i) x - gradient (f i) y‖ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hw_nonneg i)]
      _ ≤ ∑ i : Fin m, w i * (β * ‖x - y‖) := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
            ((hf i).lipschitz x y) (hw_nonneg i)
      _ = (∑ i : Fin m, w i) * (β * ‖x - y‖) := (Finset.sum_mul _ _ _).symm
      _ = β * ‖x - y‖ := by rw [hw_sum, one_mul]

/-- For `w ∈ Δ_{m, wmin}` (`0 < wmin`) and `Msc`-self-concordant objectives `f i`, the weighted
objective `weightedObjective f w` is `(Msc / √wmin)`-self-concordant. -/
theorem weightedObjective_isSelfConcordant [NeZero m]
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {Msc wmin : ℝ}
    (hf : ∀ i, Optimization.IsSelfConcordant (f i) Msc)
    (hwmin : 0 < wmin) {w : Fin m → ℝ} (hw : w ∈ InMinWeightSimplex m wmin) :
    Optimization.IsSelfConcordant (weightedObjective f w) (Msc / Real.sqrt wmin) := by
  have hi₀ : Fin m := ⟨0, NeZero.pos m⟩
  refine Optimization.IsSelfConcordant.sum Finset.univ (fun i _ ↦ hf i)
    (fun i _ ↦ hwmin.trans_le (hw.1 i)) (div_nonneg (hf hi₀).nonneg (Real.sqrt_nonneg wmin))
    fun i _ ↦ ?_
  exact div_le_div_of_nonneg_left (hf i).nonneg (Real.sqrt_pos.mpr hwmin)
    (Real.sqrt_le_sqrt (hw.1 i))

end WeightedCalculus

/-! ### 3. Eigenvalue continuity, restricted-simplex bounds, and structural propositions -/

section StructuralProps

variable {m n : ℕ}

private lemma inner_toEuclideanLin_eq_dotProduct' {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    ⟪v, A.toEuclideanLin v⟫_ℝ = v.ofLp ⬝ᵥ (A *ᵥ v.ofLp) := by
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

private lemma norm_hessianMat_le_of_hasLipschitzGrad [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {β : ℝ}
    (hf_c3 : ContDiff ℝ 3 f) (hf_smooth : TauCeti.HasLipschitzGrad β f (gradient f))
    (hf_conv : ConvexOn ℝ Set.univ f) (z : EuclideanSpace ℝ (Fin n)) :
    ‖Optimization.hessianMat f z‖ ≤ β := by
  have hH : (Optimization.hessianMat f z).IsHermitian :=
    Optimization.isHermitian_hessianMat (hf_c3.of_le (by norm_num)).contDiffAt
  refine opNorm_le_of_abs_quad hH hf_smooth.nonneg fun v ↦ ?_
  rw [inner_toEuclideanLin_eq_dotProduct']
  have hpsd := Optimization.posSemidef_hessianMat (hf_c3.of_le (by norm_num)) hf_conv z
  have h0 : 0 ≤ v.ofLp ⬝ᵥ (Optimization.hessianMat f z *ᵥ v.ofLp) := by
    simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg v.ofLp
  rw [abs_of_nonneg h0]
  exact Optimization.dotProduct_hessianMat_le_of_hasLipschitzGrad hf_c3 hf_smooth z v

/-- Spectral operator-norm bound for a weighted Hessian difference `∑ i, (u i - v i) • ∇² f_i(x)`
when every `f i` is `C³`, convex, and `β`-smooth. -/
theorem opNorm_sub_weightedHessian_le [NeZero n]
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {β : ℝ}
    (hf_smooth : ∀ i, TauCeti.HasLipschitzGrad β (f i) (gradient (f i)))
    (hf_c3 : ∀ i, ContDiff ℝ 3 (f i)) (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (u v : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖(∑ i : Fin m, u i • Optimization.hessianMat (f i) x) -
        ∑ i : Fin m, v i • Optimization.hessianMat (f i) x‖ ≤
      β * ∑ i : Fin m, |u i - v i| := by
  have h_sub : (∑ i : Fin m, u i • Optimization.hessianMat (f i) x) -
      ∑ i : Fin m, v i • Optimization.hessianMat (f i) x =
      ∑ i : Fin m, (u i - v i) • Optimization.hessianMat (f i) x := by
    simp only [← Finset.sum_sub_distrib, ← sub_smul]
  rw [h_sub]
  calc ‖∑ i : Fin m, (u i - v i) • Optimization.hessianMat (f i) x‖
      ≤ ∑ i : Fin m, ‖(u i - v i) • Optimization.hessianMat (f i) x‖ := norm_sum_le _ _
    _ = ∑ i : Fin m, |u i - v i| * ‖Optimization.hessianMat (f i) x‖ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ i : Fin m, |u i - v i| * β :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          (norm_hessianMat_le_of_hasLipschitzGrad (hf_c3 i) (hf_smooth i) (hf_conv i) x)
          (abs_nonneg _)
    _ = β * ∑ i : Fin m, |u i - v i| := by rw [← Finset.sum_mul, mul_comm]

/-- Multiplicative restricted-simplex curvature bound: projecting `wStar ∈ Δ_m` via
`wHat i = (1 - m * wmin) * wStar i + wmin` yields `wHat ∈ Δ_{m, wmin}` with
`(1 - m * wmin) * λ_min(∇² f_{wStar}(x)) ≤ λ_min(∇² f_{wHat}(x))`. -/
theorem wmin_minimal_eigenvalue_mul [NeZero n]
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_c2 : ∀ i, ContDiff ℝ 2 (f i)) (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    {wmin : ℝ} (hwmin : 0 ≤ wmin) (hmw : (m : ℝ) * wmin ≤ 1)
    {wStar : Fin m → ℝ} (hwStar : ProbabilityTheory.IsProbDist wStar)
    (x : EuclideanSpace ℝ (Fin n)) :
    let wHat : Fin m → ℝ := fun i ↦ (1 - m * wmin) * wStar i + wmin
    wHat ∈ InMinWeightSimplex m wmin ∧
      (1 - m * wmin) * minEigenvalue (∑ i : Fin m, wStar i • Optimization.hessianMat (f i) x) ≤
        minEigenvalue (∑ i : Fin m, wHat i • Optimization.hessianMat (f i) x) := by
  intro wHat
  have h1mw : 0 ≤ 1 - (m : ℝ) * wmin := sub_nonneg.mpr hmw
  have hin : wHat ∈ InMinWeightSimplex m wmin := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · have : 0 ≤ (1 - (m : ℝ) * wmin) * wStar i := mul_nonneg h1mw (hwStar.1 i)
      dsimp [wHat]; linarith
    · simp only [wHat, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul]
      rw [hwStar.2]
      ring
  refine ⟨hin, le_minEigenvalue_of_forall (isHermitian_hessianMat_weightedObjective hf_c2 wHat x)
    fun v ↦ ?_⟩
  rw [inner_toEuclideanLin_eq_dotProduct']
  have h_quad : v.ofLp ⬝ᵥ ((∑ i : Fin m, wHat i • Optimization.hessianMat (f i) x) *ᵥ v.ofLp) =
      (1 - (m : ℝ) * wmin) *
        ⟪v, (∑ i : Fin m, wStar i • Optimization.hessianMat (f i) x).toEuclideanLin v⟫_ℝ +
      wmin * ∑ i : Fin m, v.ofLp ⬝ᵥ (Optimization.hessianMat (f i) x *ᵥ v.ofLp) := by
    rw [inner_toEuclideanLin_eq_dotProduct']
    have hmul : ∀ u : Fin m → ℝ,
        v.ofLp ⬝ᵥ ((∑ i : Fin m, u i • Optimization.hessianMat (f i) x) *ᵥ v.ofLp) =
          ∑ i : Fin m, u i * (v.ofLp ⬝ᵥ (Optimization.hessianMat (f i) x *ᵥ v.ofLp)) := by
      intro u
      simp [Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul, smul_eq_mul]
    rw [hmul wHat, hmul wStar]
    simp only [wHat, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]
  have h_psd_sum : 0 ≤ wmin * ∑ i : Fin m, v.ofLp ⬝ᵥ (Optimization.hessianMat (f i) x *ᵥ v.ofLp) :=
    mul_nonneg hwmin (Finset.sum_nonneg fun i _ ↦ by
      simpa only [star_trivial] using
        (Optimization.posSemidef_hessianMat (hf_c2 i) (hf_conv i) x).dotProduct_mulVec_nonneg
          v.ofLp)
  have h_ray := minEigenvalue_mul_norm_sq_le
    (isHermitian_hessianMat_weightedObjective hf_c2 wStar x) v
  nlinarith

/-- Additive restricted-simplex eigenvalue perturbation bound for the projected weight
`wHat i = (1 - m * wmin) * wStar i + wmin`:
`λ_min(∇² f_{wStar}(x)) - 2 * m * wmin * β ≤ λ_min(∇² f_{wHat}(x))`. -/
theorem wmin_minimal_eigenvalue [NeZero n] [NeZero m]
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {β : ℝ}
    (hf_smooth : ∀ i, TauCeti.HasLipschitzGrad β (f i) (gradient (f i)))
    (hf_c3 : ∀ i, ContDiff ℝ 3 (f i)) (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    {wmin : ℝ} (hwmin : 0 ≤ wmin)
    {wStar : Fin m → ℝ} (hwStar : ProbabilityTheory.IsProbDist wStar)
    (x : EuclideanSpace ℝ (Fin n)) :
    let wHat : Fin m → ℝ := fun i ↦ (1 - m * wmin) * wStar i + wmin
    minEigenvalue (∑ i : Fin m, wStar i • Optimization.hessianMat (f i) x) - 2 * m * wmin * β ≤
      minEigenvalue (∑ i : Fin m, wHat i • Optimization.hessianMat (f i) x) := by
  intro wHat
  have h_diff_sum : ∑ i : Fin m, |wStar i - wHat i| ≤ 2 * m * wmin := by
    calc ∑ i : Fin m, |wStar i - wHat i|
        = ∑ i : Fin m, |(m : ℝ) * wmin * wStar i - wmin| := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [wHat]; ring_nf
      _ ≤ ∑ i : Fin m, ((m : ℝ) * wmin * wStar i + wmin) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have h1 : 0 ≤ (m : ℝ) * wmin * wStar i := mul_nonneg (by positivity) (hwStar.1 i)
            exact (abs_sub _ _).trans (by rw [abs_of_nonneg h1, abs_of_nonneg hwmin])
      _ = 2 * m * wmin := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
              Finset.card_fin, nsmul_eq_mul]
            rw [hwStar.2]
            ring
  have h_weyl := abs_minEigenvalue_sub_le_opNorm
    (isHermitian_hessianMat_weightedObjective (fun i ↦ (hf_c3 i).of_le (by norm_num)) wStar x)
    (isHermitian_hessianMat_weightedObjective (fun i ↦ (hf_c3 i).of_le (by norm_num)) wHat x)
  have h_op := opNorm_sub_weightedHessian_le hf_smooth hf_c3 hf_conv wStar wHat x
  have hβ_nonneg : 0 ≤ β := (hf_smooth ⟨0, NeZero.pos m⟩).nonneg
  have h_prod : β * ∑ i : Fin m, |wStar i - wHat i| ≤ 2 * m * wmin * β := by
    calc β * ∑ i : Fin m, |wStar i - wHat i|
        ≤ β * (2 * m * wmin) := mul_le_mul_of_nonneg_left h_diff_sum hβ_nonneg
      _ = 2 * m * wmin * β := by ring
  linarith [(abs_le.mp h_weyl).2]

/-- Continuity of the minimal eigenvalue of the Hessian over the restricted simplex `Δ_{m, wmin}`:
for any `wStar ∈ Δ_m` and any `CAMOO` maximizer `wHat ∈ argmax_{Δ_{m, wmin}} λ_min(∇² f_w(x))`,
`λ_min(∇² f_{wStar}(x)) - 2 * m * wmin * β ≤ λ_min(∇² f_{wHat}(x))`. -/
theorem wmin_minimal_eigenvalue_argmax [NeZero n] [NeZero m]
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {β : ℝ}
    (hf_smooth : ∀ i, TauCeti.HasLipschitzGrad β (f i) (gradient (f i)))
    (hf_c3 : ∀ i, ContDiff ℝ 3 (f i)) (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    {wmin : ℝ} (hwmin : 0 ≤ wmin) (hmw : (m : ℝ) * wmin ≤ 1)
    {wStar wHat : Fin m → ℝ} (hwStar : ProbabilityTheory.IsProbDist wStar)
    {x : EuclideanSpace ℝ (Fin n)} (hwHat : IsCamooWeight f wmin x wHat) :
    minEigenvalue (∑ i : Fin m, wStar i • Optimization.hessianMat (f i) x) - 2 * m * wmin * β ≤
      minEigenvalue (∑ i : Fin m, wHat i • Optimization.hessianMat (f i) x) := by
  let wProj : Fin m → ℝ := fun i ↦ (1 - m * wmin) * wStar i + wmin
  have hmem : wProj ∈ InMinWeightSimplex m wmin :=
    (wmin_minimal_eigenvalue_mul (fun i ↦ (hf_c3 i).of_le (by norm_num)) hf_conv hwmin hmw
      hwStar x).1
  have h1 := wmin_minimal_eigenvalue hf_smooth hf_c3 hf_conv hwmin hwStar x
  exact h1.trans (hwHat.2 hmem)

private lemma minEigenvalue_weightedHessian_le [NeZero n]
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {β : ℝ}
    (hf_smooth : ∀ i, TauCeti.HasLipschitzGrad β (f i) (gradient (f i)))
    (hf_c3 : ∀ i, ContDiff ℝ 3 (f i))
    {w : Fin m → ℝ} (hw : ProbabilityTheory.IsProbDist w) (x : EuclideanSpace ℝ (Fin n)) :
    minEigenvalue (∑ i : Fin m, w i • Optimization.hessianMat (f i) x) ≤ β := by
  have hc2 : ∀ i, ContDiff ℝ 2 (f i) := fun i ↦ (hf_c3 i).of_le (by norm_num)
  have h_herm := isHermitian_hessianMat_weightedObjective hc2 w x
  refine (minEigenvalue_le_maxEigenvalue h_herm).trans
    (maxEigenvalue_le_of_forall h_herm fun v ↦ ?_)
  rw [← hessianMat_weightedObjective hc2 w x, inner_toEuclideanLin_eq_dotProduct']
  have hsm := weightedObjective_hasLipschitzGrad hf_smooth hw.1 hw.2
  exact Optimization.dotProduct_hessianMat_le_of_hasLipschitzGrad
    (weightedObjective_contDiff hf_c3 w) hsm x v

/-- Continuity of `w ↦ minEigenvalue (∑ i, w i • A i)` for any family of real symmetric matrices.
-/
theorem continuous_minEigenvalue_sum_smul [NeZero n]
    {A : Fin m → Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i, (A i).IsHermitian) :
    Continuous (fun w : Fin m → ℝ ↦ minEigenvalue (∑ i : Fin m, w i • A i)) := by
  set L : ℝ := ∑ i : Fin m, ‖A i‖
  have hL_nonneg : 0 ≤ L := Finset.sum_nonneg fun i _ ↦ norm_nonneg _
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal L) fun u v ↦ ?_).continuous
  rw [Real.dist_eq, Real.coe_toNNReal L hL_nonneg]
  have h_weyl := abs_minEigenvalue_sub_le_opNorm
    (isHermitian_sum_smul hA u) (isHermitian_sum_smul hA v)
  have h_sub : (∑ i : Fin m, u i • A i) - ∑ i : Fin m, v i • A i =
      ∑ i : Fin m, (u i - v i) • A i := by
    simp only [← Finset.sum_sub_distrib, ← sub_smul]
  have h_op : ‖(∑ i : Fin m, u i • A i) - ∑ i : Fin m, v i • A i‖ ≤ L * dist u v := by
    rw [h_sub]
    calc ‖∑ i : Fin m, (u i - v i) • A i‖
        ≤ ∑ i : Fin m, ‖(u i - v i) • A i‖ := norm_sum_le _ _
      _ = ∑ i : Fin m, |u i - v i| * ‖A i‖ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ i : Fin m, dist u v * ‖A i‖ := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          rw [← Real.dist_eq]
          exact dist_le_pi_dist u v i
      _ = L * dist u v := (Finset.mul_sum _ _ _).symm.trans (mul_comm _ _)
  exact h_weyl.trans h_op

/-- Continuity of `w ↦ minEigenvalue (∑ i, w i • ∇² f_i(x))` for `C²` objectives. -/
theorem continuous_weightedHessian_minEigenvalue [NeZero n]
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} (hf_c2 : ∀ i, ContDiff ℝ 2 (f i))
    (x : EuclideanSpace ℝ (Fin n)) :
    Continuous (fun w : Fin m → ℝ ↦
      minEigenvalue (∑ i : Fin m, w i • Optimization.hessianMat (f i) x)) :=
  continuous_minEigenvalue_sum_smul fun i ↦ Optimization.isHermitian_hessianMat (hf_c2 i).contDiffAt

/-- Compactness of the restricted probability simplex `InMinWeightSimplex m wmin`. -/
theorem isCompact_inMinWeightSimplex (m : ℕ) (wmin : ℝ) :
    IsCompact (InMinWeightSimplex m wmin) := by
  have hbox : IsCompact (Set.pi Set.univ fun _ : Fin m ↦
      Set.Icc wmin (1 - ((m - 1 : ℕ) : ℝ) * wmin)) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hclosed1 : IsClosed { w : Fin m → ℝ | ∀ i : Fin m, wmin ≤ w i } := by
    rw [show { w : Fin m → ℝ | ∀ i : Fin m, wmin ≤ w i } =
        ⋂ i : Fin m, { w : Fin m → ℝ | wmin ≤ w i } by ext; simp]
    exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)
  have hclosed2 : IsClosed { w : Fin m → ℝ | ∑ i : Fin m, w i = 1 } :=
    isClosed_eq (by fun_prop) continuous_const
  have hsub : InMinWeightSimplex m wmin ⊆
      Set.pi Set.univ fun _ : Fin m ↦ Set.Icc wmin (1 - ((m - 1 : ℕ) : ℝ) * wmin) := by
    intro w hw i _
    refine ⟨hw.1 i, ?_⟩
    have hsplit : ∑ j : Fin m, w j = w i + ∑ j ∈ Finset.univ.erase i, w j :=
      (Finset.add_sum_erase Finset.univ w (Finset.mem_univ i)).symm
    have herase : ((m - 1 : ℕ) : ℝ) * wmin ≤ ∑ j ∈ Finset.univ.erase i, w j := by
      have hcard : (Finset.univ.erase i : Finset (Fin m)).card = m - 1 := by
        simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
      calc ((m - 1 : ℕ) : ℝ) * wmin
          = ∑ _j ∈ Finset.univ.erase i, wmin := by simp [hcard]
        _ ≤ ∑ j ∈ Finset.univ.erase i, w j := Finset.sum_le_sum fun j _ ↦ hw.1 j
    linarith [hw.2]
  exact hbox.of_isClosed_subset (hclosed1.inter hclosed2) hsub

/-- Nonemptiness of `InMinWeightSimplex m wmin` whenever `0 < m` and `m * wmin ≤ 1`. -/
theorem nonempty_inMinWeightSimplex [NeZero m] {wmin : ℝ} (hmw : (m : ℝ) * wmin ≤ 1) :
    (InMinWeightSimplex m wmin).Nonempty := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  refine ⟨fun _ ↦ (1 : ℝ) / m, fun _ ↦ ?_, by simp⟩
  rwa [le_div_iff₀ hm_pos, mul_comm]

/-- Existence of an optimal `CAMOO` weight vector in `Δ_{m, wmin}` at any `x : ℝ^n`. -/
theorem exists_isCamooWeight [NeZero n] [NeZero m]
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} (hf_c2 : ∀ i, ContDiff ℝ 2 (f i))
    {wmin : ℝ} (hmw : (m : ℝ) * wmin ≤ 1) (x : EuclideanSpace ℝ (Fin n)) :
    ∃ w : Fin m → ℝ, IsCamooWeight f wmin x w :=
  (isCompact_inMinWeightSimplex m wmin).exists_isMaxOn
    (nonempty_inMinWeightSimplex hmw)
    (continuous_weightedHessian_minEigenvalue hf_c2 x).continuousOn

/-- Attainment of the maximum minimal eigenvalue over the full probability simplex `Δ_m` at `x`. -/
theorem exists_isMaxOn_isProbDist_minEigenvalue [NeZero n] [NeZero m]
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} (hf_c2 : ∀ i, ContDiff ℝ 2 (f i))
    (x : EuclideanSpace ℝ (Fin n)) :
    ∃ w : Fin m → ℝ, ProbabilityTheory.IsProbDist w ∧
      IsMaxOn (fun u ↦ minEigenvalue (∑ i : Fin m, u i • Optimization.hessianMat (f i) x))
        { u | ProbabilityTheory.IsProbDist u } w :=
  PaperLib.Optimization.SimplexMixture.isCompact_isProbDist.exists_isMaxOn
    ⟨fun _ ↦ (1 : ℝ) / m, ⟨fun _ ↦ by positivity, by simp⟩⟩
    (continuous_weightedHessian_minEigenvalue hf_c2 x).continuousOn

/-- At any `x`, `pointMaxMinEigenvalue f x` equals `minEigenvalue (∑ i, wStar i • ∇² f_i(x))`
for any `Δ_m`-maximizing weight `wStar`. -/
theorem pointMaxMinEigenvalue_eq_minEigenvalue [NeZero n]
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {wStar : Fin m → ℝ}
    (hwStar : ProbabilityTheory.IsProbDist wStar)
    (hwStar_max : IsMaxOn
      (fun u ↦ minEigenvalue (∑ i : Fin m, u i • Optimization.hessianMat (f i) x))
      { u | ProbabilityTheory.IsProbDist u } wStar) :
    pointMaxMinEigenvalue f x =
      minEigenvalue (∑ i : Fin m, wStar i • Optimization.hessianMat (f i) x) := by
  refine le_antisymm ?_ (le_csSup ⟨_, fun μ ⟨u, hu, hμ⟩ ↦ hμ.trans (hwStar_max hu)⟩
    ⟨wStar, hwStar, le_rfl⟩)
  exact csSup_le ⟨_, wStar, hwStar, le_rfl⟩ fun μ ⟨u, hu, hμ⟩ ↦ hμ.trans (hwStar_max hu)

/-- Nonnegativity of `pointMaxMinEigenvalue f x` for `C²` convex objectives. -/
theorem pointMaxMinEigenvalue_nonneg [NeZero n] [NeZero m]
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_c2 : ∀ i, ContDiff ℝ 2 (f i)) (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ pointMaxMinEigenvalue f x := by
  let u₀ : Fin m → ℝ := fun _ ↦ (1 : ℝ) / m
  have hu₀ : ProbabilityTheory.IsProbDist u₀ := ⟨fun _ ↦ by positivity, by simp [u₀]⟩
  refine le_csSup ?_ ⟨u₀, hu₀, ?_⟩
  · obtain ⟨wStar, _, hwStar_max⟩ := exists_isMaxOn_isProbDist_minEigenvalue hf_c2 x
    exact ⟨_, fun μ ⟨u, hu, hμ⟩ ↦ hμ.trans (hwStar_max hu)⟩
  · refine le_minEigenvalue_of_forall (isHermitian_hessianMat_weightedObjective hf_c2 u₀ x)
      fun v ↦ ?_
    rw [zero_mul, inner_toEuclideanLin_eq_dotProduct', ← hessianMat_weightedObjective hf_c2 u₀ x]
    simpa only [star_trivial] using
      (Optimization.posSemidef_hessianMat (weightedObjective_contDiff hf_c2 u₀)
        (weightedObjective_convexOn hf_conv hu₀.1) x).dotProduct_mulVec_nonneg v.ofLp

/-- Boundedness below of `Set.range (pointMaxMinEigenvalue f)` for `C²` convex objectives. -/
theorem bddBelow_range_pointMaxMinEigenvalue [NeZero n] [NeZero m]
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_c2 : ∀ i, ContDiff ℝ 2 (f i)) (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i)) :
    BddBelow (Set.range (pointMaxMinEigenvalue f)) :=
  ⟨0, by rintro _ ⟨x, rfl⟩; exact pointMaxMinEigenvalue_nonneg hf_c2 hf_conv x⟩

/-- Upper bound `pointMaxMinEigenvalue f x ≤ β` for `C³`, `β`-smooth objectives. -/
theorem pointMaxMinEigenvalue_le [NeZero n] [NeZero m]
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {β : ℝ}
    (hf_smooth : ∀ i, TauCeti.HasLipschitzGrad β (f i) (gradient (f i)))
    (hf_c3 : ∀ i, ContDiff ℝ 3 (f i)) (x : EuclideanSpace ℝ (Fin n)) :
    pointMaxMinEigenvalue f x ≤ β := by
  have hc2 : ∀ i, ContDiff ℝ 2 (f i) := fun i ↦ (hf_c3 i).of_le (by norm_num)
  obtain ⟨wStar, hwStar, hwStar_max⟩ := exists_isMaxOn_isProbDist_minEigenvalue hc2 x
  rw [pointMaxMinEigenvalue_eq_minEigenvalue hwStar hwStar_max]
  exact minEigenvalue_weightedHessian_le hf_smooth hf_c3 hwStar x

/-- Global upper bound `μ_G ≤ β` for `C³`, `β`-smooth objectives. -/
theorem globalAdaptiveStrongConvex_le [NeZero n] [NeZero m]
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {β : ℝ}
    (hf_smooth : ∀ i, TauCeti.HasLipschitzGrad β (f i) (gradient (f i)))
    (hf_c3 : ∀ i, ContDiff ℝ 3 (f i)) :
    globalAdaptiveStrongConvex f ≤ β := by
  have hβ_nonneg : 0 ≤ β := (hf_smooth ⟨0, NeZero.pos m⟩).nonneg
  by_cases h_bdd : BddBelow (Set.range (pointMaxMinEigenvalue f))
  · exact (csInf_le h_bdd ⟨0, rfl⟩).trans (pointMaxMinEigenvalue_le hf_smooth hf_c3 0)
  · rw [globalAdaptiveStrongConvex_def, Real.sInf_of_not_bddBelow h_bdd]
    exact hβ_nonneg

/-- Upper bound `μ_L^ε ≤ β` for `C³`, `β`-smooth objectives when `𝒞_ε` is nonempty. -/
theorem epsLocalStrongConvex_le [NeZero n] [NeZero m]
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {β ε : ℝ}
    (hf_smooth : ∀ i, TauCeti.HasLipschitzGrad β (f i) (gradient (f i)))
    (hf_c3 : ∀ i, ContDiff ℝ 3 (f i)) (hne : (epsApproxSolutionSet f ε).Nonempty) :
    epsLocalStrongConvex f ε ≤ β := by
  obtain ⟨x₀, hx₀⟩ := hne
  refine csSup_le ⟨pointMaxMinEigenvalue f x₀, x₀, hx₀, rfl⟩ ?_
  rintro μ ⟨y, _, rfl⟩
  exact pointMaxMinEigenvalue_le hf_smooth hf_c3 y

/-- Attainment of `globalAdaptiveStrongConvex f` at every point `x : ℝ^n` via compactness of `Δ_m`.
-/
theorem exists_isProbDist_le_minEigenvalue [NeZero n] [NeZero m]
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_c2 : ∀ i, ContDiff ℝ 2 (f i)) (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (x : EuclideanSpace ℝ (Fin n)) :
    ∃ w : Fin m → ℝ, ProbabilityTheory.IsProbDist w ∧
      globalAdaptiveStrongConvex f ≤
        minEigenvalue (∑ i : Fin m, w i • Optimization.hessianMat (f i) x) := by
  obtain ⟨wStar, hwStar, hwStar_max⟩ := exists_isMaxOn_isProbDist_minEigenvalue hf_c2 x
  refine ⟨wStar, hwStar, ?_⟩
  rw [← pointMaxMinEigenvalue_eq_minEigenvalue hwStar hwStar_max]
  exact csInf_le (bddBelow_range_pointMaxMinEigenvalue hf_c2 hf_conv) ⟨x, rfl⟩

/-- Curvature monotonicity `μ_G ≤ μ_L`. -/
theorem globalAdaptiveStrongConvex_le_localStrongConvex [NeZero n] [NeZero m]
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_c2 : ∀ i, ContDiff ℝ 2 (f i)) (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (xStar : EuclideanSpace ℝ (Fin n)) :
    globalAdaptiveStrongConvex f ≤ localStrongConvex f xStar :=
  csInf_le (bddBelow_range_pointMaxMinEigenvalue hf_c2 hf_conv) ⟨xStar, rfl⟩

/-- Curvature monotonicity `μ_L ≤ μ_L^ε` whenever `xStar` is a common minimizer and `0 ≤ ε`. -/
theorem localStrongConvex_le_epsLocalStrongConvex [NeZero n] [NeZero m]
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {β ε : ℝ}
    (hf_smooth : ∀ i, TauCeti.HasLipschitzGrad β (f i) (gradient (f i)))
    (hf_c3 : ∀ i, ContDiff ℝ 3 (f i))
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : IsCommonMinimizer f xStar) (hε : 0 ≤ ε) :
    localStrongConvex f xStar ≤ epsLocalStrongConvex f ε := by
  have hxStar_mem : xStar ∈ epsApproxSolutionSet f ε :=
    fun i ↦ ⟨xStar, hxStar i, by simpa using hε⟩
  refine le_csSup ⟨β, ?_⟩ ⟨xStar, hxStar_mem, rfl⟩
  rintro μ ⟨y, _, rfl⟩
  exact pointMaxMinEigenvalue_le hf_smooth hf_c3 y

/-- Curvature monotonicity `μ_G ≤ μ_L^ε` whenever `𝒞_ε` is nonempty. -/
theorem globalAdaptiveStrongConvex_le_epsLocalStrongConvex [NeZero n] [NeZero m]
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {β ε : ℝ}
    (hf_smooth : ∀ i, TauCeti.HasLipschitzGrad β (f i) (gradient (f i)))
    (hf_c3 : ∀ i, ContDiff ℝ 3 (f i)) (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hne : (epsApproxSolutionSet f ε).Nonempty) :
    globalAdaptiveStrongConvex f ≤ epsLocalStrongConvex f ε := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hc2 : ∀ i, ContDiff ℝ 2 (f i) := fun i ↦ (hf_c3 i).of_le (by norm_num)
  refine (csInf_le (bddBelow_range_pointMaxMinEigenvalue hc2 hf_conv) ⟨x₀, rfl⟩).trans
    (le_csSup ⟨β, ?_⟩ ⟨x₀, hx₀, rfl⟩)
  rintro μ ⟨y, _, rfl⟩
  exact pointMaxMinEigenvalue_le hf_smooth hf_c3 y

private lemma hasDerivAt_comp_line_first_second {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (x v : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ f (x + s • v)) ⟪v, gradient f (x + t • v)⟫_ℝ t ∧
      HasDerivAt (fun s : ℝ ↦ ⟪v, gradient f (x + s • v)⟫_ℝ)
        (v.ofLp ⬝ᵥ (Optimization.hessianMat f (x + t • v) *ᵥ v.ofLp)) t := by
  have hγ : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  have hd := (hf.differentiable (by norm_num) (x + t • v)).hasGradientAt.hasFDerivAt
  have hg := (hf.contDiffAt (x := x + t • v)).hasDerivAt_gradient_comp hγ
  refine ⟨?_, ?_⟩
  · simpa only [Function.comp_def, toDual_apply_apply, real_inner_comm] using
      hd.comp_hasDerivAt t hγ
  · simpa only [Function.comp_def, innerSL_apply_apply, real_inner_comm,
      Optimization.dotProduct_hessianMat_mulVec_eq_inner_hessianOperator] using
      (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt t hg

/-- Uniqueness of the common minimizer: if `xStar` simultaneously minimizes `C²` convex
objectives `{f_i}` and `localStrongConvex f xStar > 0`, then `xStar` is the unique common
minimizer. -/
theorem unique_optimal_sol [NeZero n]
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_c2 : ∀ i, ContDiff ℝ 2 (f i)) (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : IsCommonMinimizer f xStar)
    (hmu : 0 < localStrongConvex f xStar) :
    ∀ xHat : EuclideanSpace ℝ (Fin n), IsCommonMinimizer f xHat → xHat = xStar := by
  intro xHat hxHat
  have hex : ∃ wStar : Fin m → ℝ, ProbabilityTheory.IsProbDist wStar ∧
      0 < minEigenvalue (∑ i : Fin m, wStar i • Optimization.hessianMat (f i) xStar) := by
    by_contra hno
    push Not at hno
    have hle : localStrongConvex f xStar ≤ 0 :=
      Real.sSup_le (fun μ ⟨w, hw, hμ⟩ ↦ hμ.trans (hno w hw)) le_rfl
    linarith
  obtain ⟨wStar, hwStar, hμ₀⟩ := hex
  set g : EuclideanSpace ℝ (Fin n) → ℝ := weightedObjective f wStar
  have hg_c2 : ContDiff ℝ 2 g := weightedObjective_contDiff hf_c2 wStar
  have hg_conv : ConvexOn ℝ Set.univ g := weightedObjective_convexOn hf_conv hwStar.1
  have hg_min1 : IsMinOn g Set.univ xStar := fun y _ ↦ optimality_of_x_star hxStar hwStar.1 y
  have hg_min2 : IsMinOn g Set.univ xHat := fun y _ ↦ optimality_of_x_star hxHat hwStar.1 y
  have hg_eq : g xHat = g xStar :=
    le_antisymm (hg_min2 (mem_univ xStar)) (hg_min1 (mem_univ xHat))
  set v : EuclideanSpace ℝ (Fin n) := xHat - xStar
  set φ : ℝ → ℝ := fun t ↦ g (xStar + t • v)
  set ψ : ℝ → ℝ := fun t ↦ ⟪v, gradient g (xStar + t • v)⟫_ℝ
  have hφ_const : Set.EqOn φ (fun _ ↦ g xStar) (Set.Icc 0 1) := by
    intro t ht
    refine le_antisymm ?_ (hg_min1 (mem_univ _))
    have hcomb : xStar + t • v = (1 - t) • xStar + t • xHat := by
      dsimp [v]; module
    dsimp [φ]
    rw [hcomb]
    have hconv := hg_conv.2 (mem_univ xStar) (mem_univ xHat) (sub_nonneg.mpr ht.2) ht.1
      (sub_add_cancel 1 t)
    simp only [smul_eq_mul] at hconv
    have h_eq_rhs : (1 - t) * g xStar + t * g xHat = g xStar := by rw [hg_eq]; ring
    linarith
  have hψ_zero : Set.EqOn ψ (fun _ ↦ (0 : ℝ)) (Set.Icc 0 1) := by
    intro t ht
    have hd_within : HasDerivWithinAt φ 0 (Set.Icc 0 1) t :=
      (hasDerivWithinAt_const t (Set.Icc 0 1) (g xStar)).congr hφ_const (hφ_const ht)
    have hd_at : HasDerivWithinAt φ (ψ t) (Set.Icc 0 1) t :=
      (hasDerivAt_comp_line_first_second hg_c2 xStar v t).1.hasDerivWithinAt
    have hud := uniqueDiffOn_Icc_zero_one t ht
    exact (hd_at.derivWithin hud).symm.trans (hd_within.derivWithin hud)
  have h2_within : HasDerivWithinAt ψ 0 (Set.Icc 0 1) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) (Set.Icc 0 1) (0 : ℝ)).congr hψ_zero
      (hψ_zero ⟨le_rfl, zero_le_one⟩)
  have h2_at : HasDerivWithinAt ψ (v.ofLp ⬝ᵥ (Optimization.hessianMat g xStar *ᵥ v.ofLp))
      (Set.Icc 0 1) 0 := by
    simpa only [zero_smul, add_zero] using
      (hasDerivAt_comp_line_first_second hg_c2 xStar v 0).2.hasDerivWithinAt
  have hud0 := uniqueDiffOn_Icc_zero_one (0 : ℝ) ⟨le_rfl, zero_le_one⟩
  have hquad0 : v.ofLp ⬝ᵥ (Optimization.hessianMat g xStar *ᵥ v.ofLp) = 0 :=
    (h2_at.derivWithin hud0).symm.trans (h2_within.derivWithin hud0)
  have hray := minEigenvalue_mul_norm_sq_le
    (isHermitian_hessianMat_weightedObjective hf_c2 wStar xStar) v
  have hrhs : ⟪v, (∑ i : Fin m, wStar i • Optimization.hessianMat (f i) xStar).toEuclideanLin v⟫_ℝ =
      0 := by
    rw [inner_toEuclideanLin_eq_dotProduct',
      ← hessianMat_weightedObjective hf_c2 wStar xStar, hquad0]
  rw [hrhs] at hray
  have hv_sq : ‖v‖ ^ 2 ≤ 0 := by nlinarith
  have hv0 : v = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hv_sq (sq_nonneg _)))
  exact sub_eq_zero.mp hv0

private lemma abs_minEigenvalue_weighted_sub_le [NeZero n]
    {A B : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i, (A i).IsHermitian) (hB : ∀ i, (B i).IsHermitian)
    {δ : ℝ} (h_err : ∀ i, ‖A i - B i‖ ≤ δ)
    {w : Fin m → ℝ} (hw : ProbabilityTheory.IsProbDist w) :
    |minEigenvalue (∑ i : Fin m, w i • A i) - minEigenvalue (∑ i : Fin m, w i • B i)| ≤ δ := by
  have h_weyl := abs_minEigenvalue_sub_le_opNorm
    (isHermitian_sum_smul hA w) (isHermitian_sum_smul hB w)
  have h_sub : (∑ i : Fin m, w i • A i) - ∑ i : Fin m, w i • B i =
      ∑ i : Fin m, w i • (A i - B i) := by
    simp only [← Finset.sum_sub_distrib, ← smul_sub]
  have h_op : ‖(∑ i : Fin m, w i • A i) - ∑ i : Fin m, w i • B i‖ ≤ δ := by
    rw [h_sub]
    calc ‖∑ i : Fin m, w i • (A i - B i)‖
        ≤ ∑ i : Fin m, ‖w i • (A i - B i)‖ := norm_sum_le _ _
      _ = ∑ i : Fin m, w i * ‖A i - B i‖ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [norm_smul, Real.norm_of_nonneg (hw.1 i)]
      _ ≤ ∑ i : Fin m, w i * δ :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (h_err i) (hw.1 i)
      _ = δ := by rw [← Finset.sum_mul, hw.2, one_mul]
  exact h_weyl.trans h_op

/-- General symmetric Hessian approximation stability: if `A i` are symmetric matrices with
`‖∇² f_i(x) - A i‖ ≤ δ` and `wStar ∈ Δ_m` maximizes `λ_min(∑ i, w i • A i)`, then
`globalAdaptiveStrongConvex f - 2 * δ ≤ minEigenvalue (∑ i, wStar i • ∇² f_i(x))`. -/
theorem approx_hessian_eigenvalue [NeZero n] [NeZero m]
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_c2 : ∀ i, ContDiff ℝ 2 (f i)) (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (A : Fin m → Matrix (Fin n) (Fin n) ℝ) (hA_symm : ∀ i, (A i).IsHermitian)
    (x : EuclideanSpace ℝ (Fin n)) {δ : ℝ}
    (h_err : ∀ i, ‖Optimization.hessianMat (f i) x - A i‖ ≤ δ)
    {wStar : Fin m → ℝ} (hwStar : ProbabilityTheory.IsProbDist wStar)
    (hwStar_max : IsMaxOn (fun u ↦ minEigenvalue (∑ i : Fin m, u i • A i))
      { u | ProbabilityTheory.IsProbDist u } wStar) :
    globalAdaptiveStrongConvex f - 2 * δ ≤
      minEigenvalue (∑ i : Fin m, wStar i • Optimization.hessianMat (f i) x) := by
  have hH : ∀ i, (Optimization.hessianMat (f i) x).IsHermitian := fun i ↦
    Optimization.isHermitian_hessianMat (hf_c2 i).contDiffAt
  obtain ⟨wOpt, hwOpt, hwOpt_max⟩ := exists_isMaxOn_isProbDist_minEigenvalue hf_c2 x
  have h1 := (abs_le.mp (abs_minEigenvalue_weighted_sub_le hH hA_symm h_err hwOpt)).2
  have h2 : minEigenvalue (∑ i : Fin m, wOpt i • A i) ≤
      minEigenvalue (∑ i : Fin m, wStar i • A i) := hwStar_max hwOpt
  have h3 := (abs_le.mp (abs_minEigenvalue_weighted_sub_le hH hA_symm h_err hwStar)).1
  have hμG : globalAdaptiveStrongConvex f ≤
      minEigenvalue (∑ i : Fin m, wOpt i • Optimization.hessianMat (f i) x) := by
    rw [← pointMaxMinEigenvalue_eq_minEigenvalue hwOpt hwOpt_max]
    exact csInf_le (bddBelow_range_pointMaxMinEigenvalue hf_c2 hf_conv) ⟨x, rfl⟩
  linarith

/-- Diagonal Hessian approximation stability: specializing `approx_hessian_eigenvalue` to
`Matrix.diagonal (Optimization.hessianMat (f i) x).diag`. -/
theorem approx_hessian_eigenvalue_diag [NeZero n] [NeZero m]
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_c2 : ∀ i, ContDiff ℝ 2 (f i)) (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (x : EuclideanSpace ℝ (Fin n)) {δ : ℝ}
    (h_err : ∀ i, ‖Optimization.hessianMat (f i) x -
      Matrix.diagonal (Optimization.hessianMat (f i) x).diag‖ ≤ δ)
    {wStar : Fin m → ℝ} (hwStar : ProbabilityTheory.IsProbDist wStar)
    (hwStar_max : IsMaxOn (fun u ↦ minEigenvalue
        (∑ i : Fin m, u i • Matrix.diagonal (Optimization.hessianMat (f i) x).diag))
      { u | ProbabilityTheory.IsProbDist u } wStar) :
    globalAdaptiveStrongConvex f - 2 * δ ≤
      minEigenvalue (∑ i : Fin m, wStar i • Optimization.hessianMat (f i) x) :=
  approx_hessian_eigenvalue hf_c2 hf_conv
    (fun i ↦ Matrix.diagonal (Optimization.hessianMat (f i) x).diag)
    (fun i ↦ by rw [Matrix.isHermitian_iff_isSymm]; simp)
    x h_err hwStar hwStar_max

/-- Continuity of `x ↦ pointMaxMinEigenvalue f x` on `ℝ^n` for `C²` objectives. -/
theorem continuous_pointMaxMinEigenvalue [NeZero n] [NeZero m]
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} (hf_c2 : ∀ i, ContDiff ℝ 2 (f i)) :
    Continuous (pointMaxMinEigenvalue f) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  have h_cont_i : ∀ i : Fin m,
      ContinuousAt (fun x ↦ ‖Optimization.hessianMat (f i) x -
        Optimization.hessianMat (f i) x₀‖) x₀ := fun i ↦
    ((Optimization.continuous_hessianMat (hf_c2 i)).sub continuous_const).norm.continuousAt
  have h_ev : ∀ᶠ x in 𝓝 x₀, ∀ i : Fin m,
      ‖Optimization.hessianMat (f i) x - Optimization.hessianMat (f i) x₀‖ < ε / 2 := by
    rw [eventually_all]
    intro i
    exact (h_cont_i i).eventually (gt_mem_nhds (by simpa using half_pos hε :
      (fun x ↦ ‖Optimization.hessianMat (f i) x -
        Optimization.hessianMat (f i) x₀‖) x₀ < ε / 2))
  rw [Metric.eventually_nhds_iff] at h_ev
  obtain ⟨δ, hδ_pos, hδ⟩ := h_ev
  refine ⟨δ, hδ_pos, fun {x} hx ↦ ?_⟩
  rw [Real.dist_eq]
  obtain ⟨wx, hwx, hwx_max⟩ := exists_isMaxOn_isProbDist_minEigenvalue hf_c2 x
  obtain ⟨wx₀, hwx₀, hwx₀_max⟩ := exists_isMaxOn_isProbDist_minEigenvalue hf_c2 x₀
  rw [pointMaxMinEigenvalue_eq_minEigenvalue hwx hwx_max,
    pointMaxMinEigenvalue_eq_minEigenvalue hwx₀ hwx₀_max]
  have hHx : ∀ i, (Optimization.hessianMat (f i) x).IsHermitian := fun i ↦
    Optimization.isHermitian_hessianMat (hf_c2 i).contDiffAt
  have hHx₀ : ∀ i, (Optimization.hessianMat (f i) x₀).IsHermitian := fun i ↦
    Optimization.isHermitian_hessianMat (hf_c2 i).contDiffAt
  have h_err : ∀ i, ‖Optimization.hessianMat (f i) x -
      Optimization.hessianMat (f i) x₀‖ ≤ ε / 2 := fun i ↦ (hδ hx i).le
  have hA1 := (abs_le.mp (abs_minEigenvalue_weighted_sub_le hHx hHx₀ h_err hwx)).2
  have hA2 : minEigenvalue (∑ i : Fin m, wx i • Optimization.hessianMat (f i) x₀) ≤
      minEigenvalue (∑ i : Fin m, wx₀ i • Optimization.hessianMat (f i) x₀) := hwx₀_max hwx
  have hB1 := (abs_le.mp (abs_minEigenvalue_weighted_sub_le hHx hHx₀ h_err hwx₀)).1
  have hB2 : minEigenvalue (∑ i : Fin m, wx₀ i • Optimization.hessianMat (f i) x) ≤
      minEigenvalue (∑ i : Fin m, wx i • Optimization.hessianMat (f i) x) := hwx_max hwx₀
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Under exact alignment, the per-objective-minimum `PAMOO` objective coincides with the
common-minimizer `PAMOO` objective `pamooObj f xStar`. -/
theorem pamooIndivObj_eq_pamooObj_of_isMinOn {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : IsCommonMinimizer f xStar)
    {xStarI : Fin m → EuclideanSpace ℝ (Fin n)} (hxStarI : ∀ i, IsMinOn (f i) Set.univ (xStarI i))
    (x : EuclideanSpace ℝ (Fin n)) (w : Fin m → ℝ) :
    pamooIndivObj f xStarI x w = pamooObj f xStar x w := by
  have hval : ∀ i : Fin m, f i (xStarI i) = f i xStar := fun i ↦
    le_antisymm (hxStarI i (mem_univ xStar)) (hxStar i (mem_univ (xStarI i)))
  simp only [pamooIndivObj_apply, pamooObj_apply, weightedObjective_apply]
  congr 2
  simp_rw [mul_sub, Finset.sum_sub_distrib, hval]

/-- Equivalence between `IsPamooIndivWeight` and `IsPamooWeight f xStar` under exact alignment. -/
theorem isPamooIndivWeight_iff_isPamooWeight_of_isMinOn
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : IsCommonMinimizer f xStar)
    {xStarI : Fin m → EuclideanSpace ℝ (Fin n)} (hxStarI : ∀ i, IsMinOn (f i) Set.univ (xStarI i))
    (x : EuclideanSpace ℝ (Fin n)) (w : Fin m → ℝ) :
    IsPamooIndivWeight f xStarI x w ↔ IsPamooWeight f xStar x w := by
  have hfun : pamooIndivObj f xStarI x = pamooObj f xStar x :=
    funext fun u ↦ pamooIndivObj_eq_pamooObj_of_isMinOn hxStar hxStarI x u
  simp only [isPamooIndivWeight_iff, isPamooWeight_iff, hfun]

end StructuralProps

end Papers.arxiv_2502_14096
