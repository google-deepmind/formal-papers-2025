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

public import Papers.arxiv_2502_14096.Structural

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Motivating Examples, Structural Challenges, and Non-Quadratic Witness (`arXiv:2502.14096v2`)

Motivating examples, analytical reduction challenges, and a smooth non-quadratic (`D³ f ≠ 0`)
self-concordant benchmark family for Efroni et al., *"Aligned Multi Objective Optimization"*
(`arXiv:2502.14096v2`).

## Main declarations

* `specExample`, `isCommonMinimizer_specExample`, `specExample_uniform_eq`,
  `specExample_hessian_eigenvalues`, `globalAdaptiveStrongConvex_specExample`.
* `selectExample`, `isCommonMinimizer_selectExample`, `selectExample_uniform_curvature`,
  `globalAdaptiveStrongConvex_selectExample`.
* `localCurvExample`, `isCommonMinimizer_localCurvExample`, `localCurvExample_hessian`,
  `globalAdaptiveStrongConvex_localCurvExample`, `localCurvExample_not_strongly_convex`.
* `naiveReductionExample`, `isCommonMinimizer_naiveReductionExample`,
  `naiveReductionExample_all_weights_optimal`, `naiveReduction_sinCos_not_convex`,
  `naiveReduction_step_not_differentiable`.
* `nonQuadObjective`, `nonQuadObjective_hasLipschitzGrad`, `nonQuadObjective_isSelfConcordant`,
  `nonQuadObjective_thirdDeriv_ne_zero`, `nonQuadObjective_isCommonMinimizer`,
  `nonQuadObjective_globalAdaptiveStrongConvex_pos`, `nonQuadObjective_localStrongConvex_eq`.

## Source correspondence

`main_paper.tex` (Section 3, lines 136–183) and `appendix.tex`
(`\label{app:fwk is not strongly convex}`, lines 98–156).

## Formalization Notes

In `main_paper.tex` lines 168–172 (Selection Example, `arXiv:2502.14096v2`), the printed uniform
average `f_{w_U}` drops the factor `m - 1` on the first `m - 1` objectives (for `m` total
objectives, indexed here as `m + 1`), yielding `(2 - Δ) / m` and `(Δ + 1) / m` instead of
`((m - 1) (1 - Δ) + 1) / m` and `((m - 1) Δ + 1) / m` and stating `O(1 / m)` strong convexity
rather than `2 ((m - 1) Δ + 1) / m ≥ 2 Δ`. `selectExample_uniform_curvature` proves the exact
repaired formula; see `README.md#formalization-notes` and `Papers/arxiv_2502_14096/Errata.lean`.
-/

@[expose] public section

open Filter InnerProductSpace ProbabilityTheory Set
open scoped Matrix MatrixOrder RealInnerProductSpace Topology

namespace Papers.arxiv_2502_14096

/-! ### Private calculus and eigenvalue helpers -/

private lemma inner_toEuclideanLin_eq_dot {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : ⟪v, A.toEuclideanLin v⟫_ℝ = v.ofLp ⬝ᵥ (A *ᵥ v.ofLp) := by
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

private lemma isHermitian_diagonal {n : ℕ} (d : Fin n → ℝ) : (Matrix.diagonal d).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]; simp

private lemma minEigenvalue_le_diag {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (j : Fin n) : minEigenvalue A ≤ A j j := by
  have h := minEigenvalue_mul_norm_sq_le hA (EuclideanSpace.single j (1 : ℝ))
  rw [show ‖(EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ = 1 by simp,
    one_pow, mul_one, inner_toEuclideanLin_eq_dot] at h
  rwa [show (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin n)).ofLp ⬝ᵥ
      (A *ᵥ (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin n)).ofLp) = A j j by
    simp [dotProduct, Matrix.mulVec]] at h

private lemma minEigenvalue_diagonal_eq {n : ℕ} [NeZero n] (d : Fin n → ℝ) {μ : ℝ}
    (hle : ∀ j, μ ≤ d j) {j₀ : Fin n} (heq : d j₀ = μ) : minEigenvalue (Matrix.diagonal d) = μ := by
  refine le_antisymm (by simpa [heq] using minEigenvalue_le_diag (isHermitian_diagonal d) j₀)
    (le_minEigenvalue_of_forall (isHermitian_diagonal d) fun v ↦ ?_)
  rw [inner_toEuclideanLin_eq_dot, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, Matrix.mulVec_diagonal, dotProduct, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ by nlinarith [hle j, sq_nonneg (v.ofLp j)]

private lemma minEigenvalue_fin_one (A : Matrix (Fin 1) (Fin 1) ℝ) : minEigenvalue A = A 0 0 := by
  rw [show A = Matrix.diagonal (fun _ : Fin 1 ↦ A 0 0) by ext i j; fin_cases i; fin_cases j; simp]
  exact minEigenvalue_diagonal_eq _ (fun _ ↦ le_rfl) (j₀ := 0) rfl

private lemma single0_apply (t : ℝ) : (EuclideanSpace.single (0 : Fin 1) t) 0 = t := by simp

private lemma norm_sub_fin_one (x y : EuclideanSpace ℝ (Fin 1)) : ‖x - y‖ = |x 0 - y 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]; simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

private noncomputable def coordCLM {n : ℕ} (j : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  innerSL ℝ (EuclideanSpace.single j (1 : ℝ))

private lemma coordCLM_apply {n : ℕ} (j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    coordCLM j x = x j := by simp [coordCLM, EuclideanSpace.inner_single_left]

private lemma hasFDerivAt_coord {n : ℕ} (j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y j) (coordCLM j) x := by
  rw [show (fun y : EuclideanSpace ℝ (Fin n) ↦ y j) = ⇑(coordCLM j) from
    funext fun y ↦ (coordCLM_apply j y).symm]; exact (coordCLM j).hasFDerivAt

private lemma hessianMat_diagQuad {n : ℕ} (d : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Optimization.hessianMat (fun y : EuclideanSpace ℝ (Fin n) ↦ ∑ j : Fin n, d j * (y j) ^ 2) x =
      Matrix.diagonal (fun j ↦ 2 * d j) := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
    ∑ j : Fin n, (2 * d j) • (coordCLM j).smulRight (coordCLM j)
  have hf1 : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ ∑ j, d j * (y j) ^ 2) = ⇑L :=
    funext fun y ↦ by
      have hfd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ ∑ j, d j * (z j) ^ 2)
          (∑ j, (2 * d j * y j) • coordCLM j) y := by
        rw [show (fun z : EuclideanSpace ℝ (Fin n) ↦ ∑ j, d j * (z j) ^ 2) =
            ∑ j : Fin n, fun z : EuclideanSpace ℝ (Fin n) ↦ d j * (z j) ^ 2 from
          funext fun z ↦ (Finset.sum_apply z Finset.univ
            (fun j (z : EuclideanSpace ℝ (Fin n)) ↦ d j * (z j) ^ 2)).symm]
        refine HasFDerivAt.sum fun j _ ↦ ?_
        simpa only [sq] using (((hasFDerivAt_coord j y).fun_mul
          (hasFDerivAt_coord j y)).const_mul (d j)).congr_fderiv
            (by ext v; simp [smul_eq_mul]; ring)
      rw [hfd.fderiv]; ext v; simp [L, coordCLM_apply, mul_assoc]
  ext a b
  rw [Optimization.hessianMat_apply, hf1, L.fderiv]
  simp only [L, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
    ContinuousLinearMap.smulRight_apply, coordCLM_apply, smul_eq_mul, Matrix.diagonal_apply]
  by_cases hab : a = b
  · subst hab; rw [Finset.sum_eq_single a (fun j _ hja ↦ by simp [hja]) (by simp)]; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hab]
    exact Finset.sum_eq_zero fun j _ ↦ by
      by_cases hja : j = a
      · subst hja; simp [hab]
      · simp [hja]

private lemma hessianMat_quad2 (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Optimization.hessianMat (fun y : EuclideanSpace ℝ (Fin 2) ↦ a * (y 0) ^ 2 + b * (y 1) ^ 2) x =
      Matrix.diagonal ![2 * a, 2 * b] := by
  rw [show (fun y : EuclideanSpace ℝ (Fin 2) ↦ a * (y 0) ^ 2 + b * (y 1) ^ 2) =
      fun y ↦ ∑ j : Fin 2, (![a, b] j) * (y j) ^ 2 from
    funext fun y ↦ by simp [Fin.sum_univ_two], hessianMat_diagQuad]
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma hasFDerivAt_lift1D {φ φ' : ℝ → ℝ} (hφ : ∀ t, HasDerivAt φ (φ' t) t)
    (x : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ φ (y 0)) (φ' (x 0) • coordCLM 0) x :=
  (hφ (x 0)).comp_hasFDerivAt x (hasFDerivAt_coord 0 x)

private lemma gradient_lift1D {φ φ' : ℝ → ℝ} (hφ : ∀ t, HasDerivAt φ (φ' t) t)
    (x : EuclideanSpace ℝ (Fin 1)) :
    gradient (fun y : EuclideanSpace ℝ (Fin 1) ↦ φ (y 0)) x =
      EuclideanSpace.single 0 (φ' (x 0)) := by
  have hfd := (hasFDerivAt_lift1D hφ x).congr_fderiv (by
    ext v; simp [coordCLM_apply, toDual_apply_apply, EuclideanSpace.inner_single_left] :
    φ' (x 0) • coordCLM 0 = toDual ℝ _ (EuclideanSpace.single 0 (φ' (x 0))))
  simpa only [LinearIsometryEquiv.symm_apply_apply] using hfd.hasGradientAt.gradient

private lemma hasFDerivAt_fderiv_lift1D {φ φ' φ'' : ℝ → ℝ} (hφ : ∀ t, HasDerivAt φ (φ' t) t)
    (hφ' : ∀ t, HasDerivAt φ' (φ'' t) t) (x : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ φ (y 0)))
      ((φ'' (x 0) • coordCLM 0).smulRight (coordCLM 0)) x := by
  rw [show fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ φ (y 0)) =
      fun y ↦ φ' (y 0) • coordCLM 0 from funext fun y ↦ (hasFDerivAt_lift1D hφ y).fderiv]
  exact (hasFDerivAt_lift1D hφ' x).smul_const (coordCLM 0)

private lemma hessianMat_lift1D {φ φ' φ'' : ℝ → ℝ} (hφ : ∀ t, HasDerivAt φ (φ' t) t)
    (hφ' : ∀ t, HasDerivAt φ' (φ'' t) t) (x : EuclideanSpace ℝ (Fin 1)) :
    Optimization.hessianMat (fun y : EuclideanSpace ℝ (Fin 1) ↦ φ (y 0)) x 0 0 = φ'' (x 0) := by
  rw [Optimization.hessianMat_apply, (hasFDerivAt_fderiv_lift1D hφ hφ' x).fderiv]
  simp [coordCLM_apply]

private lemma iteratedFDeriv_three_lift1D {φ φ' φ'' φ''' : ℝ → ℝ}
    (hφ : ∀ t, HasDerivAt φ (φ' t) t) (hφ' : ∀ t, HasDerivAt φ' (φ'' t) t)
    (hφ'' : ∀ t, HasDerivAt φ'' (φ''' t) t) (x u : EuclideanSpace ℝ (Fin 1)) :
    iteratedFDeriv ℝ 3 (fun y : EuclideanSpace ℝ (Fin 1) ↦ φ (y 0)) x ![u, u, u] =
      φ''' (x 0) * (u 0) ^ 3 := by
  let B₂ : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 1)) ℝ :=
    (ContinuousMultilinearMap.mkPiRing ℝ (Fin 2) (1 : ℝ)).compContinuousLinearMap fun _ ↦ coordCLM 0
  have hB₂ : ∀ v, B₂ v = v 0 0 * v 1 0 := fun v ↦ by simp [B₂, Fin.prod_univ_two, coordCLM_apply]
  have hfd2 : HasFDerivAt (iteratedFDeriv ℝ 2 (fun y : EuclideanSpace ℝ (Fin 1) ↦ φ (y 0)))
      ((φ''' (x 0) • coordCLM 0).smulRight B₂) x := by
    rw [show iteratedFDeriv ℝ 2 (fun y : EuclideanSpace ℝ (Fin 1) ↦ φ (y 0)) =
        fun y ↦ φ'' (y 0) • B₂ from funext fun y ↦ by
      ext v; rw [iteratedFDeriv_two_apply, (hasFDerivAt_fderiv_lift1D hφ hφ' y).fderiv]
      simp [hB₂, coordCLM_apply, mul_assoc]]
    exact (hasFDerivAt_lift1D hφ'' x).smul_const B₂
  rw [iteratedFDeriv_succ_apply_left, hfd2.fderiv,
    show Fin.tail ![u, u, u] = ![u, u] by ext i; fin_cases i <;> rfl]
  simp only [ContinuousLinearMap.smulRight_apply, smul_apply, coordCLM_apply, smul_eq_mul,
    hB₂, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

private lemma pointMaxMinEigenvalue_eq_of_le {m n : ℕ} [NeZero n]
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} {w₀ : Fin m → ℝ}
    {c : ℝ} (hw₀ : IsProbDist w₀)
    (hval : minEigenvalue (∑ i, w₀ i • Optimization.hessianMat (f i) x) = c)
    (hle : ∀ w, IsProbDist w → minEigenvalue (∑ i, w i • Optimization.hessianMat (f i) x) ≤ c) :
    pointMaxMinEigenvalue f x = c :=
  (pointMaxMinEigenvalue_eq_minEigenvalue hw₀ fun w hw ↦ by
    change minEigenvalue (∑ i, w i • Optimization.hessianMat (f i) x) ≤
      minEigenvalue (∑ i, w₀ i • Optimization.hessianMat (f i) x)
    rw [hval]; exact hle w hw).trans hval

private lemma pointMaxMinEigenvalue_const {m n : ℕ} [NeZero n]
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {c : ℝ}
    (h : ∀ x, pointMaxMinEigenvalue f x = c) : globalAdaptiveStrongConvex f = c := by
  rw [globalAdaptiveStrongConvex_def,
    show Set.range (pointMaxMinEigenvalue f) = {c} from Set.ext fun y ↦ by
      simp only [Set.mem_range, Set.mem_singleton_iff]
      exact ⟨fun ⟨x, hx⟩ ↦ (h x).symm.trans hx |>.symm, fun hy ↦ ⟨0, hy ▸ h 0⟩⟩, csInf_singleton]

/-! ### 1. The Specification Example -/

/-- Two-objective quadratic specification example on `ℝ²`:
`f_0(x) = (1 - Δ) x_0² + Δ x_1²` and `f_1(x) = Δ x_0² + (1 - Δ) x_1²`. -/
def specExample (Δ : ℝ) : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ
  | ⟨0, _⟩ => fun x ↦ (1 - Δ) * (x 0) ^ 2 + Δ * (x 1) ^ 2
  | ⟨1, _⟩ => fun x ↦ Δ * (x 0) ^ 2 + (1 - Δ) * (x 1) ^ 2

@[simp, grind =] theorem specExample_zero (Δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    specExample Δ 0 x = (1 - Δ) * (x 0) ^ 2 + Δ * (x 1) ^ 2 := rfl

@[simp, grind =] theorem specExample_one (Δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    specExample Δ 1 x = Δ * (x 0) ^ 2 + (1 - Δ) * (x 1) ^ 2 := rfl

/-- The origin `0 ∈ ℝ²` is a common minimizer of the specification example for `0 ≤ Δ ≤ 1`. -/
theorem isCommonMinimizer_specExample {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) :
    IsCommonMinimizer (specExample Δ) 0 := by
  rw [isCommonMinimizer_iff, Fin.forall_fin_two]; have h1 : 0 ≤ 1 - Δ := sub_nonneg.mpr hΔ1
  refine ⟨fun x _ ↦ ?_, fun x _ ↦ ?_⟩
  · change specExample Δ 0 0 ≤ specExample Δ 0 x
    simp only [specExample_zero, PiLp.zero_apply, zero_pow two_ne_zero, mul_zero, add_zero]
    positivity
  · change specExample Δ 1 0 ≤ specExample Δ 1 x
    simp only [specExample_one, PiLp.zero_apply, zero_pow two_ne_zero, mul_zero, add_zero]
    positivity

/-- Uniform weighting `(1 / 2, 1 / 2)` of the specification example recovers `(1 / 2) ‖x‖²`. -/
theorem specExample_uniform_eq (Δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    weightedObjective (specExample Δ) (fun _ ↦ (1 / 2 : ℝ)) x = (1 / 2 : ℝ) * ‖x‖ ^ 2 := by
  rw [weightedObjective_apply, Fin.sum_univ_two, specExample_zero, specExample_one,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]; ring

/-- For `Δ ≤ 1 / 2`, each individual objective in the specification example has minimal Hessian
eigenvalue `2 * Δ`, whereas the uniformly weighted objective has minimal Hessian eigenvalue `1`. -/
theorem specExample_hessian_eigenvalues {Δ : ℝ} (hΔ : Δ ≤ 1 / 2) (x : EuclideanSpace ℝ (Fin 2)) :
    (∀ i : Fin 2, minEigenvalue (Optimization.hessianMat (specExample Δ i) x) = 2 * Δ) ∧
      minEigenvalue (Optimization.hessianMat
        (weightedObjective (specExample Δ) (fun _ ↦ (1 / 2 : ℝ))) x) = 1 := by
  refine ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, ?_⟩
  · rw [funext (specExample_zero Δ), hessianMat_quad2]
    exact minEigenvalue_diagonal_eq _ (fun j ↦ by fin_cases j <;> dsimp <;> linarith) (j₀ := 1) rfl
  · rw [funext (specExample_one Δ), hessianMat_quad2]
    exact minEigenvalue_diagonal_eq _ (fun j ↦ by fin_cases j <;> dsimp <;> linarith) (j₀ := 0) rfl
  · rw [show weightedObjective (specExample Δ) (fun _ ↦ (1 / 2 : ℝ)) =
        fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * (y 0) ^ 2 + (1 / 2 : ℝ) * (y 1) ^ 2 from
      funext fun y ↦ by
        rw [specExample_uniform_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs]; ring, hessianMat_quad2]
    exact minEigenvalue_diagonal_eq _ (fun j ↦ by fin_cases j <;> norm_num) (j₀ := 0) (by norm_num)

/-- Global adaptive strong convexity of the specification example equals `1`. -/
theorem globalAdaptiveStrongConvex_specExample (Δ : ℝ) :
    globalAdaptiveStrongConvex (specExample Δ) = 1 := by
  refine pointMaxMinEigenvalue_const fun x ↦ ?_
  have hsum : ∀ w : Fin 2 → ℝ,
      (∑ i : Fin 2, w i • Optimization.hessianMat (specExample Δ i) x) =
        Matrix.diagonal ![2 * (w 0 * (1 - Δ) + w 1 * Δ), 2 * (w 0 * Δ + w 1 * (1 - Δ))] :=
    fun w ↦ by
      rw [Fin.sum_univ_two, funext (specExample_zero Δ), funext (specExample_one Δ),
        hessianMat_quad2, hessianMat_quad2]
      ext a b; fin_cases a <;> fin_cases b <;> simp <;> ring
  refine pointMaxMinEigenvalue_eq_of_le (w₀ := fun _ : Fin 2 ↦ (1 / 2 : ℝ))
    ⟨fun _ ↦ by norm_num, by simp⟩ ?_ fun w hw ↦ ?_
  · rw [hsum]
    exact minEigenvalue_diagonal_eq _ (fun j ↦ by fin_cases j <;> dsimp <;> linarith)
      (j₀ := 0) (by dsimp; ring)
  · rw [hsum]
    set d : Fin 2 → ℝ := ![2 * (w 0 * (1 - Δ) + w 1 * Δ), 2 * (w 0 * Δ + w 1 * (1 - Δ))]
    have h0 := minEigenvalue_le_diag (isHermitian_diagonal d) 0
    have h1 := minEigenvalue_le_diag (isHermitian_diagonal d) 1
    simp only [d, Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    linarith [show w 0 + w 1 = 1 by simpa [Fin.sum_univ_two] using hw.2]

/-! ### 2. The Selection Example -/

/-- `(m + 1)`-objective quadratic selection example on `ℝ^(n + 1)`: the first `m` objectives place
weight `1 - Δ` on coordinate `0` and `Δ` on all remaining coordinates, while the final objective
`Fin.last m` is the isotropic quadratic `∑ j, (x j)²`. -/
def selectExample (m n : ℕ) (Δ : ℝ) (i : Fin (m + 1)) (x : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  if i = Fin.last m then ∑ j : Fin (n + 1), (x j) ^ 2
  else (1 - Δ) * (x 0) ^ 2 + Δ * ∑ j ∈ Finset.univ.erase (0 : Fin (n + 1)), (x j) ^ 2

@[simp, grind =] theorem selectExample_last (m n : ℕ) (Δ : ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    selectExample m n Δ (Fin.last m) x = ∑ j : Fin (n + 1), (x j) ^ 2 := by simp [selectExample]

theorem selectExample_of_ne_last {m n : ℕ} (Δ : ℝ) {i : Fin (m + 1)} (hi : i ≠ Fin.last m)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    selectExample m n Δ i x =
      (1 - Δ) * (x 0) ^ 2 + Δ * ∑ j ∈ Finset.univ.erase (0 : Fin (n + 1)), (x j) ^ 2 := by
  simp [selectExample, hi]

private def selectCoeff (m n : ℕ) (Δ : ℝ) (i : Fin (m + 1)) (j : Fin (n + 1)) : ℝ :=
  if i = Fin.last m then 1 else if j = 0 then 1 - Δ else Δ

private lemma selectExample_eq_diagQuad (m n : ℕ) (Δ : ℝ) (i : Fin (m + 1)) :
    selectExample m n Δ i = fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
      ∑ j : Fin (n + 1), selectCoeff m n Δ i j * (x j) ^ 2 := funext fun x ↦ by
  by_cases hi : i = Fin.last m
  · subst hi; simp [selectCoeff]
  · rw [selectExample_of_ne_last Δ hi,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (n + 1)))]
    simp only [selectCoeff, hi, ↓reduceIte, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun j hj ↦ by
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hj)]

private lemma hessianMat_selectExample (m n : ℕ) (Δ : ℝ) (i : Fin (m + 1))
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    Optimization.hessianMat (selectExample m n Δ i) x =
      Matrix.diagonal (fun j ↦ 2 * selectCoeff m n Δ i j) := by
  rw [selectExample_eq_diagQuad, hessianMat_diagQuad]

/-- The origin `0 ∈ ℝ^(n + 1)` is a common minimizer of the selection example for `0 ≤ Δ ≤ 1`. -/
theorem isCommonMinimizer_selectExample (m n : ℕ) {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) :
    IsCommonMinimizer (selectExample m n Δ) 0 := by
  rw [isCommonMinimizer_iff]; intro i x _
  change selectExample m n Δ i 0 ≤ selectExample m n Δ i x
  rw [selectExample_eq_diagQuad]
  simp only [PiLp.zero_apply, zero_pow two_ne_zero, mul_zero, Finset.sum_const_zero]
  exact Finset.sum_nonneg fun j _ ↦
    mul_nonneg (by dsimp [selectCoeff]; split_ifs <;> linarith) (sq_nonneg _)

/-- In dimension `n + 2` with `Δ ≤ 1 / 2`, the uniform weight `1 / (m + 1)` yields coefficient
`((m : ℝ) * Δ + 1) / (m + 1)` on every coordinate `j ≠ 0` and minimal Hessian eigenvalue
`2 * ((m : ℝ) * Δ + 1) / (m + 1)` (shrinking to `2 / (m + 1)` at `Δ = 0`), whereas selecting the
last objective `Fin.last m` yields minimal Hessian eigenvalue `2`. -/
theorem selectExample_uniform_curvature (m n : ℕ) {Δ : ℝ} (hΔ : Δ ≤ 1 / 2)
    (x : EuclideanSpace ℝ (Fin (n + 2))) :
    weightedObjective (selectExample m (n + 1) Δ) (fun _ ↦ 1 / ((m : ℝ) + 1)) x =
        ((m : ℝ) * (1 - Δ) + 1) / ((m : ℝ) + 1) * (x 0) ^ 2 +
          ((m : ℝ) * Δ + 1) / ((m : ℝ) + 1) *
            ∑ j ∈ Finset.univ.erase (0 : Fin (n + 2)), (x j) ^ 2 ∧
      minEigenvalue (Optimization.hessianMat
        (weightedObjective (selectExample m (n + 1) Δ) (fun _ ↦ 1 / ((m : ℝ) + 1))) x) =
        2 * ((m : ℝ) * Δ + 1) / ((m : ℝ) + 1) ∧
      minEigenvalue (Optimization.hessianMat (selectExample m (n + 1) Δ (Fin.last m)) x) = 2 := by
  let dU : Fin (n + 2) → ℝ := fun j ↦ ((m : ℝ) * (if j = 0 then 1 - Δ else Δ) + 1) / ((m : ℝ) + 1)
  have hfun : weightedObjective (selectExample m (n + 1) Δ) (fun _ ↦ 1 / ((m : ℝ) + 1)) =
      fun y : EuclideanSpace ℝ (Fin (n + 2)) ↦ ∑ j : Fin (n + 2), dU j * (y j) ^ 2 := funext fun y ↦
    by
      rw [weightedObjective_apply]
      simp_rw [selectExample_eq_diagQuad, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp_rw [← mul_assoc, ← Finset.sum_mul, ← Finset.mul_sum]
      have hrest : ∑ i ∈ Finset.univ.erase (Fin.last m), selectCoeff m (n + 1) Δ i j =
          (m : ℝ) * (if j = 0 then 1 - Δ else Δ) := calc
        _ = ∑ _i ∈ Finset.univ.erase (Fin.last m), (if j = 0 then 1 - Δ else Δ) :=
            Finset.sum_congr rfl fun i hi ↦ by simp [selectCoeff, Finset.ne_of_mem_erase hi]
        _ = _ := by simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Fin.last m)), hrest]
      simp only [selectCoeff, ↓reduceIte, dU]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hfun]; dsimp only
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (n + 2)))]
    simp only [dU, ↓reduceIte, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun j hj ↦ by
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hj)]
  · rw [hfun, hessianMat_diagQuad]
    have h1ne0 : (1 : Fin (n + 2)) ≠ 0 := fun h ↦ by have := congrArg Fin.val h; simp at this
    refine minEigenvalue_diagonal_eq (fun j ↦ 2 * dU j) (fun j ↦ ?_) (j₀ := 1)
      (by simp only [dU, h1ne0, ↓reduceIte]; ring)
    by_cases hj : j = 0
    · subst hj; simp only [dU, ↓reduceIte, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) m]) (by positivity)
    · simp only [dU, hj, ↓reduceIte, ← mul_div_assoc]; exact le_rfl
  · rw [hessianMat_selectExample]
    exact minEigenvalue_diagonal_eq _ (fun j ↦ by simp [selectCoeff]) (j₀ := 0)
      (by simp [selectCoeff])

/-- Global adaptive strong convexity of the selection example equals `2` whenever `0 ≤ Δ`. -/
theorem globalAdaptiveStrongConvex_selectExample (m n : ℕ) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    globalAdaptiveStrongConvex (selectExample m n Δ) = 2 := by
  refine pointMaxMinEigenvalue_const fun x ↦ ?_
  let wLast : Fin (m + 1) → ℝ := Pi.single (Fin.last m) 1
  have hmat : ∀ w : Fin (m + 1) → ℝ,
      (∑ i : Fin (m + 1), w i • Optimization.hessianMat (selectExample m n Δ i) x) =
        Matrix.diagonal (fun j ↦ ∑ i : Fin (m + 1), w i * (2 * selectCoeff m n Δ i j)) :=
    fun w ↦ by
      ext a b; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        hessianMat_selectExample, Matrix.diagonal_apply]
      by_cases hab : a = b <;> simp [hab]
  refine pointMaxMinEigenvalue_eq_of_le (w₀ := wLast)
    ⟨fun i ↦ by by_cases hi : i = Fin.last m <;> simp [wLast, hi], by simp [wLast]⟩ ?_
    fun w hw ↦ ?_
  · rw [hmat]
    have hrow : ∀ j, ∑ i : Fin (m + 1), wLast i * (2 * selectCoeff m n Δ i j) = 2 := fun j ↦ by
      rw [Finset.sum_eq_single (Fin.last m) (fun i _ hi ↦ by simp [wLast, hi]) (by simp)]
      simp [wLast, selectCoeff]
    exact minEigenvalue_diagonal_eq _ (fun j ↦ (hrow j).ge) (j₀ := 0) (hrow 0)
  · rw [hmat]
    refine (minEigenvalue_le_diag (isHermitian_diagonal _) (0 : Fin (n + 1))).trans ?_
    rw [Matrix.diagonal_apply_eq]
    calc ∑ i : Fin (m + 1), w i * (2 * selectCoeff m n Δ i 0)
        ≤ ∑ i : Fin (m + 1), w i * 2 := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (by dsimp [selectCoeff]; split_ifs <;> linarith) (hw.1 i)
      _ = 2 := by rw [← Finset.sum_mul, hw.2, one_mul]

/-! ### 3. The Local Curvature Example and Strong-Convexity Challenge -/

/-- One-dimensional two-objective local curvature example:
`f_0(x) = exp(x_0) - x_0` and `f_1(x) = exp(-x_0) + x_0`. -/
noncomputable def localCurvExample : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ
  | ⟨0, _⟩ => fun x ↦ Real.exp (x 0) - x 0
  | ⟨1, _⟩ => fun x ↦ Real.exp (-(x 0)) + x 0

@[simp, grind =] theorem localCurvExample_zero (x : EuclideanSpace ℝ (Fin 1)) :
    localCurvExample 0 x = Real.exp (x 0) - x 0 := rfl

@[simp, grind =] theorem localCurvExample_one (x : EuclideanSpace ℝ (Fin 1)) :
    localCurvExample 1 x = Real.exp (-(x 0)) + x 0 := rfl

/-- The origin `0 ∈ ℝ¹` is a common minimizer of the local curvature example. -/
theorem isCommonMinimizer_localCurvExample : IsCommonMinimizer localCurvExample 0 := by
  rw [isCommonMinimizer_iff, Fin.forall_fin_two]
  refine ⟨fun x _ ↦ ?_, fun x _ ↦ ?_⟩
  · change localCurvExample 0 0 ≤ localCurvExample 0 x
    simp only [localCurvExample_zero, PiLp.zero_apply, Real.exp_zero, sub_zero]
    linarith [Real.add_one_le_exp (x 0)]
  · change localCurvExample 1 0 ≤ localCurvExample 1 x
    simp only [localCurvExample_one, PiLp.zero_apply, neg_zero, Real.exp_zero, add_zero]
    linarith [Real.add_one_le_exp (-(x 0))]

/-- Exact Hessian entries of the local curvature example:
`∇² f_0(x) = exp(x_0)` and `∇² f_1(x) = exp(-x_0)`. -/
theorem localCurvExample_hessian (x : EuclideanSpace ℝ (Fin 1)) :
    Optimization.hessianMat (localCurvExample 0) x 0 0 = Real.exp (x 0) ∧
      Optimization.hessianMat (localCurvExample 1) x 0 0 = Real.exp (-(x 0)) := by
  have hneg : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := fun t ↦
    ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).congr_deriv (by ring)
  exact ⟨hessianMat_lift1D (φ := fun t ↦ Real.exp t - t) (φ' := fun t ↦ Real.exp t - 1)
      (φ'' := Real.exp) (fun t ↦ (Real.hasDerivAt_exp t).sub (hasDerivAt_id t))
      (fun t ↦ by simpa using (Real.hasDerivAt_exp t).sub_const (1 : ℝ)) x,
    hessianMat_lift1D (φ := fun t ↦ Real.exp (-t) + t) (φ' := fun t ↦ -Real.exp (-t) + 1)
      (φ'' := fun t ↦ Real.exp (-t)) (fun t ↦ (hneg t).add (hasDerivAt_id t))
      (fun t ↦ by simpa using (hneg t).neg.add_const (1 : ℝ)) x⟩

/-- Global adaptive strong convexity of the local curvature example equals `1`. -/
theorem globalAdaptiveStrongConvex_localCurvExample :
    globalAdaptiveStrongConvex localCurvExample = 1 := by
  have hpt : ∀ x : EuclideanSpace ℝ (Fin 1),
      pointMaxMinEigenvalue localCurvExample x = max (Real.exp (x 0)) (Real.exp (-(x 0))) := by
    intro x; set M : ℝ := max (Real.exp (x 0)) (Real.exp (-(x 0)))
    have hval : ∀ w : Fin 2 → ℝ,
        minEigenvalue (∑ i : Fin 2, w i • Optimization.hessianMat (localCurvExample i) x) =
          w 0 * Real.exp (x 0) + w 1 * Real.exp (-(x 0)) := fun w ↦ by
      rw [minEigenvalue_fin_one]; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Fin.sum_univ_two, (localCurvExample_hessian x).1, (localCurvExample_hessian x).2]
    let wOpt : Fin 2 → ℝ := if Real.exp (-(x 0)) ≤ Real.exp (x 0) then ![1, 0] else ![0, 1]
    refine pointMaxMinEigenvalue_eq_of_le (w₀ := wOpt)
      (by dsimp [wOpt]; split_ifs <;>
        exact ⟨fun i ↦ by fin_cases i <;> norm_num, by simp [Fin.sum_univ_two]⟩)
      (by rw [hval]; dsimp [wOpt, M]; split_ifs with h
          · simp [max_eq_left h]
          · simp [max_eq_right (le_of_not_ge h)])
      fun w hw ↦ by
        rw [hval]
        calc w 0 * Real.exp (x 0) + w 1 * Real.exp (-(x 0))
            ≤ w 0 * M + w 1 * M := add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (hw.1 0))
              (mul_le_mul_of_nonneg_left (le_max_right _ _) (hw.1 1))
          _ = M := by rw [← add_mul, show w 0 + w 1 = 1 by simpa [Fin.sum_univ_two] using hw.2,
            one_mul]
  have hge1 : ∀ x, 1 ≤ pointMaxMinEigenvalue localCurvExample x := fun x ↦ by
    rw [hpt]; rcases le_total 0 (x 0) with hx | hx
    · exact (Real.one_le_exp hx).trans (le_max_left _ _)
    · exact (Real.one_le_exp (neg_nonneg.mpr hx)).trans (le_max_right _ _)
  rw [globalAdaptiveStrongConvex_def]
  exact le_antisymm (csInf_le ⟨1, by rintro _ ⟨x, rfl⟩; exact hge1 x⟩ ⟨0, by rw [hpt]; simp⟩)
    (le_csInf ⟨_, 0, rfl⟩ (by rintro _ ⟨x, rfl⟩; exact hge1 x))

/-- Neither component objective of the local curvature example is `μ`-strongly convex on `ℝ¹` for
any `μ > 0`, despite having global adaptive strong convexity `1`. -/
theorem localCurvExample_not_strongly_convex :
    ∀ i : Fin 2, ∀ μ : ℝ, 0 < μ → ¬ StrongConvexOn Set.univ μ (localCurvExample i) := by
  have hexp_not : ∀ μ : ℝ, 0 < μ →
      ¬ StrongConvexOn Set.univ μ (fun x : EuclideanSpace ℝ (Fin 1) ↦ Real.exp (x 0) - x 0) := by
    intro μ hμ hsc
    set C : ℝ := Real.exp (-1) + Real.exp 1; have hC : 0 < C := by positivity
    set t : ℝ := Real.log (μ / (2 * C))
    have hmid := hsc.2 (mem_univ (EuclideanSpace.single 0 (t - 1)))
      (mem_univ (EuclideanSpace.single 0 (t + 1)))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    dsimp only at hmid
    rw [show ((1 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 1) (t - 1) +
        (1 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 1) (t + 1)) 0 = t by
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, single0_apply]; ring,
      show ‖EuclideanSpace.single (0 : Fin 1) (t - 1) -
        EuclideanSpace.single (0 : Fin 1) (t + 1)‖ = 2 by
          rw [norm_sub_fin_one, single0_apply, single0_apply, show t - 1 - (t + 1) = -2 by ring]
          norm_num] at hmid
    simp only [smul_eq_mul, single0_apply] at hmid
    rw [show Real.exp (t - 1) = Real.exp t * Real.exp (-1) by rw [sub_eq_add_neg, Real.exp_add],
      Real.exp_add t 1] at hmid
    have hmul : Real.exp t * C = μ / 2 := by
      rw [Real.exp_log (by positivity)]; field_simp [hC.ne']
    linarith [Real.exp_pos t]
  rw [Fin.forall_fin_two]
  refine ⟨hexp_not, fun μ hμ hsc ↦ hexp_not μ hμ ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩⟩
  have h := hsc.2 (mem_univ (-x)) (mem_univ (-y)) ha hb hab
  rw [show a • (-x) + b • (-y) = -(a • x + b • y) by module,
    show (-x) - (-y) = -(x - y) by abel, norm_neg] at h
  simpa only [localCurvExample_one, PiLp.neg_apply, neg_neg, ← sub_eq_add_neg] using h

/-! ### 4. Challenge: Failure of Naive Pointwise-Weight Reduction -/

/-- Two-objective constant-offset quadratic example on `ℝ¹` illustrating failure of naive
pointwise-weight reductions: `f_0(x) = x_0²` and `f_1(x) = x_0² + c`. -/
def naiveReductionExample (c : ℝ) : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ
  | ⟨0, _⟩ => fun x ↦ (x 0) ^ 2
  | ⟨1, _⟩ => fun x ↦ (x 0) ^ 2 + c

@[simp, grind =] theorem naiveReductionExample_zero (c : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    naiveReductionExample c 0 x = (x 0) ^ 2 := rfl

@[simp, grind =] theorem naiveReductionExample_one (c : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    naiveReductionExample c 1 x = (x 0) ^ 2 + c := rfl

/-- The origin `0 ∈ ℝ¹` is a common minimizer of `naiveReductionExample c` for every `c : ℝ`. -/
theorem isCommonMinimizer_naiveReductionExample (c : ℝ) :
    IsCommonMinimizer (naiveReductionExample c) 0 := by
  rw [isCommonMinimizer_iff, Fin.forall_fin_two]
  refine ⟨fun x _ ↦ ?_, fun x _ ↦ ?_⟩
  · change naiveReductionExample c 0 0 ≤ naiveReductionExample c 0 x
    simp only [naiveReductionExample_zero, PiLp.zero_apply, zero_pow two_ne_zero]; positivity
  · change naiveReductionExample c 1 0 ≤ naiveReductionExample c 1 x
    simp only [naiveReductionExample_one, PiLp.zero_apply, zero_pow two_ne_zero, zero_add]
    linarith [sq_nonneg (x 0)]

/-- Every weight vector in the probability simplex `Δ_2` maximizes the minimal Hessian eigenvalue
(attaining value `2`) at every point `x ∈ ℝ¹` for `naiveReductionExample c`. -/
theorem naiveReductionExample_all_weights_optimal (c : ℝ) (x : EuclideanSpace ℝ (Fin 1))
    {w : Fin 2 → ℝ} (hw : ProbabilityTheory.IsProbDist w) :
    minEigenvalue (∑ i : Fin 2, w i • Optimization.hessianMat (naiveReductionExample c i) x) = 2 ∧
      IsCamooWeight (naiveReductionExample c) 0 x w := by
  have hH : ∀ d : ℝ, Optimization.hessianMat
      (fun y : EuclideanSpace ℝ (Fin 1) ↦ (y 0) ^ 2 + d) x 0 0 = 2 := fun d ↦
    hessianMat_lift1D (φ := fun t ↦ t ^ 2 + d) (φ' := fun t ↦ 2 * t) (φ'' := fun _ ↦ 2)
      (fun t ↦ by simpa using (hasDerivAt_pow 2 t).add_const d)
      (fun t ↦ by simpa using (hasDerivAt_id t).const_mul (2 : ℝ)) x
  have hH0 : Optimization.hessianMat (naiveReductionExample c 0) x 0 0 = 2 := by
    rw [show naiveReductionExample c 0 = fun y ↦ (y 0) ^ 2 + 0 from funext fun y ↦ by simp]
    exact hH 0
  have hval : ∀ u : Fin 2 → ℝ, ProbabilityTheory.IsProbDist u →
      minEigenvalue (∑ i : Fin 2, u i • Optimization.hessianMat (naiveReductionExample c i) x) = 2
      := fun u hu ↦ by
    rw [minEigenvalue_fin_one]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two, hH0,
      show Optimization.hessianMat (naiveReductionExample c 1) x 0 0 = 2 from hH c]
    linarith [show u 0 + u 1 = 1 by simpa [Fin.sum_univ_two] using hu.2]
  refine ⟨hval w hw, ⟨⟨hw.1, hw.2⟩, fun u hu ↦ ?_⟩⟩
  change minEigenvalue (∑ i : Fin 2, u i • Optimization.hessianMat (naiveReductionExample c i) x) ≤
    minEigenvalue (∑ i : Fin 2, w i • Optimization.hessianMat (naiveReductionExample c i) x)
  rw [hval w hw, hval u ⟨hu.1, hu.2⟩]

private lemma exists_sq_lt_mul_sin_sq {α : ℝ} (hα : 1 < α) :
    ∃ t : ℝ, t ^ 2 < α * Real.sin t ^ 2 := by
  have hslope : Filter.Tendsto (fun t : ℝ ↦ Real.sin t / t) (𝓝[≠] 0) (𝓝 1) := by
    simpa [slope, Real.sin_zero, Real.cos_zero, div_eq_inv_mul] using
      (Real.hasDerivAt_sin 0).tendsto_slope_zero
  have htend : Filter.Tendsto (fun t : ℝ ↦ 1 - α * (Real.sin t / t) ^ 2) (𝓝[≠] 0) (𝓝 (1 - α)) :=
    by simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul (hslope.pow 2))
  obtain ⟨t, ht_neg, ht_ne⟩ := ((htend.eventually
    (gt_mem_nhds (by linarith : 1 - α < 0))).and self_mem_nhdsWithin).exists
  have hmul := mul_lt_mul_of_pos_right ht_neg (sq_pos_of_ne_zero ht_ne)
  rw [div_pow, zero_mul, sub_mul, one_mul, mul_assoc,
    div_mul_cancel₀ _ (sq_pos_of_ne_zero ht_ne).ne'] at hmul
  exact ⟨t, by linarith⟩

/-- Selecting the smooth simplex-valued optimal weight map `w(x) = (sin²(x_0), cos²(x_0))`
produces the non-convex function `x ↦ x_0² + c cos²(x_0)` whenever `1 < |c|`. -/
theorem naiveReduction_sinCos_not_convex {c : ℝ} (hc : 1 < |c|) :
    let w : EuclideanSpace ℝ (Fin 1) → Fin 2 → ℝ :=
      fun x ↦ ![Real.sin (x 0) ^ 2, Real.cos (x 0) ^ 2]
    (∀ x, ProbabilityTheory.IsProbDist (w x) ∧ IsCamooWeight (naiveReductionExample c) 0 x (w x)) ∧
      ¬ ConvexOn ℝ Set.univ (fun x ↦ weightedObjective (naiveReductionExample c) (w x) x) := by
  intro w
  have hw_prob : ∀ x : EuclideanSpace ℝ (Fin 1), ProbabilityTheory.IsProbDist (w x) := fun x ↦
    ⟨fun i ↦ by fin_cases i <;> simp [w, sq_nonneg], by
      simp [w, Fin.sum_univ_two, Real.sin_sq_add_cos_sq]⟩
  refine ⟨fun x ↦ ⟨hw_prob x, (naiveReductionExample_all_weights_optimal c x (hw_prob x)).2⟩, ?_⟩
  have heval : ∀ x : EuclideanSpace ℝ (Fin 1),
      weightedObjective (naiveReductionExample c) (w x) x =
        (x 0) ^ 2 + c * Real.cos (x 0) ^ 2 := fun x ↦ by
    rw [weightedObjective_apply, Fin.sum_univ_two, naiveReductionExample_zero,
      naiveReductionExample_one]; simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [Real.sin_sq_add_cos_sq (x 0)]
  intro hconv; obtain ⟨t, ht⟩ := exists_sq_lt_mul_sin_sq hc
  have hnot : ∀ a : ℝ, ((a - t) ^ 2 + c * Real.cos (a - t) ^ 2 +
      ((a + t) ^ 2 + c * Real.cos (a + t) ^ 2)) / 2 < a ^ 2 + c * Real.cos a ^ 2 → False :=
    fun a ha ↦ by
      have hmid := hconv.2 (mem_univ (EuclideanSpace.single 0 (a - t)))
        (mem_univ (EuclideanSpace.single 0 (a + t)))
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      dsimp only at hmid
      rw [heval, heval, heval, show ((1 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 1) (a - t) +
          (1 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 1) (a + t)) 0 = a by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, single0_apply]; ring] at hmid
      simp only [smul_eq_mul, single0_apply] at hmid; linarith
  rcases lt_or_gt_of_ne (by intro h0; subst h0; norm_num at hc : c ≠ 0) with hc_neg | hc_pos
  · refine hnot (Real.pi / 2) ?_; rw [abs_of_neg hc_neg] at ht
    simp only [Real.cos_pi_div_two, zero_pow two_ne_zero, mul_zero, add_zero,
      Real.cos_pi_div_two_sub]
    rw [add_comm (Real.pi / 2) t, Real.cos_add_pi_div_two, neg_sq]; nlinarith
  · refine hnot 0 ?_; rw [abs_of_pos hc_pos] at ht
    simp only [zero_sub, zero_add, Real.cos_zero, one_pow, mul_one, zero_pow two_ne_zero,
      zero_add, neg_sq, Real.cos_neg]; nlinarith [Real.sin_sq_add_cos_sq t]

/-- Selecting the piecewise-constant optimal weight map `w(x) = (0, 1)` for `x_0 > 0` and `(1, 0)`
for `x_0 ≤ 0` produces a discontinuous (hence non-differentiable) function at `0` whenever `c ≠ 0`.
-/
theorem naiveReduction_step_not_differentiable {c : ℝ} (hc : c ≠ 0) :
    let w : EuclideanSpace ℝ (Fin 1) → Fin 2 → ℝ :=
      fun x ↦ if 0 < x 0 then ![0, 1] else ![1, 0]
    (∀ x, ProbabilityTheory.IsProbDist (w x) ∧ IsCamooWeight (naiveReductionExample c) 0 x (w x)) ∧
      ¬ ContinuousAt (fun x ↦ weightedObjective (naiveReductionExample c) (w x) x) 0 ∧
      ¬ DifferentiableAt ℝ (fun x ↦ weightedObjective (naiveReductionExample c) (w x) x) 0 := by
  intro w
  have hw_prob : ∀ x : EuclideanSpace ℝ (Fin 1), ProbabilityTheory.IsProbDist (w x) := fun x ↦ by
    dsimp [w]; split_ifs <;> exact ⟨fun i ↦ by fin_cases i <;> norm_num, by simp [Fin.sum_univ_two]⟩
  have hnot_cont :
      ¬ ContinuousAt (fun x ↦ weightedObjective (naiveReductionExample c) (w x) x) 0 := by
    intro hcont
    let u : ℕ → EuclideanSpace ℝ (Fin 1) := fun k ↦ EuclideanSpace.single 0 (1 / ((k : ℝ) + 1))
    have hcomp := hcont.tendsto.comp (show Filter.Tendsto u atTop (𝓝 0) by
      rw [tendsto_zero_iff_norm_tendsto_zero,
        show (fun k : ℕ ↦ ‖u k‖) = fun k : ℕ ↦ 1 / ((k : ℝ) + 1) from funext fun k ↦ by
          rw [show ‖u k‖ = ‖u k - 0‖ by simp, norm_sub_fin_one]
          simp only [u, PiLp.zero_apply, single0_apply, sub_zero,
            abs_of_pos (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))]]
      exact tendsto_one_div_add_atTop_nhds_zero_nat)
    rw [show weightedObjective (naiveReductionExample c) (w 0) 0 = 0 by
      simp [w, weightedObjective_apply, Fin.sum_univ_two]] at hcomp
    refine hc (tendsto_nhds_unique (show Filter.Tendsto
        (fun k ↦ weightedObjective (naiveReductionExample c) (w (u k)) (u k)) atTop (𝓝 c) by
      rw [show (fun k ↦ weightedObjective (naiveReductionExample c) (w (u k)) (u k)) =
          fun k : ℕ ↦ (1 / ((k : ℝ) + 1)) ^ 2 + c from funext fun k ↦ by
        rw [weightedObjective_apply, Fin.sum_univ_two, naiveReductionExample_zero,
          naiveReductionExample_one]; simp [w, u, (by positivity : (0 : ℝ) < (k : ℝ) + 1)]]
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.pow 2).add (tendsto_const_nhds (x := c)))
      hcomp)
  exact ⟨fun x ↦ ⟨hw_prob x, (naiveReductionExample_all_weights_optimal c x (hw_prob x)).2⟩,
    hnot_cont, fun hdiff ↦ hnot_cont hdiff.continuousAt⟩

/-! ### 5. Non-Quadratic Smooth Self-Concordant Benchmark Family -/

/-- Smooth non-quadratic benchmark `x ↦ atanIntegral1D (x 0) + (x 0)² / 2` on `ℝ¹`, with second
derivative `1 / (1 + t²) + 1 ∈ (1, 2]` and nonzero third derivative `-2 t / (1 + t²)²`. -/
noncomputable def nonQuadObjective (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  Optimization.atanIntegral1D (x 0) + (x 0) ^ 2 / 2

@[simp, grind =] theorem nonQuadObjective_apply (x : EuclideanSpace ℝ (Fin 1)) :
    nonQuadObjective x = Optimization.atanIntegral1D (x 0) + (x 0) ^ 2 / 2 := rfl

private lemma hasDerivAt_nonQuad1D (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Optimization.atanIntegral1D s + s ^ 2 / 2) (Real.arctan t + t) t :=
  (Optimization.hasDerivAt_atanIntegral1D t).add
    (((hasDerivAt_pow 2 t).div_const (2 : ℝ)).congr_deriv (by ring))

private lemma hasDerivAt_nonQuad1D_deriv (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.arctan s + s) (1 / (1 + t ^ 2) + 1) t :=
  (Real.hasDerivAt_arctan t).add (hasDerivAt_id t)

private lemma hasDerivAt_nonQuad1D_secondDeriv (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ 1 / (1 + s ^ 2) + 1) (-2 * t / (1 + t ^ 2) ^ 2) t :=
  ((hasDerivAt_const t (1 : ℝ)).fun_div
    (by simpa using (hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_pow 2 t))
    (by positivity)).add_const 1 |>.congr_deriv (by ring)

private lemma contDiff_nonQuadObjective : ContDiff ℝ 3 nonQuadObjective := by
  rw [show nonQuadObjective = (fun t : ℝ ↦ Optimization.atanIntegral1D t + t ^ 2 / 2) ∘ coordCLM 0
    from funext fun x ↦ by simp [nonQuadObjective_apply, coordCLM_apply]]
  exact ((contDiffOn_univ.mp Optimization.isSelfConcordant1DOn_atanIntegral1D.2.1).add
    ((contDiff_id.pow 2).div_const 2)).comp (coordCLM 0).contDiff

/-- `nonQuadObjective` has `2`-Lipschitz gradient on `ℝ¹`. -/
theorem nonQuadObjective_hasLipschitzGrad :
    TauCeti.HasLipschitzGrad 2 nonQuadObjective (gradient nonQuadObjective) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  have hgrad : ∀ x : EuclideanSpace ℝ (Fin 1),
      gradient nonQuadObjective x = EuclideanSpace.single 0 (Real.arctan (x 0) + x 0) := fun x ↦ by
    rw [funext nonQuadObjective_apply]; exact gradient_lift1D hasDerivAt_nonQuad1D x
  refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
  · rw [funext nonQuadObjective_apply]
    refine (hasFDerivAt_lift1D hasDerivAt_nonQuad1D x).congr_fderiv ?_
    ext v; rw [← funext nonQuadObjective_apply, hgrad]
    simp [coordCLM_apply, innerSL_apply_apply, EuclideanSpace.inner_single_left]
  · have hatan : |Real.arctan (x 0) - Real.arctan (y 0)| ≤ |x 0 - y 0| := by
      have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Real.arctan)
        (f' := fun t ↦ 1 / (1 + t ^ 2)) (fun t _ ↦ (Real.hasDerivAt_arctan t).hasDerivWithinAt)
        (fun t _ ↦ by
          rw [Real.norm_of_nonneg (by positivity : 0 ≤ 1 / (1 + t ^ 2)), div_le_one (by positivity)]
          linarith [sq_nonneg t]) convex_univ (mem_univ (y 0)) (mem_univ (x 0))
      rwa [Real.norm_eq_abs, Real.norm_eq_abs, one_mul] at h
    rw [hgrad x, hgrad y, norm_sub_fin_one, norm_sub_fin_one, single0_apply, single0_apply,
      show Real.arctan (x 0) + x 0 - (Real.arctan (y 0) + y 0) =
        (Real.arctan (x 0) - Real.arctan (y 0)) + (x 0 - y 0) by ring]
    linarith [abs_add_le (Real.arctan (x 0) - Real.arctan (y 0)) (x 0 - y 0)]

/-- `nonQuadObjective` is `1`-self-concordant on `ℝ¹`. -/
theorem nonQuadObjective_isSelfConcordant :
    Optimization.IsSelfConcordant nonQuadObjective 1 := by
  have hH : ∀ x : EuclideanSpace ℝ (Fin 1),
      Optimization.hessianMat nonQuadObjective x 0 0 = 1 / (1 + (x 0) ^ 2) + 1 := fun x ↦ by
    rw [funext nonQuadObjective_apply]
    exact hessianMat_lift1D hasDerivAt_nonQuad1D hasDerivAt_nonQuad1D_deriv x
  have hquad : ∀ (x : EuclideanSpace ℝ (Fin 1)) (v : Fin 1 → ℝ),
      v ⬝ᵥ (Optimization.hessianMat nonQuadObjective x *ᵥ v) =
        (1 / (1 + (x 0) ^ 2) + 1) * (v 0) ^ 2 := fun x v ↦ by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, hH x]; ring
  have hconv : ConvexOn ℝ Set.univ nonQuadObjective := by
    have hcd2 : ContDiff ℝ 2 nonQuadObjective := contDiff_nonQuadObjective.of_le (by norm_num)
    refine (Optimization.strictConvexOn_univ_of_posDef_hessianMat hcd2 fun x ↦
      Matrix.PosDef.of_dotProduct_mulVec_pos (Optimization.isHermitian_hessianMat hcd2.contDiffAt)
        fun u hu ↦ ?_).convexOn
    rw [star_trivial, hquad]
    exact mul_pos (by positivity) (sq_pos_of_ne_zero fun h0 ↦ hu (by ext j; fin_cases j; exact h0))
  rw [Optimization.isSelfConcordant_iff]
  refine ⟨zero_le_one, contDiff_nonQuadObjective, hconv, fun x u ↦ ?_⟩
  rw [show iteratedFDeriv ℝ 3 nonQuadObjective x ![u, u, u] =
      -2 * x 0 / (1 + (x 0) ^ 2) ^ 2 * (u 0) ^ 3 by
    rw [funext nonQuadObjective_apply]; exact iteratedFDeriv_three_lift1D hasDerivAt_nonQuad1D
      hasDerivAt_nonQuad1D_deriv hasDerivAt_nonQuad1D_secondDeriv x u,
    hquad x u.ofLp, Real.mul_rpow (by positivity) (sq_nonneg _), abs_mul, abs_pow,
    show ((u 0) ^ 2) ^ ((3 : ℝ) / 2) = |u 0| ^ 3 by
      rw [← sq_abs (u 0), ← Real.rpow_natCast |u 0| 2, ← Real.rpow_mul (abs_nonneg _)]; norm_num]
  have hbound : |-2 * x 0 / (1 + (x 0) ^ 2) ^ 2| ≤
      2 * (1 / (1 + (x 0) ^ 2) + 1) ^ ((3 : ℝ) / 2) :=
    le_of_pow_le_pow_left₀ two_ne_zero (by positivity) <| by
      rw [sq_abs, mul_pow, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (by positivity),
        show (3 : ℝ) / 2 * (2 : ℕ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
      have hstep1 : (-2 * x 0 / (1 + (x 0) ^ 2) ^ 2) ^ 2 ≤ 4 * (1 / (1 + (x 0) ^ 2)) ^ 3 := by
        rw [div_pow, one_div_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg (x 0)]
      linarith [pow_le_pow_left₀ (by positivity : 0 ≤ 1 / (1 + (x 0) ^ 2))
        (by linarith : 1 / (1 + (x 0) ^ 2) ≤ 1 / (1 + (x 0) ^ 2) + 1) 3]
  linarith [mul_le_mul_of_nonneg_right hbound (pow_nonneg (abs_nonneg (u 0)) 3)]

/-- `nonQuadObjective` is genuinely non-quadratic: its third Fréchet derivative at `e_0` is
`-1 / 2 ≠ 0`. -/
theorem nonQuadObjective_thirdDeriv_ne_zero :
    let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    iteratedFDeriv ℝ 3 nonQuadObjective e ![e, e, e] ≠ 0 := by
  intro e
  rw [funext nonQuadObjective_apply, iteratedFDeriv_three_lift1D hasDerivAt_nonQuad1D
    hasDerivAt_nonQuad1D_deriv hasDerivAt_nonQuad1D_secondDeriv]
  simp only [e, single0_apply]; norm_num

/-- The origin `0 ∈ ℝ¹` is a common minimizer of the single-objective family `nonQuadObjective`. -/
theorem nonQuadObjective_isCommonMinimizer :
    IsCommonMinimizer (fun _ : Fin 1 ↦ nonQuadObjective) 0 := by
  rw [isCommonMinimizer_iff]; intro _ x _
  have hgrad0 : gradient nonQuadObjective 0 = 0 := by
    rw [funext nonQuadObjective_apply, gradient_lift1D hasDerivAt_nonQuad1D]
    simp [Real.arctan_zero]
  simpa [hgrad0] using nonQuadObjective_isSelfConcordant.convexOn.add_inner_le_of_hasFDerivAt
    (nonQuadObjective_hasLipschitzGrad.hasFDerivAt 0) x

private lemma pointMaxMinEigenvalue_nonQuadObjective (x : EuclideanSpace ℝ (Fin 1)) :
    pointMaxMinEigenvalue (fun _ : Fin 1 ↦ nonQuadObjective) x = 1 / (1 + (x 0) ^ 2) + 1 := by
  have hval : ∀ u : Fin 1 → ℝ, IsProbDist u →
      minEigenvalue (∑ i : Fin 1, u i • Optimization.hessianMat nonQuadObjective x) =
        1 / (1 + (x 0) ^ 2) + 1 := fun u hu ↦ by
    rw [minEigenvalue_fin_one]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.smul_apply,
      smul_eq_mul, show u 0 = 1 by simpa using hu.2, one_mul, funext nonQuadObjective_apply]
    exact hessianMat_lift1D hasDerivAt_nonQuad1D hasDerivAt_nonQuad1D_deriv x
  exact pointMaxMinEigenvalue_eq_of_le (w₀ := fun _ : Fin 1 ↦ (1 : ℝ))
    ⟨fun _ ↦ zero_le_one, by simp⟩ (hval _ ⟨fun _ ↦ zero_le_one, by simp⟩) fun u hu ↦ (hval u hu).le

/-- The single-objective family `nonQuadObjective` has strictly positive global adaptive strong
convexity (at least `1`). -/
theorem nonQuadObjective_globalAdaptiveStrongConvex_pos :
    0 < globalAdaptiveStrongConvex (fun _ : Fin 1 ↦ nonQuadObjective) := by
  rw [globalAdaptiveStrongConvex_def]
  refine lt_of_lt_of_le zero_lt_one (le_csInf ⟨_, 0, rfl⟩ fun _ ⟨x, hx⟩ ↦ ?_)
  rw [← hx, pointMaxMinEigenvalue_nonQuadObjective]
  linarith [show (0 : ℝ) ≤ 1 / (1 + (x 0) ^ 2) by positivity]

/-- The local strong convexity of `nonQuadObjective` at `0` equals `2`. -/
theorem nonQuadObjective_localStrongConvex_eq :
    localStrongConvex (fun _ : Fin 1 ↦ nonQuadObjective) 0 = 2 := by
  rw [localStrongConvex_eq_pointMaxMinEigenvalue, pointMaxMinEigenvalue_nonQuadObjective]; norm_num

end Papers.arxiv_2502_14096
