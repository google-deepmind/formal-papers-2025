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

public import Papers.arxiv_2502_14096.Examples
public import Papers.arxiv_2502_14096.Structural

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Source Discrepancy Counterexamples (`arXiv:2502.14096v2`)

Compiling counterexamples on genuine Euclidean smooth self-concordant objectives satisfying every
standing assumption of Yonathan Efroni, Ben Kretzu, Daniel Jiang, Jalaj Bhandari, Zheqing (Bill)
Zhu, and Karen Ullrich, *"Aligned Multi Objective Optimization"* (`arXiv:2502.14096v2`),
documenting five statement-level discrepancies in the v1 manuscript.

## Main declarations

* `counterexample_lemma_self_con_omega_typo`: refutes the printed `t - ln(1 - t)` sign in the
  self-concordant lower bound on `x ↦ atanIntegral1D (x 0)`.
* `counterexample_epsilon_pamoo_incremental_rate`: refutes the printed `k < k₀` incremental-rate
  slope `1 / 64` paired with `k₀` having numerator `4^4` in approximate `PAMOO` convergence on
  `f(x) = ‖x‖² / 2`.
* `counterexample_epsilon_pamoo_asymptotic_residual`: refutes the printed `k ≥ k₀` asymptotic
  residual containing `32 √(2 β ε)` instead of `16 √(2 ε / β)` in approximate `PAMOO` convergence
  for `β = 1 / 128 < 1 / 2` on `f(x) = (1 / 256) ‖x‖²`.
* `counterexample_pamoo_indiv_unbounded_eps_aamoo`: shows that for every `ε > 0`, the
  per-objective-minimum `PAMOO` quadratic program is unbounded above at `0 ∈ 𝒞_ε` on shifted
  quadratics `(x_0 ∓ √(2ε))² / 2`, whereas the reference-point formulation attains its maximum at
  `w = 0`.
* `counterexample_selection_example_uniform_average`: refutes the printed uniform-average formula
  and `O(1 / m)` strong-convexity claim for the Selection Example on `selectExample m (n + 1) Δ`
  for all `m + 1 ≥ 3` objectives and `Δ ∈ [0, 1 / 2]`.

## Source correspondence

Read against `main_paper.tex` and `appendix.tex`
(`arXiv:2502.14096v2`):

* `\label{lemma:self_con_consequences}` (`appendix.tex` line 223):
  `counterexample_lemma_self_con_omega_typo`.
* `\label{thm:epsilon_pamoo_convergence}` (`appendix.tex` lines 504–511):
  `counterexample_epsilon_pamoo_incremental_rate`,
  `counterexample_epsilon_pamoo_asymptotic_residual`.
* `\label{alg:PAMOO}` (`main_paper.tex` line 408), `\label{thm:informal_epsilon_AAMOO}`
  (`main_paper.tex` lines 483–493), and `appendix.tex` line 517:
  `counterexample_pamoo_indiv_unbounded_eps_aamoo`.
* Selection Example (`main_paper.tex` lines 160–172):
  `counterexample_selection_example_uniform_average`.

## Formalization Notes

Each theorem in this module provides a verified counterexample for the corresponding discrepancy in
`arXiv:2502.14096v2`; see `README.md#formalization-notes`.
-/

@[expose] public section

open Filter InnerProductSpace ProbabilityTheory Set
open scoped Matrix MatrixOrder RealInnerProductSpace Topology

namespace Papers.arxiv_2502_14096

/-! ### Private 1D calculus and eigenvalue helpers -/

section Helpers

private lemma inner_toEuclideanLin_eq_dot {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : ⟪v, A.toEuclideanLin v⟫_ℝ = v.ofLp ⬝ᵥ (A *ᵥ v.ofLp) := by
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

private lemma minEigenvalue_fin_one (A : Matrix (Fin 1) (Fin 1) ℝ) :
    minEigenvalue A = A 0 0 := by
  have hH : A.IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]; ext i j; fin_cases i; fin_cases j; rfl
  refine le_antisymm ?_ (le_minEigenvalue_of_forall hH fun v ↦ ?_)
  · have h := minEigenvalue_mul_norm_sq_le hH (EuclideanSpace.single 0 (1 : ℝ))
    have hnorm : ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 1))‖ = 1 := by simp
    rw [hnorm, one_pow, mul_one, inner_toEuclideanLin_eq_dot] at h
    have hquad : (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 1)).ofLp ⬝ᵥ
        (A *ᵥ (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 1)).ofLp) = A 0 0 := by
      simp [dotProduct, Matrix.mulVec]
    rwa [hquad] at h
  · rw [inner_toEuclideanLin_eq_dot, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
    ring_nf; exact le_rfl

private lemma single0_apply (t : ℝ) :
    (EuclideanSpace.single (0 : Fin 1) t : EuclideanSpace ℝ (Fin 1)) 0 = t := by simp

private lemma norm_sub_fin_one (x y : EuclideanSpace ℝ (Fin 1)) : ‖x - y‖ = |x 0 - y 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
  simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

private noncomputable def coord0CLM : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
  innerSL ℝ (EuclideanSpace.single 0 (1 : ℝ))

private lemma coord0CLM_apply (x : EuclideanSpace ℝ (Fin 1)) : coord0CLM x = x 0 := by
  simp [coord0CLM, EuclideanSpace.inner_single_left]

private lemma hasFDerivAt_coord0 (x : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) coord0CLM x := by
  rw [show (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) = ⇑coord0CLM from
    funext fun y ↦ (coord0CLM_apply y).symm]
  exact coord0CLM.hasFDerivAt

private lemma hasFDerivAt_lift1D {φ φ' : ℝ → ℝ}
    (hφ : ∀ t : ℝ, HasDerivAt φ (φ' t) t) (x : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ φ (y 0)) (φ' (x 0) • coord0CLM) x :=
  (hφ (x 0)).comp_hasFDerivAt x (hasFDerivAt_coord0 x)

private lemma gradient_lift1D {φ φ' : ℝ → ℝ}
    (hφ : ∀ t : ℝ, HasDerivAt φ (φ' t) t) (x : EuclideanSpace ℝ (Fin 1)) :
    gradient (fun y : EuclideanSpace ℝ (Fin 1) ↦ φ (y 0)) x =
      EuclideanSpace.single 0 (φ' (x 0)) := by
  have hfd := (hasFDerivAt_lift1D hφ x).congr_fderiv (by
    ext v; simp [coord0CLM_apply, toDual_apply_apply, EuclideanSpace.inner_single_left] :
    φ' (x 0) • coord0CLM =
      toDual ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace.single 0 (φ' (x 0))))
  simpa only [LinearIsometryEquiv.symm_apply_apply] using hfd.hasGradientAt.gradient

private lemma hasFDerivAt_fderiv_lift1D {φ φ' φ'' : ℝ → ℝ}
    (hφ : ∀ t : ℝ, HasDerivAt φ (φ' t) t) (hφ' : ∀ t : ℝ, HasDerivAt φ' (φ'' t) t)
    (x : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ φ (y 0)))
      ((φ'' (x 0) • coord0CLM).smulRight coord0CLM) x := by
  rw [show fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ φ (y 0)) =
      fun y ↦ φ' (y 0) • coord0CLM from funext fun y ↦ (hasFDerivAt_lift1D hφ y).fderiv]
  exact (hasFDerivAt_lift1D hφ' x).smul_const coord0CLM

private lemma hessianMat_lift1D {φ φ' φ'' : ℝ → ℝ}
    (hφ : ∀ t : ℝ, HasDerivAt φ (φ' t) t) (hφ' : ∀ t : ℝ, HasDerivAt φ' (φ'' t) t)
    (x : EuclideanSpace ℝ (Fin 1)) :
    Optimization.hessianMat (fun y : EuclideanSpace ℝ (Fin 1) ↦ φ (y 0)) x 0 0 = φ'' (x 0) := by
  rw [Optimization.hessianMat_apply, (hasFDerivAt_fderiv_lift1D hφ hφ' x).fderiv]
  simp [coord0CLM_apply]

private lemma iteratedFDeriv_three_lift1D {φ φ' φ'' φ''' : ℝ → ℝ}
    (hφ : ∀ t : ℝ, HasDerivAt φ (φ' t) t) (hφ' : ∀ t : ℝ, HasDerivAt φ' (φ'' t) t)
    (hφ'' : ∀ t : ℝ, HasDerivAt φ'' (φ''' t) t) (x u : EuclideanSpace ℝ (Fin 1)) :
    iteratedFDeriv ℝ 3 (fun y : EuclideanSpace ℝ (Fin 1) ↦ φ (y 0)) x ![u, u, u] =
      φ''' (x 0) * (u 0) ^ 3 := by
  let B₂ : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 1)) ℝ :=
    (ContinuousMultilinearMap.mkPiRing ℝ (Fin 2) (1 : ℝ)).compContinuousLinearMap
      (fun _ ↦ coord0CLM)
  have hB₂ : ∀ v : Fin 2 → EuclideanSpace ℝ (Fin 1), B₂ v = v 0 0 * v 1 0 := fun v ↦ by
    simp [B₂, Fin.prod_univ_two, coord0CLM_apply]
  have h2 : iteratedFDeriv ℝ 2 (fun y : EuclideanSpace ℝ (Fin 1) ↦ φ (y 0)) =
      fun y ↦ φ'' (y 0) • B₂ := by
    funext y; ext v
    rw [iteratedFDeriv_two_apply, (hasFDerivAt_fderiv_lift1D hφ hφ' y).fderiv]
    simp [hB₂, coord0CLM_apply, mul_assoc]
  have hfd2 : HasFDerivAt (iteratedFDeriv ℝ 2 (fun y : EuclideanSpace ℝ (Fin 1) ↦ φ (y 0)))
      ((φ''' (x 0) • coord0CLM).smulRight B₂) x := by
    rw [h2]; exact (hasFDerivAt_lift1D hφ'' x).smul_const B₂
  have htail : Fin.tail ![u, u, u] = ![u, u] := by ext i; fin_cases i <;> rfl
  rw [iteratedFDeriv_succ_apply_left, hfd2.fderiv, htail]
  simp only [ContinuousLinearMap.smulRight_apply, smul_apply, coord0CLM_apply, smul_eq_mul,
    hB₂, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma shiftedQuad_props (a : ℝ) :
    let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (x 0 - a) ^ 2 / 2
    (∀ x, gradient g x = EuclideanSpace.single 0 (x 0 - a)) ∧
      TauCeti.HasLipschitzGrad 1 g (gradient g) ∧
      Optimization.IsSelfConcordant g 1 ∧
      (∀ x, Optimization.hessianMat g x 0 0 = 1) := by
  intro g
  have hd1 : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (s - a) ^ 2 / 2) (t - a) t := fun t ↦ by
    have hsub : HasDerivAt (fun s : ℝ ↦ s - a) 1 t := by simpa using (hasDerivAt_id t).sub_const a
    have hsq0 := (hasDerivAt_pow 2 (t - a)).comp t hsub
    have hsq : HasDerivAt (fun s : ℝ ↦ (s - a) ^ 2) (2 * (t - a)) t :=
      hsq0.congr_deriv (by ring)
    exact (hsq.div_const (2 : ℝ)).congr_deriv (by ring)
  have hd2 : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ s - a) 1 t := fun t ↦ by
    simpa using (hasDerivAt_id t).sub_const a
  have hd3 : ∀ t : ℝ, HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) 0 t := fun t ↦ hasDerivAt_const t (1 : ℝ)
  have hgrad : ∀ x, gradient g x = EuclideanSpace.single 0 (x 0 - a) :=
    fun x ↦ gradient_lift1D hd1 x
  have hH : ∀ x, Optimization.hessianMat g x 0 0 = 1 := fun x ↦ hessianMat_lift1D hd1 hd2 x
  have hcd : ContDiff ℝ 3 g := by
    rw [show g = (fun t : ℝ ↦ (t - a) ^ 2 / 2) ∘ coord0CLM from
      funext fun x ↦ by simp [g, coord0CLM_apply]]
    exact (((contDiff_id.sub contDiff_const).pow 2).div_const 2).comp coord0CLM.contDiff
  have hsmooth : TauCeti.HasLipschitzGrad 1 g (gradient g) := by
    rw [TauCeti.hasLipschitzGrad_iff]
    refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
    · refine (hasFDerivAt_lift1D hd1 x).congr_fderiv ?_
      ext v; rw [hgrad]
      simp [coord0CLM_apply, innerSL_apply_apply, EuclideanSpace.inner_single_left]
    · rw [hgrad x, hgrad y, norm_sub_fin_one, norm_sub_fin_one, single0_apply, single0_apply,
        one_mul]
      ring_nf; exact le_rfl
  have hconv : ConvexOn ℝ Set.univ g := by
    have hcd2 : ContDiff ℝ 2 g := hcd.of_le (by norm_num)
    refine (Optimization.strictConvexOn_univ_of_posDef_hessianMat hcd2 fun x ↦ ?_).convexOn
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Optimization.isHermitian_hessianMat hcd2.contDiffAt) fun u hu ↦ ?_
    have hu0 : u 0 ≠ 0 := fun h0 ↦ hu (by ext j; fin_cases j; exact h0)
    have hquad : u ⬝ᵥ (Optimization.hessianMat g x *ᵥ u) = (u 0) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, hH x]; ring
    rw [star_trivial, hquad]; exact sq_pos_of_ne_zero hu0
  have hsc : Optimization.IsSelfConcordant g 1 := by
    rw [Optimization.isSelfConcordant_iff]
    refine ⟨zero_le_one, hcd, hconv, fun x u ↦ ?_⟩
    rw [iteratedFDeriv_three_lift1D hd1 hd2 hd3 x u]
    have hquad : 0 ≤ u.ofLp ⬝ᵥ (Optimization.hessianMat g x *ᵥ u.ofLp) := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, hH x]; nlinarith [sq_nonneg (u 0)]
    simp only [zero_mul, abs_zero]; positivity
  exact ⟨hgrad, hsmooth, hsc, hH⟩

end Helpers

/-! ### 1. Sign discrepancy in the self-concordant lower bound (`t - ln(1 - t)`) -/

/-- Counterexample refuting the printed lower bound with `t - log(1 - t)` instead of
`t - log(1 + t)`: the globally `1`-smooth, `1`-self-concordant function
`f(x) = atanIntegral1D (x 0)` on `ℝ¹` satisfies `1 * ‖y - 0‖_0 = 1 / 2` at `y = e_0 / 2`, yet
`f(y) < f(0) + ⟪∇ f(0), y - 0⟫ + (1 / 2 - log(1 - 1 / 2))`. -/
theorem counterexample_lemma_self_con_omega_typo :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ Optimization.atanIntegral1D (x 0)
    let x : EuclideanSpace ℝ (Fin 1) := 0
    let y : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 / 2 : ℝ)
    TauCeti.HasLipschitzGrad 1 f (gradient f) ∧
      Optimization.IsSelfConcordant f 1 ∧
      1 * Optimization.hessianLocalNorm f x (y - x) = 1 / 2 ∧
      f y < f x + ⟪gradient f x, y - x⟫_ℝ + ((1 / 2 : ℝ) - Real.log (1 - 1 / 2)) := by
  intro f x y
  have hd1 := Optimization.hasDerivAt_atanIntegral1D
  have hd2 := Real.hasDerivAt_arctan
  have hd3 : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ 1 / (1 + s ^ 2)) (-2 * t / (1 + t ^ 2) ^ 2) t :=
    fun t ↦ by
      have hquad : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * t) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_pow 2 t)
      exact ((hasDerivAt_const t (1 : ℝ)).fun_div hquad (by positivity)).congr_deriv (by ring)
  have hgrad : ∀ z : EuclideanSpace ℝ (Fin 1),
      gradient f z = EuclideanSpace.single 0 (Real.arctan (z 0)) := fun z ↦ gradient_lift1D hd1 z
  have hH : ∀ z : EuclideanSpace ℝ (Fin 1),
      Optimization.hessianMat f z 0 0 = 1 / (1 + (z 0) ^ 2) := fun z ↦ hessianMat_lift1D hd1 hd2 z
  have harctan_lip : ∀ a b : ℝ, |Real.arctan a - Real.arctan b| ≤ |a - b| := fun a b ↦ by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := Real.arctan) (f' := fun t ↦ 1 / (1 + t ^ 2))
      (fun t _ ↦ (Real.hasDerivAt_arctan t).hasDerivWithinAt)
      (fun t _ ↦ by
        rw [Real.norm_of_nonneg (by positivity : 0 ≤ 1 / (1 + t ^ 2)), div_le_one (by positivity)]
        linarith [sq_nonneg t])
      convex_univ (mem_univ b) (mem_univ a)
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, one_mul] at h
  have hsmooth : TauCeti.HasLipschitzGrad 1 f (gradient f) := by
    rw [TauCeti.hasLipschitzGrad_iff]
    refine ⟨zero_le_one, fun z ↦ ?_, fun z w ↦ ?_⟩
    · refine (hasFDerivAt_lift1D hd1 z).congr_fderiv ?_
      ext v; rw [hgrad]
      simp [coord0CLM_apply, innerSL_apply_apply, EuclideanSpace.inner_single_left]
    · rw [hgrad z, hgrad w, norm_sub_fin_one, norm_sub_fin_one, single0_apply, single0_apply,
        one_mul]
      exact harctan_lip (z 0) (w 0)
  have hcd : ContDiff ℝ 3 f := by
    rw [show f = Optimization.atanIntegral1D ∘ coord0CLM from
      funext fun z ↦ by simp [f, coord0CLM_apply]]
    exact (contDiffOn_univ.mp Optimization.isSelfConcordant1DOn_atanIntegral1D.2.1).comp
      coord0CLM.contDiff
  have hconv : ConvexOn ℝ Set.univ f := by
    have hcd2 : ContDiff ℝ 2 f := hcd.of_le (by norm_num)
    refine (Optimization.strictConvexOn_univ_of_posDef_hessianMat hcd2 fun z ↦ ?_).convexOn
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Optimization.isHermitian_hessianMat hcd2.contDiffAt) fun u hu ↦ ?_
    have hu0 : u 0 ≠ 0 := fun h0 ↦ hu (by ext j; fin_cases j; exact h0)
    have hquad : u ⬝ᵥ (Optimization.hessianMat f z *ᵥ u) = (1 / (1 + (z 0) ^ 2)) * (u 0) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, hH z]; ring
    rw [star_trivial, hquad]; exact mul_pos (by positivity) (sq_pos_of_ne_zero hu0)
  have hsc : Optimization.IsSelfConcordant f 1 := by
    rw [Optimization.isSelfConcordant_iff]
    refine ⟨zero_le_one, hcd, hconv, fun z u ↦ ?_⟩
    rw [iteratedFDeriv_three_lift1D hd1 hd2 hd3 z u]
    have hquad : u.ofLp ⬝ᵥ (Optimization.hessianMat f z *ᵥ u.ofLp) =
        (1 / (1 + (z 0) ^ 2)) * (u 0) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, hH z]; ring
    rw [hquad, Real.mul_rpow (by positivity) (sq_nonneg _), abs_mul, abs_pow,
      show ((u 0) ^ 2) ^ ((3 : ℝ) / 2) = |u 0| ^ 3 by
        rw [← sq_abs (u 0), ← Real.rpow_natCast |u 0| 2, ← Real.rpow_mul (abs_nonneg _)]; norm_num]
    have hbound : |-2 * z 0 / (1 + (z 0) ^ 2) ^ 2| ≤ 2 * (1 / (1 + (z 0) ^ 2)) ^ ((3 : ℝ) / 2) :=
      by
        refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
        rw [sq_abs, mul_pow, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (by positivity),
          show (3 : ℝ) / 2 * (2 : ℕ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
        have h1z : 0 < 1 + (z 0) ^ 2 := by positivity
        rw [show (-2 * z 0 / (1 + (z 0) ^ 2) ^ 2) ^ 2 = 4 * (z 0) ^ 2 / (1 + (z 0) ^ 2) ^ 4 by
            field_simp [h1z.ne']; ring,
          show (2 : ℝ) ^ 2 * (1 / (1 + (z 0) ^ 2)) ^ 3 = 4 * (1 + (z 0) ^ 2) / (1 + (z 0) ^ 2) ^ 4
            by field_simp [h1z.ne']; ring]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    calc |-2 * z 0 / (1 + (z 0) ^ 2) ^ 2| * |u 0| ^ 3
        ≤ (2 * (1 / (1 + (z 0) ^ 2)) ^ ((3 : ℝ) / 2)) * |u 0| ^ 3 :=
          mul_le_mul_of_nonneg_right hbound (pow_nonneg (abs_nonneg _) 3)
      _ = 2 * 1 * ((1 / (1 + (z 0) ^ 2)) ^ ((3 : ℝ) / 2) * |u 0| ^ 3) := by ring
  have hlnorm : 1 * Optimization.hessianLocalNorm f x (y - x) = 1 / 2 := by
    rw [one_mul, sub_zero, Optimization.hessianLocalNorm_def]
    have hquad : y.ofLp ⬝ᵥ (Optimization.hessianMat f x *ᵥ y.ofLp) = (1 / 2 : ℝ) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, hH x, x, y, PiLp.zero_apply,
        single0_apply]
      norm_num
    rw [hquad, Real.sqrt_sq (by norm_num)]
  have hlt : f y < f x + ⟪gradient f x, y - x⟫_ℝ + ((1 / 2 : ℝ) - Real.log (1 - 1 / 2)) := by
    have hfx : f x = 0 := by simp [f, x]
    have hgx : gradient f x = 0 := by rw [hgrad]; simp [x, Real.arctan_zero]
    have harctan_half : Real.arctan (1 / 2 : ℝ) ≤ 1 / 2 := by
      have h := harctan_lip (1 / 2 : ℝ) 0
      rw [Real.arctan_zero, sub_zero, sub_zero, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h
      exact (abs_le.mp h).2
    have hlog_nonneg : 0 ≤ Real.log (1 + (1 / 2 : ℝ) ^ 2) := Real.log_nonneg (by norm_num)
    have hfy_le : f y ≤ 1 / 4 := by
      simp only [f, y, Optimization.atanIntegral1D_def, single0_apply]; nlinarith
    have hlog_half : Real.log (1 - (1 / 2 : ℝ)) < 0 := by
      rw [show (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
      linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
    rw [hfx, hgx, inner_zero_left, add_zero, zero_add]
    linarith
  exact ⟨hsmooth, hsc, hlnorm, hlt⟩

/-! ### 2. Incremental-rate slope discrepancy in approximate `PAMOO` convergence -/

/-- Counterexample refuting the printed `k < k₀` incremental-decrease slope `1 / 64` when paired
with `k₀ = ⌈4^4 β (‖x₀ - x̂‖ (3 √m β Mf / √μ_L^ε) - 1) / (3 μ_L^ε)⌉` in approximate `PAMOO`
convergence: on `f(x) = ‖x‖² / 2` in `ℝ¹` (`m = 1, β = 1, Mf = 1, ε = 1 / 65536, μ_L^ε = 1`),
starting at `x₀ = 10 e₀`, the exact `PAMOO` trajectory `x_k = (10 / 2^k) e₀` satisfies all
hypotheses, yet at `k = 641 < 2475 = k₀` the printed right-hand side equals `-1 / 64 < 0`. -/
theorem counterexample_epsilon_pamoo_incremental_rate :
    let f : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ ‖x‖ ^ 2 / 2
    let x : ℕ → EuclideanSpace ℝ (Fin 1) :=
      fun k ↦ EuclideanSpace.single 0 (10 * (1 / 2 : ℝ) ^ k)
    let w : ℕ → Fin 1 → ℝ := fun _ _ ↦ (1 / 2 : ℝ)
    let ε : ℝ := 1 / 65536
    let k₀ : ℕ :=
      Int.toNat ⌈(4 : ℝ) ^ 4 * 1 *
        (‖x 0 - 0‖ * (3 * Real.sqrt 1 * 1 * 1 / Real.sqrt 1) - 1) / (3 * 1)⌉
    (∀ i : Fin 1, TauCeti.HasLipschitzGrad 1 (f i) (gradient (f i))) ∧
      (∀ i : Fin 1, Optimization.IsSelfConcordant (f i) 1) ∧
      (0 : EuclideanSpace ℝ (Fin 1)) ∈ epsApproxSolutionSet f ε ∧
      epsLocalStrongConvex f ε = 1 ∧
      pointMaxMinEigenvalue f 0 = 1 ∧
      (0 < ε ∧ ε ≤ min ((1 : ℝ) / 8) (1 / 2) * 1 ^ 3 / (4 ^ 4 * 1 ^ 4 * 1 * 1 ^ 2)) ∧
      (∀ k : ℕ, IsPamooWeight f 0 (x k) (w k)) ∧
      (∀ k : ℕ, x (k + 1) = weightedGDStep f 1 (w k) (x k)) ∧
      641 < k₀ ∧
      ¬ (‖x 641 - 0‖ ≤
          ‖x 0 - 0‖ - (641 : ℝ) * ((1 : ℝ) ^ ((3 : ℝ) / 2) / (64 * 1 ^ 2 * Real.sqrt 1 * 1))) := by
  intro f x w ε k₀
  have hf_eq : ∀ i : Fin 1, f i = fun y : EuclideanSpace ℝ (Fin 1) ↦ (y 0 - 0) ^ 2 / 2 :=
    fun _ ↦ funext fun y ↦ by
      simp only [f, sub_zero, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
  obtain ⟨hgrad0, hsmooth0, hsc0, hH0⟩ := shiftedQuad_props 0
  have hsmooth : ∀ i : Fin 1, TauCeti.HasLipschitzGrad 1 (f i) (gradient (f i)) := fun i ↦ by
    rw [hf_eq i]; exact hsmooth0
  have hsc : ∀ i : Fin 1, Optimization.IsSelfConcordant (f i) 1 := fun i ↦ by
    rw [hf_eq i]; exact hsc0
  have hgrad_id : ∀ i : Fin 1, ∀ y : EuclideanSpace ℝ (Fin 1), gradient (f i) y = y := fun i y ↦ by
    rw [hf_eq i, hgrad0 y]; ext j; fin_cases j; simp
  have hH_all : ∀ i : Fin 1, ∀ y : EuclideanSpace ℝ (Fin 1),
      Optimization.hessianMat (f i) y 0 0 = 1 := fun i y ↦ by rw [hf_eq i]; exact hH0 y
  have hpt : ∀ y : EuclideanSpace ℝ (Fin 1), pointMaxMinEigenvalue f y = 1 := fun y ↦ by
    have hu1 : ProbabilityTheory.IsProbDist (fun _ : Fin 1 ↦ (1 : ℝ)) :=
      ⟨fun _ ↦ zero_le_one, by simp⟩
    have hval : ∀ u : Fin 1 → ℝ, ProbabilityTheory.IsProbDist u →
        minEigenvalue (∑ i : Fin 1, u i • Optimization.hessianMat (f i) y) = 1 := fun u hu ↦ by
      have hu0 : u 0 = 1 := by simpa using hu.2
      rw [minEigenvalue_fin_one]
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_one, hu0, one_mul,
        hH_all 0 y]
    rw [pointMaxMinEigenvalue_eq_minEigenvalue hu1]
    · exact hval (fun _ ↦ 1) hu1
    · intro u hu
      change minEigenvalue (∑ i : Fin 1, u i • Optimization.hessianMat (f i) y) ≤
        minEigenvalue (∑ i : Fin 1, (1 : ℝ) • Optimization.hessianMat (f i) y)
      rw [hval u hu, hval (fun _ ↦ 1) hu1]
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ epsApproxSolutionSet f ε := by
    rw [mem_epsApproxSolutionSet]
    refine fun i ↦ ⟨0, fun y _ ↦ ?_, by simp [f, ε]⟩
    change f i 0 ≤ f i y
    simp only [f, norm_zero, zero_pow two_ne_zero, zero_div]; positivity
  have heps_curv : epsLocalStrongConvex f ε = 1 := by
    rw [epsLocalStrongConvex_def]
    have himg : pointMaxMinEigenvalue f '' epsApproxSolutionSet f ε = {1} := by
      ext r; simp only [Set.mem_image, Set.mem_singleton_iff]
      exact ⟨fun ⟨y, _, hy⟩ ↦ (hpt y).symm.trans hy |>.symm, fun hr ↦ ⟨0, h0_mem, hr ▸ hpt 0⟩⟩
    rw [himg, csSup_singleton]
  have hdiff : ∀ i : Fin 1, Differentiable ℝ (f i) :=
    fun i y ↦ ((hsmooth i).hasFDerivAt y).differentiableAt
  have hpamoo : ∀ k : ℕ, IsPamooWeight f 0 (x k) (w k) := fun k ↦ by
    rw [isPamooWeight_iff]
    refine ⟨fun _ ↦ by norm_num [w], fun u _ ↦ ?_⟩
    change pamooObj f 0 (x k) u ≤ pamooObj f 0 (x k) (w k)
    rw [pamooObj_apply, pamooObj_apply, weightedObjective_apply, weightedObjective_apply,
      weightedObjective_apply, weightedObjective_apply, gradient_weightedObjective hdiff,
      gradient_weightedObjective hdiff]
    simp only [Fin.sum_univ_one, hgrad_id]
    simp only [f, norm_zero, zero_pow two_ne_zero, zero_div, mul_zero, sub_zero, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs, w]
    linarith [show 0 ≤ ‖x k‖ ^ 2 * (u 0 - 1 / 2) ^ 2 by positivity]
  have hstep : ∀ k : ℕ, x (k + 1) = weightedGDStep f 1 (w k) (x k) := fun k ↦ by
    rw [weightedGDStep_apply, gradient_weightedObjective hdiff]
    simp only [Fin.sum_univ_one, hgrad_id, one_smul, w]
    ext j; fin_cases j
    change (x (k + 1)) 0 = (x k - (1 / 2 : ℝ) • x k) 0
    simp only [x, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, single0_apply, pow_succ]; ring
  have hx0_norm : ‖x 0 - 0‖ = 10 := by simp [x]
  have hk₀_gt : 641 < k₀ := by
    have hceil_val : (4 : ℝ) ^ 4 * 1 *
        (‖x 0 - 0‖ * (3 * Real.sqrt 1 * 1 * 1 / Real.sqrt 1) - 1) / (3 * 1) = 7424 / 3 := by
      rw [hx0_norm, Real.sqrt_one]; norm_num
    have hle : (2474 : ℤ) < ⌈(7424 / 3 : ℝ)⌉ := by rw [Int.lt_ceil]; norm_num
    change 641 < Int.toNat ⌈(4 : ℝ) ^ 4 * 1 *
      (‖x 0 - 0‖ * (3 * Real.sqrt 1 * 1 * 1 / Real.sqrt 1) - 1) / (3 * 1)⌉
    rw [hceil_val]; omega
  have hnot_le : ¬ (‖x 641 - 0‖ ≤
      ‖x 0 - 0‖ - (641 : ℝ) * ((1 : ℝ) ^ ((3 : ℝ) / 2) / (64 * 1 ^ 2 * Real.sqrt 1 * 1))) := by
    rw [hx0_norm, Real.one_rpow, Real.sqrt_one]
    have hnn : 0 ≤ ‖x 641‖ := norm_nonneg _
    norm_num; linarith
  exact ⟨hsmooth, hsc, h0_mem, heps_curv, hpt 0, ⟨by norm_num [ε], by norm_num [ε]⟩,
    hpamoo, hstep, hk₀_gt, hnot_le⟩

/-! ### 3. Unboundedness of per-objective-minimum `PAMOO` under `ε`-AAMOO -/

/-- Counterexample showing that for every `ε > 0`, the per-objective-minimum `PAMOO` quadratic
program has no maximizer on `ℝ_+^2` at `0 ∈ 𝒞_ε` for the two `1`-smooth, `1`-self-concordant
shifted quadratics `f_0(x) = (x_0 - √(2ε))² / 2` and `f_1(x) = (x_0 + √(2ε))² / 2` (its value on
`(t, t)` is `4 t ε → +∞`), whereas the reference-point formulation relative to `0 ∈ 𝒞_ε` is
maximized at `w = 0`. -/
theorem counterexample_pamoo_indiv_unbounded_eps_aamoo {ε : ℝ} (hε : 0 < ε) :
    let a : ℝ := Real.sqrt (2 * ε)
    let f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun i x ↦ if i = 0 then (x 0 - a) ^ 2 / 2 else (x 0 + a) ^ 2 / 2
    let xStarI : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      fun i ↦ if i = 0 then EuclideanSpace.single 0 a else EuclideanSpace.single 0 (-a)
    (∀ i : Fin 2, TauCeti.HasLipschitzGrad 1 (f i) (gradient (f i))) ∧
      (∀ i : Fin 2, Optimization.IsSelfConcordant (f i) 1) ∧
      (∀ i : Fin 2, IsMinOn (f i) Set.univ (xStarI i)) ∧
      (0 : EuclideanSpace ℝ (Fin 1)) ∈ epsApproxSolutionSet f ε ∧
      epsLocalStrongConvex f ε = 1 ∧
      (∀ t : ℝ, pamooIndivObj f xStarI 0 (fun _ ↦ t) = 4 * t * ε) ∧
      (¬ ∃ w : Fin 2 → ℝ, IsPamooIndivWeight f xStarI 0 w) ∧
      IsPamooWeight f 0 0 (fun _ ↦ 0) := by
  intro a f xStarI
  have ha_sq : a ^ 2 = 2 * ε := Real.sq_sqrt (by positivity)
  have hf0 : f 0 = fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0 - a) ^ 2 / 2 :=
    funext fun x ↦ by simp [f]
  have hf1 : f 1 = fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0 - (-a)) ^ 2 / 2 :=
    funext fun x ↦ by simp [f, sub_neg_eq_add]
  obtain ⟨hgrad0, hsmooth0, hsc0, hH0⟩ := shiftedQuad_props a
  obtain ⟨hgrad1, hsmooth1, hsc1, hH1⟩ := shiftedQuad_props (-a)
  have hsmooth : ∀ i : Fin 2, TauCeti.HasLipschitzGrad 1 (f i) (gradient (f i)) :=
    Fin.forall_fin_two.mpr ⟨by rw [hf0]; exact hsmooth0, by rw [hf1]; exact hsmooth1⟩
  have hsc : ∀ i : Fin 2, Optimization.IsSelfConcordant (f i) 1 :=
    Fin.forall_fin_two.mpr ⟨by rw [hf0]; exact hsc0, by rw [hf1]; exact hsc1⟩
  have hmin : ∀ i : Fin 2, IsMinOn (f i) Set.univ (xStarI i) :=
    Fin.forall_fin_two.mpr ⟨fun x _ ↦ by
        change f 0 (xStarI 0) ≤ f 0 x
        simp only [f, xStarI, ↓reduceIte, single0_apply, sub_self, zero_pow two_ne_zero, zero_div]
        positivity,
      fun x _ ↦ by
        change f 1 (xStarI 1) ≤ f 1 x
        simp only [f, xStarI, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte, single0_apply,
          neg_add_cancel, zero_pow two_ne_zero, zero_div]
        positivity⟩
  have hgap : ∀ i : Fin 2, f i 0 - f i (xStarI i) = ε :=
    Fin.forall_fin_two.mpr ⟨by
        simp only [f, xStarI, ↓reduceIte, PiLp.zero_apply, zero_sub, neg_sq, ha_sq, single0_apply,
          sub_self, zero_pow two_ne_zero, zero_div, sub_zero]; ring,
      by
        simp only [f, xStarI, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte, PiLp.zero_apply,
          zero_add, ha_sq, single0_apply, neg_add_cancel, zero_pow two_ne_zero, zero_div, sub_zero]
        ring⟩
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ epsApproxSolutionSet f ε :=
    mem_epsApproxSolutionSet.mpr fun i ↦ ⟨xStarI i, hmin i, (hgap i).le⟩
  have hpt : ∀ y : EuclideanSpace ℝ (Fin 1), pointMaxMinEigenvalue f y = 1 := fun y ↦ by
    have hH_all : ∀ i : Fin 2, Optimization.hessianMat (f i) y 0 0 = 1 :=
      Fin.forall_fin_two.mpr ⟨by rw [hf0]; exact hH0 y, by rw [hf1]; exact hH1 y⟩
    have hval : ∀ u : Fin 2 → ℝ, ProbabilityTheory.IsProbDist u →
        minEigenvalue (∑ i : Fin 2, u i • Optimization.hessianMat (f i) y) = 1 := fun u hu ↦ by
      rw [minEigenvalue_fin_one]
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two, hH_all 0,
        hH_all 1, mul_one]
      simpa [Fin.sum_univ_two] using hu.2
    have hu0 : ProbabilityTheory.IsProbDist (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) :=
      ⟨fun _ ↦ by norm_num, by simp⟩
    rw [pointMaxMinEigenvalue_eq_minEigenvalue hu0]
    · exact hval (fun _ ↦ 1 / 2) hu0
    · intro u hu
      change minEigenvalue (∑ i : Fin 2, u i • Optimization.hessianMat (f i) y) ≤
        minEigenvalue (∑ i : Fin 2, (1 / 2 : ℝ) • Optimization.hessianMat (f i) y)
      rw [hval u hu, hval (fun _ ↦ 1 / 2) hu0]
  have heps_curv : epsLocalStrongConvex f ε = 1 := by
    rw [epsLocalStrongConvex_def]
    have himg : pointMaxMinEigenvalue f '' epsApproxSolutionSet f ε = {1} := by
      ext r; simp only [Set.mem_image, Set.mem_singleton_iff]
      exact ⟨fun ⟨y, _, hy⟩ ↦ (hpt y).symm.trans hy |>.symm, fun hr ↦ ⟨0, h0_mem, hr ▸ hpt 0⟩⟩
    rw [himg, csSup_singleton]
  have hdiff : ∀ i : Fin 2, Differentiable ℝ (f i) :=
    fun i y ↦ ((hsmooth i).hasFDerivAt y).differentiableAt
  have hray : ∀ t : ℝ, pamooIndivObj f xStarI 0 (fun _ ↦ t) = 4 * t * ε := fun t ↦ by
    rw [pamooIndivObj_apply, gradient_weightedObjective hdiff]
    have hgrad_sum : ∑ i : Fin 2, t • gradient (f i) 0 = 0 := by
      rw [Fin.sum_univ_two, hf0, hf1, hgrad0 0, hgrad1 0]
      ext j; fin_cases j; simp
    rw [hgrad_sum, norm_zero, zero_pow two_ne_zero, sub_zero, Fin.sum_univ_two, hgap 0, hgap 1]
    ring
  have hno_max : ¬ ∃ w : Fin 2 → ℝ, IsPamooIndivWeight f xStarI 0 w := by
    rintro ⟨w, hw⟩
    rw [isPamooIndivWeight_iff] at hw
    set M : ℝ := pamooIndivObj f xStarI 0 w
    set t : ℝ := max 0 (M / (4 * ε) + 1)
    have hle : pamooIndivObj f xStarI 0 (fun _ ↦ t) ≤ M :=
      hw.2 (show (fun _ : Fin 2 ↦ t) ∈ { u : Fin 2 → ℝ | ∀ i, 0 ≤ u i } from
        fun _ ↦ le_max_left _ _)
    rw [hray t] at hle
    have hmul : M + 4 * ε ≤ 4 * t * ε := by
      have h1 := mul_le_mul_of_nonneg_right (le_max_right 0 (M / (4 * ε) + 1))
        (by positivity : 0 ≤ 4 * ε)
      have hid : (M / (4 * ε) + 1) * (4 * ε) = M + 4 * ε := by field_simp [hε.ne']
      linarith
    linarith
  have href_max : IsPamooWeight f 0 0 (fun _ ↦ 0) := by
    rw [isPamooWeight_iff]
    refine ⟨fun _ ↦ le_rfl, fun u _ ↦ ?_⟩
    change pamooObj f 0 0 u ≤ pamooObj f 0 0 (fun _ ↦ 0)
    rw [pamooObj_apply, pamooObj_apply, sub_self, mul_zero, zero_sub, sub_self, mul_zero, zero_sub]
    have hgrad0_zero : gradient (weightedObjective f (fun _ ↦ 0)) 0 = 0 := by
      rw [gradient_weightedObjective hdiff]; simp
    rw [hgrad0_zero, norm_zero, zero_pow two_ne_zero, neg_zero]
    exact neg_nonpos.mpr (sq_nonneg _)
  exact ⟨hsmooth, hsc, hmin, h0_mem, heps_curv, hray, hno_max, href_max⟩

/-! ### 4. Asymptotic residual discrepancy in approximate `PAMOO` convergence for `β < 1 / 2` -/

/-- Counterexample refuting the printed `k ≥ k₀` asymptotic residual containing `32 √(2 β ε)`
instead of `16 √(2 ε / β)` in approximate `PAMOO` convergence when `β < 1 / 2`: on the globally
`β`-smooth, `1`-self-concordant quadratic `f(x) = (β / 2) ‖x‖²` in `ℝ¹` with `β = 1 / 128`,
`Mf = 1`, `ε = 1 / 2048`, `μ_L^ε = β`, and `xHat = (1 / √8) e_0 ∈ 𝒞_ε`, the stationary exact
`PAMOO` trajectory `x_k = -xHat`, `w_k = 0` satisfies all hypotheses with `k₀ = 0`, yet at
`k = 100` one has `‖x_100 - xHat‖ = 1 / √2` while the printed right-hand side is strictly smaller
than `103 / 150 < 1 / √2`. -/
theorem counterexample_epsilon_pamoo_asymptotic_residual :
    let β : ℝ := 1 / 128
    let ε : ℝ := 1 / 2048
    let f : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ (β / 2) * ‖x‖ ^ 2
    let xHat : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 / Real.sqrt 8)
    let x : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ -xHat
    let w : ℕ → Fin 1 → ℝ := fun _ _ ↦ 0
    let k₀ : ℕ :=
      Int.toNat ⌈(4 : ℝ) ^ 4 * β *
        (‖x 0 - xHat‖ * (3 * Real.sqrt 1 * β * 1 / Real.sqrt β) - 1) / (3 * β)⌉
    (∀ i : Fin 1, TauCeti.HasLipschitzGrad β (f i) (gradient (f i))) ∧
      (∀ i : Fin 1, Optimization.IsSelfConcordant (f i) 1) ∧
      xHat ∈ epsApproxSolutionSet f ε ∧
      epsLocalStrongConvex f ε = β ∧
      pointMaxMinEigenvalue f xHat = β ∧
      (0 < ε ∧ ε ≤ min (β / 8) (1 / (2 * β)) * β ^ 3 / (4 ^ 4 * β ^ 4 * 1 * 1 ^ 2)) ∧
      (∀ k : ℕ, IsPamooWeight f xHat (x k) (w k)) ∧
      (∀ k : ℕ, x (k + 1) = weightedGDStep f 1 (w k) (x k)) ∧
      k₀ ≤ 100 ∧
      ¬ (‖x 100 - xHat‖ ≤
          ‖x k₀ - xHat‖ * (1 - 3 * β / (32 * β)) ^ (((100 - k₀ : ℕ) : ℝ) / 2) +
            Real.sqrt (16 * ε / (3 * β) +
              32 * Real.sqrt (2 * β * ε) / (9 * Real.sqrt (β * 1) * 1))) := by
  intro β ε f xHat x w k₀
  have hβ_pos : 0 < β := by norm_num [β]
  have hd1 : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (β / 2) * s ^ 2) (β * t) t := fun t ↦
    ((hasDerivAt_pow 2 t).const_mul (β / 2)).congr_deriv (by ring)
  have hd2 : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ β * s) β t := fun t ↦ by
    simpa using (hasDerivAt_id t).const_mul β
  have hd3 : ∀ t : ℝ, HasDerivAt (fun _ : ℝ ↦ β) 0 t := fun t ↦ hasDerivAt_const t β
  have hf_eq : ∀ i : Fin 1, f i = fun y : EuclideanSpace ℝ (Fin 1) ↦ (β / 2) * (y 0) ^ 2 :=
    fun _ ↦ funext fun y ↦ by
      simp only [f, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
  have hgrad : ∀ i : Fin 1, ∀ y : EuclideanSpace ℝ (Fin 1),
      gradient (f i) y = EuclideanSpace.single 0 (β * y 0) := fun i y ↦ by
    rw [hf_eq i]; exact gradient_lift1D hd1 y
  have hH : ∀ i : Fin 1, ∀ y : EuclideanSpace ℝ (Fin 1),
      Optimization.hessianMat (f i) y 0 0 = β := fun i y ↦ by
    rw [hf_eq i]; exact hessianMat_lift1D hd1 hd2 y
  have hcd : ∀ i : Fin 1, ContDiff ℝ 3 (f i) := fun i ↦ by
    rw [show f i = (fun t : ℝ ↦ (β / 2) * t ^ 2) ∘ coord0CLM from
      funext fun y ↦ by rw [hf_eq i]; simp [coord0CLM_apply]]
    exact (contDiff_const.mul (contDiff_id.pow 2)).comp coord0CLM.contDiff
  have hsmooth : ∀ i : Fin 1, TauCeti.HasLipschitzGrad β (f i) (gradient (f i)) := fun i ↦ by
    rw [TauCeti.hasLipschitzGrad_iff]
    refine ⟨hβ_pos.le, fun y ↦ ?_, fun y z ↦ ?_⟩
    · rw [hf_eq i]
      refine (hasFDerivAt_lift1D hd1 y).congr_fderiv ?_
      ext v; rw [← hf_eq i, hgrad i]
      simp [coord0CLM_apply, innerSL_apply_apply, EuclideanSpace.inner_single_left]
    · rw [hgrad i y, hgrad i z, norm_sub_fin_one, norm_sub_fin_one, single0_apply, single0_apply,
        ← mul_sub, abs_mul, abs_of_pos hβ_pos]
  have hsc : ∀ i : Fin 1, Optimization.IsSelfConcordant (f i) 1 := fun i ↦ by
    have hcd2 : ContDiff ℝ 2 (f i) := (hcd i).of_le (by norm_num)
    have hconv : ConvexOn ℝ Set.univ (f i) := by
      refine (Optimization.strictConvexOn_univ_of_posDef_hessianMat hcd2 fun y ↦ ?_).convexOn
      refine Matrix.PosDef.of_dotProduct_mulVec_pos
        (Optimization.isHermitian_hessianMat hcd2.contDiffAt) fun u hu ↦ ?_
      have hu0 : u 0 ≠ 0 := fun h0 ↦ hu (by ext j; fin_cases j; exact h0)
      have hquad : u ⬝ᵥ (Optimization.hessianMat (f i) y *ᵥ u) = β * (u 0) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, hH i y]; ring
      rw [star_trivial, hquad]; exact mul_pos hβ_pos (sq_pos_of_ne_zero hu0)
    rw [Optimization.isSelfConcordant_iff]
    refine ⟨zero_le_one, hcd i, hconv, fun y u ↦ ?_⟩
    rw [hf_eq i, iteratedFDeriv_three_lift1D hd1 hd2 hd3 y u]
    have hquad : 0 ≤ u.ofLp ⬝ᵥ (Optimization.hessianMat (f i) y *ᵥ u.ofLp) := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, hH i y]
      nlinarith [sq_nonneg (u.ofLp 0), hβ_pos]
    rw [← hf_eq i]; simp only [zero_mul, abs_zero]; positivity
  have hxHat_sq : ‖xHat‖ ^ 2 = 1 / 8 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    simp only [xHat, single0_apply, Real.norm_eq_abs, sq_abs, div_pow, one_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8)]
  have hxHat_mem : xHat ∈ epsApproxSolutionSet f ε := by
    rw [mem_epsApproxSolutionSet]
    refine fun i ↦ ⟨0, fun y _ ↦ ?_, ?_⟩
    · change f i 0 ≤ f i y
      simp only [f, norm_zero, zero_pow two_ne_zero, mul_zero]; positivity
    · simp only [f, hxHat_sq, norm_zero, zero_pow two_ne_zero, mul_zero, sub_zero, β, ε]
      norm_num
  have hpt : ∀ y : EuclideanSpace ℝ (Fin 1), pointMaxMinEigenvalue f y = β := fun y ↦ by
    have hu1 : ProbabilityTheory.IsProbDist (fun _ : Fin 1 ↦ (1 : ℝ)) :=
      ⟨fun _ ↦ zero_le_one, by simp⟩
    have hval : ∀ u : Fin 1 → ℝ, ProbabilityTheory.IsProbDist u →
        minEigenvalue (∑ i : Fin 1, u i • Optimization.hessianMat (f i) y) = β := fun u hu ↦ by
      have hu0 : u 0 = 1 := by simpa using hu.2
      rw [minEigenvalue_fin_one]
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_one, hu0, one_mul,
        hH 0 y]
    rw [pointMaxMinEigenvalue_eq_minEigenvalue hu1]
    · exact hval (fun _ ↦ 1) hu1
    · intro u hu
      change minEigenvalue (∑ i : Fin 1, u i • Optimization.hessianMat (f i) y) ≤
        minEigenvalue (∑ i : Fin 1, (1 : ℝ) • Optimization.hessianMat (f i) y)
      rw [hval u hu, hval (fun _ ↦ 1) hu1]
  have heps_curv : epsLocalStrongConvex f ε = β := by
    rw [epsLocalStrongConvex_def]
    have himg : pointMaxMinEigenvalue f '' epsApproxSolutionSet f ε = {β} := by
      ext r; simp only [Set.mem_image, Set.mem_singleton_iff]
      exact ⟨fun ⟨y, _, hy⟩ ↦ (hpt y).symm.trans hy |>.symm, fun hr ↦ ⟨xHat, hxHat_mem, hr ▸ hpt _⟩⟩
    rw [himg, csSup_singleton]
  have hdiff : ∀ i : Fin 1, Differentiable ℝ (f i) :=
    fun i y ↦ ((hsmooth i).hasFDerivAt y).differentiableAt
  have hpamoo : ∀ k : ℕ, IsPamooWeight f xHat (x k) (w k) := fun k ↦ by
    rw [isPamooWeight_iff]
    refine ⟨fun _ ↦ le_rfl, fun u _ ↦ ?_⟩
    change pamooObj f xHat (-xHat) u ≤ pamooObj f xHat (-xHat) 0
    have hval0 : ∀ v : Fin 1 → ℝ,
        weightedObjective f v (-xHat) - weightedObjective f v xHat = 0 := fun v ↦ by
      simp only [weightedObjective_apply, f, norm_neg, sub_self]
    have hg0 : gradient (weightedObjective f 0) (-xHat) = 0 := by
      rw [gradient_weightedObjective hdiff]; simp
    rw [pamooObj_apply, pamooObj_apply, hval0 u, hval0 0, mul_zero, zero_sub, zero_sub, hg0,
      norm_zero, zero_pow two_ne_zero, neg_zero]
    exact neg_nonpos.mpr (sq_nonneg _)
  have hstep : ∀ k : ℕ, x (k + 1) = weightedGDStep f 1 (w k) (x k) := fun k ↦ by
    rw [weightedGDStep_apply, gradient_weightedObjective hdiff]
    simp [x, w]
  have hdist : ‖-xHat - xHat‖ = 1 / Real.sqrt 2 := by
    have h1 : -xHat - xHat = (-2 : ℝ) • xHat := by module
    rw [h1, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos two_pos]
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow, hxHat_sq, div_pow, one_pow, Real.sq_sqrt zero_le_two]
    norm_num
  have hk₀_eq : k₀ = 0 := by
    have hsqrtβ : Real.sqrt β = 1 / (8 * Real.sqrt 2) := by
      refine (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr ?_
      rw [div_pow, one_pow, mul_pow, Real.sq_sqrt zero_le_two]; norm_num [β]
    have hprod : ‖x 0 - xHat‖ * (3 * Real.sqrt 1 * β * 1 / Real.sqrt β) = 3 / 16 := by
      change ‖-xHat - xHat‖ * (3 * Real.sqrt 1 * β * 1 / Real.sqrt β) = 3 / 16
      rw [hdist, Real.sqrt_one, hsqrtβ]
      have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
      field_simp [hsq2]; norm_num [β]
    have harg_neg : (4 : ℝ) ^ 4 * β *
        (‖x 0 - xHat‖ * (3 * Real.sqrt 1 * β * 1 / Real.sqrt β) - 1) / (3 * β) ≤ 0 := by
      rw [hprod]; norm_num [β]
    exact Int.toNat_eq_zero.mpr (Int.ceil_le.mpr (by simpa using harg_neg))
  have hnot_le : ¬ (‖x 100 - xHat‖ ≤
      ‖x k₀ - xHat‖ * (1 - 3 * β / (32 * β)) ^ (((100 - k₀ : ℕ) : ℝ) / 2) +
        Real.sqrt (16 * ε / (3 * β) +
          32 * Real.sqrt (2 * β * ε) / (9 * Real.sqrt (β * 1) * 1))) := by
    have hres_eq : Real.sqrt (16 * ε / (3 * β) +
        32 * Real.sqrt (2 * β * ε) / (9 * Real.sqrt (β * 1) * 1)) = 2 / 3 := by
      have hterm1 : 16 * ε / (3 * β) = 1 / 3 := by norm_num [β, ε]
      have hterm2 : 32 * Real.sqrt (2 * β * ε) / (9 * Real.sqrt (β * 1) * 1) = 1 / 9 := by
        rw [mul_one, mul_one, show 2 * β * ε = β * (2 * ε) by ring,
          Real.sqrt_mul hβ_pos.le (2 * ε),
          show 2 * ε = (1 / 32 : ℝ) ^ 2 by norm_num [ε],
          Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 32)]
        have hsqβ : Real.sqrt β ≠ 0 := (Real.sqrt_pos.mpr hβ_pos).ne'
        field_simp [hsqβ]
      rw [hterm1, hterm2, show (1 / 3 : ℝ) + 1 / 9 = (2 / 3 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2 / 3)]
    have hpow_le : (1 - 3 * β / (32 * β)) ^ (((100 - k₀ : ℕ) : ℝ) / 2) ≤ 1 / 50 := by
      rw [hk₀_eq, show 1 - 3 * β / (32 * β) = (29 / 32 : ℝ) by norm_num [β],
        show (((100 - 0 : ℕ) : ℝ) / 2) = (50 : ℕ) by norm_num, Real.rpow_natCast]
      norm_num
    have hdist_le_one : ‖-xHat - xHat‖ ≤ 1 := by
      rw [hdist, div_le_one (Real.sqrt_pos.mpr zero_lt_two)]
      exact (Real.le_sqrt_of_sq_le (by norm_num))
    have hdist_gt : (103 / 150 : ℝ) < 1 / Real.sqrt 2 := by
      refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
      rw [div_pow, div_pow, one_pow, Real.sq_sqrt zero_le_two]; norm_num
    intro hle
    change ‖-xHat - xHat‖ ≤ _ at hle
    rw [hres_eq] at hle
    have hmul : ‖-xHat - xHat‖ * (1 - 3 * β / (32 * β)) ^ (((100 - k₀ : ℕ) : ℝ) / 2) ≤ 1 / 50 := by
      calc ‖-xHat - xHat‖ * (1 - 3 * β / (32 * β)) ^ (((100 - k₀ : ℕ) : ℝ) / 2)
          ≤ 1 * (1 / 50) := mul_le_mul hdist_le_one hpow_le (by positivity) zero_le_one
        _ = 1 / 50 := one_mul _
    rw [hdist] at hle hmul
    linarith
  exact ⟨hsmooth, hsc, hxHat_mem, heps_curv, hpt xHat, ⟨by norm_num [ε], by norm_num [β, ε]⟩,
    hpamoo, hstep, hk₀_eq ▸ Nat.zero_le 100, hnot_le⟩

/-! ### 5. Uniform-average formula and strong-convexity scaling in the Selection Example -/

/-- Counterexample to the printed uniform-average formula and `O(1 / m)` strong-convexity claim
for the Selection Example in `main_paper.tex:168–172` (`arXiv:2502.14096v2`): for `m + 1 ≥ 3`
objectives on `ℝ^(n + 2)` and any `Δ ∈ [0, 1 / 2]`, the family `selectExample m (n + 1) Δ` has
common minimizer `0`, yet at `e₀ = EuclideanSpace.single 0 1` the uniform average strictly exceeds
the printed value `(2 - Δ) / (m + 1)` (missing the multiplicity `m` on the first `m` objectives),
and its minimal Hessian eigenvalue at every `x` exceeds `2 * Δ` (remaining bounded away from `0`
uniformly in `m` whenever `Δ > 0`). -/
theorem counterexample_selection_example_uniform_average {m n : ℕ} (hm : 2 ≤ m) {Δ : ℝ}
    (hΔ0 : 0 ≤ Δ) (hΔ : Δ ≤ 1 / 2) :
    let f := selectExample m (n + 1) Δ
    let wU : Fin (m + 1) → ℝ := fun _ ↦ 1 / ((m : ℝ) + 1)
    let e₀ : EuclideanSpace ℝ (Fin (n + 2)) := EuclideanSpace.single 0 1
    IsCommonMinimizer f 0 ∧
    ProbabilityTheory.IsProbDist wU ∧
    weightedObjective f wU e₀ ≠
      (2 - Δ) / ((m : ℝ) + 1) * (e₀ 0) ^ 2 +
        ((Δ + 1) / ((m : ℝ) + 1)) * ∑ j ∈ Finset.univ.erase (0 : Fin (n + 2)), (e₀ j) ^ 2 ∧
    (∀ x : EuclideanSpace ℝ (Fin (n + 2)),
      2 * Δ < minEigenvalue (Optimization.hessianMat (weightedObjective f wU) x)) := by
  intro f wU e₀
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hwU : ProbabilityTheory.IsProbDist wU := by
    refine ⟨fun _ ↦ by positivity, ?_⟩
    simp only [wU, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one]
    exact mul_one_div_cancel hm1.ne'
  have hne : weightedObjective f wU e₀ ≠
      (2 - Δ) / ((m : ℝ) + 1) * (e₀ 0) ^ 2 +
        ((Δ + 1) / ((m : ℝ) + 1)) * ∑ j ∈ Finset.univ.erase (0 : Fin (n + 2)), (e₀ j) ^ 2 := by
    rw [(selectExample_uniform_curvature m n hΔ e₀).1]
    have hzero : ∑ j ∈ Finset.univ.erase (0 : Fin (n + 2)), (e₀ j) ^ 2 = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        simp [e₀, Finset.ne_of_mem_erase hj]
    have he0 : e₀ 0 = 1 := by simp [e₀]
    rw [hzero, he0, one_pow, mul_one, mul_zero, add_zero, mul_one, mul_zero, add_zero]
    refine ne_of_gt (div_lt_div_of_pos_right ?_ hm1)
    nlinarith
  have heig : ∀ x : EuclideanSpace ℝ (Fin (n + 2)),
      2 * Δ < minEigenvalue (Optimization.hessianMat (weightedObjective f wU) x) := fun x ↦ by
    rw [(selectExample_uniform_curvature m n hΔ x).2.1, lt_div_iff₀ hm1]
    nlinarith
  exact ⟨isCommonMinimizer_selectExample m (n + 1) hΔ0 (by linarith), hwU, hne, heig⟩

end Papers.arxiv_2502_14096
