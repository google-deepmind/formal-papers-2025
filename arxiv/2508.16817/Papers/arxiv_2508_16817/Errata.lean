module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xavier Gonzalez, Leo Kozachkov, David M. Zoltowski, Kenneth L. Clarkson, and Scott Linderman,
"Predictability Enables Parallelization of Nonlinear State Space Models", arXiv:2508.16817v4
(2026-02-07 source snapshot), https://arxiv.org/abs/2508.16817. Original paper copyright (c)
2025-2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2508_16817.Complexity

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Source Statement Discrepancy Counterexamples

Compiling counterexamples on genuine smooth nonlinear state space models (satisfying every standing
and local assumption of `arXiv:2508.16817v4`, `2026-02-07` source snapshot) for the
formula discrepancies recorded in `Papers/arxiv_2508_16817/README.md` (`## Formalization Notes`).

## Main declarations

- `Papers.arxiv_2508_16817.erratum_appendixE_weight_matrix_bound`: refutes the unguarded
  `(w⁻¹)^T = ((2 ρ a + β e^λ) / β)^T` Euclidean prefactor in Appendix E
  (general DEER convergence bound) at both `i = 0` and `i = 1` when `w > 1`.
- `Papers.arxiv_2508_16817.erratum_appendixF_basin_step_bound`: refutes the Appendix F
  basin-entry step bound `log(1 / β) * log(e^λ * ‖e^(0)‖ * L / μ)` on a smooth contractive
  nonlinear SSM starting outside the `2μ / L` quadratic basin (`k_Q ≥ 1`).
- `Papers.arxiv_2508_16817.erratum_appendixK1_ansatz_sign`: refutes the missing sign in the
  Appendix K.1 two-phase step-count ansatz (`1 / log β * log(...) < 0` when `‖r₀‖ > μ / (χ_w L)`).
- `Papers.arxiv_2508_16817.discrepancy_appendixC_remark3_two_factor`: documents the two algebraic
  discrepancies in Appendix C, Remark 3 (`07_appendix.tex`, lines 505–511): submultiplicativity
  forces `‖J₂ * J₁‖ ≤ 1` whenever `‖J₁‖ ≤ 1` and `‖J₂‖ ≤ 1`, while the two-factor envelope
  `a * exp (-2 * λ)` can already lie strictly below `1` even when `a > exp λ`.

## Source correspondence

- `07_appendix.tex`, Appendix C, Remark 3 (lines 505–511):
  `discrepancy_appendixC_remark3_two_factor`.
- `07_appendix.tex`, Appendix E (diagonal weight matrix `W` and general DEER convergence bound):
  `erratum_appendixE_weight_matrix_bound` (repaired in `deer_converges_globally_of_beta`).
- `07_appendix.tex`, Appendix F ("Number of Steps to reach basin of quadratic convergence"):
  `erratum_appendixF_basin_step_bound` (repaired in
  `deer_steps_to_quadratic_basin_of_contraction` and
  `deer_steps_to_quadratic_basin_of_constant_metric`).
- `07_appendix.tex`, Appendix K.1 (two-phase step-count ansatz):
  `erratum_appendixK1_ansatz_sign` (repaired in `two_phase_step_count_iff`).

## Formalization notes

All items in this module document verified discrepancies in `07_appendix.tex` (`arXiv:2508.16817v4`,
`2026-02-07` snapshot) and accompany `Papers/arxiv_2508_16817/README.md`
(`## Formalization Notes`).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace

namespace Papers.arxiv_2508_16817

noncomputable section Counterexamples

/-- Smooth 1D nonlinear contractive step map `x ↦ x / 100 + sin(x) / 200`. -/
def erratumStepE (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ : Fin 1 ↦ (1 / 100 : ℝ) * x 0 + (1 / 200 : ℝ) * Real.sin (x 0)

/-- Definitional equation for `erratumStepE`. -/
theorem erratumStepE_def :
    erratumStepE = fun x : EuclideanSpace ℝ (Fin 1) ↦
      WithLp.toLp 2 fun _ : Fin 1 ↦ (1 / 100 : ℝ) * x 0 + (1 / 200 : ℝ) * Real.sin (x 0) :=
  rfl

/-- Pointwise evaluation of `erratumStepE`. -/
@[simp, grind =]
theorem erratumStepE_apply (x : EuclideanSpace ℝ (Fin 1)) :
    erratumStepE x =
      WithLp.toLp 2 fun _ : Fin 1 ↦ (1 / 100 : ℝ) * x 0 + (1 / 200 : ℝ) * Real.sin (x 0) :=
  rfl

private lemma contDiff_erratumStepE : ContDiff ℝ 1 erratumStepE := by
  let e : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] (Fin 1 → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)
  let coord : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp e.toContinuousLinearMap
  have hpi : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦
      fun _ : Fin 1 ↦ (1 / 100 : ℝ) * x 0 + (1 / 200 : ℝ) * Real.sin (x 0)) := by
    rw [contDiff_pi]
    intro _
    exact (contDiff_const.mul coord.contDiff).add
      (contDiff_const.mul (Real.contDiff_sin.comp coord.contDiff))
  exact e.symm.contDiff.comp hpi

private lemma hasFDerivAt_erratumStepE (x : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt erratumStepE
      (Matrix.toEuclideanCLM (𝕜 := ℝ)
        (Matrix.diagonal fun _ : Fin 1 ↦ (1 / 100 : ℝ) + (1 / 200 : ℝ) * Real.cos (x 0))) x := by
  let e : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] (Fin 1 → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)
  let coord : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp e.toContinuousLinearMap
  have hcoord : ∀ i : Fin 1, HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 1) ↦
        (1 / 100 : ℝ) * y 0 + (1 / 200 : ℝ) * Real.sin (y 0))
      (((1 / 100 : ℝ) + (1 / 200 : ℝ) * Real.cos (x 0)) • coord) x := fun _ ↦ by
    have hlin : HasFDerivAt (fun y ↦ (1 / 100 : ℝ) * coord y) ((1 / 100 : ℝ) • coord) x :=
      coord.hasFDerivAt.const_mul (1 / 100 : ℝ)
    have hsin := ((Real.hasDerivAt_sin (x 0)).comp_hasFDerivAt x coord.hasFDerivAt).const_mul
      (1 / 200 : ℝ)
    exact (hlin.add hsin).congr_fderiv (by rw [smul_smul, add_smul])
  have hcomp := e.symm.toContinuousLinearMap.hasFDerivAt.comp x (hasFDerivAt_pi.mpr hcoord)
  have hderiv_eq :
      e.symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.pi fun _ ↦
            ((1 / 100 : ℝ) + (1 / 200 : ℝ) * Real.cos (x 0)) • coord) =
        Matrix.toEuclideanCLM (𝕜 := ℝ)
          (Matrix.diagonal fun _ : Fin 1 ↦ (1 / 100 : ℝ) + (1 / 200 : ℝ) * Real.cos (x 0)) := by
    ext y i
    fin_cases i
    simp [e, coord, Matrix.mulVec_diagonal]
  rwa [hderiv_eq] at hcomp

private lemma stepJacobian_erratumStepE (t : Fin 2) (u : EuclideanSpace ℝ (Fin 1)) :
    stepJacobian (fun _ : Fin 2 ↦ erratumStepE) t u =
      Matrix.diagonal fun _ : Fin 1 ↦ (1 / 100 : ℝ) + (1 / 200 : ℝ) * Real.cos (u 0) := by
  rw [stepJacobian_def, (hasFDerivAt_erratumStepE u).fderiv]
  exact Matrix.toEuclideanLin.symm_apply_apply _

private lemma abs_cos_sub_cos_le_abs (x y : ℝ) : |Real.cos x - Real.cos y| ≤ |x - y| := by
  have hdiff : ∀ z ∈ Set.univ, DifferentiableAt ℝ Real.cos z := fun z _ ↦
    (Real.hasDerivAt_cos z).differentiableAt
  have hbd : ∀ z ∈ Set.univ, ‖deriv Real.cos z‖ ≤ (1 : ℝ) := fun z _ ↦ by
    rw [(Real.hasDerivAt_cos z).deriv, Real.norm_eq_abs, abs_neg]
    exact Real.abs_sin_le_one z
  simpa only [Real.norm_eq_abs, one_mul] using
    convex_univ.norm_image_sub_le_of_norm_deriv_le hdiff hbd (Set.mem_univ y) (Set.mem_univ x)

/-- **Weight-matrix prefactor counterexample**:
on a smooth `2`-step `1`-dimensional nonlinear contractive SSM (`f_t(x) = x / 100 + sin(x) / 200`)
with `a = 1`, `b = 1 / 3`, `λ = log(3 / 200)`, `ρ = 3 / 200`, and `β = 1 / 2`, the weight formula
`w = β / (2 ρ a + β e^λ)` evaluates to `w = 40 / 3 > 1`, so
`((2 ρ a + β e^λ) / β)^T = 9 / 1600 < 1` and the unguarded `(w⁻¹)^T` prefactor bound fails at
both `i = 0` and `i = 1`. -/
theorem erratum_appendixE_weight_matrix_bound :
    let f : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ ↦ erratumStepE
    let a : ℝ := 1
    let b : ℝ := 1 / 3
    let lam : ℝ := Real.log (3 / 200)
    let ρ : ℝ := 3 / 200
    let β : ℝ := 1 / 2
    let w : ℝ := β / (2 * ρ * a + β * Real.exp lam)
    let s₀ : EuclideanSpace ℝ (Fin 1) := 0
    let sInit : EuclideanSpace ℝ (Fin 2 × Fin 1) := stackSingle 0 (WithLp.toLp 2 ![Real.pi])
    (∀ t : Fin 2, ContDiff ℝ 1 (f t)) ∧
      HasLLERegularity f a b lam ∧
      (∀ (t : Fin 2) (s : EuclideanSpace ℝ (Fin 2 × Fin 1)),
        0 < t.val → ‖stepJacobian f t (prevState 0 s t)‖ ≤ ρ) ∧
      1 < w ∧
      ‖deerIter f s₀ sInit 0 - trueTrajectory f s₀‖ >
        ((2 * ρ * a + β * Real.exp lam) / β) ^ (2 : ℕ) * β ^ (0 : ℕ) *
          ‖sInit - trueTrajectory f s₀‖ ∧
      ‖deerIter f s₀ sInit 1 - trueTrajectory f s₀‖ >
        ((2 * ρ * a + β * Real.exp lam) / β) ^ (2 : ℕ) * β ^ (1 : ℕ) *
          ‖sInit - trueTrajectory f s₀‖ := by
  dsimp only
  let f : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ erratumStepE
  let s₀ : EuclideanSpace ℝ (Fin 1) := 0
  let sInit : EuclideanSpace ℝ (Fin 2 × Fin 1) := stackSingle 0 (WithLp.toLp 2 ![Real.pi])
  have hcont : ∀ t : Fin 2, ContDiff ℝ 1 (f t) := fun _ ↦ contDiff_erratumStepE
  have hnorm_diag : ∀ x : ℝ,
      ‖Matrix.diagonal fun _ : Fin 1 ↦ x‖ = |x| := fun x ↦ by
    rw [Matrix.l2_opNorm_diagonal]
    exact le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg x)).mpr fun _ ↦ by
        rw [Real.norm_eq_abs])
      (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (fun _ : Fin 1 ↦ x) 0)
  have hstep_bd : ∀ u : EuclideanSpace ℝ (Fin 1),
      (1 / 200 : ℝ) ≤ (1 / 100 : ℝ) + (1 / 200 : ℝ) * Real.cos (u 0) ∧
        (1 / 100 : ℝ) + (1 / 200 : ℝ) * Real.cos (u 0) ≤ 3 / 200 := fun u ↦ by
    have h1 := Real.neg_one_le_cos (u 0); have h2 := Real.cos_le_one (u 0)
    constructor <;> linarith
  have hstep_norm : ∀ (t : Fin 2) (s : EuclideanSpace ℝ (Fin 2 × Fin 1)),
      0 < t.val → ‖stepJacobian f t (prevState 0 s t)‖ ≤ (3 / 200 : ℝ) := fun t s _ ↦ by
    rw [stepJacobian_erratumStepE, hnorm_diag, abs_of_nonneg (by
      linarith [(hstep_bd (prevState 0 s t)).1])]
    exact (hstep_bd (prevState 0 s t)).2
  have hlle : HasLLERegularity f 1 (1 / 3) (Real.log (3 / 200)) := by
    rw [hasLLERegularity_iff]
    refine ⟨le_rfl, by norm_num, by norm_num, fun t k hkt ht s ↦ ?_⟩
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · rw [chainProd_zero, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one, mul_one]
      rw [← Matrix.diagonal_one, hnorm_diag, abs_one]
      constructor <;> norm_num
    · have hexp1 : Real.exp (Real.log (3 / 200 : ℝ) * ((1 : ℕ) : ℝ)) = 3 / 200 := by
        rw [Nat.cast_one, mul_one, Real.exp_log (by norm_num)]
      rw [chainProd_one, dite_eq_left_of_eq_true (eq_true ht), stepJacobian_erratumStepE,
        hnorm_diag, hexp1]
      have hb1 := (hstep_bd (prevState 0 s ⟨t, ht⟩)).1
      have hb2 := (hstep_bd (prevState 0 s ⟨t, ht⟩)).2
      rw [abs_of_nonneg (by linarith)]
      exact ⟨by linarith, by linarith⟩
  have htrue0 : trueTrajectory f s₀ = 0 := by
    rw [blockVec_ext_iff]
    intro t
    have hzero : ∀ k : ℕ, (hk : k < 3) → trueState f s₀ ⟨k, hk⟩ = 0 := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        have hlt : k < 2 := by omega
        have heq : (⟨k + 1, hk⟩ : Fin 3) = (⟨k, hlt⟩ : Fin 2).succ := rfl
        rw [heq, trueState_succ]
        have ihk : trueState f s₀ (⟨k, hlt⟩ : Fin 2).castSucc = 0 := ih (by omega)
        rw [ihk]
        ext i; fin_cases i; simp [f]
    rw [blockVec_trueTrajectory, blockVec_zero]
    exact hzero (t.val + 1) (by omega)
  have hsInit_norm : ‖sInit - trueTrajectory f s₀‖ = Real.pi := by
    rw [htrue0, sub_zero, norm_stackSingle, EuclideanSpace.norm_eq]
    simp [Real.norm_eq_abs, Real.sqrt_sq Real.pi_pos.le]
  have hw_gt :
      (1 : ℝ) < (1 / 2) / (2 * (3 / 200) * 1 + (1 / 2) * Real.exp (Real.log (3 / 200))) := by
    rw [Real.exp_log (by norm_num)]; norm_num
  have hpref : ((2 * (3 / 200) * 1 + (1 / 2) * Real.exp (Real.log (3 / 200))) / (1 / 2 : ℝ)) ^ 2 =
      9 / 1600 := by
    rw [Real.exp_log (by norm_num)]; norm_num
  have hfail0 : ‖deerIter f s₀ sInit 0 - trueTrajectory f s₀‖ >
      ((2 * (3 / 200) * 1 + (1 / 2) * Real.exp (Real.log (3 / 200))) / (1 / 2 : ℝ)) ^ 2 *
        (1 / 2 : ℝ) ^ 0 * ‖sInit - trueTrajectory f s₀‖ := by
    rw [deerIter_zero, hsInit_norm, hpref, pow_zero, mul_one]
    linarith [Real.pi_pos]
  have hstep1 : blockVec (deerIter f s₀ sInit 1) 1 = WithLp.toLp 2 ![Real.pi / 200] := by
    rw [deerIter_succ, deerIter_zero]
    have h0 : blockVec (deerStep f s₀ sInit - sInit) 0 = -WithLp.toLp 2 ![Real.pi] := by
      rw [blockVec_deerStep_sub_eq]
      ext i; fin_cases i; simp [f, s₀, sInit]
    have h1 := blockVec_deerStep_sub_eq f s₀ sInit 1
    have hp0 : prevState 0 (deerStep f s₀ sInit - sInit) 1 = -WithLp.toLp 2 ![Real.pi] := by
      rw [prevState_of_pos 0 _ (by norm_num)]; exact h0
    have hps : prevState s₀ sInit 1 = WithLp.toLp 2 ![Real.pi] := by
      rw [prevState_of_pos s₀ sInit (by norm_num)]; simp [sInit]
    have hb1 : blockVec sInit 1 = 0 := by simp [sInit]
    rw [blockVec_sub, hb1, sub_zero, hp0, blockVec_residual, hb1, hps, zero_sub] at h1
    dsimp only [f] at h1 ⊢
    rw [stepJacobian_erratumStepE] at h1
    rw [h1]
    ext i; fin_cases i
    have hf1 : erratumStepE (WithLp.toLp 2 ![Real.pi]) 0 = Real.pi / 100 := by
      simp [erratumStepE, Real.sin_pi]; ring
    have hlin1 :
        ((Matrix.diagonal fun _ : Fin 1 ↦
          (1 / 100 : ℝ) + (1 / 200 : ℝ) * Real.cos (WithLp.toLp 2 ![Real.pi] 0)).toEuclideanLin
          (-WithLp.toLp 2 ![Real.pi])) 0 = -(Real.pi / 200) := by
      simp [Matrix.toLpLin_apply, Real.cos_pi]; ring
    change ((Matrix.diagonal fun _ : Fin 1 ↦
        (1 / 100 : ℝ) + (1 / 200 : ℝ) * Real.cos (WithLp.toLp 2 ![Real.pi] 0)).toEuclideanLin
        (-WithLp.toLp 2 ![Real.pi]) - -erratumStepE (WithLp.toLp 2 ![Real.pi])) 0 =
        Real.pi / 200
    rw [PiLp.sub_apply, PiLp.neg_apply, hlin1, hf1]
    ring
  have hnorm1 : Real.pi / 200 ≤ ‖deerIter f s₀ sInit 1 - trueTrajectory f s₀‖ := by
    rw [htrue0, sub_zero]
    have hblk := norm_blockVec_le (deerIter f s₀ sInit 1) 1
    rw [hstep1, EuclideanSpace.norm_eq] at hblk
    simpa [Real.norm_eq_abs, Real.sqrt_sq (by positivity : (0 : ℝ) ≤ Real.pi / 200)] using hblk
  have hfail1 : ‖deerIter f s₀ sInit 1 - trueTrajectory f s₀‖ >
      ((2 * (3 / 200) * 1 + (1 / 2) * Real.exp (Real.log (3 / 200))) / (1 / 2 : ℝ)) ^ 2 *
        (1 / 2 : ℝ) ^ 1 * ‖sInit - trueTrajectory f s₀‖ := by
    rw [hsInit_norm, hpref, pow_one]
    linarith [Real.pi_pos]
  exact ⟨hcont, hlle, hstep_norm, hw_gt, hfail0, hfail1⟩

/-- Smooth 2-step 1D contractive SSM with `f₀ = 0` and `f₁(x) = (3 / 10) sin(x)`. -/
def erratumStepF (t : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  if t.val = 0 then (0 : EuclideanSpace ℝ (Fin 1))
  else WithLp.toLp 2 fun _ : Fin 1 ↦ (3 / 10 : ℝ) * Real.sin (x 0)

/-- Definitional equation for `erratumStepF`. -/
theorem erratumStepF_def :
    erratumStepF = fun (t : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) ↦
      if t.val = 0 then (0 : EuclideanSpace ℝ (Fin 1))
      else WithLp.toLp 2 fun _ : Fin 1 ↦ (3 / 10 : ℝ) * Real.sin (x 0) :=
  rfl

/-- Pointwise evaluation of `erratumStepF`. -/
@[simp, grind =]
theorem erratumStepF_apply (t : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) :
    erratumStepF t x =
      if t.val = 0 then (0 : EuclideanSpace ℝ (Fin 1))
      else WithLp.toLp 2 fun _ : Fin 1 ↦ (3 / 10 : ℝ) * Real.sin (x 0) :=
  rfl

private lemma contDiff_erratumStepF (t : Fin 2) : ContDiff ℝ 1 (erratumStepF t) := by
  by_cases ht : t.val = 0
  · have hz : erratumStepF t = 0 := funext fun x ↦ by simp [erratumStepF, ht]
    rw [hz]; exact contDiff_const
  · have hf1 : erratumStepF t =
        fun x ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ (3 / 10 : ℝ) * Real.sin (x 0) :=
      funext fun x ↦ by simp [erratumStepF, ht]
    rw [hf1]
    let e : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] (Fin 1 → ℝ) :=
      PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)
    let coord : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp e.toContinuousLinearMap
    have hpi : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦
        fun _ : Fin 1 ↦ (3 / 10 : ℝ) * Real.sin (x 0)) := by
      rw [contDiff_pi]
      intro _
      exact contDiff_const.mul (Real.contDiff_sin.comp coord.contDiff)
    exact e.symm.contDiff.comp hpi

private lemma stepJacobian_erratumStepF1 (u : EuclideanSpace ℝ (Fin 1)) :
    stepJacobian erratumStepF 1 u =
      Matrix.diagonal fun _ : Fin 1 ↦ (3 / 10 : ℝ) * Real.cos (u 0) := by
  let e : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] (Fin 1 → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)
  let coord : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp e.toContinuousLinearMap
  have h1 : erratumStepF 1 =
      fun x ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ (3 / 10 : ℝ) * Real.sin (x 0) :=
    funext fun x ↦ by simp [erratumStepF]
  have hfderiv : HasFDerivAt (erratumStepF 1)
      (Matrix.toEuclideanCLM (𝕜 := ℝ)
        (Matrix.diagonal fun _ : Fin 1 ↦ (3 / 10 : ℝ) * Real.cos (u 0))) u := by
    rw [h1]
    have hcoord : ∀ i : Fin 1, HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin 1) ↦ (3 / 10 : ℝ) * Real.sin (y 0))
        (((3 / 10 : ℝ) * Real.cos (u 0)) • coord) u := fun _ ↦
      (((Real.hasDerivAt_sin (u 0)).comp_hasFDerivAt u coord.hasFDerivAt).const_mul
        (3 / 10 : ℝ)).congr_fderiv (by rw [smul_smul])
    have hcomp := e.symm.toContinuousLinearMap.hasFDerivAt.comp u (hasFDerivAt_pi.mpr hcoord)
    have hderiv_eq :
        e.symm.toContinuousLinearMap.comp
            (ContinuousLinearMap.pi fun _ ↦ ((3 / 10 : ℝ) * Real.cos (u 0)) • coord) =
          Matrix.toEuclideanCLM (𝕜 := ℝ)
            (Matrix.diagonal fun _ : Fin 1 ↦ (3 / 10 : ℝ) * Real.cos (u 0)) := by
      ext y i; fin_cases i; simp [e, coord, Matrix.mulVec_diagonal]
    rwa [hderiv_eq] at hcomp
  rw [stepJacobian_def, hfderiv.fderiv]
  exact Matrix.toEuclideanLin.symm_apply_apply _

/-- **Basin-entry step-count counterexample**:
on a smooth `2`-step `1`-dimensional nonlinear contractive SSM (`f₀ = 0`, `f₁(x) = (3 / 10) sin(x)`)
with `L = 3 / 10`, `λ = log(3 / 10)`, `β = 99 / 100` (satisfying `e^λ ≤ β / (2 + β)`), and initial
guess `sInit = (20, 0)` strictly outside the `2μ / L` quadratic basin (`k_Q ≥ 1`), the expression
`log(1 / β) * log(e^λ * ‖e^(0)‖ * L / μ)` is strictly positive yet strictly less than `1`, failing
to upper-bound `k_Q`. -/
theorem erratum_appendixF_basin_step_bound :
    let f : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := erratumStepF
    let lam : ℝ := Real.log (3 / 10)
    let β : ℝ := 99 / 100
    let L : ℝ := 3 / 10
    let μ : ℝ := meritPLConst f Set.univ
    let s₀ : EuclideanSpace ℝ (Fin 1) := 0
    let sInit : EuclideanSpace ℝ (Fin 2 × Fin 1) := stackSingle 0 (WithLp.toLp 2 ![20])
    (∀ t : Fin 2, ContDiff ℝ 1 (f t)) ∧
      (0 ≤ β ∧ β < 1) ∧
      Real.exp lam ≤ β / (2 + β) ∧
      (∀ (t : Fin 2) (s : EuclideanSpace ℝ (Fin 2 × Fin 1)),
        0 < t.val → ‖stepJacobian f t (prevState 0 s t)‖ ≤ Real.exp lam) ∧
      (∀ t : Fin 2, 0 < t.val → ∀ u v : EuclideanSpace ℝ (Fin 1),
        ‖stepJacobian f t u - stepJacobian f t v‖ ≤ L * ‖u - v‖) ∧
      0 < μ ∧
      2 * μ / L < ‖residual f s₀ sInit‖ ∧
      0 < Real.log (1 / β) * Real.log (Real.exp lam * ‖sInit - trueTrajectory f s₀‖ * L / μ) ∧
      Real.log (1 / β) * Real.log (Real.exp lam * ‖sInit - trueTrajectory f s₀‖ * L / μ) < 1 := by
  dsimp only
  let f : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := erratumStepF
  let lam : ℝ := Real.log (3 / 10)
  let β : ℝ := 99 / 100
  let L : ℝ := 3 / 10
  let μ : ℝ := meritPLConst f Set.univ
  let s₀ : EuclideanSpace ℝ (Fin 1) := 0
  let sInit : EuclideanSpace ℝ (Fin 2 × Fin 1) := stackSingle 0 (WithLp.toLp 2 ![20])
  have hnorm_diag : ∀ x : ℝ, ‖Matrix.diagonal fun _ : Fin 1 ↦ x‖ = |x| := fun x ↦ by
    rw [Matrix.l2_opNorm_diagonal]
    exact le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg x)).mpr fun _ ↦ by
        rw [Real.norm_eq_abs])
      (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (fun _ : Fin 1 ↦ x) 0)
  have hstep : ∀ (t : Fin 2) (s : EuclideanSpace ℝ (Fin 2 × Fin 1)),
      0 < t.val → ‖stepJacobian f t (prevState 0 s t)‖ ≤ Real.exp lam := fun t s ht ↦ by
    have ht1 : t = 1 := Fin.ext (by omega)
    subst ht1
    rw [stepJacobian_erratumStepF1, hnorm_diag, Real.exp_log (by norm_num), abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 10)]
    exact mul_le_of_le_one_right (by norm_num) (Real.abs_cos_le_one _)
  have hlip : ∀ t : Fin 2, 0 < t.val → ∀ u v : EuclideanSpace ℝ (Fin 1),
      ‖stepJacobian f t u - stepJacobian f t v‖ ≤ L * ‖u - v‖ := fun t ht u v ↦ by
    have ht1 : t = 1 := Fin.ext (by omega)
    subst ht1
    rw [stepJacobian_erratumStepF1, stepJacobian_erratumStepF1]
    have hsub :
        (Matrix.diagonal fun _ : Fin 1 ↦ (3 / 10 : ℝ) * Real.cos (u 0)) -
          (Matrix.diagonal fun _ : Fin 1 ↦ (3 / 10 : ℝ) * Real.cos (v 0)) =
          Matrix.diagonal fun _ : Fin 1 ↦ (3 / 10 : ℝ) * (Real.cos (u 0) - Real.cos (v 0)) := by
      ext i j; by_cases hij : i = j <;> [subst hij; skip] <;> simp [*, mul_sub]
    rw [hsub, hnorm_diag, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 10)]
    have hcos := abs_cos_sub_cos_le_abs (u 0) (v 0)
    have hi : |u 0 - v 0| ≤ ‖u - v‖ := by
      simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (u - v) 0
    exact mul_le_mul_of_nonneg_left (hcos.trans hi) (by norm_num)
  have hstep' : ∀ (t : Fin 2) (s : EuclideanSpace ℝ (Fin 2 × Fin 1)),
      0 < t.val → ‖stepJacobian f t (prevState 0 s t)‖ ≤ (3 / 10 : ℝ) := fun t s ht ↦ by
    simpa only [lam, Real.exp_log (by norm_num : (0 : ℝ) < 3 / 10)] using hstep t s ht
  have hμ_lb : (49 / 100 : ℝ) ≤ μ := by
    have h := meritPLConst_ge_one_sub_sq_of_contraction (by norm_num) (by norm_num) f
      (by norm_num) (by norm_num) hstep'
    linarith
  have hμ_ub : μ ≤ 1 := meritPLConst_le_one_of_nonempty f Set.univ Set.univ_nonempty
  have hμ_pos : 0 < μ := by linarith
  have htrue0 : trueTrajectory f s₀ = 0 := by
    rw [blockVec_ext_iff]
    intro t
    have hzero : ∀ k : ℕ, (hk : k < 3) → trueState f s₀ ⟨k, hk⟩ = 0 := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        have hlt : k < 2 := by omega
        have heq : (⟨k + 1, hk⟩ : Fin 3) = (⟨k, hlt⟩ : Fin 2).succ := rfl
        rw [heq, trueState_succ]
        have ihk : trueState f s₀ (⟨k, hlt⟩ : Fin 2).castSucc = 0 := ih (by omega)
        rw [ihk]
        rcases Nat.eq_zero_or_pos k with rfl | hk_pos
        · simp [f]
        · ext i; fin_cases i; simp [f, hk_pos.ne']
    rw [blockVec_trueTrajectory, blockVec_zero]
    exact hzero (t.val + 1) (by omega)
  have he0_norm : ‖sInit - trueTrajectory f s₀‖ = 20 := by
    rw [htrue0, sub_zero, norm_stackSingle, EuclideanSpace.norm_eq]
    simp
  have hr0_ge : 20 ≤ ‖residual f s₀ sInit‖ := by
    have hblk := norm_blockVec_le (residual f s₀ sInit) 0
    rw [blockVec_residual, show blockVec sInit 0 = WithLp.toLp 2 ![20] by simp [sInit],
      prevState_of_val_eq_zero s₀ sInit rfl, show f 0 s₀ = 0 by simp [f], sub_zero,
      EuclideanSpace.norm_eq] at hblk
    simpa using hblk
  have hbasin_out : 2 * μ / L < ‖residual f s₀ sInit‖ := by
    have h1 : 2 * μ / L ≤ 20 / 3 := by dsimp [L]; linarith
    linarith
  have harg_gt1 : 1 < Real.exp lam * ‖sInit - trueTrajectory f s₀‖ * L / μ := by
    rw [Real.exp_log (by norm_num), he0_norm]
    dsimp [L]
    rw [lt_div_iff₀ hμ_pos]
    linarith
  have harg_lt : Real.exp lam * ‖sInit - trueTrajectory f s₀‖ * L / μ < Real.exp 2 := by
    rw [Real.exp_log (by norm_num), he0_norm]
    have hnum : (3 / 10 : ℝ) * 20 * L / μ ≤ 180 / 49 := by
      dsimp [L]
      rw [div_le_iff₀ hμ_pos]
      linarith
    have hexp2 : (4 : ℝ) < Real.exp 2 := by
      have hexp1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith
    linarith
  have hlogβ_pos : 0 < Real.log (1 / β) := Real.log_pos (by dsimp [β]; norm_num)
  have hlogβ_le : Real.log (1 / β) ≤ 1 / 99 := by
    have hle := Real.log_le_sub_one_of_pos (by dsimp [β]; norm_num : (0 : ℝ) < 1 / β)
    dsimp [β] at hle ⊢
    linarith
  have hlog_arg_pos : 0 < Real.log (Real.exp lam * ‖sInit - trueTrajectory f s₀‖ * L / μ) :=
    Real.log_pos harg_gt1
  have hlog_arg_lt : Real.log (Real.exp lam * ‖sInit - trueTrajectory f s₀‖ * L / μ) < 2 := by
    simpa only [Real.log_exp] using
      Real.log_lt_log (zero_lt_one.trans harg_gt1) harg_lt
  have hprod_lt : Real.log (1 / β) *
      Real.log (Real.exp lam * ‖sInit - trueTrajectory f s₀‖ * L / μ) < 1 := by
    have h1 : Real.log (1 / β) *
        Real.log (Real.exp lam * ‖sInit - trueTrajectory f s₀‖ * L / μ) ≤
        (1 / 99 : ℝ) * 2 :=
      mul_le_mul hlogβ_le hlog_arg_lt.le hlog_arg_pos.le (by norm_num)
    linarith
  exact ⟨contDiff_erratumStepF, ⟨by norm_num [β], by norm_num [β]⟩,
    by rw [Real.exp_log (by norm_num)]; norm_num [β], hstep, hlip, hμ_pos, hbasin_out,
    mul_pos hlogβ_pos hlog_arg_pos, hprod_lt⟩

/-- **Two-phase step-count sign counterexample**:
on the smooth `2`-step `1`-dimensional contractive nonlinear SSM `erratumStepF`
(`f₀ = 0`, `f₁(x) = (3 / 10) sin(x)`) with `L = 3 / 10`, `μ = meritPLConst f Set.univ > 0`,
`χ = 1`, `β = 9 / 10` (satisfying `e^λ = 3 / 10 ≤ β / (2 + β)`), and initial residual
`r₀ = ‖residual f s₀ sInit‖ > 2 * μ / L > μ / L`, the unique positive step count
`k = Real.log (χ * L * r₀ / μ) / Real.log (1 / β) > 0` solves `μ / L = χ * β ^ k * r₀`, whereas the
unnegated expression `(1 / Real.log β) * Real.log (χ * L * r₀ / μ)` equals `-k < 0` and disagrees
with `k`. -/
theorem erratum_appendixK1_ansatz_sign :
    let f : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := erratumStepF
    let lam : ℝ := Real.log (3 / 10)
    let χ : ℝ := 1
    let β : ℝ := 9 / 10
    let L : ℝ := 3 / 10
    let μ : ℝ := meritPLConst f Set.univ
    let s₀ : EuclideanSpace ℝ (Fin 1) := 0
    let sInit : EuclideanSpace ℝ (Fin 2 × Fin 1) := stackSingle 0 (WithLp.toLp 2 ![20])
    let r₀ : ℝ := ‖residual f s₀ sInit‖
    let k : ℝ := Real.log (χ * L * r₀ / μ) / Real.log (1 / β)
    (∀ t : Fin 2, ContDiff ℝ 1 (f t)) ∧
      (0 < β ∧ β < 1) ∧
      Real.exp lam ≤ β / (2 + β) ∧
      (∀ (t : Fin 2) (s : EuclideanSpace ℝ (Fin 2 × Fin 1)),
        0 < t.val → ‖stepJacobian f t (prevState 0 s t)‖ ≤ Real.exp lam) ∧
      (∀ t : Fin 2, 0 < t.val → ∀ u v : EuclideanSpace ℝ (Fin 1),
        ‖stepJacobian f t u - stepJacobian f t v‖ ≤ L * ‖u - v‖) ∧
      0 < μ ∧
      2 * μ / L < r₀ ∧
      0 < k ∧
      μ / L = χ * β ^ k * r₀ ∧
      (1 / Real.log β) * Real.log (χ * L * r₀ / μ) = -k ∧
      (1 / Real.log β) * Real.log (χ * L * r₀ / μ) < 0 ∧
      (1 / Real.log β) * Real.log (χ * L * r₀ / μ) ≠ k := by
  dsimp only
  let f : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := erratumStepF
  let lam : ℝ := Real.log (3 / 10)
  let χ : ℝ := 1
  let β : ℝ := 9 / 10
  let L : ℝ := 3 / 10
  let μ : ℝ := meritPLConst f Set.univ
  let s₀ : EuclideanSpace ℝ (Fin 1) := 0
  let sInit : EuclideanSpace ℝ (Fin 2 × Fin 1) := stackSingle 0 (WithLp.toLp 2 ![20])
  let r₀ : ℝ := ‖residual f s₀ sInit‖
  let k : ℝ := Real.log (χ * L * r₀ / μ) / Real.log (1 / β)
  obtain ⟨hcont, -, -, hstep, hlip, hμ_pos, hbasin_out, -, -⟩ := erratum_appendixF_basin_step_bound
  have hμ_ub : μ ≤ 1 := meritPLConst_le_one_of_nonempty f Set.univ Set.univ_nonempty
  have hβ₀ : 0 < β := by norm_num [β]
  have hβ₁ : β < 1 := by norm_num [β]
  have hL_pos : 0 < L := by norm_num [L]
  have hχ_pos : 0 < χ := by norm_num [χ]
  have hr₀_pos : 0 < r₀ := lt_trans (by positivity : 0 < 2 * μ / L) hbasin_out
  have hratio_gt1 : 1 < χ * L * r₀ / μ := by
    have hμL_lt : μ / L < r₀ := lt_trans (lt_two_mul_self (div_pos hμ_pos hL_pos) |>.trans_eq
      (mul_div_assoc 2 μ L).symm) hbasin_out
    rw [one_lt_div hμ_pos]
    have hmul := (div_lt_iff₀ hL_pos).mp hμL_lt
    dsimp [χ]; linarith
  have hlog_num_pos : 0 < Real.log (χ * L * r₀ / μ) := Real.log_pos hratio_gt1
  have hlog_den_pos : 0 < Real.log (1 / β) := Real.log_pos (one_lt_one_div hβ₀ hβ₁)
  have hk_pos : 0 < k := div_pos hlog_num_pos hlog_den_pos
  have htwo := two_phase_step_count_iff (k := k) hχ_pos hβ₀ hβ₁ hL_pos hr₀_pos hμ_pos
  have hansatz : μ / L = χ * β ^ k * r₀ := (htwo.1.mpr rfl).symm
  have hprinted_eq : (1 / Real.log β) * Real.log (χ * L * r₀ / μ) = -k := by
    dsimp [k]; linarith [htwo.2.1]
  have hprinted_neg : (1 / Real.log β) * Real.log (χ * L * r₀ / μ) < 0 := by
    rw [hprinted_eq]; linarith
  have hprinted_ne : (1 / Real.log β) * Real.log (χ * L * r₀ / μ) ≠ k := by linarith
  exact ⟨hcont, ⟨hβ₀, hβ₁⟩, by rw [Real.exp_log (by norm_num)]; norm_num [β],
    hstep, hlip, hμ_pos, hbasin_out, hk_pos, hansatz, hprinted_eq, hprinted_neg, hprinted_ne⟩

/-- **Two-factor Jacobian product discrepancy**:
submultiplicativity of the Euclidean operator norm forces `‖J₂ * J₁‖ ≤ 1` whenever `‖J₁‖ ≤ 1` and
`‖J₂‖ ≤ 1`, ruling out norm growth in a two-factor product under unit step-Jacobian bounds; and for
the exponential envelope `a * exp (-λ * j)` with `a = 3` and `λ = 1`, one has `1 ≤ a`, `0 < λ`,
and `exp λ < a`, yet the two-factor envelope `a * exp (-2 * λ)` is already strictly less than `1`.
-/
theorem discrepancy_appendixC_remark3_two_factor :
    (∀ (D : ℕ) (J₁ J₂ : Matrix (Fin D) (Fin D) ℝ),
      ‖J₁‖ ≤ 1 → ‖J₂‖ ≤ 1 → ‖J₂ * J₁‖ ≤ 1) ∧
    (let a : ℝ := 3
     let lam : ℝ := 1
     1 ≤ a ∧ 0 < lam ∧ Real.exp lam < a ∧ a * Real.exp (-(2 : ℝ) * lam) < 1) := by
  refine ⟨fun D J₁ J₂ h₁ h₂ ↦ ?_, ?_⟩
  · exact (Matrix.l2_opNorm_mul J₂ J₁).trans ((mul_le_of_le_one_left (norm_nonneg J₁) h₂).trans h₁)
  · dsimp only
    have hexp1_lt : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have hexp1_gt : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hexp2_gt : (3 : ℝ) < Real.exp 2 := by
      have hsq : (4 : ℝ) < Real.exp 1 * Real.exp 1 := by nlinarith
      rw [← Real.exp_add] at hsq
      norm_num at hsq
      linarith
    have htwo : (3 : ℝ) * Real.exp (-(2 : ℝ) * 1) < 1 := by
      rw [mul_one, Real.exp_neg, mul_inv_lt_iff₀ (Real.exp_pos 2), one_mul]
      exact hexp2_gt
    exact ⟨by norm_num, by norm_num, hexp1_lt, htwo⟩

end Counterexamples

end Papers.arxiv_2508_16817
