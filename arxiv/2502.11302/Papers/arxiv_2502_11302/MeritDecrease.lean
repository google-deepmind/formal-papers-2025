module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank E. Curtis, Shima Dezfulian, Andreas
   Waechter, "An interior-point algorithm for continuous nonlinearly constrained optimization
   with noisy function and derivative evaluations", arXiv:2502.11302 (v1),
   https://arxiv.org/abs/2502.11302, DOI: https://doi.org/10.1007/s10107-026-02433-2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_11302.ModelReductionErrors

import PaperLib.Optimization.NonlinearProgramming.MeritFunction
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# True Merit Decrease and Model-Reduction Equivalence (`arxiv-2502.11302`)

Formalizes `Lemma 4.14`, `Lemma 4.15`, and
`Lemma 4.16` (`body.tex:764-825`).

## Main declarations

- Merit decrease: `xiTwo`, `xiTwo_def`, `xiTwo_nonneg`, `xiTwo_pos`,
  `abs_log_add_sub_sub_div_le`, `norm_cBarI_add_sub_linear_le`, `dec_phi_delta_m_at`,
  `dec_phi_delta_m`, `dec_phi_delta_m_of_trialSeg`, `dec_phi_delta_m_2`,
  `dec_phi_delta_m_2_of_trialSeg`.
- Step-norm equivalence: `xiThreeFormula`, `xiThreeFormula_def`, `xiThreeFormula_pos`,
  `xiFourFormula`, `xiFourFormula_def`, `xiFourFormula_pos`, `delta_m_1`.

## Source correspondence

* `body.tex`, `body.tex:764-825` (`Lemma 4.14`,
  `Lemma 4.15`, `Lemma 4.16`).

## Formalization notes

* Trial-segment domain (`body.tex:55, 765, 794`): `dec_phi_delta_m` and `dec_phi_delta_m_2`
  require explicit trial-segment containment in `X` and componentwise
  `∀ i, -p.etaS ≤ α * primalS (dSeq k) i`.
-/

public section

open Filter Matrix Set
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator MatrixOrder Topology

namespace Papers.arxiv_2502_11302

noncomputable section

/-! ### 3. True Merit Decrease (`Lemma 4.14`, `dec_phi_delta_m_2`) -/

section MeritDecrease

variable {n q : ℕ}

/-- Quadratic merit-decrease constant
`ξ₂(L_g, L_J, μ, η_s, τ) = max ((1/2)(τ L_g + L_J)) (τ μ / (1 - η_s))`. -/
def xiTwo (Lg LJ μ ηs τ : ℝ) : ℝ :=
  max ((1 / 2 : ℝ) * (τ * Lg + LJ)) (τ * μ / (1 - ηs))

theorem xiTwo_def (Lg LJ μ ηs τ : ℝ) :
    xiTwo Lg LJ μ ηs τ = max ((1 / 2 : ℝ) * (τ * Lg + LJ)) (τ * μ / (1 - ηs)) := by rfl

/-- Nonnegativity of `xiTwo` when `0 ≤ Lg`, `0 ≤ LJ`, and `0 ≤ τ`. -/
theorem xiTwo_nonneg {Lg LJ μ ηs τ : ℝ} (hLg : 0 ≤ Lg) (hLJ : 0 ≤ LJ) (hτ : 0 ≤ τ) :
    0 ≤ xiTwo Lg LJ μ ηs τ :=
  le_max_of_le_left (mul_nonneg (by positivity) (add_nonneg (mul_nonneg hτ hLg) hLJ))

/-- Strict positivity of `xiTwo` when `0 ≤ Lg`, `0 < LJ`, and `0 ≤ τ`. -/
theorem xiTwo_pos {Lg LJ μ ηs τ : ℝ} (hLg : 0 ≤ Lg) (hLJ : 0 < LJ) (hτ : 0 ≤ τ) :
    0 < xiTwo Lg LJ μ ηs τ :=
  lt_max_of_lt_left (mul_pos (by positivity) (add_pos_of_nonneg_of_pos (mul_nonneg hτ hLg) hLJ))

private lemma abs_log_one_add_sub_le {ηs r : ℝ} (hη0 : 0 ≤ ηs) (hη1 : ηs < 1) (hr : -ηs ≤ r) :
    |Real.log (1 + r) - r| ≤ (1 / (1 - ηs)) * r ^ 2 := by
  let g : ℝ → ℝ := fun t ↦ t - Real.log (1 + t)
  have h1t : ∀ t : ℝ, -ηs ≤ t → 0 < 1 + t := fun t ht ↦ by linarith
  have hgd : ∀ t : ℝ, -ηs ≤ t → HasDerivAt g (t / (1 + t)) t := fun t ht ↦ by
    have h := (hasDerivAt_id t).sub ((Real.hasDerivAt_log (h1t t ht).ne').comp t
      ((hasDerivAt_id t).const_add 1))
    rwa [show (1 : ℝ) - (1 + t)⁻¹ * 1 = t / (1 + t) by
      rw [mul_one, ← one_div, one_sub_div (h1t t ht).ne']; ring] at h
  have hg0 : g 0 = 0 := by simp [g]
  have hgb : 0 ≤ g r ∧ g r ≤ (1 / (1 - ηs)) * r ^ 2 := by
    rcases le_total 0 r with hr_nn | hr_np
    · let φ : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * t ^ 2 - g t
      have hφd : ∀ t : ℝ, -ηs ≤ t → HasDerivAt φ (t ^ 2 / (1 + t)) t := fun t ht ↦ by
        have hsq : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2) t t := by
          simpa using (hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ)
        convert hsq.sub (hgd t ht) using 1; rw [sub_div' (h1t t ht).ne']; ring
      have hm1 := monotoneOn_of_deriv_nonneg (convex_Icc 0 r)
        (fun t ht ↦ (hgd t (by linarith [ht.1])).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hgd t (by
          linarith [(interior_subset ht).1])).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by
          rw [(hgd t (by linarith [(interior_subset ht).1])).deriv]
          exact div_nonneg (interior_subset ht).1 (h1t t (by linarith [(interior_subset ht).1])).le)
        (left_mem_Icc.mpr hr_nn) (right_mem_Icc.mpr hr_nn) hr_nn
      have hm2 := monotoneOn_of_deriv_nonneg (convex_Icc 0 r)
        (fun t ht ↦ (hφd t (by linarith [ht.1])).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hφd t (by
          linarith [(interior_subset ht).1])).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by
          rw [(hφd t (by linarith [(interior_subset ht).1])).deriv]
          exact div_nonneg (sq_nonneg t) (h1t t (by linarith [(interior_subset ht).1])).le)
        (left_mem_Icc.mpr hr_nn) (right_mem_Icc.mpr hr_nn) hr_nn
      rw [hg0] at hm1; dsimp only [φ] at hm2; simp only [zero_pow two_ne_zero, mul_zero, hg0,
        sub_zero] at hm2
      have hhalf : (1 / 2 : ℝ) ≤ 1 / (1 - ηs) := by
        rw [one_div_le_one_div (by norm_num) (sub_pos.mpr hη1)]; linarith
      exact ⟨hm1, le_trans (by linarith) (mul_le_mul_of_nonneg_right hhalf (sq_nonneg r))⟩
    · let ψ : ℝ → ℝ := fun t ↦ (1 / (1 - ηs)) * t ^ 2 - g t
      have hψd : ∀ t : ℝ, -ηs ≤ t → HasDerivAt ψ (t * (2 / (1 - ηs) - 1 / (1 + t))) t :=
        fun t ht ↦ by
          have hsq : HasDerivAt (fun s : ℝ ↦ (1 / (1 - ηs)) * s ^ 2) ((2 / (1 - ηs)) * t) t := by
            convert (hasDerivAt_pow 2 t).const_mul (1 / (1 - ηs)) using 1; simp; ring
          convert hsq.sub (hgd t ht) using 1; ring
      have ha1 := antitoneOn_of_deriv_nonpos (convex_Icc (-ηs) 0)
        (fun t ht ↦ (hgd t ht.1).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hgd t (interior_subset ht).1).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by
          rw [(hgd t (interior_subset ht).1).deriv]
          exact div_nonpos_of_nonpos_of_nonneg (interior_subset ht).2
            (h1t t (interior_subset ht).1).le) ⟨hr, hr_np⟩ ⟨neg_nonpos.mpr hη0, le_rfl⟩ hr_np
      have ha2 := antitoneOn_of_deriv_nonpos (convex_Icc (-ηs) 0)
        (fun t ht ↦ (hψd t ht.1).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hψd t (interior_subset ht).1).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by
          rw [(hψd t (interior_subset ht).1).deriv]
          have hle : 1 - ηs ≤ 1 + t := by linarith [(interior_subset ht).1]
          have hinv := (one_div_le_one_div_of_le (sub_pos.mpr hη1) hle).trans
            (div_le_div_of_nonneg_right one_le_two (sub_pos.mpr hη1).le)
          exact mul_nonpos_of_nonpos_of_nonneg (interior_subset ht).2 (sub_nonneg.mpr hinv))
        ⟨hr, hr_np⟩ ⟨neg_nonpos.mpr hη0, le_rfl⟩ hr_np
      rw [hg0] at ha1; dsimp only [ψ] at ha2; simp only [zero_pow two_ne_zero, mul_zero, hg0,
        sub_zero] at ha2
      exact ⟨ha1, by linarith⟩
  rw [show Real.log (1 + r) - r = -g r by simp [g], abs_neg, abs_of_nonneg hgb.1]; exact hgb.2

/-- Scalar logarithm quadratic remainder (`body.tex:772-775`, guarded at `0 ≤ η_s < 1` and
`0 < ξ`): `|log (ξ + ξ') - log ξ - ξ' / ξ| ≤ (1 / (1 - η_s)) (ξ' / ξ)^2` whenever
`ξ' ≥ -η_s ξ`. -/
theorem abs_log_add_sub_sub_div_le {ηs ξ ξ' : ℝ}
    (hη0 : 0 ≤ ηs) (hη1 : ηs < 1) (hξ : 0 < ξ) (hξ' : -ηs * ξ ≤ ξ') :
    |Real.log (ξ + ξ') - Real.log ξ - ξ' / ξ| ≤ (1 / (1 - ηs)) * (ξ' / ξ) ^ 2 := by
  let r := ξ' / ξ
  have hr : -ηs ≤ r := (le_div_iff₀ hξ).mpr hξ'
  have h1r : 0 < 1 + r := by linarith
  rw [show ξ + ξ' = ξ * (1 + r) by dsimp only [r]; field_simp [hξ.ne'], Real.log_mul hξ.ne' h1r.ne']
  simpa [r, add_sub_cancel_left] using abs_log_one_add_sub_le hη0 hη1 hr

/-- Vector Lipschitz-Jacobian Taylor remainder (`body.tex:782`) proved via scalar duality from
`Optimization.abs_sub_fderiv_le_of_fderiv_lipschitzOn_segment`. -/
theorem norm_cBarI_add_sub_linear_le {P : NlpProblem n q}
    {S : Set (EuclideanSpace ℝ (Fin n))} {x dx : EuclideanSpace ℝ (Fin n)} {α LJ : ℝ}
    (hα : 0 ≤ α) (hLJ : 0 ≤ LJ) (hseg : ∀ t ∈ Set.Icc 0 α, x + t • dx ∈ S)
    (hdiff : ∀ z ∈ S, DifferentiableAt ℝ P.cBarI z)
    (hlip : ∀ y ∈ S, ∀ z ∈ S, ‖P.trueJacI y - P.trueJacI z‖ ≤ LJ * ‖y - z‖) :
    ‖P.cBarI (x + α • dx) - P.cBarI x - α • (P.trueJacI x).toEuclideanLin dx‖ ≤
      (LJ / 2) * α ^ 2 * ‖dx‖ ^ 2 := by
  let r := P.cBarI (x + α • dx) - P.cBarI x - α • (P.trueJacI x).toEuclideanLin dx
  change ‖r‖ ≤ _; by_cases hr : r = 0
  · rw [hr, norm_zero]; positivity
  have hr_pos : 0 < ‖r‖ := norm_pos_iff.mpr hr
  let u : EuclideanSpace ℝ (Fin q) := (‖r‖⁻¹) • r
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hr_pos.le),
      inv_mul_cancel₀ hr_pos.ne']
  have hur : ⟪u, r⟫_ℝ = ‖r‖ := by
    rw [inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
      inv_mul_cancel₀ hr_pos.ne', one_mul]
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ ⟪u, P.cBarI z⟫_ℝ
  let dualU := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin q)) u
  have hfd : ∀ z ∈ S, HasFDerivAt f (dualU.toContinuousLinearMap.comp (fderiv ℝ P.cBarI z)) z :=
    fun z hz ↦ (dualU.toContinuousLinearMap.hasFDerivAt).comp z (hdiff z hz).hasFDerivAt
  have hlip_f : ∀ y ∈ S, ∀ z ∈ S, ‖fderiv ℝ f y - fderiv ℝ f z‖ ≤ LJ * ‖y - z‖ := by
    intro y hy z hz
    rw [(hfd y hy).fderiv, (hfd z hz).fderiv, ← ContinuousLinearMap.comp_sub]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have hd1 : ‖dualU.toContinuousLinearMap‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _
      zero_le_one fun w ↦ by
        change |⟪u, w⟫_ℝ| ≤ 1 * ‖w‖; simpa [hu_norm] using abs_real_inner_le_norm u w
    have hfl : ‖fderiv ℝ P.cBarI y - fderiv ℝ P.cBarI z‖ ≤ LJ * ‖y - z‖ := by
      rw [← P.l2_opNorm_trueJacI_sub_eq y z]; exact hlip y hy z hz
    exact (mul_le_mul hd1 hfl (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hs := Optimization.abs_sub_fderiv_le_of_fderiv_lipschitzOn_segment hα hseg
    (fun z hz ↦ (hfd z hz).differentiableAt) hlip_f
  have hdx : fderiv ℝ f x dx = ⟪u, (P.trueJacI x).toEuclideanLin dx⟫_ℝ := by
    rw [(hfd x (by simpa using hseg 0 (left_mem_Icc.mpr hα))).fderiv,
      ContinuousLinearMap.comp_apply, ← P.toContinuousLinearMap_trueJacI x]; rfl
  rwa [show f (x + α • dx) - f x - α * fderiv ℝ f x dx = ‖r‖ by
    rw [hdx, ← hur]; simp only [f, r, inner_sub_right, inner_smul_right],
    abs_of_nonneg hr_pos.le] at hs

/-- Pointwise true merit decrease (`Lemma 4.14`, repaired per Formalization Note 5):
requires explicit segment containment `x + [0, α] d^x ⊆ S` and componentwise `α d^s ≥ -η_s`,
without unused `AssumptionBounded` or `AssumptionSBounded` hypotheses. -/
theorem dec_phi_delta_m_at {P : NlpProblem n q} {S : Set (EuclideanSpace ℝ (Fin n))}
    {μ ηs τ α Lg LJ : ℝ} {z d : EuclideanSpace ℝ (Fin n ⊕ Fin q)}
    (hμ : 0 ≤ μ) (hη0 : 0 ≤ ηs) (hη1 : ηs < 1) (hτ : 0 ≤ τ)
    (hα : α ∈ Set.Icc 0 1) (hLJ : 0 ≤ LJ)
    (hs : ∀ i, 0 < primalS z i) (hds : ∀ i, -ηs ≤ α * primalS d i)
    (hseg : ∀ t ∈ Set.Icc 0 α, primalX z + t • primalX d ∈ S)
    (hf0 : ∀ w ∈ S, DifferentiableAt ℝ P.fBar0 w)
    (hcI : ∀ w ∈ S, DifferentiableAt ℝ P.cBarI w)
    (hlipG : ∀ y ∈ S, ∀ w ∈ S, ‖P.trueGrad0 y - P.trueGrad0 w‖ ≤ Lg * ‖y - w‖)
    (hlipJ : ∀ y ∈ S, ∀ w ∈ S, ‖P.trueJacI y - P.trueJacI w‖ ≤ LJ * ‖y - w‖) :
    P.trueMerit μ τ (z + α • unscaleDir (primalS z) d) - P.trueMerit μ τ z ≤
      -α * modelRed (P.trueBarrierGrad μ z) (P.trueBarrierCon z) (P.trueBarrierJac z) d τ +
        xiTwo Lg LJ μ ηs τ * α ^ 2 * ‖d‖ ^ 2 := by
  let x := primalX z; let s := primalS z; let dx := primalX d; let ds := primalS d
  let dHat := unscaleDir s d
  have hobj_grad : P.fBar0 (x + α • dx) - P.fBar0 x ≤
      α * ⟪P.trueGrad0 x, dx⟫_ℝ + (Lg / 2) * α ^ 2 * ‖dx‖ ^ 2 := by
    have hg := Optimization.abs_sub_inner_gradient_le_of_gradient_lipschitzOn_segment
      hα.1 hseg hf0 fun y hy w hw ↦ by simpa only [NlpProblem.trueGrad0_def] using hlipG y hy w hw
    rw [← P.trueGrad0_def x] at hg; linarith [(abs_le.mp hg).2]
  have hlog_sum : -μ * ∑ i : Fin q,
        (Real.log (s i + α * (s i * ds i)) - Real.log (s i)) ≤
      -μ * α * ∑ i : Fin q, ds i + (μ / (1 - ηs)) * α ^ 2 * ‖ds‖ ^ 2 := by
    have hterm : ∀ i : Fin q, -(Real.log (s i + α * (s i * ds i)) - Real.log (s i)) ≤
        -α * ds i + (1 / (1 - ηs)) * α ^ 2 * ds i ^ 2 := fun i ↦ by
      have hξ' : -ηs * s i ≤ α * (s i * ds i) := by
        linarith [mul_le_mul_of_nonneg_right (hds i) (hs i).le]
      have hlog := abs_log_add_sub_sub_div_le hη0 hη1 (hs i) hξ'
      rw [show α * (s i * ds i) / s i = α * ds i by
        rw [show α * (s i * ds i) = (α * ds i) * s i by ring, mul_div_cancel_right₀ _ (hs i).ne']]
        at hlog
      linarith [(abs_le.mp hlog).1, show (1 / (1 - ηs)) * (α * ds i) ^ 2 =
        (1 / (1 - ηs)) * α ^ 2 * ds i ^ 2 by ring]
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hterm i
    simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    rw [show ∑ i : Fin q, ds i ^ 2 = ‖ds‖ ^ 2 by
      rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Real.norm_eq_abs, sq_abs]] at hsum
    linarith [mul_le_mul_of_nonneg_left hsum hμ,
      show μ * (-α * ∑ i : Fin q, ds i + (1 / (1 - ηs)) * α ^ 2 * ‖ds‖ ^ 2) =
        -μ * α * ∑ i : Fin q, ds i + (μ / (1 - ηs)) * α ^ 2 * ‖ds‖ ^ 2 by ring]
  have hcon_step : P.trueBarrierCon (z + α • dHat) = P.trueBarrierCon z +
      α • (P.trueBarrierJac z).toEuclideanLin d +
      (P.cBarI (x + α • dx) - P.cBarI x - α • (P.trueJacI x).toEuclideanLin dx) := by
    rw [NlpProblem.trueBarrierCon_def, NlpProblem.trueBarrierCon_def, NlpProblem.trueBarrierJac_def,
      combinedJac_toEuclideanLin, primalX_add, primalX_smul, primalX_unscaleDir,
      primalS_add, primalS_smul, primalS_unscaleDir]
    change P.cBarI (x + α • dx) + (s + α • (diagMat s).toEuclideanLin ds) =
      (P.cBarI x + s) + α • ((P.trueJacI x).toEuclideanLin dx + (diagMat s).toEuclideanLin ds) +
        (P.cBarI (x + α • dx) - P.cBarI x - α • (P.trueJacI x).toEuclideanLin dx)
    rw [smul_add]; abel
  have hcon_lin : ‖P.trueBarrierCon z + α • (P.trueBarrierJac z).toEuclideanLin d‖ -
      ‖P.trueBarrierCon z‖ ≤ -α * (‖P.trueBarrierCon z‖ -
        ‖P.trueBarrierCon z + (P.trueBarrierJac z).toEuclideanLin d‖) := by
    have hnorm : ‖P.trueBarrierCon z + α • (P.trueBarrierJac z).toEuclideanLin d‖ ≤
        (1 - α) * ‖P.trueBarrierCon z‖ +
          α * ‖P.trueBarrierCon z + (P.trueBarrierJac z).toEuclideanLin d‖ := by
      rw [show P.trueBarrierCon z + α • (P.trueBarrierJac z).toEuclideanLin d =
        (1 - α) • P.trueBarrierCon z + α • (P.trueBarrierCon z +
          (P.trueBarrierJac z).toEuclideanLin d) by rw [smul_add, sub_smul, one_smul]; abel]
      refine (norm_add_le _ _).trans_eq ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hα.2), Real.norm_of_nonneg hα.1]
    linarith only [hnorm]
  have hcon_le : ‖P.trueBarrierCon (z + α • dHat)‖ - ‖P.trueBarrierCon z‖ ≤
      -α * (‖P.trueBarrierCon z‖ - ‖P.trueBarrierCon z + (P.trueBarrierJac z).toEuclideanLin d‖) +
        (LJ / 2) * α ^ 2 * ‖dx‖ ^ 2 := by
    have htri := norm_add_le (P.trueBarrierCon z + α • (P.trueBarrierJac z).toEuclideanLin d)
      (P.cBarI (x + α • dx) - P.cBarI x - α • (P.trueJacI x).toEuclideanLin dx)
    rw [← hcon_step] at htri
    linarith only [htri, hcon_lin, norm_cBarI_add_sub_linear_le hα.1 hLJ hseg hcI hlipJ]
  have hbar_obj : P.trueBarrierObj μ (z + α • dHat) - P.trueBarrierObj μ z ≤
      α * ⟪P.trueBarrierGrad μ z, d⟫_ℝ +
        (Lg / 2) * α ^ 2 * ‖dx‖ ^ 2 + (μ / (1 - ηs)) * α ^ 2 * ‖ds‖ ^ 2 := by
    rw [NlpProblem.trueBarrierObj_def, NlpProblem.trueBarrierObj_def, primalX_add, primalX_smul,
      primalX_unscaleDir, primalS_add, primalS_smul, primalS_unscaleDir]
    have hlog_eq : ∑ i : Fin q, Real.log ((s + α • (diagMat s).toEuclideanLin ds) i) -
        ∑ i : Fin q, Real.log (s i) =
        ∑ i : Fin q, (Real.log (s i + α * (s i * ds i)) - Real.log (s i)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [diagMat_toEuclideanLin_apply]
    have hinner_g : ⟪P.trueBarrierGrad μ z, d⟫_ℝ =
        ⟪P.trueGrad0 x, dx⟫_ℝ - μ * ∑ i : Fin q, ds i := by
      rw [NlpProblem.trueBarrierGrad_def, inner_eq_primal, primalX_combinedGrad,
        primalS_combinedGrad, inner_smul_left, conj_trivial,
        show ⟪onesVec q, ds⟫_ℝ = ∑ i : Fin q, ds i by
          simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, onesVec_apply]]; ring
    change (P.fBar0 (x + α • dx) - μ * ∑ i : Fin q,
          Real.log ((s + α • (diagMat s).toEuclideanLin ds) i)) -
        (P.fBar0 x - μ * ∑ i : Fin q, Real.log (s i)) ≤ _
    rw [show (P.fBar0 (x + α • dx) - μ * ∑ i : Fin q,
          Real.log ((s + α • (diagMat s).toEuclideanLin ds) i)) -
        (P.fBar0 x - μ * ∑ i : Fin q, Real.log (s i)) = (P.fBar0 (x + α • dx) - P.fBar0 x) +
          (-μ * (∑ i : Fin q, Real.log ((s + α • (diagMat s).toEuclideanLin ds) i) -
            ∑ i : Fin q, Real.log (s i))) from by ring, hlog_eq, hinner_g]
    linarith only [hobj_grad, hlog_sum]
  have hqx := mul_le_mul_of_nonneg_right (le_max_left ((1 / 2 : ℝ) * (τ * Lg + LJ))
    (τ * μ / (1 - ηs))) (mul_nonneg (sq_nonneg α) (sq_nonneg ‖dx‖))
  have hqs := mul_le_mul_of_nonneg_right (le_max_right ((1 / 2 : ℝ) * (τ * Lg + LJ))
    (τ * μ / (1 - ηs))) (mul_nonneg (sq_nonneg α) (sq_nonneg ‖ds‖))
  rw [NlpProblem.trueMerit_def, NlpProblem.trueMerit_def, modelRed_def, xiTwo_def]
  change τ * P.trueBarrierObj μ (z + α • dHat) + ‖P.trueBarrierCon (z + α • dHat)‖ -
      (τ * P.trueBarrierObj μ z + ‖P.trueBarrierCon z‖) ≤ -α * (-τ * ⟪P.trueBarrierGrad μ z, d⟫_ℝ +
      ‖P.trueBarrierCon z‖ - ‖P.trueBarrierCon z + (P.trueBarrierJac z).toEuclideanLin d‖) +
    max ((1 / 2 : ℝ) * (τ * Lg + LJ)) (τ * μ / (1 - ηs)) * α ^ 2 * ‖d‖ ^ 2
  rw [show ‖d‖ ^ 2 = ‖dx‖ ^ 2 + ‖ds‖ ^ 2 from norm_sq_eq_primal d]
  linarith only [mul_le_mul_of_nonneg_left hbar_obj hτ, hcon_le, hqx, hqs,
    show τ * (P.trueBarrierObj μ (z + α • dHat) - P.trueBarrierObj μ z) =
      τ * P.trueBarrierObj μ (z + α • dHat) - τ * P.trueBarrierObj μ z by ring,
    show τ * (α * ⟪P.trueBarrierGrad μ z, d⟫_ℝ + (Lg / 2) * α ^ 2 * ‖dx‖ ^ 2 +
        (μ / (1 - ηs)) * α ^ 2 * ‖ds‖ ^ 2) + ((LJ / 2) * α ^ 2 * ‖dx‖ ^ 2) =
      τ * α * ⟪P.trueBarrierGrad μ z, d⟫_ℝ + ((1 / 2 : ℝ) * (τ * Lg + LJ)) * (α ^ 2 * ‖dx‖ ^ 2) +
        (τ * μ / (1 - ηs)) * (α ^ 2 * ‖ds‖ ^ 2) by ring,
    show max ((1 / 2 : ℝ) * (τ * Lg + LJ)) (τ * μ / (1 - ηs)) * α ^ 2 * (‖dx‖ ^ 2 + ‖ds‖ ^ 2) =
      max ((1 / 2 : ℝ) * (τ * Lg + LJ)) (τ * μ / (1 - ηs)) * (α ^ 2 * ‖dx‖ ^ 2) +
        max ((1 / 2 : ℝ) * (τ * Lg + LJ)) (τ * μ / (1 - ηs)) * (α ^ 2 * ‖ds‖ ^ 2) by ring]

section RunMerit

variable {P : NlpProblem n q} {O : NoisyOracle n q} {ε : NoiseBounds} {p : AlgoParams} {μ : ℝ}
  {y0 : EuclideanSpace ℝ (Fin q)} {X : Set (EuclideanSpace ℝ (Fin n))}
  {zSeq vSeq dSeq vBarSeq uBarSeq dBarSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)}
  {WSeq : ℕ → Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ}
  {ySeq yBarSeq : ℕ → EuclideanSpace ℝ (Fin q)} {tauSeq alphaMaxSeq alphaSeq tauBarSeq : ℕ → ℝ}
  {Lg LJ : ℝ}

/-- `Lemma 4.14` (`body.tex:764-789`, repaired per Formalization Note 5) along an
`IsAlgoRun` under `AssumptionErr0`, with explicit segment containment and componentwise
`∀ i, -p.etaS ≤ α * primalS (dSeq k) i` (unused `AssumptionBounded` and `AssumptionSBounded`
are omitted). -/
theorem dec_phi_delta_m (hErr : AssumptionErr0 P O ε X (fun k ↦ primalX (zSeq k)))
    (hRun : IsAlgoRun P O ε p μ y0 zSeq vSeq WSeq dSeq ySeq tauSeq alphaMaxSeq alphaSeq
      vBarSeq uBarSeq dBarSeq yBarSeq tauBarSeq) (hLJ : 0 ≤ LJ)
    (hlipG : ∀ x ∈ X, ∀ y ∈ X, ‖P.trueGrad0 x - P.trueGrad0 y‖ ≤ Lg * ‖x - y‖)
    (hlipJ : ∀ x ∈ X, ∀ y ∈ X, ‖P.trueJacI x - P.trueJacI y‖ ≤ LJ * ‖x - y‖)
    {k : ℕ} {α : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hseg : ∀ t ∈ Set.Icc 0 α, primalX (zSeq k) + t • primalX (dSeq k) ∈ X)
    (hds : ∀ i, -p.etaS ≤ α * primalS (dSeq k) i) :
    P.trueMerit μ (tauSeq k) (zSeq k + α • unscaleDir (primalS (zSeq k)) (dSeq k)) -
        P.trueMerit μ (tauSeq k) (zSeq k) ≤
      -α * modelRed (P.trueBarrierGrad μ (zSeq k)) (P.trueBarrierCon (zSeq k))
          (P.trueBarrierJac (zSeq k)) (dSeq k) (tauSeq k) +
        xiTwo Lg LJ μ p.etaS (tauSeq k) * α ^ 2 * ‖dSeq k‖ ^ 2 :=
  dec_phi_delta_m_at hRun.mu_pos.le hRun.params_inRange.etaS_pos.le
    hRun.params_inRange.etaS_lt_one (hRun.tauSeq_nonneg k) ⟨hα.1.le, hα.2⟩ hLJ (hRun.s_pos k)
    hds hseg (fun w hw ↦ (hErr.contDiff_fBar0.differentiableOn one_ne_zero w hw).differentiableAt
      (hErr.isOpen_X.mem_nhds hw)) (fun w hw ↦
      (hErr.contDiff_cBarI.differentiableOn one_ne_zero w hw).differentiableAt
        (hErr.isOpen_X.mem_nhds hw)) hlipG hlipJ

/-- Trial-segment specialization of `dec_phi_delta_m` for `α ∈ Set.Ioc 0 (alphaMaxSeq k)` under
`TrialSegInDomain`. -/
theorem dec_phi_delta_m_of_trialSeg (hErr : AssumptionErr0 P O ε X (fun k ↦ primalX (zSeq k)))
    (hRun : IsAlgoRun P O ε p μ y0 zSeq vSeq WSeq dSeq ySeq tauSeq alphaMaxSeq alphaSeq
      vBarSeq uBarSeq dBarSeq yBarSeq tauBarSeq)
    (hTrial : TrialSegInDomain X zSeq dSeq alphaMaxSeq) (hLJ : 0 ≤ LJ)
    (hlipG : ∀ x ∈ X, ∀ y ∈ X, ‖P.trueGrad0 x - P.trueGrad0 y‖ ≤ Lg * ‖x - y‖)
    (hlipJ : ∀ x ∈ X, ∀ y ∈ X, ‖P.trueJacI x - P.trueJacI y‖ ≤ LJ * ‖x - y‖)
    {k : ℕ} {α : ℝ} (hα : α ∈ Set.Ioc 0 (alphaMaxSeq k)) :
    P.trueMerit μ (tauSeq k) (zSeq k + α • unscaleDir (primalS (zSeq k)) (dSeq k)) -
        P.trueMerit μ (tauSeq k) (zSeq k) ≤
      -α * modelRed (P.trueBarrierGrad μ (zSeq k)) (P.trueBarrierCon (zSeq k))
          (P.trueBarrierJac (zSeq k)) (dSeq k) (tauSeq k) +
        xiTwo Lg LJ μ p.etaS (tauSeq k) * α ^ 2 * ‖dSeq k‖ ^ 2 :=
  dec_phi_delta_m hErr hRun hLJ hlipG hlipJ ⟨hα.1, hα.2.trans (hRun.alphaMaxSeq_le_one k)⟩
    (fun t ht ↦ hTrial k t ⟨ht.1, ht.2.trans hα.2⟩) (neg_etaS_le_mul_of_le_fracToBoundaryBound
      hRun.params_inRange.etaS_pos.le hα.1.le ((isFracToBoundary_iff hRun.params_inRange.etaS_pos
        (hRun.s_pos k) (primalS (dSeq k)) (alphaMaxSeq k)).mp (hRun.alpha_max_spec k) ▸ hα.2))

/-- `Lemma 4.15` (`body.tex:793-802`, repaired per Formalization Note 5):
rewrites `dec_phi_delta_m` in terms of `Δm̄_k(d̄_k, τ̄_k)`, `E_k^{m,2}`, and `d̄_k + ε_k^d`. -/
theorem dec_phi_delta_m_2 (hErr : AssumptionErr0 P O ε X (fun k ↦ primalX (zSeq k)))
    (hRun : IsAlgoRun P O ε p μ y0 zSeq vSeq WSeq dSeq ySeq tauSeq alphaMaxSeq alphaSeq
      vBarSeq uBarSeq dBarSeq yBarSeq tauBarSeq) (hLJ : 0 ≤ LJ)
    (hlipG : ∀ x ∈ X, ∀ y ∈ X, ‖P.trueGrad0 x - P.trueGrad0 y‖ ≤ Lg * ‖x - y‖)
    (hlipJ : ∀ x ∈ X, ∀ y ∈ X, ‖P.trueJacI x - P.trueJacI y‖ ≤ LJ * ‖x - y‖)
    {k : ℕ} {α : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hseg : ∀ t ∈ Set.Icc 0 α, primalX (zSeq k) + t • primalX (dSeq k) ∈ X)
    (hds : ∀ i, -p.etaS ≤ α * primalS (dSeq k) i) :
    P.trueMerit μ (tauSeq k) (zSeq k + α • unscaleDir (primalS (zSeq k)) (dSeq k)) -
        P.trueMerit μ (tauSeq k) (zSeq k) ≤
      -α * modelRed (P.trueBarrierGrad μ (zSeq k)) (P.trueBarrierCon (zSeq k))
          (P.trueBarrierJac (zSeq k)) (dBarSeq k) (tauBarSeq k) -
        α * EkmTwo P μ zSeq dSeq tauSeq dBarSeq tauBarSeq k +
        xiTwo Lg LJ μ p.etaS (tauSeq k) * α ^ 2 * ‖dBarSeq k + epskd dSeq dBarSeq k‖ ^ 2 := by
  have hd_eq : dBarSeq k + epskd dSeq dBarSeq k = dSeq k := by rw [epskd_def]; abel
  have hdec := dec_phi_delta_m hErr hRun hLJ hlipG hlipJ hα hseg hds
  rw [modelRed_true_eq_trueBar_add_ekmTwo P μ zSeq dSeq tauSeq dBarSeq tauBarSeq k] at hdec
  nth_rw 2 [← hd_eq] at hdec; rw [mul_add] at hdec; linarith only [hdec]

/-- Trial-segment specialization of `dec_phi_delta_m_2` for `α ∈ Set.Ioc 0 (alphaMaxSeq k)`
under `TrialSegInDomain`. -/
theorem dec_phi_delta_m_2_of_trialSeg (hErr : AssumptionErr0 P O ε X (fun k ↦ primalX (zSeq k)))
    (hRun : IsAlgoRun P O ε p μ y0 zSeq vSeq WSeq dSeq ySeq tauSeq alphaMaxSeq alphaSeq
      vBarSeq uBarSeq dBarSeq yBarSeq tauBarSeq)
    (hTrial : TrialSegInDomain X zSeq dSeq alphaMaxSeq) (hLJ : 0 ≤ LJ)
    (hlipG : ∀ x ∈ X, ∀ y ∈ X, ‖P.trueGrad0 x - P.trueGrad0 y‖ ≤ Lg * ‖x - y‖)
    (hlipJ : ∀ x ∈ X, ∀ y ∈ X, ‖P.trueJacI x - P.trueJacI y‖ ≤ LJ * ‖x - y‖)
    {k : ℕ} {α : ℝ} (hα : α ∈ Set.Ioc 0 (alphaMaxSeq k)) :
    P.trueMerit μ (tauSeq k) (zSeq k + α • unscaleDir (primalS (zSeq k)) (dSeq k)) -
        P.trueMerit μ (tauSeq k) (zSeq k) ≤
      -α * modelRed (P.trueBarrierGrad μ (zSeq k)) (P.trueBarrierCon (zSeq k))
          (P.trueBarrierJac (zSeq k)) (dBarSeq k) (tauBarSeq k) -
        α * EkmTwo P μ zSeq dSeq tauSeq dBarSeq tauBarSeq k +
        xiTwo Lg LJ μ p.etaS (tauSeq k) * α ^ 2 * ‖dBarSeq k + epskd dSeq dBarSeq k‖ ^ 2 := by
  have hd_eq : dBarSeq k + epskd dSeq dBarSeq k = dSeq k := by rw [epskd_def]; abel
  have hdec := dec_phi_delta_m_of_trialSeg hErr hRun hTrial hLJ hlipG hlipJ hα
  rw [modelRed_true_eq_trueBar_add_ekmTwo P μ zSeq dSeq tauSeq dBarSeq tauBarSeq k] at hdec
  nth_rw 2 [← hd_eq] at hdec; rw [mul_add] at hdec; linarith only [hdec]

end RunMerit

end MeritDecrease

/-! ### 4. Model-Reduction vs Step-Norm Equivalence (`Lemma 4.16`) -/

section StepNormEquivalence

variable {n q : ℕ}

/-- Explicit lower constant `ξ₃(σ, σ_W, ω, cBarSup, JSup)` in `Lemma 4.16`. -/
def xiThreeFormula (σ σW ω cBarSup JSup : ℝ) : ℝ :=
  min ((1 / 2 : ℝ) * σW) (σ * ((1 / 2 : ℝ) * min ((JSup ^ 2)⁻¹) ω) / cBarSup)

theorem xiThreeFormula_def (σ σW ω cBarSup JSup : ℝ) :
    xiThreeFormula σ σW ω cBarSup JSup =
      min ((1 / 2 : ℝ) * σW) (σ * ((1 / 2 : ℝ) * min ((JSup ^ 2)⁻¹) ω) / cBarSup) := by rfl

/-- Strict positivity of `xiThreeFormula` under positive parameters. -/
theorem xiThreeFormula_pos {σ σW ω cBarSup JSup : ℝ} (hσ : 0 < σ) (hσW : 0 < σW) (hω : 0 < ω)
    (hc : 0 < cBarSup) (hJ : 0 < JSup) : 0 < xiThreeFormula σ σW ω cBarSup JSup := by
  rw [xiThreeFormula_def]
  exact lt_min (mul_pos (by positivity) hσW) (div_pos (mul_pos hσ (mul_pos (by positivity)
    (lt_min (inv_pos.mpr (sq_pos_of_pos hJ)) hω))) hc)

/-- Explicit upper constant `ξ₄(ω) = 2 max(1, ω^2)` in `Lemma 4.16`. -/
def xiFourFormula (ω : ℝ) : ℝ := 2 * max 1 (ω ^ 2)

theorem xiFourFormula_def (ω : ℝ) : xiFourFormula ω = 2 * max 1 (ω ^ 2) := by rfl

/-- Strict positivity of `xiFourFormula` for all `ω : ℝ`. -/
theorem xiFourFormula_pos (ω : ℝ) : 0 < xiFourFormula ω := by
  rw [xiFourFormula_def]; exact mul_pos two_pos (lt_max_of_lt_left zero_lt_one)

/-- `Lemma 4.16` (`body.tex:806-825`): uniform equivalence between
`Δm̄_k(d̄_k, τ̄_k)`, `‖d̄_k‖^2`, and `‖ū_k‖^2` + `‖J̄_k^T c̄_k‖^2`, guarding `‖c̄_k‖ = 0` cleanly
without division by `‖c̄_k‖`. -/
theorem delta_m_1 {P : NlpProblem n q} {O : NoisyOracle n q} {ε : NoiseBounds} {p : AlgoParams}
    {μ : ℝ} {y0 : EuclideanSpace ℝ (Fin q)} {X : Set (EuclideanSpace ℝ (Fin n))}
    {zSeq vSeq dSeq vBarSeq uBarSeq dBarSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)}
    {WSeq : ℕ → Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ}
    {ySeq yBarSeq : ℕ → EuclideanSpace ℝ (Fin q)} {tauSeq alphaMaxSeq alphaSeq tauBarSeq : ℕ → ℝ}
    (hErr : AssumptionErr0 P O ε X (fun k ↦ primalX (zSeq k)))
    (hBnd : AssumptionBounded P O μ zSeq vSeq vBarSeq WSeq) (hS : AssumptionSBounded zSeq)
    (hRun : IsAlgoRun P O ε p μ y0 zSeq vSeq WSeq dSeq ySeq tauSeq alphaMaxSeq alphaSeq
      vBarSeq uBarSeq dBarSeq yBarSeq tauBarSeq) :
    ∃ xiThree xiFour : ℝ, 0 < xiThree ∧ 0 < xiFour ∧ ∀ k : ℕ,
      xiThree * (tauBarSeq k * ‖uBarSeq k‖ ^ 2 +
        ‖(P.trueBarrierJac (zSeq k))ᵀ.toEuclideanLin (P.trueBarrierCon (zSeq k))‖ ^ 2) ≤
        modelRed (P.trueBarrierGrad μ (zSeq k)) (P.trueBarrierCon (zSeq k))
          (P.trueBarrierJac (zSeq k)) (dBarSeq k) (tauBarSeq k) ∧
      ‖dBarSeq k‖ ^ 2 ≤ xiFour * (‖uBarSeq k‖ ^ 2 +
        ‖(P.trueBarrierJac (zSeq k))ᵀ.toEuclideanLin (P.trueBarrierCon (zSeq k))‖ ^ 2) := by
  obtain ⟨σW, hσW, hnull⟩ := hBnd.posDef_null; obtain ⟨cISup, hcI_pos, hcI⟩ := hErr.bdd_cBarI
  obtain ⟨sSup, hs_pos, hs⟩ := (AssumptionSBounded.def zSeq).mp hS
  obtain ⟨_, JSup, _, hJ_pos, hGJ⟩ := trueGrad_trueJac_bdd_of_assumptionSBounded hErr hS μ
  let cBarSup := cISup + sSup; have hp := hRun.params_inRange
  let xiThree := xiThreeFormula p.sigma σW p.omega cBarSup JSup
  refine ⟨xiThree, xiFourFormula p.omega, xiThreeFormula_pos hp.sigma_pos hσW hp.omega_pos
    (add_pos hcI_pos hs_pos) hJ_pos, xiFourFormula_pos p.omega, fun k ↦ ?_⟩
  let cBar := P.trueBarrierCon (zSeq k); let JBar := P.trueBarrierJac (zSeq k)
  have hu_null : JBar.toEuclideanLin (uBarSeq k) = 0 := by
    rw [hRun.u_bar_eq k]; exact (hRun.newton_step_true k).J_tangStep_eq_zero
  have hu_W : (1 / 2 : ℝ) * σW * (tauBarSeq k * ‖uBarSeq k‖ ^ 2) ≤
      (1 / 2 : ℝ) * tauBarSeq k * ⟪uBarSeq k, (WSeq k).toEuclideanLin (uBarSeq k)⟫_ℝ := by
    linarith only [mul_le_mul_of_nonneg_left (hnull k (uBarSeq k) (Or.inr hu_null))
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (hRun.tauBarSeq_nonneg k))]
  have h1_term : xiThree * (tauBarSeq k * ‖uBarSeq k‖ ^ 2) ≤ (1 / 2 : ℝ) * tauBarSeq k *
      ⟪uBarSeq k, (WSeq k).toEuclideanLin (uBarSeq k)⟫_ℝ := (mul_le_mul_of_nonneg_right
    (min_le_left _ _) (mul_nonneg (hRun.tauBarSeq_nonneg k) (sq_nonneg _))).trans hu_W
  have hprog_nn := (hRun.normal_step_true k).progress_nonneg hp.omega_pos.le
  have h2_term : xiThree * ‖JBarᵀ.toEuclideanLin cBar‖ ^ 2 ≤
      p.sigma * (‖cBar‖ - ‖cBar + JBar.toEuclideanLin (vBarSeq k)‖) := by
    by_cases hjt : JBarᵀ.toEuclideanLin cBar = 0
    · rw [hjt, norm_zero, zero_pow two_ne_zero, mul_zero]; exact mul_nonneg hp.sigma_pos.le hprog_nn
    · have hJ_ne : JBar ≠ 0 := fun hJ0 ↦ hjt (by rw [hJ0, Matrix.transpose_zero]; simp)
      have hc_le : ‖cBar‖ ≤ cBarSup := by
        dsimp only [cBar]; rw [NlpProblem.trueBarrierCon_def]
        exact (norm_add_le (P.cBarI (primalX (zSeq k))) (primalS (zSeq k))).trans
          (add_le_add (hcI _ (hErr.iter_mem k)) (hs k))
      have hprod : ((1 / 2 : ℝ) * min ((JSup ^ 2)⁻¹) p.omega) * ‖JBarᵀ.toEuclideanLin cBar‖ ^ 2 ≤
          cBarSup * (‖cBar‖ - ‖cBar + JBar.toEuclideanLin (vBarSeq k)‖) :=
        calc ((1 / 2 : ℝ) * min ((JSup ^ 2)⁻¹) p.omega) * ‖JBarᵀ.toEuclideanLin cBar‖ ^ 2
            = ((1 / 2 : ℝ) * 1 * min ((JSup ^ 2)⁻¹) p.omega) *
                ‖JBarᵀ.toEuclideanLin cBar‖ ^ 2 := by ring
          _ ≤ xiOne JBar p.omega 1 * ‖JBarᵀ.toEuclideanLin cBar‖ ^ 2 := mul_le_mul_of_nonneg_right
              (le_xiOne_of_norm_le hJ_ne (hGJ k).2 zero_le_one) (sq_nonneg _)
          _ ≤ ‖cBar‖ * (‖cBar‖ - ‖cBar + JBar.toEuclideanLin (vBarSeq k)‖) :=
              prelim_cauchy_det_one hp.omega_pos (hRun.normal_step_true k)
          _ ≤ cBarSup * (‖cBar‖ - ‖cBar + JBar.toEuclideanLin (vBarSeq k)‖) :=
              mul_le_mul_of_nonneg_right hc_le hprog_nn
      have h1 := mul_le_mul_of_nonneg_left
        ((div_le_iff₀ (add_pos hcI_pos hs_pos)).mpr (hprod.trans_eq (mul_comm _ _))) hp.sigma_pos.le
      refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans ?_
      linarith only [h1, show p.sigma * ((1 / 2 : ℝ) * min ((JSup ^ 2)⁻¹) p.omega *
          ‖JBarᵀ.toEuclideanLin cBar‖ ^ 2 / cBarSup) =
        (p.sigma * ((1 / 2 : ℝ) * min ((JSup ^ 2)⁻¹) p.omega) / cBarSup) *
          ‖JBarᵀ.toEuclideanLin cBar‖ ^ 2 by ring]
  have hmrc := hRun.modelRedCond_true k; rw [modelRedCond_def] at hmrc
  refine ⟨?_, ?_⟩
  · calc xiThree * (tauBarSeq k * ‖uBarSeq k‖ ^ 2 + ‖JBarᵀ.toEuclideanLin cBar‖ ^ 2)
        = xiThree * (tauBarSeq k * ‖uBarSeq k‖ ^ 2) +
            xiThree * ‖JBarᵀ.toEuclideanLin cBar‖ ^ 2 := by ring
      _ ≤ _ := (add_le_add h1_term h2_term).trans hmrc
  · have hd_norm : ‖dBarSeq k‖ ^ 2 ≤ 2 * (‖uBarSeq k‖ ^ 2 + ‖vBarSeq k‖ ^ 2) := by
      rw [show dBarSeq k = uBarSeq k + vBarSeq k by rw [hRun.u_bar_eq k, tangStep_def]; abel]
      nlinarith [sq_nonneg (‖uBarSeq k‖ - ‖vBarSeq k‖),
        pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (uBarSeq k) (vBarSeq k)) 2]
    have hv_norm : ‖vBarSeq k‖ ^ 2 ≤ p.omega ^ 2 * ‖JBarᵀ.toEuclideanLin cBar‖ ^ 2 := by
      simpa only [mul_pow] using
        pow_le_pow_left₀ (norm_nonneg _) (hRun.normal_step_true k).norm_le 2
    rw [xiFourFormula_def]
    nlinarith [hd_norm, hv_norm, le_max_left (1 : ℝ) (p.omega ^ 2),
      le_max_right (1 : ℝ) (p.omega ^ 2),
      sq_nonneg ‖uBarSeq k‖, sq_nonneg ‖JBarᵀ.toEuclideanLin cBar‖]

end StepNormEquivalence

end

end Papers.arxiv_2502_11302
