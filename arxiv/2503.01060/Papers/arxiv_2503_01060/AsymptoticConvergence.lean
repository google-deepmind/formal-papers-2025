module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lahcen El Bourkhissi, Ion Necoara,
   "Convergence rates for an inexact linearized ADMM for nonsmooth nonconvex optimization with
   nonlinear equality constraints", arXiv:2503.01060v1, https://arxiv.org/abs/2503.01060v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_01060.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Primal Descent, Dual-Step Bounds, and Lyapunov Decrease for iL-ADMM (`arXiv:2503.01060v1`)

Primal descent inequalities for the augmented Lagrangian, first-order optimality for the second
primal block, dual-step bounds under Lipschitz bounded normal cones and uniform normal-cone
transversality, and sufficient decrease of the Lyapunov merit function along iL-ADMM iterates.

## Main declarations

- `Papers.arxiv_2503_01060.ConstrainedOptProblem.augLagReal_descent_x`,
  `Papers.arxiv_2503_01060.ConstrainedOptProblem.augLagReal_descent_y`:
  first-block and second-block primal descent inequalities for the real augmented Lagrangian.
- `Papers.arxiv_2503_01060.ConstrainedOptProblem.step5_firstOrder_opt`:
  first-order normal-cone optimality condition for the second primal subproblem.
- `Papers.arxiv_2503_01060.ConstrainedOptProblem.dual_step_bound`,
  `Papers.arxiv_2503_01060.ConstrainedOptProblem.dual_step_sq_bound`,
  `Papers.arxiv_2503_01060.ConstrainedOptProblem.dual_step_bound_ball`:
  dual-step bounds under Lipschitz bounded normal cones and uniform transversality.
- `Papers.arxiv_2503_01060.ConstrainedOptProblem.lyapunov_decrease`:
  sufficient decrease of the Lyapunov potential along iL-ADMM iterates.

## Source correspondence

Formalizes Section 4.1 (`lemma3`, `lemma4`, `lambda_bound`, `decrease`) of `arXiv:2503.01060v1`
(`revision1.tex`).

## Formalization Notes

See `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2503_01060

open Filter Set
open scoped Topology RealInnerProductSpace

public section

namespace ConstrainedOptProblem

variable {n p m : ℕ} (P : ConstrainedOptProblem n p m)

/-! ### Primal Descent for the Augmented Lagrangian -/

/-- Descent of the real augmented Lagrangian with respect to the first primal block `x` along an
iL-ADMM iterate sequence. -/
theorem augLagReal_descent_x
    {ρ β₀ θ₀ βMax θMax α : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {y : ℕ → EuclideanSpace ℝ (Fin p)}
    {lam : ℕ → EuclideanSpace ℝ (Fin m)} {β θ : ℕ → ℝ}
    (hseq : P.IsILADMMSeq ρ β₀ θ₀ βMax θMax α x y lam β θ) (k : ℕ) :
    P.augLagReal ρ (x (k + 1)) (y k) (lam k) ≤
      P.augLagReal ρ (x k) (y k) (lam k) - β (k + 1) / 4 * ‖x (k + 1) - x k‖ ^ 2 := by
  have hdesc := hseq.step4_descent k
  have hdom1 := Convex.mem_effectiveDomain_iff.1 (hseq.mem_dom (k + 1))
  have hdom0 := Convex.mem_effectiveDomain_iff.1 (hseq.mem_dom k)
  have hgx1 : P.g (x (k + 1)) = ((P.g (x (k + 1))).toReal : EReal) :=
    (EReal.coe_toReal hdom1.2 hdom1.1).symm
  have hgx0 : P.g (x k) = ((P.g (x k)).toReal : EReal) :=
    (EReal.coe_toReal hdom0.2 hdom0.1).symm
  rw [linAugLag_def, linAugLag_def, hgx1, hgx0, linearizeScalar_self, linearizeScalar_self,
    linearizeMap_self, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at hdesc
  set dx : EuclideanSpace ℝ (Fin n) := x (k + 1) - x k
  set r : EuclideanSpace ℝ (Fin m) := P.residual (x k) (y k)
  set dF : EuclideanSpace ℝ (Fin m) := fderiv ℝ P.F (x k) dx
  have hr_eq : P.F (x k) + matrixCLM P.G (y k) = r := (P.residual_def (x k) (y k)).symm
  have hlinF : linearizeMap P.F (x (k + 1)) (x k) + matrixCLM P.G (y k) = r + dF := by
    rw [linearizeMap_def, ← hr_eq]
    abel
  have hinner_lam : ⟪lam k, r + dF⟫ = ⟪lam k, r⟫ + ⟪lam k, dF⟫ := inner_add_right _ _ _
  have hnorm_sq : ‖r + dF‖ ^ 2 = ‖r‖ ^ 2 + 2 * ⟪r, dF⟫ + ‖dF‖ ^ 2 := norm_add_sq_real r dF
  have hadj : ⟪P.gradXPsiRho ρ (x k) (y k) (lam k), dx⟫ =
      ⟪gradient P.f (x k), dx⟫ + ⟪lam k, dF⟫ + ρ * ⟪r, dF⟫ := by
    rw [gradXPsiRho_def, inner_add_left, ContinuousLinearMap.adjoint_inner_left,
      inner_add_left, inner_smul_left]
    simp only [conj_trivial, dF, r]
    ring
  rw [linearizeScalar_def, hlinF, hinner_lam, hnorm_sq, hr_eq] at hdesc
  have hF_nonneg : 0 ≤ ρ / 2 * ‖dF‖ ^ 2 := by
    have hρ : 0 < ρ := hseq.rho_pos
    positivity
  have hgx_diff : (P.g (x (k + 1))).toReal - (P.g (x k)).toReal ≤
      -⟪P.gradXPsiRho ρ (x k) (y k) (lam k), dx⟫ - β (k + 1) / 2 * ‖dx‖ ^ 2 := by
    linarith
  have hcurv := hseq.step4_curv k
  rw [linearizePsi_def] at hcurv
  rw [augLagReal_def, augLagReal_def]
  linarith

/-- Descent of the real augmented Lagrangian with respect to the second primal block `y` along an
iL-ADMM iterate sequence. -/
theorem augLagReal_descent_y
    {ρ β₀ θ₀ βMax θMax α : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {y : ℕ → EuclideanSpace ℝ (Fin p)}
    {lam : ℕ → EuclideanSpace ℝ (Fin m)} {β θ : ℕ → ℝ}
    (hseq : P.IsILADMMSeq ρ β₀ θ₀ βMax θMax α x y lam β θ) (k : ℕ) :
    P.augLagReal ρ (x (k + 1)) (y (k + 1)) (lam k) ≤
      P.augLagReal ρ (x (k + 1)) (y k) (lam k) - θ (k + 1) / 4 * ‖y (k + 1) - y k‖ ^ 2 := by
  have hmin : P.linAugLag ρ (x (k + 1)) (y (k + 1)) (lam k) (x (k + 1)) (y k) +
      ((θ (k + 1) / 2 * ‖y (k + 1) - y k‖ ^ 2 : ℝ) : EReal) ≤
      P.linAugLag ρ (x (k + 1)) (y k) (lam k) (x (k + 1)) (y k) +
        ((θ (k + 1) / 2 * ‖y k - y k‖ ^ 2 : ℝ) : EReal) :=
    hseq.step5_min k (hseq.mem_Y k)
  have hdom1 := Convex.mem_effectiveDomain_iff.1 (hseq.mem_dom (k + 1))
  have hgx : P.g (x (k + 1)) = ((P.g (x (k + 1))).toReal : EReal) :=
    (EReal.coe_toReal hdom1.2 hdom1.1).symm
  rw [linAugLag_def, linAugLag_def, hgx, linearizeScalar_self, linearizeScalar_self,
    linearizeMap_self, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero,
    ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at hmin
  have hcurv := hseq.step5_curv k
  rw [augLagReal_def, augLagReal_def, psiRho_def, psiRho_def, residual_def, residual_def]
  linarith

/-! ### Step-5 First-Order Optimality and Dual-Step Bounds -/

private lemma hasFDerivAt_half_norm_sq_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (c : ℝ) (y₀ y : E) :
    HasFDerivAt (fun y' : E ↦ c / 2 * ‖y' - y₀‖ ^ 2) (innerSL ℝ (c • (y - y₀))) y := by
  have h1 : HasFDerivAt (fun y' : E ↦ ‖y' - y₀‖ ^ 2)
      ((2 : ℕ) • innerSL ℝ (y - y₀)) y := by
    have hcomp := (hasStrictFDerivAt_norm_sq (y - y₀)).hasFDerivAt.comp y
      ((hasFDerivAt_id y).sub_const y₀)
    simpa [Function.comp_def] using hcomp
  have h2 := h1.const_mul (c / 2)
  convert h2 using 1
  ext v
  simp only [innerSL_apply_apply, smul_apply, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat,
    inner_smul_left, conj_trivial]
  ring

private lemma hasFDerivAt_step5_quad (ρ θval : ℝ)
    (x1 : EuclideanSpace ℝ (Fin n)) (y0 y1 : EuclideanSpace ℝ (Fin p))
    (lam0 lam1 : EuclideanSpace ℝ (Fin m))
    (hdual : lam1 = lam0 + ρ • P.residual x1 y1) :
    HasFDerivAt
      (fun y' : EuclideanSpace ℝ (Fin p) ↦
        linearizeScalar P.h y' y0 + ⟪lam0, P.F x1 + matrixCLM P.G y'⟫ +
          ρ / 2 * ‖P.F x1 + matrixCLM P.G y'‖ ^ 2 + θval / 2 * ‖y' - y0‖ ^ 2)
      (innerSL ℝ (gradient P.h y0 + matrixCLM P.G.transpose lam1 + θval • (y1 - y0))) y1 := by
  have hlin : HasFDerivAt (fun y' ↦ linearizeScalar P.h y' y0)
      (innerSL ℝ (gradient P.h y0)) y1 := by
    have h1 := (hasFDerivAt_const (P.h y0) y1).fun_add
      ((innerSL ℝ (gradient P.h y0)).hasFDerivAt.comp y1 ((hasFDerivAt_id y1).sub_const y0))
    convert h1 using 1
    · ext y'; simp [linearizeScalar_def]
    · ext v; simp
  have haff : HasFDerivAt (fun y' ↦ P.F x1 + matrixCLM P.G y') (matrixCLM P.G) y1 := by
    simpa using (hasFDerivAt_const (P.F x1) y1).fun_add (matrixCLM P.G).hasFDerivAt
  have hlam : HasFDerivAt (fun y' ↦ ⟪lam0, P.F x1 + matrixCLM P.G y'⟫)
      ((innerSL ℝ lam0).comp (matrixCLM P.G)) y1 :=
    (innerSL ℝ lam0).hasFDerivAt.comp y1 haff
  have hpen : HasFDerivAt (fun y' ↦ ρ / 2 * ‖P.F x1 + matrixCLM P.G y'‖ ^ 2)
      ((ρ / 2) • (((2 : ℕ) • innerSL ℝ (P.residual x1 y1)).comp (matrixCLM P.G))) y1 := by
    have h1 := ((hasStrictFDerivAt_norm_sq (P.F x1 + matrixCLM P.G y1)).hasFDerivAt.comp
      y1 haff).const_mul (ρ / 2)
    rw [← P.residual_def x1 y1] at h1
    exact h1
  have hprox := hasFDerivAt_half_norm_sq_sub θval y0 y1
  have hsum := ((hlin.fun_add hlam).fun_add hpen).fun_add hprox
  convert hsum using 1
  ext v
  have hadj : ∀ u : EuclideanSpace ℝ (Fin m),
      ⟪matrixCLM P.G.transpose u, v⟫ = ⟪u, matrixCLM P.G v⟫ := fun u ↦ by
    rw [← adjoint_matrixCLM, ContinuousLinearMap.adjoint_inner_left]
  simp only [add_apply, ContinuousLinearMap.comp_apply, smul_apply, nsmul_eq_mul,
    Nat.cast_ofNat, innerSL_apply_apply, smul_eq_mul, inner_add_left, inner_smul_left,
    conj_trivial]
  rw [hdual, map_add, map_smul, inner_add_left, inner_smul_left, conj_trivial, hadj, hadj]
  ring

/-- First-order normal-cone optimality condition for the second primal subproblem of iL-ADMM. -/
theorem step5_firstOrder_opt
    {ρ β₀ θ₀ βMax θMax α : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {y : ℕ → EuclideanSpace ℝ (Fin p)}
    {lam : ℕ → EuclideanSpace ℝ (Fin m)} {β θ : ℕ → ℝ}
    (hseq : P.IsILADMMSeq ρ β₀ θ₀ βMax θMax α x y lam β θ) (k : ℕ) :
    -gradient P.h (y k) - matrixCLM P.G.transpose (lam (k + 1)) -
        θ (k + 1) • (y (k + 1) - y k) ∈
      VariationalAnalysis.innerLimitingNormalCone P.Y (y (k + 1)) := by
  let q : EuclideanSpace ℝ (Fin p) → ℝ := fun y' ↦
    linearizeScalar P.h y' (y k) + ⟪lam k, P.F (x (k + 1)) + matrixCLM P.G y'⟫ +
      ρ / 2 * ‖P.F (x (k + 1)) + matrixCLM P.G y'‖ ^ 2 + θ (k + 1) / 2 * ‖y' - y k‖ ^ 2
  have hmin_q : IsMinOn q P.Y (y (k + 1)) := by
    intro y' hy'
    have hle : P.linAugLag ρ (x (k + 1)) (y (k + 1)) (lam k) (x (k + 1)) (y k) +
        ((θ (k + 1) / 2 * ‖y (k + 1) - y k‖ ^ 2 : ℝ) : EReal) ≤
        P.linAugLag ρ (x (k + 1)) y' (lam k) (x (k + 1)) (y k) +
          ((θ (k + 1) / 2 * ‖y' - y k‖ ^ 2 : ℝ) : EReal) :=
      hseq.step5_min k hy'
    have hdom1 := Convex.mem_effectiveDomain_iff.1 (hseq.mem_dom (k + 1))
    have hgx : P.g (x (k + 1)) = ((P.g (x (k + 1))).toReal : EReal) :=
      (EReal.coe_toReal hdom1.2 hdom1.1).symm
    rw [linAugLag_def, linAugLag_def, hgx, linearizeScalar_self, linearizeMap_self,
      ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hle
    change q (y (k + 1)) ≤ q y'
    dsimp only [q]
    linarith
  have hderiv := P.hasFDerivAt_step5_quad ρ (θ (k + 1)) (x (k + 1)) (y k) (y (k + 1))
    (lam k) (lam (k + 1)) (hseq.step6_dual k)
  have hfrechet := VariationalAnalysis.neg_mem_frechetNormalCone_of_isLocalMinOn_hasFDerivAt
    (hseq.mem_Y (k + 1)) hmin_q.isLocalMinOn hderiv
  have hlim := VariationalAnalysis.frechetNormalCone_subset_limitingNormalCone
    P.Y (y (k + 1)) hfrechet
  rw [VariationalAnalysis.mem_innerLimitingNormalCone_iff]
  have hneg : innerSL ℝ (-gradient P.h (y k) - matrixCLM P.G.transpose (lam (k + 1)) -
      θ (k + 1) • (y (k + 1) - y k)) =
      -innerSL ℝ (gradient P.h (y k) + matrixCLM P.G.transpose (lam (k + 1)) +
        θ (k + 1) • (y (k + 1) - y k)) := by
    rw [← map_neg]
    congr 1
    abel
  rwa [hneg]

/-- Upper bound on the dual step norm `‖λ_{k+1} - λ_k‖` in terms of consecutive primal `y`-steps
under Lipschitz bounded normal cones and uniform normal-cone transversality. -/
theorem dual_step_bound
    {ρ β₀ θ₀ βMax θMax α σ Lf Lh LF κ : ℝ}
    {Sx : Set (EuclideanSpace ℝ (Fin n))} {Sy : Set (EuclideanSpace ℝ (Fin p))}
    {NBar : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin p))}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {y : ℕ → EuclideanSpace ℝ (Fin p)}
    {lam : ℕ → EuclideanSpace ℝ (Fin m)} {β θ : ℕ → ℝ}
    (hseq : P.IsILADMMSeq ρ β₀ θ₀ βMax θMax α x y lam β θ)
    (hsmooth : P.SatisfiesSmoothAssump Sx Sy σ Lf Lh LF)
    (hyS : ∀ k, y k ∈ Sy)
    (hlips : HasLipschitzNormalCone P.Y NBar κ)
    (hNBar_mem : ∀ k, -gradient P.h (y k) - matrixCLM P.G.transpose (lam (k + 1)) -
      θ (k + 1) • (y (k + 1) - y k) ∈ NBar (y (k + 1)))
    (htrans : P.HasUniformTransversality Sy σ)
    {k : ℕ} (hk : 1 ≤ k) :
    ‖lam (k + 1) - lam k‖ ≤
      ((κ + θ (k + 1)) * ‖y (k + 1) - y k‖ + (θ k + Lh) * ‖y k - y (k - 1)‖) / σ := by
  rw [hasLipschitzNormalCone_iff] at hlips
  rw [hasUniformTransversality_iff] at htrans
  have hk_eq : k - 1 + 1 = k := Nat.sub_add_cancel hk
  set w1 : EuclideanSpace ℝ (Fin p) :=
    -gradient P.h (y k) - matrixCLM P.G.transpose (lam (k + 1)) - θ (k + 1) • (y (k + 1) - y k)
  set w0 : EuclideanSpace ℝ (Fin p) :=
    -gradient P.h (y (k - 1)) - matrixCLM P.G.transpose (lam k) - θ k • (y k - y (k - 1))
  have hw1_mem : w1 ∈ NBar (y (k + 1)) := hNBar_mem k
  have hw0_mem : w0 ∈ NBar (y k) := by
    have h := hNBar_mem (k - 1)
    rwa [hk_eq] at h
  have hY0 := hlips.2.1 (y k) (hseq.mem_Y k)
  have hY1 := hlips.2.1 (y (k + 1)) (hseq.mem_Y (k + 1))
  have hinf_le : Metric.infDist w0 (NBar (y (k + 1))) ≤ κ * ‖y (k + 1) - y k‖ := by
    have hhd_le : Metric.hausdorffDist (NBar (y k)) (NBar (y (k + 1))) ≤
        κ * ‖y (k + 1) - y k‖ := by
      have h := hlips.2.2 (y k) (hseq.mem_Y k) (y (k + 1)) (hseq.mem_Y (k + 1))
      rwa [norm_sub_rev] at h
    have hinf_hd : Metric.infDist w0 (NBar (y (k + 1))) ≤
        Metric.hausdorffDist (NBar (y k)) (NBar (y (k + 1))) :=
      Metric.infDist_le_hausdorffDist_of_mem hw0_mem
        (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hY0.1 hY1.1 hY0.2.1 hY1.2.1)
    exact hinf_hd.trans hhd_le
  have hθ1_nn : 0 ≤ θ (k + 1) := le_trans hseq.theta0_pos.le (hseq.theta_bounds k).1
  have hθ0_nn : 0 ≤ θ k := by
    have h := (hseq.theta_bounds (k - 1)).1
    rw [hk_eq] at h
    exact le_trans hseq.theta0_pos.le h
  have hmul_le : σ * ‖lam (k + 1) - lam k‖ ≤
      (κ + θ (k + 1)) * ‖y (k + 1) - y k‖ + (θ k + Lh) * ‖y k - y (k - 1)‖ := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨wTilde, hwTilde_mem, hwTilde_dist⟩ :=
      (Metric.infDist_lt_iff hY1.1).1 (hinf_le.trans_lt (lt_add_of_pos_right _ hε))
    rw [dist_eq_norm] at hwTilde_dist
    have hid : matrixCLM P.G.transpose (lam (k + 1) - lam k) + (w1 - wTilde) =
        (w0 - wTilde) - (gradient P.h (y k) - gradient P.h (y (k - 1))) -
          θ (k + 1) • (y (k + 1) - y k) + θ k • (y k - y (k - 1)) := by
      rw [map_sub]
      dsimp only [w1, w0]
      abel
    have htr := htrans.2 (y (k + 1)) (hyS (k + 1)) (lam (k + 1) - lam k)
      w1 (hY1.2.2 hw1_mem) wTilde (hY1.2.2 hwTilde_mem)
    have hnorm_id : ‖matrixCLM P.G.transpose (lam (k + 1) - lam k) + (w1 - wTilde)‖ ≤
        ‖w0 - wTilde‖ + ‖gradient P.h (y k) - gradient P.h (y (k - 1))‖ +
          θ (k + 1) * ‖y (k + 1) - y k‖ + θ k * ‖y k - y (k - 1)‖ := by
      rw [hid]
      have h1 := norm_add_le
        ((w0 - wTilde) - (gradient P.h (y k) - gradient P.h (y (k - 1))) -
          θ (k + 1) • (y (k + 1) - y k))
        (θ k • (y k - y (k - 1)))
      have h2 := norm_sub_le
        ((w0 - wTilde) - (gradient P.h (y k) - gradient P.h (y (k - 1))))
        (θ (k + 1) • (y (k + 1) - y k))
      have h3 := norm_sub_le (w0 - wTilde) (gradient P.h (y k) - gradient P.h (y (k - 1)))
      rw [norm_smul, Real.norm_of_nonneg hθ1_nn] at h2
      rw [norm_smul, Real.norm_of_nonneg hθ0_nn] at h1
      linarith
    have hlip_h := hsmooth.lip_grad_h (y k) (hyS k) (y (k - 1)) (hyS (k - 1))
    linarith
  exact (le_div_iff₀ hsmooth.sigma_pos).2 (by linarith)

/-- Squared dual-step norm bound `‖λ_{k+1} - λ_k‖²` in terms of consecutive squared primal
`y`-steps under Lipschitz bounded normal cones and uniform normal-cone transversality. -/
theorem dual_step_sq_bound
    {ρ β₀ θ₀ βMax θMax α σ Lf Lh LF κ : ℝ}
    {Sx : Set (EuclideanSpace ℝ (Fin n))} {Sy : Set (EuclideanSpace ℝ (Fin p))}
    {NBar : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin p))}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {y : ℕ → EuclideanSpace ℝ (Fin p)}
    {lam : ℕ → EuclideanSpace ℝ (Fin m)} {β θ : ℕ → ℝ}
    (hseq : P.IsILADMMSeq ρ β₀ θ₀ βMax θMax α x y lam β θ)
    (hsmooth : P.SatisfiesSmoothAssump Sx Sy σ Lf Lh LF)
    (hyS : ∀ k, y k ∈ Sy)
    (hlips : HasLipschitzNormalCone P.Y NBar κ)
    (hNBar_mem : ∀ k, -gradient P.h (y k) - matrixCLM P.G.transpose (lam (k + 1)) -
      θ (k + 1) • (y (k + 1) - y k) ∈ NBar (y (k + 1)))
    (htrans : P.HasUniformTransversality Sy σ)
    {k : ℕ} (hk : 1 ≤ k) :
    ‖lam (k + 1) - lam k‖ ^ 2 ≤
      2 * ((θ (k + 1) + κ) ^ 2 / σ ^ 2) * ‖y (k + 1) - y k‖ ^ 2 +
        2 * ((θ k + Lh) ^ 2 / σ ^ 2) * ‖y k - y (k - 1)‖ ^ 2 := by
  have h1 := P.dual_step_bound hseq hsmooth hyS hlips hNBar_mem htrans hk
  set a : ℝ := (κ + θ (k + 1)) * ‖y (k + 1) - y k‖ / σ
  set b : ℝ := (θ k + Lh) * ‖y k - y (k - 1)‖ / σ
  have h1' : ‖lam (k + 1) - lam k‖ ≤ a + b := by
    simpa only [a, b, add_div] using h1
  have hsq : ‖lam (k + 1) - lam k‖ ^ 2 ≤ (a + b) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (lam (k + 1) - lam k)]) h1'
  have h2ab : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by nlinarith [sq_nonneg (a - b)]
  have hfinal : 2 * a ^ 2 + 2 * b ^ 2 =
      2 * ((θ (k + 1) + κ) ^ 2 / σ ^ 2) * ‖y (k + 1) - y k‖ ^ 2 +
        2 * ((θ k + Lh) ^ 2 / σ ^ 2) * ‖y k - y (k - 1)‖ ^ 2 := by
    dsimp only [a, b]
    ring
  linarith

/-- Specialization of `dual_step_bound` to ball-truncated normal cones `boundedNormalConeBall`,
deriving the truncation radius automatically from boundedness of the dual iterates and compactness
of `Sy`. -/
theorem dual_step_bound_ball
    {ρ β₀ θ₀ βMax θMax α σ Lf Lh LF : ℝ}
    {Sx : Set (EuclideanSpace ℝ (Fin n))} {Sy : Set (EuclideanSpace ℝ (Fin p))}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {y : ℕ → EuclideanSpace ℝ (Fin p)}
    {lam : ℕ → EuclideanSpace ℝ (Fin m)} {β θ : ℕ → ℝ}
    (hseq : P.IsILADMMSeq ρ β₀ θ₀ βMax θMax α x y lam β θ)
    (hsmooth : P.SatisfiesSmoothAssump Sx Sy σ Lf Lh LF)
    (hyS : ∀ k, y k ∈ Sy)
    (hlam_bdd : ∃ B, ∀ k, ‖lam k‖ ≤ B)
    (hlips_all : ∀ r > 0, ∃ κ, HasLipschitzNormalCone P.Y (boundedNormalConeBall P.Y r) κ)
    (htrans : P.HasUniformTransversality Sy σ) :
    ∃ κ > 0, ∀ k, 1 ≤ k →
      ‖lam (k + 1) - lam k‖ ≤
        ((κ + θ (k + 1)) * ‖y (k + 1) - y k‖ + (θ k + Lh) * ‖y k - y (k - 1)‖) / σ := by
  obtain ⟨B, hB⟩ := hlam_bdd
  obtain ⟨My, hMy⟩ := hsmooth.compact_Sy.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin p))
  have hy_norm : ∀ k, ‖y k‖ ≤ My := fun k ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using hMy (hyS k)
  have hMy_nn : 0 ≤ My := le_trans (norm_nonneg (y 0)) (hy_norm 0)
  have hB_nn : 0 ≤ B := le_trans (norm_nonneg (lam 0)) (hB 0)
  have hθMax_nn : 0 ≤ θMax := le_trans hseq.theta0_pos.le
    (le_trans (hseq.theta_bounds 0).1 (hseq.theta_bounds 0).2)
  let R : ℝ := (‖gradient P.h (y 0)‖ + Lh * (2 * My)) +
    ‖matrixCLM P.G.transpose‖ * B + θMax * (2 * My) + 1
  have hR_pos : 0 < R := by
    have hLh : 0 < Lh := hsmooth.Lh_pos
    dsimp only [R]
    positivity
  obtain ⟨κ, hlips⟩ := hlips_all R hR_pos
  have hκ_pos : 0 < κ := (hasLipschitzNormalCone_iff.1 hlips).1
  refine ⟨κ, hκ_pos, fun k hk ↦ P.dual_step_bound hseq hsmooth hyS hlips (fun j ↦ ?_) htrans hk⟩
  rw [mem_boundedNormalConeBall_iff]
  refine ⟨P.step5_firstOrder_opt hseq j, ?_⟩
  have hgrad_h : ‖gradient P.h (y j)‖ ≤ ‖gradient P.h (y 0)‖ + Lh * (2 * My) := by
    have hdiff := hsmooth.lip_grad_h (y j) (hyS j) (y 0) (hyS 0)
    have htri := norm_sub_le (y j) (y 0)
    have h1 := norm_le_norm_sub_add (gradient P.h (y j)) (gradient P.h (y 0))
    nlinarith [hsmooth.Lh_pos, hy_norm j, hy_norm 0]
  have hG_lam : ‖matrixCLM P.G.transpose (lam (j + 1))‖ ≤ ‖matrixCLM P.G.transpose‖ * B :=
    ((matrixCLM P.G.transpose).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hB (j + 1)) (norm_nonneg _))
  have hθj_nn : 0 ≤ θ (j + 1) := le_trans hseq.theta0_pos.le (hseq.theta_bounds j).1
  have hprox : ‖θ (j + 1) • (y (j + 1) - y j)‖ ≤ θMax * (2 * My) := by
    rw [norm_smul, Real.norm_of_nonneg hθj_nn]
    have hdy : ‖y (j + 1) - y j‖ ≤ 2 * My := by
      linarith [norm_sub_le (y (j + 1)) (y j), hy_norm (j + 1), hy_norm j]
    exact mul_le_mul (hseq.theta_bounds j).2 hdy (norm_nonneg _) hθMax_nn
  have htot1 := norm_sub_le (-gradient P.h (y j) - matrixCLM P.G.transpose (lam (j + 1)))
    (θ (j + 1) • (y (j + 1) - y j))
  have htot2 := norm_sub_le (-gradient P.h (y j)) (matrixCLM P.G.transpose (lam (j + 1)))
  rw [norm_neg] at htot2
  dsimp only [R]
  linarith

/-! ### Lyapunov Potential Decrease -/

/-- Sufficient decrease of the Lyapunov potential along iL-ADMM iterates for penalty parameter `ρ`
above `rhoThreshold θMax Lh κ θ₀ σ`. -/
theorem lyapunov_decrease
    {ρ β₀ θ₀ βMax θMax α σ Lf Lh LF κ : ℝ}
    {Sx : Set (EuclideanSpace ℝ (Fin n))} {Sy : Set (EuclideanSpace ℝ (Fin p))}
    {NBar : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin p))}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {y : ℕ → EuclideanSpace ℝ (Fin p)}
    {lam : ℕ → EuclideanSpace ℝ (Fin m)} {β θ : ℕ → ℝ}
    (hseq : P.IsILADMMSeq ρ β₀ θ₀ βMax θMax α x y lam β θ)
    (hsmooth : P.SatisfiesSmoothAssump Sx Sy σ Lf Lh LF)
    (hyS : ∀ k, y k ∈ Sy)
    (hlips : HasLipschitzNormalCone P.Y NBar κ)
    (hNBar_mem : ∀ k, -gradient P.h (y k) - matrixCLM P.G.transpose (lam (k + 1)) -
      θ (k + 1) • (y (k + 1) - y k) ∈ NBar (y (k + 1)))
    (htrans : P.HasUniformTransversality Sy σ)
    (hρ : rhoThreshold θMax Lh κ θ₀ σ ≤ ρ)
    {k : ℕ} (hk : 1 ≤ k) :
    P.lyapunovReal ρ (x (k + 1)) (y (k + 1)) (lam (k + 1)) (y k) (θ (k + 1) / 4) -
      P.lyapunovReal ρ (x k) (y k) (lam k) (y (k - 1)) (θ k / 4) ≤
      -(β (k + 1) / 4) * ‖x (k + 1) - x k‖ ^ 2 -
        θ (k + 1) / 16 * ‖y (k + 1) - y k‖ ^ 2 -
        θ k / 16 * ‖y k - y (k - 1)‖ ^ 2 := by
  have hdx := P.augLagReal_descent_x hseq k
  have hdy := P.augLagReal_descent_y hseq k
  have hdlam_diff : P.augLagReal ρ (x (k + 1)) (y (k + 1)) (lam (k + 1)) -
      P.augLagReal ρ (x (k + 1)) (y (k + 1)) (lam k) =
      1 / ρ * ‖lam (k + 1) - lam k‖ ^ 2 := by
    rw [augLagReal_def, augLagReal_def, psiRho_def, psiRho_def]
    have hstep : lam (k + 1) - lam k = ρ • P.residual (x (k + 1)) (y (k + 1)) := by
      rw [hseq.step6_dual k, add_sub_cancel_left]
    have hinner : ⟪lam (k + 1), P.residual (x (k + 1)) (y (k + 1))⟫ -
        ⟪lam k, P.residual (x (k + 1)) (y (k + 1))⟫ =
        1 / ρ * ‖lam (k + 1) - lam k‖ ^ 2 := by
      rw [← inner_sub_left, hstep, inner_smul_left, norm_smul, Real.norm_of_nonneg hseq.rho_pos.le,
        real_inner_self_eq_norm_sq, conj_trivial]
      have hρne : ρ ≠ 0 := hseq.rho_pos.ne'
      field_simp [hρne]
    linarith
  have hdlam_sq := P.dual_step_sq_bound hseq hsmooth hyS hlips hNBar_mem htrans hk
  have hdlam_div : 1 / ρ * ‖lam (k + 1) - lam k‖ ^ 2 ≤
      2 * (θ (k + 1) + κ) ^ 2 / (ρ * σ ^ 2) * ‖y (k + 1) - y k‖ ^ 2 +
        2 * (θ k + Lh) ^ 2 / (ρ * σ ^ 2) * ‖y k - y (k - 1)‖ ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hdlam_sq (one_div_nonneg.2 hseq.rho_pos.le)
    have hrhs : 1 / ρ * (2 * ((θ (k + 1) + κ) ^ 2 / σ ^ 2) * ‖y (k + 1) - y k‖ ^ 2 +
        2 * ((θ k + Lh) ^ 2 / σ ^ 2) * ‖y k - y (k - 1)‖ ^ 2) =
        2 * (θ (k + 1) + κ) ^ 2 / (ρ * σ ^ 2) * ‖y (k + 1) - y k‖ ^ 2 +
        2 * (θ k + Lh) ^ 2 / (ρ * σ ^ 2) * ‖y k - y (k - 1)‖ ^ 2 := by ring
    linarith
  have hρ_mul : 32 * (θMax + max Lh κ) ^ 2 ≤ ρ * (θ₀ * σ ^ 2) := by
    rw [rhoThreshold_def] at hρ
    exact (div_le_iff₀ (mul_pos hseq.theta0_pos (sq_pos_of_pos hsmooth.sigma_pos))).1 hρ
  have hθ1_lo : θ₀ ≤ θ (k + 1) := (hseq.theta_bounds k).1
  have hθ1_hi : θ (k + 1) ≤ θMax := (hseq.theta_bounds k).2
  have hk_eq : k - 1 + 1 = k := Nat.sub_add_cancel hk
  have hθ0_lo : θ₀ ≤ θ k := by
    have h := (hseq.theta_bounds (k - 1)).1; rwa [hk_eq] at h
  have hθ0_hi : θ k ≤ θMax := by
    have h := (hseq.theta_bounds (k - 1)).2; rwa [hk_eq] at h
  have hκ_pos : 0 < κ := (hasLipschitzNormalCone_iff.1 hlips).1
  have hden_pos : 0 < ρ * σ ^ 2 := mul_pos hseq.rho_pos (sq_pos_of_pos hsmooth.sigma_pos)
  have hcoeff1 : 2 * (θ (k + 1) + κ) ^ 2 / (ρ * σ ^ 2) ≤ θ (k + 1) / 16 := by
    rw [div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 16)]
    have hsq1 : (θ (k + 1) + κ) ^ 2 ≤ (θMax + max Lh κ) ^ 2 := by
      have h0 : 0 ≤ θ (k + 1) + κ := by linarith [hseq.theta0_pos, hκ_pos]
      have h1 : θ (k + 1) + κ ≤ θMax + max Lh κ := add_le_add hθ1_hi (le_max_right _ _)
      nlinarith
    have h2 : ρ * (θ₀ * σ ^ 2) ≤ θ (k + 1) * (ρ * σ ^ 2) := by
      have h := mul_le_mul_of_nonneg_right hθ1_lo hden_pos.le
      linarith
    linarith
  have hcoeff0 : 2 * (θ k + Lh) ^ 2 / (ρ * σ ^ 2) ≤ θ k / 16 := by
    rw [div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 16)]
    have hsq0 : (θ k + Lh) ^ 2 ≤ (θMax + max Lh κ) ^ 2 := by
      have h0 : 0 ≤ θ k + Lh := by linarith [hseq.theta0_pos, hsmooth.Lh_pos]
      have h1 : θ k + Lh ≤ θMax + max Lh κ := add_le_add hθ0_hi (le_max_left _ _)
      nlinarith
    have h2 : ρ * (θ₀ * σ ^ 2) ≤ θ k * (ρ * σ ^ 2) := by
      have h := mul_le_mul_of_nonneg_right hθ0_lo hden_pos.le
      linarith
    linarith
  have hy1_term := mul_le_mul_of_nonneg_right hcoeff1 (sq_nonneg ‖y (k + 1) - y k‖)
  have hy0_term := mul_le_mul_of_nonneg_right hcoeff0 (sq_nonneg ‖y k - y (k - 1)‖)
  rw [lyapunovReal_def, lyapunovReal_def]
  linarith

end ConstrainedOptProblem

end

end Papers.arxiv_2503_01060
