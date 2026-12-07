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

public import Papers.arxiv_2502_11302.MeritDecrease
public import Papers.arxiv_2502_11302.TangentialStep

/-!
# Step Bounds, Positive Lower Bound on `τ̄_k`, and Global Discrepancy Bounds (`arxiv-2502.11302`)

Formalizes `Lemma 4.17`, `Lemma 4.18`, `Lemma 4.19`,
`Lemma 4.20`, and `Corollary 4.3`
(`body.tex:829-915`).

## Main declarations

- Step bounds: `xiFiveFormula`, `xiFiveFormula_def`, `xiFiveFormula_pos`, `vBar_bnd_uniform`,
  `vBar_bnd`, `uBarBoundFormula`, `uBarBoundFormula_def`, `uBarBoundFormula_nonneg`, `uBar_bnd`.
- Positive limit `τ̄`: `bounded_tauBar`.
- Global `‖d̄_k‖^2 ≤ ξ_d⁻¹ Δm̄_k`: `dBar_sq_le_delta_m`.
- Global error bounds: `emOneOneFormula`, `emOneTwoFormula`, `emTwoOneFormula`, `emTwoTwoFormula`,
  `cor_m1_m2_bound_of_epsD`, `cor_m1_m2_bound`, `cor_m1_m2_bound_tauNegOne`.

## Source correspondence

* `body.tex`, `body.tex:829-915` (`Lemma 4.17`, `Lemma 4.18`,
  `Lemma 4.19`, `Lemma 4.20`, `Corollary 4.3`).

## Formalization notes

* Merit-parameter discrepancy (`body.tex:908, 913`): replaces `|ε_k^τ| ≤ τ_0` and
  `c_2^{m,2} := τ_0 g_sup` with `emTwoTwo := max (tauSeq 0) (tauBarSeq 0) * gSup` (plus
  `cor_m1_m2_bound_tauNegOne` using `p.tauNegOne * gSup`).
* Generalizes away unused `AssumptionBounded` in `vBar_bnd_uniform`/`vBar_bnd` and unused
  `AssumptionNoiseLevel` in `cor_m1_m2_bound` (as `exists_pos_ub_epskd` does not require it).
-/

public section

open Filter Matrix Set
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator MatrixOrder Topology

namespace Papers.arxiv_2502_11302

noncomputable section

section Helpers

private lemma inner_eq_transpose_toEuclideanLin {m p : Type*} [Fintype m] [DecidableEq m]
    [Fintype p] [DecidableEq p] (A : Matrix m p ℝ) (x : EuclideanSpace ℝ m)
    (y : EuclideanSpace ℝ p) : ⟪x, A.toEuclideanLin y⟫_ℝ = ⟪Aᵀ.toEuclideanLin x, y⟫_ℝ := by
  have hadj : Aᵀ.toEuclideanLin = LinearMap.adjoint A.toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [hadj, LinearMap.adjoint_inner_left, real_inner_comm]

private lemma l2_opNorm_transpose_eq {m p : Type*} [Fintype m] [DecidableEq m]
    [Fintype p] [DecidableEq p] (A : Matrix m p ℝ) : ‖Aᵀ‖ = ‖A‖ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]

end Helpers

/-! ### 1. Bounds on True Normal and Tangential Steps (`Lemma 4.17`, `Lemma 4.18`) -/

section StepBounds

variable {n q : ℕ}

/-- Explicit constant `ξ₅` in `Lemma 4.17` (`\xitwo` in `shared.tex:177`):
`ω J_sup / ((1 / 2) min ((J_sup^2)⁻¹) ω γ̄^2)`. -/
def xiFiveFormula (ω JSup γBar : ℝ) : ℝ :=
  ω * JSup / ((1 / 2 : ℝ) * min ((JSup ^ 2)⁻¹) ω * γBar ^ 2)

theorem xiFiveFormula_def (ω JSup γBar : ℝ) :
    xiFiveFormula ω JSup γBar =
      ω * JSup / ((1 / 2 : ℝ) * min ((JSup ^ 2)⁻¹) ω * γBar ^ 2) := by rfl

/-- Strict positivity of `xiFiveFormula` when `0 < ω`, `0 < JSup`, and `0 < γBar`. -/
theorem xiFiveFormula_pos {ω JSup γBar : ℝ} (hω : 0 < ω) (hJ : 0 < JSup) (hγ : 0 < γBar) :
    0 < xiFiveFormula ω JSup γBar := by
  rw [xiFiveFormula_def]
  exact div_pos (mul_pos hω hJ) (mul_pos (mul_pos (by positivity)
    (lt_min (inv_pos.mpr (sq_pos_of_pos hJ)) hω)) (sq_pos_of_pos hγ))

/-- Explicit upper bound on `‖ū_k‖` in `Lemma 4.18`:
`σ_W⁻¹ (g_sup + κ_W ω J_sup (c_{I,sup} + s_sup))`. -/
def uBarBoundFormula (σW gSup κW ω JSup cISup sSup : ℝ) : ℝ :=
  σW⁻¹ * (gSup + κW * ω * JSup * (cISup + sSup))

theorem uBarBoundFormula_def (σW gSup κW ω JSup cISup sSup : ℝ) :
    uBarBoundFormula σW gSup κW ω JSup cISup sSup =
      σW⁻¹ * (gSup + κW * ω * JSup * (cISup + sSup)) := by rfl

theorem uBarBoundFormula_nonneg {σW gSup κW ω JSup cISup sSup : ℝ} (hσW : 0 ≤ σW)
    (hg : 0 ≤ gSup) (hκW : 0 ≤ κW) (hω : 0 ≤ ω) (hJ : 0 ≤ JSup) (hc : 0 ≤ cISup)
    (hs : 0 ≤ sSup) : 0 ≤ uBarBoundFormula σW gSup κW ω JSup cISup sSup := by
  rw [uBarBoundFormula_def]
  exact mul_nonneg (inv_nonneg.mpr hσW) (add_nonneg hg (by positivity))

section RunStepBounds

variable {P : NlpProblem n q} {O : NoisyOracle n q} {ε : NoiseBounds} {p : AlgoParams} {μ : ℝ}
  {y0 : EuclideanSpace ℝ (Fin q)} {X : Set (EuclideanSpace ℝ (Fin n))}
  {zSeq vSeq dSeq vBarSeq uBarSeq dBarSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)}
  {WSeq : ℕ → Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ}
  {ySeq yBarSeq : ℕ → EuclideanSpace ℝ (Fin q)} {tauSeq alphaMaxSeq alphaSeq tauBarSeq : ℕ → ℝ}

/-- First part of `Lemma 4.17` (`body.tex:829-833`, generalizing away unused
`AssumptionBounded`): uniform norm bound `‖v̄_k‖ ≤ ω J_sup (c_{I,sup} + s_sup)`. -/
theorem vBar_bnd_uniform (hErr : AssumptionErr0 P O ε X (fun k ↦ primalX (zSeq k)))
    (hS : AssumptionSBounded zSeq)
    (hRun : IsAlgoRun P O ε p μ y0 zSeq vSeq WSeq dSeq ySeq tauSeq alphaMaxSeq alphaSeq
      vBarSeq uBarSeq dBarSeq yBarSeq tauBarSeq) :
    ∃ cISup sSup JSup : ℝ, 0 < cISup ∧ 0 < sSup ∧ 0 < JSup ∧
      ∀ k : ℕ, ‖vBarSeq k‖ ≤ p.omega * JSup * (cISup + sSup) := by
  obtain ⟨cISup, hcI_pos, hcI⟩ := hErr.bdd_cBarI
  obtain ⟨sSup, hs_pos, hs⟩ := (AssumptionSBounded.def zSeq).mp hS
  obtain ⟨_, JSup, _, hJ_pos, hgJ⟩ := trueGrad_trueJac_bdd_of_assumptionSBounded hErr hS μ
  refine ⟨cISup, sSup, JSup, hcI_pos, hs_pos, hJ_pos, fun k ↦ ?_⟩
  let cBar := P.trueBarrierCon (zSeq k); let JBar := P.trueBarrierJac (zSeq k)
  have hcBar_le : ‖cBar‖ ≤ cISup + sSup := by
    rw [show cBar = P.trueBarrierCon (zSeq k) from rfl, NlpProblem.trueBarrierCon_def]
    exact (norm_add_le _ _).trans (add_le_add (hcI _ (hErr.iter_mem k)) (hs k))
  have hJc : ‖JBarᵀ.toEuclideanLin cBar‖ ≤ JSup * (cISup + sSup) :=
    (Matrix.l2_opNorm_mulVec JBarᵀ cBar).trans <| by
      rw [l2_opNorm_transpose_eq]
      exact mul_le_mul (hgJ k).2 hcBar_le (norm_nonneg _) hJ_pos.le
  exact (hRun.normal_step_true k).norm_le.trans
    ((mul_le_mul_of_nonneg_left hJc hRun.params_inRange.omega_pos.le).trans_eq (by ring))

/-- Full `Lemma 4.17` (`body.tex:829-845`, generalizing away unused
`AssumptionBounded`): uniform norm bound on `‖v̄_k‖` together with linear control by Cauchy
progress `‖c̄_k‖ - ‖c̄_k + J̄_k v̄_k‖` for all `k ≥ k_J`. -/
theorem vBar_bnd (hErr : AssumptionErr0 P O ε X (fun k ↦ primalX (zSeq k)))
    (hS : AssumptionSBounded zSeq) (hSig : AssumptionSigmaJ O ε zSeq)
    (hRun : IsAlgoRun P O ε p μ y0 zSeq vSeq WSeq dSeq ySeq tauSeq alphaMaxSeq alphaSeq
      vBarSeq uBarSeq dBarSeq yBarSeq tauBarSeq) :
    (∃ cISup sSup JSup : ℝ, 0 < cISup ∧ 0 < sSup ∧ 0 < JSup ∧
      ∀ k : ℕ, ‖vBarSeq k‖ ≤ p.omega * JSup * (cISup + sSup)) ∧
    ∃ (kJ : ℕ) (xiFive : ℝ), 0 < xiFive ∧ ∀ k, kJ ≤ k →
      ‖vBarSeq k‖ ≤ xiFive * (‖P.trueBarrierCon (zSeq k)‖ -
        ‖P.trueBarrierCon (zSeq k) + (P.trueBarrierJac (zSeq k)).toEuclideanLin (vBarSeq k)‖) := by
  refine ⟨vBar_bnd_uniform hErr hS hRun, ?_⟩
  obtain ⟨hq, kJ, γ, _, _, hγ_gt, _, _, hkJ⟩ := sigmaJ_bounds_of_assumptionSigmaJ hErr hSig
  obtain ⟨_, JSup, _, hJ_pos, hgJ⟩ := trueGrad_trueJac_bdd_of_assumptionSBounded hErr hS μ
  let γBar := γ - ε.epsJ; have hγBar : 0 < γBar := sub_pos.mpr hγ_gt
  have hp := hRun.params_inRange
  let xiFive := xiFiveFormula p.omega JSup γBar
  refine ⟨kJ, xiFive, xiFiveFormula_pos hp.omega_pos hJ_pos hγBar, fun k hk ↦ ?_⟩
  let cBar := P.trueBarrierCon (zSeq k); let JBar := P.trueBarrierJac (zSeq k)
  have hprog_nn := (hRun.normal_step_true k).progress_nonneg hp.omega_pos.le
  by_cases hc0 : cBar = 0
  · have hv0 : vBarSeq k = 0 :=
      (hRun.normal_step_true k).eq_zero_of_transpose_mulVec_eq_zero
        (by change JBarᵀ.toEuclideanLin cBar = 0; rw [hc0, map_zero])
    rw [hv0, norm_zero]
    exact mul_nonneg (xiFiveFormula_pos hp.omega_pos hJ_pos hγBar).le (hv0 ▸ hprog_nn)
  · have hc_pos : 0 < ‖cBar‖ := norm_pos_iff.mpr hc0
    have hsing : γBar * ‖cBar‖ ≤ ‖JBarᵀ.toEuclideanLin cBar‖ :=
      (mul_le_mul_of_nonneg_right (hkJ k hk).2.1 (norm_nonneg _)).trans
        (minRowSingularValue_mul_norm_le_norm_transpose_apply hq JBar cBar)
    have hjt_ne : JBarᵀ.toEuclideanLin cBar ≠ 0 := by
      rw [← norm_pos_iff]; exact (mul_pos hγBar hc_pos).trans_le hsing
    have hJ_ne : JBar ≠ 0 := fun hJ0 ↦ hjt_ne (by rw [hJ0, Matrix.transpose_zero]; simp)
    have hc_prod : ((1 / 2 : ℝ) * min ((JSup ^ 2)⁻¹) p.omega * γBar ^ 2) * ‖cBar‖ ^ 2 ≤
        ‖cBar‖ * (‖cBar‖ - ‖cBar + JBar.toEuclideanLin (vBarSeq k)‖) := by
      have h1 : ((1 / 2 : ℝ) * min ((JSup ^ 2)⁻¹) p.omega) * ‖JBarᵀ.toEuclideanLin cBar‖ ^ 2 ≤
          ‖cBar‖ * (‖cBar‖ - ‖cBar + JBar.toEuclideanLin (vBarSeq k)‖) := by
        calc ((1 / 2 : ℝ) * min ((JSup ^ 2)⁻¹) p.omega) * ‖JBarᵀ.toEuclideanLin cBar‖ ^ 2
            = ((1 / 2 : ℝ) * 1 * min ((JSup ^ 2)⁻¹) p.omega) *
                ‖JBarᵀ.toEuclideanLin cBar‖ ^ 2 := by ring
          _ ≤ xiOne JBar p.omega 1 * ‖JBarᵀ.toEuclideanLin cBar‖ ^ 2 := mul_le_mul_of_nonneg_right
              (le_xiOne_of_norm_le hJ_ne (hgJ k).2 zero_le_one) (sq_nonneg _)
          _ ≤ ‖cBar‖ * (‖cBar‖ - ‖cBar + JBar.toEuclideanLin (vBarSeq k)‖) :=
              prelim_cauchy_det_one hp.omega_pos (hRun.normal_step_true k)
      have h2 : (γBar * ‖cBar‖) ^ 2 ≤ ‖JBarᵀ.toEuclideanLin cBar‖ ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hγBar.le (norm_nonneg _)) hsing 2
      have hmin_nn : 0 ≤ (1 / 2 : ℝ) * min ((JSup ^ 2)⁻¹) p.omega :=
        mul_nonneg (by positivity) (le_min (inv_nonneg.mpr (sq_nonneg _)) hp.omega_pos.le)
      calc ((1 / 2 : ℝ) * min ((JSup ^ 2)⁻¹) p.omega * γBar ^ 2) * ‖cBar‖ ^ 2
          = ((1 / 2 : ℝ) * min ((JSup ^ 2)⁻¹) p.omega) * (γBar * ‖cBar‖) ^ 2 := by ring
        _ ≤ ((1 / 2 : ℝ) * min ((JSup ^ 2)⁻¹) p.omega) * ‖JBarᵀ.toEuclideanLin cBar‖ ^ 2 :=
            mul_le_mul_of_nonneg_left h2 hmin_nn
        _ ≤ ‖cBar‖ * (‖cBar‖ - ‖cBar + JBar.toEuclideanLin (vBarSeq k)‖) := h1
    have hprog_lb : ((1 / 2 : ℝ) * min ((JSup ^ 2)⁻¹) p.omega * γBar ^ 2) * ‖cBar‖ ≤
        ‖cBar‖ - ‖cBar + JBar.toEuclideanLin (vBarSeq k)‖ :=
      le_of_mul_le_mul_left (by
        calc ‖cBar‖ * (((1 / 2 : ℝ) * min ((JSup ^ 2)⁻¹) p.omega * γBar ^ 2) * ‖cBar‖)
            = ((1 / 2 : ℝ) * min ((JSup ^ 2)⁻¹) p.omega * γBar ^ 2) * ‖cBar‖ ^ 2 := by ring
          _ ≤ ‖cBar‖ * (‖cBar‖ - ‖cBar + JBar.toEuclideanLin (vBarSeq k)‖) := hc_prod) hc_pos
    have hv_le : ‖vBarSeq k‖ ≤ p.omega * JSup * ‖cBar‖ := by
      calc ‖vBarSeq k‖ ≤ p.omega * ‖JBarᵀ.toEuclideanLin cBar‖ := (hRun.normal_step_true k).norm_le
        _ ≤ p.omega * (‖JBarᵀ‖ * ‖cBar‖) :=
            mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mulVec JBarᵀ cBar) hp.omega_pos.le
        _ = p.omega * ‖JBar‖ * ‖cBar‖ := by rw [l2_opNorm_transpose_eq, mul_assoc]
        _ ≤ p.omega * JSup * ‖cBar‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hgJ k).2 hp.omega_pos.le)
              (norm_nonneg _)
    have hc_denom : 0 < (1 / 2 : ℝ) * min ((JSup ^ 2)⁻¹) p.omega * γBar ^ 2 :=
      mul_pos (mul_pos (by positivity) (lt_min (inv_pos.mpr (sq_pos_of_pos hJ_pos)) hp.omega_pos))
        (sq_pos_of_pos hγBar)
    calc ‖vBarSeq k‖ ≤ p.omega * JSup * ‖cBar‖ := hv_le
      _ = (p.omega * JSup / ((1 / 2 : ℝ) * min ((JSup ^ 2)⁻¹) p.omega * γBar ^ 2)) *
            (((1 / 2 : ℝ) * min ((JSup ^ 2)⁻¹) p.omega * γBar ^ 2) * ‖cBar‖) := by
          rw [← mul_assoc, div_mul_cancel₀ _ hc_denom.ne']
      _ ≤ xiFive * (‖cBar‖ - ‖cBar + JBar.toEuclideanLin (vBarSeq k)‖) :=
          mul_le_mul_of_nonneg_left hprog_lb
            (div_nonneg (mul_pos hp.omega_pos hJ_pos).le hc_denom.le)

/-- `Lemma 4.18` (`body.tex:847-858`): uniform bound on the true tangential step
`‖ū_k‖ ≤ σ_W⁻¹ (g_sup + κ_W ω J_sup (c_{I,sup} + s_sup))`. -/
theorem uBar_bnd (hErr : AssumptionErr0 P O ε X (fun k ↦ primalX (zSeq k)))
    (hBnd : AssumptionBounded P O μ zSeq vSeq vBarSeq WSeq) (hS : AssumptionSBounded zSeq)
    (hRun : IsAlgoRun P O ε p μ y0 zSeq vSeq WSeq dSeq ySeq tauSeq alphaMaxSeq alphaSeq
      vBarSeq uBarSeq dBarSeq yBarSeq tauBarSeq) :
    ∃ σW gSup κW JSup cISup sSup : ℝ, 0 < σW ∧ 0 < gSup ∧ 0 < κW ∧ 0 < JSup ∧ 0 < cISup ∧
      0 < sSup ∧ ∀ k : ℕ, ‖uBarSeq k‖ ≤ uBarBoundFormula σW gSup κW p.omega JSup cISup sSup := by
  obtain ⟨σW, hσW, hnull⟩ := hBnd.posDef_null
  obtain ⟨κW, hκW, hW⟩ := hBnd.bdd_norm
  obtain ⟨cISup, hcI_pos, hcI⟩ := hErr.bdd_cBarI
  obtain ⟨sSup, hs_pos, hs⟩ := (AssumptionSBounded.def zSeq).mp hS
  obtain ⟨gSup, JSup, hg_pos, hJ_pos, hgJ⟩ := trueGrad_trueJac_bdd_of_assumptionSBounded hErr hS μ
  refine ⟨σW, gSup, κW, JSup, cISup, sSup, hσW, hg_pos, hκW, hJ_pos, hcI_pos, hs_pos, fun k ↦ ?_⟩
  by_cases hu0 : uBarSeq k = 0
  · rw [hu0, norm_zero]
    exact uBarBoundFormula_nonneg hσW.le hg_pos.le hκW.le hRun.params_inRange.omega_pos.le
      hJ_pos.le hcI_pos.le hs_pos.le
  · have hu_pos : 0 < ‖uBarSeq k‖ := norm_pos_iff.mpr hu0
    let cBar := P.trueBarrierCon (zSeq k); let JBar := P.trueBarrierJac (zSeq k)
    let gBar := P.trueBarrierGrad μ (zSeq k)
    have hu_null : JBar.toEuclideanLin (uBarSeq k) = 0 := by
      rw [hRun.u_bar_eq k]; exact (hRun.newton_step_true k).J_tangStep_eq_zero
    have hWu_eq : (WSeq k).toEuclideanLin (uBarSeq k) =
        -(gBar + (WSeq k).toEuclideanLin (vBarSeq k) +
          JBarᵀ.toEuclideanLin (yBarSeq (k + 1))) := by
      have h1 := (hRun.newton_step_true k).1
      rw [show dBarSeq k = uBarSeq k + vBarSeq k by rw [hRun.u_bar_eq k, tangStep_def]; abel,
        map_add] at h1
      refine eq_neg_of_add_eq_zero_left ?_
      calc (WSeq k).toEuclideanLin (uBarSeq k) +
              (gBar + (WSeq k).toEuclideanLin (vBarSeq k) + JBarᵀ.toEuclideanLin (yBarSeq (k + 1)))
          = ((WSeq k).toEuclideanLin (uBarSeq k) + (WSeq k).toEuclideanLin (vBarSeq k) +
              JBarᵀ.toEuclideanLin (yBarSeq (k + 1))) + gBar := by abel
        _ = -gBar + gBar := by rw [h1]
        _ = 0 := neg_add_cancel _
    have huJy : ⟪uBarSeq k, JBarᵀ.toEuclideanLin (yBarSeq (k + 1))⟫_ℝ = 0 := by
      rw [inner_eq_transpose_toEuclideanLin, Matrix.transpose_transpose, hu_null, inner_zero_left]
    have hcoer : σW * ‖uBarSeq k‖ ^ 2 ≤
        ⟪uBarSeq k, -(gBar + (WSeq k).toEuclideanLin (vBarSeq k))⟫_ℝ := by
      calc σW * ‖uBarSeq k‖ ^ 2 ≤ ⟪uBarSeq k, (WSeq k).toEuclideanLin (uBarSeq k)⟫_ℝ :=
            hnull k (uBarSeq k) (Or.inr hu_null)
        _ = ⟪uBarSeq k, -(gBar + (WSeq k).toEuclideanLin (vBarSeq k))⟫_ℝ := by
            rw [hWu_eq, inner_neg_right, inner_neg_right, inner_add_right, huJy, add_zero]
    have hv_bnd : ‖vBarSeq k‖ ≤ p.omega * JSup * (cISup + sSup) := by
      have hcBar_le : ‖cBar‖ ≤ cISup + sSup := by
        rw [show cBar = P.trueBarrierCon (zSeq k) from rfl, NlpProblem.trueBarrierCon_def]
        exact (norm_add_le _ _).trans (add_le_add (hcI _ (hErr.iter_mem k)) (hs k))
      have hJc : ‖JBarᵀ.toEuclideanLin cBar‖ ≤ JSup * (cISup + sSup) :=
        (Matrix.l2_opNorm_mulVec JBarᵀ cBar).trans <| by
          rw [l2_opNorm_transpose_eq]
          exact mul_le_mul (hgJ k).2 hcBar_le (norm_nonneg _) hJ_pos.le
      exact (hRun.normal_step_true k).norm_le.trans
        ((mul_le_mul_of_nonneg_left hJc hRun.params_inRange.omega_pos.le).trans_eq (by ring))
    have hrhs_le : ‖gBar + (WSeq k).toEuclideanLin (vBarSeq k)‖ ≤
        gSup + κW * p.omega * JSup * (cISup + sSup) :=
      (norm_add_le _ _).trans (add_le_add (hgJ k).1 ((Matrix.l2_opNorm_mulVec (WSeq k)
        (vBarSeq k)).trans ((mul_le_mul (hW k) hv_bnd (norm_nonneg _) hκW.le).trans_eq (by ring))))
    have hnorm_ineq : σW * ‖uBarSeq k‖ ^ 2 ≤
        (gSup + κW * p.omega * JSup * (cISup + sSup)) * ‖uBarSeq k‖ := by
      refine hcoer.trans ?_
      rw [inner_neg_right]
      calc -⟪uBarSeq k, gBar + (WSeq k).toEuclideanLin (vBarSeq k)⟫_ℝ
          ≤ |⟪uBarSeq k, gBar + (WSeq k).toEuclideanLin (vBarSeq k)⟫_ℝ| := neg_le_abs _
        _ ≤ ‖uBarSeq k‖ * ‖gBar + (WSeq k).toEuclideanLin (vBarSeq k)‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ (gSup + κW * p.omega * JSup * (cISup + sSup)) * ‖uBarSeq k‖ := by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_right hrhs_le hu_pos.le
    rw [sq, ← mul_assoc] at hnorm_ineq
    have hdiv := le_of_mul_le_mul_right hnorm_ineq hu_pos
    rw [uBarBoundFormula_def, ← div_eq_inv_mul, le_div_iff₀' hσW]; exact hdiv

end RunStepBounds

end StepBounds

/-! ### 2. Positive Limit `τ̄` and Step-Norm Equivalence (`Lemma 4.19`–`Corollary 4.3`) -/

section BoundedTauAndDiscrepancy

variable {n q : ℕ} {P : NlpProblem n q} {O : NoisyOracle n q} {ε : NoiseBounds} {p : AlgoParams}
  {μ : ℝ} {y0 : EuclideanSpace ℝ (Fin q)} {X : Set (EuclideanSpace ℝ (Fin n))}
  {zSeq vSeq dSeq vBarSeq uBarSeq dBarSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)}
  {WSeq : ℕ → Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ}
  {ySeq yBarSeq : ℕ → EuclideanSpace ℝ (Fin q)} {tauSeq alphaMaxSeq alphaSeq tauBarSeq : ℕ → ℝ}

/-- `Lemma 4.19` (`body.tex:862-876`): under `AssumptionErr0`,
`AssumptionBounded`, `AssumptionSBounded`, and `AssumptionSigmaJ`, the noiseless merit-parameter
sequence `{τ̄_k}` stabilizes at some positive limit `τ̄ > 0` for all `k ≥ k_{τ̄}`. -/
theorem bounded_tauBar (hErr : AssumptionErr0 P O ε X (fun k ↦ primalX (zSeq k)))
    (hBnd : AssumptionBounded P O μ zSeq vSeq vBarSeq WSeq) (hS : AssumptionSBounded zSeq)
    (hSig : AssumptionSigmaJ O ε zSeq)
    (hRun : IsAlgoRun P O ε p μ y0 zSeq vSeq WSeq dSeq ySeq tauSeq alphaMaxSeq alphaSeq
      vBarSeq uBarSeq dBarSeq yBarSeq tauBarSeq) :
    ∃ (kTau : ℕ) (tauBar : ℝ), 0 < tauBar ∧ ∀ k, kTau ≤ k → tauBarSeq k = tauBar := by
  obtain ⟨_, kJ, xiFive, hxi5_pos, hv_prog⟩ := vBar_bnd hErr hS hSig hRun
  obtain ⟨σW, gSup, κW, JSup, cISup, sSup, hσW, hg_pos, hκW_pos, _, _, _, hu_bnd⟩ :=
    uBar_bnd hErr hBnd hS hRun
  obtain ⟨gSup2, _, hg2_pos, _, hgJ2⟩ := trueGrad_trueJac_bdd_of_assumptionSBounded hErr hS μ
  obtain ⟨κW2, hκW2_pos, hW2⟩ := hBnd.bdd_norm
  obtain ⟨_, _, hnull⟩ := hBnd.posDef_null
  let uBnd := uBarBoundFormula σW gSup κW p.omega JSup cISup sSup
  let xiSix := max 1 (gSup2 + uBnd * κW2)
  have hxi6_pos : 0 < xiSix := lt_max_of_lt_left zero_lt_one
  have hp := hRun.params_inRange
  let tauTrialLB := (1 - p.sigma) / (xiSix * xiFive)
  have hLB_pos : 0 < tauTrialLB := div_pos (sub_pos.mpr hp.sigma_lt_one) (mul_pos hxi6_pos hxi5_pos)
  let tauMin := min (tauBarSeq kJ) ((1 - p.deltaTau) * tauTrialLB)
  have htauMin_pos : 0 < tauMin :=
    lt_min (hRun.tauBarSeq_pos hBnd kJ) (mul_pos (sub_pos.mpr hp.deltaTau_lt_one) hLB_pos)
  have hdenom_le : ∀ k, kJ ≤ k →
      ⟪P.trueBarrierGrad μ (zSeq k), dBarSeq k⟫_ℝ +
          (1 / 2 : ℝ) * ⟪uBarSeq k, (WSeq k).toEuclideanLin (uBarSeq k)⟫_ℝ ≤
        xiSix * xiFive * (‖P.trueBarrierCon (zSeq k)‖ -
          ‖P.trueBarrierCon (zSeq k) +
            (P.trueBarrierJac (zSeq k)).toEuclideanLin (vBarSeq k)‖) := by
    intro k hk
    let gBar := P.trueBarrierGrad μ (zSeq k); let JBar := P.trueBarrierJac (zSeq k)
    have hd_eq : dBarSeq k = uBarSeq k + vBarSeq k := by
      rw [hRun.u_bar_eq k, tangStep_def]; abel
    have hu_null : JBar.toEuclideanLin (uBarSeq k) = 0 := by
      rw [hRun.u_bar_eq k]; exact (hRun.newton_step_true k).J_tangStep_eq_zero
    have hgu_eq : ⟪gBar, uBarSeq k⟫_ℝ = -⟪uBarSeq k, (WSeq k).toEuclideanLin (uBarSeq k)⟫_ℝ -
        ⟪uBarSeq k, (WSeq k).toEuclideanLin (vBarSeq k)⟫_ℝ := by
      have h1 := (hRun.newton_step_true k).1
      rw [hd_eq, map_add] at h1
      have hW_d : (WSeq k).toEuclideanLin (uBarSeq k) =
          -(gBar + (WSeq k).toEuclideanLin (vBarSeq k) +
            JBarᵀ.toEuclideanLin (yBarSeq (k + 1))) := by
        refine eq_neg_of_add_eq_zero_left ?_
        calc (WSeq k).toEuclideanLin (uBarSeq k) +
                (gBar + (WSeq k).toEuclideanLin (vBarSeq k) +
                  JBarᵀ.toEuclideanLin (yBarSeq (k + 1)))
            = ((WSeq k).toEuclideanLin (uBarSeq k) + (WSeq k).toEuclideanLin (vBarSeq k) +
                JBarᵀ.toEuclideanLin (yBarSeq (k + 1))) + gBar := by abel
          _ = -gBar + gBar := by rw [h1]
          _ = 0 := neg_add_cancel _
      have huJy : ⟪uBarSeq k, JBarᵀ.toEuclideanLin (yBarSeq (k + 1))⟫_ℝ = 0 := by
        rw [inner_eq_transpose_toEuclideanLin, Matrix.transpose_transpose, hu_null, inner_zero_left]
      have hinner : ⟪uBarSeq k, (WSeq k).toEuclideanLin (uBarSeq k)⟫_ℝ =
          -⟪uBarSeq k, gBar⟫_ℝ - ⟪uBarSeq k, (WSeq k).toEuclideanLin (vBarSeq k)⟫_ℝ := by
        rw [hW_d, inner_neg_right, inner_add_right, inner_add_right, huJy, add_zero]; ring
      rw [real_inner_comm]; linarith only [hinner]
    have hW_u_nn : 0 ≤ ⟪uBarSeq k, (WSeq k).toEuclideanLin (uBarSeq k)⟫_ℝ :=
      (mul_nonneg (hBnd.posDef_null.choose_spec.1.le) (sq_nonneg _)).trans
        (hBnd.posDef_null.choose_spec.2 k (uBarSeq k) (Or.inr hu_null))
    have hgv : ⟪gBar, vBarSeq k⟫_ℝ ≤ gSup2 * ‖vBarSeq k‖ :=
      (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hgJ2 k).1 (norm_nonneg _)))
    have huWv : -⟪uBarSeq k, (WSeq k).toEuclideanLin (vBarSeq k)⟫_ℝ ≤
        (uBnd * κW2) * ‖vBarSeq k‖ := by
      refine (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans ?_)
      have hWv := (Matrix.l2_opNorm_mulVec (WSeq k) (vBarSeq k)).trans
        (mul_le_mul_of_nonneg_right (hW2 k) (norm_nonneg _))
      exact (mul_le_mul (hu_bnd k) hWv (norm_nonneg _)
        (uBarBoundFormula_nonneg hσW.le hg_pos.le hκW_pos.le
          hp.omega_pos.le (by positivity) (by positivity) (by positivity))).trans_eq (by ring)
    have hle1 : ⟪gBar, dBarSeq k⟫_ℝ +
          (1 / 2 : ℝ) * ⟪uBarSeq k, (WSeq k).toEuclideanLin (uBarSeq k)⟫_ℝ ≤
        (gSup2 + uBnd * κW2) * ‖vBarSeq k‖ := by
      rw [hd_eq, inner_add_right, hgu_eq]
      linarith only [hW_u_nn, hgv, huWv]
    exact hle1.trans ((mul_le_mul (le_max_right _ _) (hv_prog k hk) (norm_nonneg _)
      hxi6_pos.le).trans_eq (by ring))
  have hLB_all : ∀ k, kJ ≤ k → tauMin ≤ tauBarSeq k := by
    intro k hk; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction m with
    | zero => exact min_le_left _ _
    | succ m ih =>
        have hk_ge : kJ ≤ kJ + m + 1 := by omega
        have ih' := ih (by omega)
        rw [← add_assoc, hRun.tau_bar_step (kJ + m + 1)]
        simp only [show kJ + m + 1 ≠ 0 by omega, ↓reduceIte, show kJ + m + 1 - 1 = kJ + m by omega]
        rw [tauStep_def]; split_ifs with hle
        · exact ih'
        · refine le_min ?_ ?_
          · have hlt : tauTrialLB < tauBarSeq (kJ + m) := by
              by_contra hnot; push Not at hnot; apply hle
              rw [tauTrialVal_def]; dsimp only; split_ifs with hdn
              · exact le_top
              · rw [WithTop.coe_le_coe]
                have hden_pos := lt_of_not_ge hdn
                have hdiv : tauTrialLB ≤ (1 - p.sigma) *
                    (‖P.trueBarrierCon (zSeq (kJ + m + 1))‖ -
                      ‖P.trueBarrierCon (zSeq (kJ + m + 1)) +
                        (P.trueBarrierJac (zSeq (kJ + m + 1))).toEuclideanLin
                          (vBarSeq (kJ + m + 1))‖) /
                    (⟪P.trueBarrierGrad μ (zSeq (kJ + m + 1)), dBarSeq (kJ + m + 1)⟫_ℝ +
                      (1 / 2 : ℝ) * ⟪uBarSeq (kJ + m + 1),
                        (WSeq (kJ + m + 1)).toEuclideanLin (uBarSeq (kJ + m + 1))⟫_ℝ) := by
                  rw [le_div_iff₀ hden_pos,
                    show tauTrialLB = (1 - p.sigma) / (xiSix * xiFive) from rfl,
                    div_mul_eq_mul_div, div_le_iff₀ (mul_pos hxi6_pos hxi5_pos)]
                  exact (mul_le_mul_of_nonneg_left (hdenom_le _ hk_ge)
                    (sub_pos.mpr hp.sigma_lt_one).le).trans_eq (by ring)
                exact hnot.trans hdiv
            exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_left hlt.le
              (sub_pos.mpr hp.deltaTau_lt_one).le)
          · have hden_pos : 0 < ⟪P.trueBarrierGrad μ (zSeq (kJ + m + 1)), dBarSeq (kJ + m + 1)⟫_ℝ +
                (1 / 2 : ℝ) * ⟪uBarSeq (kJ + m + 1),
                  (WSeq (kJ + m + 1)).toEuclideanLin (uBarSeq (kJ + m + 1))⟫_ℝ := by
              by_contra hnot; push Not at hnot; apply hle
              rw [tauTrialVal_def]; dsimp only; simp only [hnot, ↓reduceIte, le_top]
            have hdiv : tauTrialLB ≤ (1 - p.sigma) * (‖P.trueBarrierCon (zSeq (kJ + m + 1))‖ -
                ‖P.trueBarrierCon (zSeq (kJ + m + 1)) +
                  (P.trueBarrierJac (zSeq (kJ + m + 1))).toEuclideanLin (vBarSeq (kJ + m + 1))‖) /
                (⟪P.trueBarrierGrad μ (zSeq (kJ + m + 1)), dBarSeq (kJ + m + 1)⟫_ℝ +
                  (1 / 2 : ℝ) * ⟪uBarSeq (kJ + m + 1),
                    (WSeq (kJ + m + 1)).toEuclideanLin (uBarSeq (kJ + m + 1))⟫_ℝ) := by
              rw [le_div_iff₀ hden_pos, show tauTrialLB = (1 - p.sigma) / (xiSix * xiFive) from rfl,
                div_mul_eq_mul_div, div_le_iff₀ (mul_pos hxi6_pos hxi5_pos)]
              exact (mul_le_mul_of_nonneg_left (hdenom_le _ hk_ge)
                (sub_pos.mpr hp.sigma_lt_one).le).trans_eq (by ring)
            exact (min_le_right _ _).trans ((mul_le_of_le_one_left hLB_pos.le
              (sub_le_self 1 hp.deltaTau_pos.le)).trans hdiv)
  have hstep_drop : ∀ k, tauBarSeq (k + 1) ≠ tauBarSeq k →
      tauBarSeq (k + 1) ≤ (1 - p.deltaTau) * tauBarSeq k := by
    intro k hne; rw [hRun.tau_bar_step (k + 1)] at hne ⊢
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel, tauStep_def] at hne ⊢
    split_ifs at hne ⊢
    · exact False.elim (hne rfl)
    · exact min_le_left _ _
  have hfin_drop : ∃ kTau : ℕ, kJ ≤ kTau ∧ ∀ k, kTau ≤ k → tauBarSeq (k + 1) = tauBarSeq k := by
    by_contra hno; push Not at hno
    have hex : ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ tauBarSeq (k + 1) ≠ tauBarSeq k := fun N ↦
      hno (max kJ N) (le_max_left _ _) |>.imp fun k ⟨hk1, hk2⟩ ↦ ⟨(le_max_right _ _).trans hk1, hk2⟩
    choose step hstep_ge hstep_ne using hex
    let idx : ℕ → ℕ := Nat.rec kJ fun _ prev ↦ step prev + 1
    have hidx : ∀ m : ℕ, kJ ≤ idx m ∧ tauBarSeq (idx m) ≤ (1 - p.deltaTau) ^ m * tauBarSeq kJ := by
      intro m; induction m with
      | zero => simp [idx]
      | succ m ih =>
          let k := step (idx m)
          have hk_ge : idx m ≤ k := hstep_ge (idx m)
          have hk_ne : tauBarSeq (k + 1) ≠ tauBarSeq k := hstep_ne (idx m)
          refine ⟨by change kJ ≤ k + 1; omega, ?_⟩
          calc tauBarSeq (idx (m + 1)) = tauBarSeq (k + 1) := rfl
            _ ≤ (1 - p.deltaTau) * tauBarSeq k := hstep_drop k hk_ne
            _ ≤ (1 - p.deltaTau) * tauBarSeq (idx m) := mul_le_mul_of_nonneg_left
                (hRun.tauBarSeq_antitone hk_ge) (sub_pos.mpr hp.deltaTau_lt_one).le
            _ ≤ (1 - p.deltaTau) * ((1 - p.deltaTau) ^ m * tauBarSeq kJ) :=
                mul_le_mul_of_nonneg_left ih.2 (sub_pos.mpr hp.deltaTau_lt_one).le
            _ = (1 - p.deltaTau) ^ (m + 1) * tauBarSeq kJ := by rw [pow_succ]; ring
    have htend : Tendsto (fun m : ℕ ↦ (1 - p.deltaTau) ^ m * tauBarSeq kJ) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_pos.mpr hp.deltaTau_lt_one).le
        (sub_lt_self 1 hp.deltaTau_pos)).mul_const (tauBarSeq kJ)
    obtain ⟨m, hm⟩ := (htend.eventually (gt_mem_nhds htauMin_pos)).exists
    linarith [hLB_all (idx m) (hidx m).1, (hidx m).2, hm]
  obtain ⟨kTau, _, hconst⟩ := hfin_drop
  refine ⟨kTau, tauBarSeq kTau, hRun.tauBarSeq_pos hBnd kTau, fun k hk ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction m with
  | zero => rfl
  | succ m ih => rw [← add_assoc, hconst (kTau + m) (by omega), ih (by omega)]

/-- `Lemma 4.20` (`body.tex:880-894`):
`∃ ξ_d > 0, ∀ k, ξ_d ‖d̄_k‖^2 ≤ Δm̄_k(d̄_k, τ̄_k)`. -/
theorem dBar_sq_le_delta_m (hErr : AssumptionErr0 P O ε X (fun k ↦ primalX (zSeq k)))
    (hBnd : AssumptionBounded P O μ zSeq vSeq vBarSeq WSeq) (hS : AssumptionSBounded zSeq)
    (hSig : AssumptionSigmaJ O ε zSeq)
    (hRun : IsAlgoRun P O ε p μ y0 zSeq vSeq WSeq dSeq ySeq tauSeq alphaMaxSeq alphaSeq
      vBarSeq uBarSeq dBarSeq yBarSeq tauBarSeq) :
    ∃ xiD : ℝ, 0 < xiD ∧ ∀ k : ℕ, xiD * ‖dBarSeq k‖ ^ 2 ≤
      modelRed (P.trueBarrierGrad μ (zSeq k)) (P.trueBarrierCon (zSeq k))
        (P.trueBarrierJac (zSeq k)) (dBarSeq k) (tauBarSeq k) := by
  obtain ⟨xiThree, xiFour, h3, h4, hdm1⟩ := delta_m_1 hErr hBnd hS hRun
  obtain ⟨kTau, tauBar, htau_pos, htau_eq⟩ := bounded_tauBar hErr hBnd hS hSig hRun
  let xiD := xiThree * xiFour⁻¹ * min tauBar 1
  refine ⟨xiD, mul_pos (mul_pos h3 (inv_pos.mpr h4)) (lt_min htau_pos zero_lt_one), fun k ↦ ?_⟩
  have htau_le : tauBar ≤ tauBarSeq k := by
    rw [← htau_eq (max k kTau) (le_max_right k kTau)]
    exact hRun.tauBarSeq_antitone (le_max_left k kTau)
  have hm := hdm1 k
  have hm1 : min tauBar 1 * (‖uBarSeq k‖ ^ 2 +
        ‖(P.trueBarrierJac (zSeq k))ᵀ.toEuclideanLin (P.trueBarrierCon (zSeq k))‖ ^ 2) ≤
      tauBarSeq k * ‖uBarSeq k‖ ^ 2 +
        ‖(P.trueBarrierJac (zSeq k))ᵀ.toEuclideanLin (P.trueBarrierCon (zSeq k))‖ ^ 2 := by
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans htau_le) (sq_nonneg _))
      (mul_le_of_le_one_left (sq_nonneg _) (min_le_right _ _))
  have hm2 : xiD * ‖dBarSeq k‖ ^ 2 ≤ xiThree * min tauBar 1 * (‖uBarSeq k‖ ^ 2 +
      ‖(P.trueBarrierJac (zSeq k))ᵀ.toEuclideanLin (P.trueBarrierCon (zSeq k))‖ ^ 2) := by
    have hmin_nn : 0 ≤ xiThree * min tauBar 1 := mul_nonneg h3.le (lt_min htau_pos zero_lt_one).le
    calc xiD * ‖dBarSeq k‖ ^ 2
        = (xiThree * min tauBar 1) * (xiFour⁻¹ * ‖dBarSeq k‖ ^ 2) := by dsimp only [xiD]; ring
      _ ≤ (xiThree * min tauBar 1) * (‖uBarSeq k‖ ^ 2 +
            ‖(P.trueBarrierJac (zSeq k))ᵀ.toEuclideanLin (P.trueBarrierCon (zSeq k))‖ ^ 2) :=
          mul_le_mul_of_nonneg_left ((inv_mul_le_iff₀ h4).mpr hm.2) hmin_nn
  rw [mul_assoc xiThree] at hm2
  exact hm2.trans ((mul_le_mul_of_nonneg_left hm1 h3.le).trans hm.1)

/-- Explicit constant `e_1^{m,1}` in `Corollary 4.3`
(`(44)`). -/
def emOneOneFormula (tau0 epsG epsJ epsD epsC : ℝ) : ℝ :=
  (tau0 * epsG + epsJ) * epsD + 2 * epsC

/-- Explicit constant `e_2^{m,1}` in `Corollary 4.3`
(`(44)`). -/
def emOneTwoFormula (tau0 epsG epsJ : ℝ) : ℝ := tau0 * epsG + epsJ

/-- Explicit constant `c_1^{m,2}` in `Corollary 4.3`
(`(44)`). -/
def emTwoOneFormula (tau0 gSup JSup epsD : ℝ) : ℝ := (tau0 * gSup + JSup) * epsD

/-- Explicit coefficient `c_2^{m,2}` in `Corollary 4.3`
(`(44)`), repaired per Formalization Note 8 to accept symmetric `max τ_0 τ̄_0` (or
`τ_{-1}`). -/
def emTwoTwoFormula (tauBound gSup : ℝ) : ℝ := tauBound * gSup

theorem emOneOneFormula_def (tau0 epsG epsJ epsD epsC : ℝ) :
    emOneOneFormula tau0 epsG epsJ epsD epsC = (tau0 * epsG + epsJ) * epsD + 2 * epsC := by rfl
theorem emOneTwoFormula_def (tau0 epsG epsJ : ℝ) :
    emOneTwoFormula tau0 epsG epsJ = tau0 * epsG + epsJ := by rfl
theorem emTwoOneFormula_def (tau0 gSup JSup epsD : ℝ) :
    emTwoOneFormula tau0 gSup JSup epsD = (tau0 * gSup + JSup) * epsD := by rfl
theorem emTwoTwoFormula_def (tauBound gSup : ℝ) :
    emTwoTwoFormula tauBound gSup = tauBound * gSup := by rfl

/-- Repaired `Corollary 4.3` (`body.tex:898-914`, Formalization Note 8) for any tail bound
`∀ k ≥ k_J, ‖d̄_k - d_k‖ ≤ ε_d`. -/
theorem cor_m1_m2_bound_of_epsD (hErr : AssumptionErr0 P O ε X (fun k ↦ primalX (zSeq k)))
    (hRun : IsAlgoRun P O ε p μ y0 zSeq vSeq WSeq dSeq ySeq tauSeq alphaMaxSeq alphaSeq
      vBarSeq uBarSeq dBarSeq yBarSeq tauBarSeq)
    {gSup JSup epsD : ℝ} {kJ k : ℕ} (hk : kJ ≤ k)
    (hd : ∀ j, kJ ≤ j → ‖dBarSeq j - dSeq j‖ ≤ epsD)
    (hg : ‖P.trueBarrierGrad μ (zSeq k)‖ ≤ gSup)
    (hJ : ‖P.trueBarrierJac (zSeq k)‖ ≤ JSup) :
    calEkmOne ε epsD dBarSeq tauSeq tauBarSeq k ≤
        emOneOneFormula (tauSeq 0) ε.epsG ε.epsJ epsD ε.epsC +
          emOneTwoFormula (tauSeq 0) ε.epsG ε.epsJ * ‖dBarSeq k‖ ∧
      calEkmTwo P μ epsD zSeq dBarSeq tauSeq tauBarSeq k ≤
        emTwoOneFormula (tauSeq 0) gSup JSup epsD +
          emTwoTwoFormula (max (tauSeq 0) (tauBarSeq 0)) gSup * ‖dBarSeq k‖ := by
  have hepsD_nn : 0 ≤ epsD := (norm_nonneg _).trans (hd k hk)
  have htau_le : tauBarSeq k + epsktau tauSeq tauBarSeq k ≤ tauSeq 0 := by
    rw [epsktau_def, show tauBarSeq k + (tauSeq k - tauBarSeq k) = tauSeq k by ring]
    exact hRun.tauSeq_le_tau0 k
  have habs_tau : |epsktau tauSeq tauBarSeq k| ≤ max (tauSeq 0) (tauBarSeq 0) := by
    rw [epsktau_def, abs_le]
    have h1 := hRun.tauSeq_nonneg k; have h2 := hRun.tauSeq_le_tau0 k
    have h3 := hRun.tauBarSeq_nonneg k; have h4 := hRun.tauBarSeq_le_tau0 k
    constructor <;> linarith only [h1, h2, h3, h4, le_max_left (tauSeq 0) (tauBarSeq 0),
      le_max_right (tauSeq 0) (tauBarSeq 0)]
  refine ⟨?_, ?_⟩
  · rw [calEkmOne_def, emOneOneFormula_def, emOneTwoFormula_def]
    have h1 : (tauBarSeq k + epsktau tauSeq tauBarSeq k) * ε.epsG * epsD ≤
        tauSeq 0 * ε.epsG * epsD :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right htau_le hErr.pos_noise.2.1.le) hepsD_nn
    have h2 : ((tauBarSeq k + epsktau tauSeq tauBarSeq k) * ε.epsG + ε.epsJ) * ‖dBarSeq k‖ ≤
        (tauSeq 0 * ε.epsG + ε.epsJ) * ‖dBarSeq k‖ :=
      mul_le_mul_of_nonneg_right
        (add_le_add (mul_le_mul_of_nonneg_right htau_le hErr.pos_noise.2.1.le) le_rfl)
        (norm_nonneg _)
    linarith only [h1, h2]
  · rw [calEkmTwo_def, emTwoOneFormula_def, emTwoTwoFormula_def]
    have h1 : (tauBarSeq k + epsktau tauSeq tauBarSeq k) * ‖P.trueBarrierGrad μ (zSeq k)‖ * epsD ≤
        tauSeq 0 * gSup * epsD :=
      mul_le_mul_of_nonneg_right (mul_le_mul htau_le hg (norm_nonneg _)
        (hRun.tauSeq_nonneg 0)) hepsD_nn
    have h2 : |epsktau tauSeq tauBarSeq k| * ‖P.trueBarrierGrad μ (zSeq k)‖ * ‖dBarSeq k‖ ≤
        max (tauSeq 0) (tauBarSeq 0) * gSup * ‖dBarSeq k‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul habs_tau hg (norm_nonneg _)
        (le_max_of_le_left (hRun.tauSeq_nonneg 0))) (norm_nonneg _)
    have h3 : ‖P.trueBarrierJac (zSeq k)‖ * epsD ≤ JSup * epsD :=
      mul_le_mul_of_nonneg_right hJ hepsD_nn
    linarith only [h1, h2, h3]

/-- Existential tail form of repaired `Corollary 4.3` (`body.tex:898-914`,
Formalization Note 8) with `0 < epsD` from `exists_pos_ub_epskd` and
`max (tauSeq 0) (tauBarSeq 0)`. -/
theorem cor_m1_m2_bound (hErr : AssumptionErr0 P O ε X (fun k ↦ primalX (zSeq k)))
    (hBnd : AssumptionBounded P O μ zSeq vSeq vBarSeq WSeq) (hS : AssumptionSBounded zSeq)
    (hSig : AssumptionSigmaJ O ε zSeq)
    (hRun : IsAlgoRun P O ε p μ y0 zSeq vSeq WSeq dSeq ySeq tauSeq alphaMaxSeq alphaSeq
      vBarSeq uBarSeq dBarSeq yBarSeq tauBarSeq) :
    ∃ (kJ : ℕ) (epsD gSup JSup : ℝ), 0 < epsD ∧ 0 < gSup ∧ 0 < JSup ∧ ∀ k, kJ ≤ k →
      ‖dBarSeq k - dSeq k‖ ≤ epsD ∧
      calEkmOne ε epsD dBarSeq tauSeq tauBarSeq k ≤
        emOneOneFormula (tauSeq 0) ε.epsG ε.epsJ epsD ε.epsC +
          emOneTwoFormula (tauSeq 0) ε.epsG ε.epsJ * ‖dBarSeq k‖ ∧
      calEkmTwo P μ epsD zSeq dBarSeq tauSeq tauBarSeq k ≤
        emTwoOneFormula (tauSeq 0) gSup JSup epsD +
          emTwoTwoFormula (max (tauSeq 0) (tauBarSeq 0)) gSup * ‖dBarSeq k‖ := by
  obtain ⟨kJ, epsD, hepsD, hd⟩ := exists_pos_ub_epskd hErr hBnd hS hSig hRun
  obtain ⟨gSup, JSup, hg_pos, hJ_pos, hgJ⟩ := trueGrad_trueJac_bdd_of_assumptionSBounded hErr hS μ
  refine ⟨kJ, epsD, gSup, JSup, hepsD, hg_pos, hJ_pos, fun k hk ↦ ?_⟩
  have hc := cor_m1_m2_bound_of_epsD hErr hRun hk hd (hgJ k).1 (hgJ k).2
  exact ⟨hd k hk, hc.1, hc.2⟩

/-- Variant of `cor_m1_m2_bound` bounding `max (tauSeq 0) (tauBarSeq 0)` above by `p.tauNegOne`. -/
theorem cor_m1_m2_bound_tauNegOne (hErr : AssumptionErr0 P O ε X (fun k ↦ primalX (zSeq k)))
    (hBnd : AssumptionBounded P O μ zSeq vSeq vBarSeq WSeq) (hS : AssumptionSBounded zSeq)
    (hSig : AssumptionSigmaJ O ε zSeq)
    (hRun : IsAlgoRun P O ε p μ y0 zSeq vSeq WSeq dSeq ySeq tauSeq alphaMaxSeq alphaSeq
      vBarSeq uBarSeq dBarSeq yBarSeq tauBarSeq) :
    ∃ (kJ : ℕ) (epsD gSup JSup : ℝ), 0 < epsD ∧ 0 < gSup ∧ 0 < JSup ∧ ∀ k, kJ ≤ k →
      ‖dBarSeq k - dSeq k‖ ≤ epsD ∧
      calEkmOne ε epsD dBarSeq tauSeq tauBarSeq k ≤
        emOneOneFormula (tauSeq 0) ε.epsG ε.epsJ epsD ε.epsC +
          emOneTwoFormula (tauSeq 0) ε.epsG ε.epsJ * ‖dBarSeq k‖ ∧
      calEkmTwo P μ epsD zSeq dBarSeq tauSeq tauBarSeq k ≤
        emTwoOneFormula (tauSeq 0) gSup JSup epsD +
          emTwoTwoFormula p.tauNegOne gSup * ‖dBarSeq k‖ := by
  obtain ⟨kJ, epsD, gSup, JSup, hepsD, hg_pos, hJ_pos, hc⟩ :=
    cor_m1_m2_bound hErr hBnd hS hSig hRun
  refine ⟨kJ, epsD, gSup, JSup, hepsD, hg_pos, hJ_pos, fun k hk ↦ ?_⟩
  obtain ⟨hd, h1, h2⟩ := hc k hk
  refine ⟨hd, h1, h2.trans ?_⟩
  rw [emTwoTwoFormula_def, emTwoTwoFormula_def]
  have hle : max (tauSeq 0) (tauBarSeq 0) ≤ p.tauNegOne :=
    max_le (hRun.tauSeq_le_tauNegOne 0) (hRun.tauBarSeq_le_tauNegOne 0)
  gcongr

end BoundedTauAndDiscrepancy

end

end Papers.arxiv_2502_11302
