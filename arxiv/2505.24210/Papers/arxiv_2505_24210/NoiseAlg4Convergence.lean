module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Tan, Weizhen Wang, Andrea L.
   Bertozzi, Ernest K. Ryu, "STORK: Faster Diffusion And Flow Matching Sampling By Resolving
   Both Stiffness And Structure-Dependence", arXiv:2505.24210 (v2),
   https://arxiv.org/abs/2505.24210. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_24210.ModelsAndStiffness
public import Papers.arxiv_2505_24210.ROCK4AndErrata
public import Papers.arxiv_2505_24210.NoiseConvergenceAndWitnesses
public import Papers.arxiv_2505_24210.NoiseAlg4

import Papers.arxiv_2505_24210.ConvergenceTheorem
import Papers.arxiv_2505_24210.AlgorithmsAndTaylor
import Papers.arxiv_2505_24210.NoiseAlg4Stability
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Global Convergence and 2D Non-Vacuity for Noise-DM STORK-4

Global `O(h^4)` exact and `O(h^2)` noise-DM STORK-4 convergence (`thm:STORK_convergence`,
Section 3.2 and Appendix F `app:proof` of `iclr2026_conference.tex`) for `storkNoise4Alg4Rollout`
(formalizing `v1` `alg:STORK_noise_main`), specialized to `rock4Tableau5`, together with a 2D
non-autonomous nonlinear joint non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `Papers.«arxiv-2505.24210».stork4_alg4_noise_dm_convergence`:
  order-`4` exact and order-`2` noise-DM convergence on quasi-uniform backward meshes.
* `Papers.«arxiv-2505.24210».stork4_rock4Tableau5_alg4_noise_dm_convergence`:
  concrete `rock4Tableau5` specialization.
* `Papers.«arxiv-2505.24210».stork_alg4_noise_dm_nonvacuous_example`:
  2D nonlinear non-autonomous joint non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence (`arXiv:2505.24210v2`, `iclr2026_conference.tex`)

* Section 3.2 (`thm:STORK_convergence`), Appendix E (`app:alg`), and Appendix F (`app:proof`),
  with `storkNoise4Alg4Rollout` formalizing the `v1` `alg:STORK_noise_main` pseudocode.
-/

public section

namespace Papers.arxiv_2505_24210

open NumericalAnalysis
open scoped NNReal

/-! ### Step-by-Step Error Bounds for Algorithm 4 Start-Up and Main Phases -/

private lemma alg4_startup_dm_combine {s : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {T : ButcherTableau s} (hExp : T.IsExplicit) (hnc : T.IsNodeConsistent)
    {f g σ : ℝ → ℝ} {ε : E → ℝ → E} {v : ℝ → E → E} {x : ℝ → E} {K Kε : ℝ≥0}
    (hv_def : v = fun t y ↦ dmDrift f g σ ε y t)
    (hv_lip : LipschitzWith K (Function.uncurry v))
    (hε_lip : LipschitzWith Kε (Function.uncurry fun t x ↦ ε x t))
    (haug : LipschitzWith (max K 1) (augmentField v))
    (hx : ∀ t : ℝ, HasDerivAt x (v t (x t)) t)
    {a b R Cloc Bf Bσ Cst M₃g Λst Λrk Camp Ar2 Br2 C_prev C_err t1 t0 h hstep_i : ℝ}
    {yi y1 : E} {epsApprox : Fin s → E}
    (hCloc : 0 ≤ Cloc) (hBf : 0 ≤ Bf) (hBσ : 0 ≤ Bσ) (hCst : 0 ≤ Cst)
    (hM₃g_nn : 0 ≤ M₃g) (hC_prev : 0 ≤ C_prev) (hC_err : 0 ≤ C_err)
    (hAr2 : 0 ≤ Ar2) (hBr2 : 0 ≤ Br2) (hΛst_nn : 0 ≤ Λst) (hΛrk : 0 ≤ Λrk) (hCamp : 0 ≤ Camp)
    (hΛst_eq : Λst = (1 + 1 * T.rowSumNorm * (K : ℝ)) ^ s)
    (hΛrk_eq : Λrk = T.weightNorm * (K : ℝ) * Λst)
    (hCamp_eq : Camp = T.weightNorm * Bσ * (1 + 1 * T.rowSumNorm * Bf) ^ s)
    (ht1 : t1 ∈ Set.Icc a b) (htm : ∀ q : Fin s, t1 + (-hstep_i) * T.nodes q ∈ Set.Icc a b)
    (hh1 : h ≤ 1)
    (hh_i_pos : 0 < hstep_i) (hh_i_le : hstep_i ≤ h) (hh_i_1 : |-hstep_i| ≤ 1)
    (hx1_R : x t1 ∈ Metric.closedBall (0 : E) R) (ht1_R : t1 ∈ Metric.closedBall (0 : ℝ) R)
    (ht0_eq : t0 = t1 - hstep_i)
    (he1 : ‖y1 - x t1‖ ≤ C_prev * h ^ 2) (he1' : ‖y1 - x t1‖ ≤ C_err * h ^ 2)
    (hf_bd : ∀ t ∈ Set.Icc a b, |f t| ≤ Bf)
    (hgσ_bd : ∀ t ∈ Set.Icc a b, |g t ^ 2 / (2 * σ t)| ≤ Bσ)
    (hstage : ∀ t₀ ∈ Set.Icc a b, ∀ hs : ℝ, |hs| ≤ 1 →
      (∀ j : Fin s, t₀ + hs * T.nodes j ∈ Set.Icc a b) → ∀ j : Fin s,
      ‖T.explicitStagesNonauto v t₀ hs (x t₀) j - x (t₀ + hs * T.nodes j)‖ ≤ Cst * |hs| ^ 2)
    (hloc : ∀ y ∈ Metric.closedBall (0 : E) R, ∀ t ∈ Metric.closedBall (0 : ℝ) R, ∀ hs : ℝ,
      |hs| ≤ 1 → ‖T.explicitStepNonauto v t hs y -
        (TauCeti.flowOfLipschitz (augmentField v) haug hs (y, t)).1‖ ≤ Cloc * |hs| ^ 3)
    (htv : ∀ q : Fin s, ‖epsApprox q - ε (x (t1 + (-hstep_i) * T.nodes q))
        (t1 + (-hstep_i) * T.nodes q)‖ ≤
      Ar2 * ((Kε : ℝ) * (C_err * h ^ 2)) + Br2 * M₃g * h ^ 3)
    (hyi : yi = ButcherTableau.dmNoiseStepNonauto T f g σ ε epsApprox t1 (-hstep_i) y1) :
    ‖yi - x t0‖ ≤
      ((1 + Λrk) * C_prev +
        Camp * ((Ar2 + Λst) * (Kε : ℝ) * C_err + Br2 * M₃g + (Kε : ℝ) * Cst) + Cloc) * h ^ 2 := by
  let δ : ℝ := (Ar2 + Λst) * (Kε : ℝ) * C_err * h ^ 2 + (Br2 * M₃g + (Kε : ℝ) * Cst) * h ^ 2
  have hδ : 0 ≤ δ :=
    add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (add_nonneg hAr2 hΛst_nn) Kε.coe_nonneg)
      hC_err) (sq_nonneg h))
      (mul_nonneg (add_nonneg (mul_nonneg hBr2 hM₃g_nn) (mul_nonneg Kε.coe_nonneg hCst))
        (sq_nonneg h))
  have hh3_le2 : h ^ 3 ≤ h ^ 2 := by
    rw [pow_succ]; exact (mul_le_mul_of_nonneg_left hh1 (sq_nonneg h)).trans_eq (mul_one _)
  have hcmb := alg4_dm_step_combine_le hExp hnc hv_def hv_lip haug hx hCloc hBf hBσ hδ hloc
    hx1_R ht1_R hh_i_pos hh_i_le hh_i_1 ht0_eq he1 (fun q ↦ hf_bd _ (htm q))
    (fun q ↦ hgσ_bd _ (htm q)) (fun q _ ↦ by
      have hbr : Br2 * M₃g * h ^ 3 ≤ Br2 * M₃g * h ^ 2 :=
        mul_le_mul_of_nonneg_left hh3_le2 (mul_nonneg hBr2 hM₃g_nn)
      have htv' : ‖epsApprox q - ε (x (t1 + (-hstep_i) * T.nodes q))
          (t1 + (-hstep_i) * T.nodes q)‖ ≤
          Ar2 * (Kε : ℝ) * (C_err * h ^ 2) + Br2 * M₃g * h ^ 2 := by
        linarith [htv q]
      have hst := alg4_stage_eps_err_le hv_lip hε_lip hCst hstage ht1 htm hh_i_pos hh_i_le hh_i_1
        he1' q htv'
      exact hst.trans_eq (by dsimp only [δ]; rw [hΛst_eq]; ring)) hyi
  have hbd1 : (1 + h * Λrk) * (C_prev * h ^ 2) ≤ (1 + Λrk) * C_prev * h ^ 2 := by
    have hle : h * Λrk ≤ Λrk := (mul_le_mul_of_nonneg_right hh1 hΛrk).trans_eq (one_mul _)
    have h1 : 1 + h * Λrk ≤ 1 + Λrk := add_le_add le_rfl hle
    have h2 : 0 ≤ C_prev * h ^ 2 := mul_nonneg hC_prev (sq_nonneg h)
    exact (mul_le_mul_of_nonneg_right h1 h2).trans_eq (by ring)
  have hbd2 : h * Camp * δ ≤ Camp * ((Ar2 + Λst) * (Kε : ℝ) * C_err + Br2 * M₃g +
      (Kε : ℝ) * Cst) * h ^ 2 := by
    have hle : h * Camp * δ ≤ 1 * Camp * δ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh1 hCamp) hδ
    exact hle.trans_eq (by dsimp only [δ]; ring)
  have hcl_le : Cloc * h ^ 3 ≤ Cloc * h ^ 2 := mul_le_mul_of_nonneg_left hh3_le2 hCloc
  rw [← hΛst_eq, ← hΛrk_eq, ← hCamp_eq] at hcmb
  linarith

private lemma alg4_startup_step1_le {s : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {T : ButcherTableau s} (hExp : T.IsExplicit) (hnc : T.IsNodeConsistent)
    (hnodes : ∀ j : Fin s, T.nodes j ∈ Set.Icc (0 : ℝ) 1)
    {f g σ : ℝ → ℝ} {ε : E → ℝ → E} {v : ℝ → E → E} {x : ℝ → E} {K Kε : ℝ≥0}
    (hv_def : v = fun t y ↦ dmDrift f g σ ε y t)
    (hv_lip : LipschitzWith K (Function.uncurry v))
    (hε_lip : LipschitzWith Kε (Function.uncurry fun t x ↦ ε x t))
    (haug : LipschitzWith (max K 1) (augmentField v))
    (hx : ∀ t : ℝ, HasDerivAt x (v t (x t)) t)
    (hx_cd2 : ContDiff ℝ 2 x) (hx_cd3 : ContDiff ℝ 3 x)
    (hgeps_cd3 : ContDiff ℝ 3 (fun t ↦ ε (x t) t))
    {a b r R Cloc Bf Bσ Cst M₂ M₃ M₃g Λst Λrk Camp Ar2 Br2 c₁ C1 : ℝ}
    (hr : 0 < r) (hCloc : 0 ≤ Cloc) (hBf : 0 ≤ Bf) (hBσ : 0 ≤ Bσ) (hCst : 0 ≤ Cst)
    (hM₃g_nn : 0 ≤ M₃g) (hc₁ : 0 ≤ c₁) (hAr2 : 0 ≤ Ar2) (hBr2 : 0 ≤ Br2)
    (hΛst_nn : 0 ≤ Λst) (hΛrk : 0 ≤ Λrk) (hCamp : 0 ≤ Camp)
    (hΛst_eq : Λst = (1 + 1 * T.rowSumNorm * (K : ℝ)) ^ s)
    (hΛrk_eq : Λrk = T.weightNorm * (K : ℝ) * Λst)
    (hCamp_eq : Camp = T.weightNorm * Bσ * (1 + 1 * T.rowSumNorm * Bf) ^ s)
    (hAr2_eq : Ar2 = 1 + 6 / (r / 2) + 2 / (r / 2) ^ 2)
    (hBr2_eq : Br2 = 5 / 2 + 12 / (r / 2))
    (hc₁_eq : c₁ = (1 + (3 / 4 : ℝ) * (K : ℝ)) * (M₂ / 4) + M₃ / 8)
    (hC1_eq : C1 = Camp * ((Ar2 + Λst) * (Kε : ℝ) * c₁ + Br2 * M₃g + (Kε : ℝ) * Cst) + Cloc)
    (hM₂ : ∀ t ∈ Set.Icc a b, ‖iteratedDerivWithin 2 x (Set.Icc a b) t‖ ≤ M₂)
    (hM₃ : ∀ t ∈ Set.Icc a b, ‖iteratedDerivWithin 3 x (Set.Icc a b) t‖ ≤ M₃)
    (hM₃g : ∀ t ∈ Set.Icc a b, ‖iteratedDerivWithin 3 (fun t ↦ ε (x t) t) (Set.Icc a b) t‖ ≤ M₃g)
    (hstage : ∀ t₀ ∈ Set.Icc a b, ∀ hs : ℝ, |hs| ≤ 1 →
      (∀ j : Fin s, t₀ + hs * T.nodes j ∈ Set.Icc a b) → ∀ j : Fin s,
      ‖T.explicitStagesNonauto v t₀ hs (x t₀) j - x (t₀ + hs * T.nodes j)‖ ≤ Cst * |hs| ^ 2)
    (hf_bd : ∀ t ∈ Set.Icc a b, |f t| ≤ Bf)
    (hgσ_bd : ∀ t ∈ Set.Icc a b, |g t ^ 2 / (2 * σ t)| ≤ Bσ)
    (hloc : ∀ y ∈ Metric.closedBall (0 : E) R, ∀ t ∈ Metric.closedBall (0 : ℝ) R, ∀ hs : ℝ,
      |hs| ≤ 1 → ‖T.explicitStepNonauto v t hs y -
        (TauCeti.flowOfLipschitz (augmentField v) haug hs (y, t)).1‖ ≤ Cloc * |hs| ^ 3)
    {M : ℕ} {grid : ℕ → ℝ} {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (ha : a ≤ grid 0) (hb : grid M ≤ b)
    (hgrid : ∀ i < M, r * h ≤ grid (i + 1) - grid i ∧ grid (i + 1) - grid i ≤ h)
    (hgi_R : ∀ {k : ℕ}, k ≤ M → grid k ∈ Metric.closedBall (0 : ℝ) R)
    (hxi_R : ∀ {k : ℕ}, k ≤ M → x (grid k) ∈ Metric.closedBall (0 : E) R)
    (hM1 : 1 ≤ M) :
    ‖storkNoise4Alg4Rollout T f g σ ε grid M (x (grid M)) (M - 1) - x (grid (M - 1))‖ ≤
      C1 * h ^ 2 := by
  have hΔ_pos : ∀ k < M, 0 < grid (k + 1) - grid k := fun k hk ↦
    lt_of_lt_of_le (mul_pos hr hh) (hgrid k hk).1
  have hgi1 := grid_mem_Icc_alg4 ha hb hΔ_pos (le_rfl : M ≤ M)
  have hgi0 := grid_mem_Icc_alg4 ha hb hΔ_pos (by omega : M - 1 ≤ M)
  let hM := grid M - grid (M - 1)
  let tHalf := grid M - (1 / 2 : ℝ) * hM
  have hhM_pos : 0 < hM := by
    simpa [hM, show M - 1 + 1 = M by omega] using hΔ_pos (M - 1) (by omega)
  have hhM_lo : r * h ≤ hM := by
    simpa [hM, show M - 1 + 1 = M by omega] using (hgrid (M - 1) (by omega)).1
  have hhM_le : hM ≤ h := by
    simpa [hM, show M - 1 + 1 = M by omega] using (hgrid (M - 1) (by omega)).2
  have hhM_1 : |-hM| ≤ 1 := by rw [abs_neg, abs_of_pos hhM_pos]; exact hhM_le.trans hh1
  have htm : ∀ q : Fin s, grid M + (-hM) * T.nodes q ∈ Set.Icc a b := fun q ↦ by
    have hnd := hnodes q
    have h1 : grid (M - 1) = grid M - hM := by dsimp [hM]; ring
    have hle : hM * T.nodes q ≤ hM := mul_le_of_le_one_right hhM_pos.le hnd.2
    have hge : 0 ≤ hM * T.nodes q := mul_nonneg hhM_pos.le hnd.1
    exact ⟨by linarith [hgi0.1], by linarith [hgi1.2]⟩
  have hv_eq : (fun t x ↦ dmRhs f g σ (ε x t) x t) = v :=
    funext fun t ↦ funext fun y ↦ by rw [hv_def]; exact (dmDrift_eq_dmRhs f g σ ε y t).symm
  let xHalf := startUpHalfStep v (grid M) hM (x (grid M))
  let xTilde := startUpStep1 v (grid M) hM (x (grid M))
  have hxHalf_bd : ‖xHalf - x tHalf‖ ≤ c₁ * h ^ 2 := by
    have hh0 := norm_startUpHalfStep_sub_sol_le hhM_pos hhM_le (by dsimp [hM]; linarith [hgi0.1])
      hgi1.2 hx_cd2.contDiffOn (fun t _ ↦ (hx t).hasDerivWithinAt) hM₂
    have hm2_le : M₂ / 4 ≤ c₁ := by
      rw [hc₁_eq]
      have hm2_nn : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ (grid M) hgi1)
      have hm3_nn : 0 ≤ M₃ := (norm_nonneg _).trans (hM₃ (grid M) hgi1)
      have h0 : 0 ≤ (3 / 4 : ℝ) * (K : ℝ) * (M₂ / 4) + M₃ / 8 := by positivity
      linarith
    exact hh0.trans (mul_le_mul_of_nonneg_right hm2_le (sq_nonneg h))
  have hxTilde_bd : ‖xTilde - x (grid (M - 1))‖ ≤ c₁ * h ^ 2 := by
    have ht1 := norm_startUpStep1_sub_sol_le hh hh1 hhM_pos hhM_le
      (by dsimp [hM]; linarith [hgi0.1]) hgi1.2 K.coe_nonneg
      (fun t _ u₁ u₂ ↦ lip_fst_alg4 hv_lip t u₁ u₂) hx_cd3.contDiffOn
      (fun t _ ↦ (hx t).hasDerivWithinAt) hM₂ hM₃
    rw [← hc₁_eq] at ht1
    simpa [xTilde, hM, sub_sub_cancel] using ht1
  let e0 := ε (x (grid M)) (grid M)
  let e1 := ε xHalf tHalf
  let e2 := ε xTilde (grid (M - 1))
  let epsApprox : Fin s → E := fun q ↦
    taylorVelocity2 e0 (ddDeriv1 (grid M) tHalf (grid (M - 1)) e0 e1 e2)
      (ddDeriv2 (grid M) tHalf (grid (M - 1)) e0 e1 e2) ((-hM) * T.nodes q)
  have hyM1 : storkNoise4Alg4Rollout T f g σ ε grid M (x (grid M)) (M - 1) =
      ButcherTableau.dmNoiseStepNonauto T f g σ ε epsApprox (grid M) (-hM) (x (grid M)) := by
    have hst := storkNoise4Alg4Rollout_step_one T f g σ ε grid (M := M) (i := M - 1)
      (by omega) (x (grid M))
    have hdiff : grid (M - 1) - grid M = -hM := by dsimp [hM]; ring
    rw [hst]
    dsimp only
    rw [hv_eq, hdiff]
  have hcmb := alg4_startup_dm_combine hExp hnc hv_def hv_lip hε_lip haug hx hCloc hBf
    hBσ hCst hM₃g_nn le_rfl hc₁ hAr2 hBr2 hΛst_nn hΛrk hCamp hΛst_eq hΛrk_eq hCamp_eq hgi1 htm
    hh1 hhM_pos hhM_le hhM_1 (hxi_R le_rfl) (hgi_R le_rfl) (t0 := grid (M - 1))
    (by dsimp [hM]; ring) (by simp : ‖x (grid M) - x (grid M)‖ ≤ 0 * h ^ 2)
    (by simp only [sub_self, norm_zero]; exact mul_nonneg hc₁ (sq_nonneg h))
    hf_bd hgσ_bd hstage hloc (fun q ↦ by
      have hdt_abs : |-hM * T.nodes q| ≤ h := by
        rw [abs_mul, abs_neg, abs_of_pos hhM_pos]
        exact (mul_le_mul hhM_le (abs_le.mpr ⟨(neg_nonpos.mpr zero_le_one).trans (hnodes q).1,
          (hnodes q).2⟩) (abs_nonneg _) hh.le).trans_eq (mul_one h)
      have hg0 : ‖e0 - ε (x (grid M)) (grid M)‖ ≤ (Kε : ℝ) * (c₁ * h ^ 2) := by
        simp only [e0, sub_self, norm_zero]
        exact mul_nonneg Kε.coe_nonneg (mul_nonneg hc₁ (sq_nonneg h))
      have hg1 : ‖e1 - ε (x tHalf) tHalf‖ ≤ (Kε : ℝ) * (c₁ * h ^ 2) :=
        (lip_fst_alg4 hε_lip tHalf xHalf (x tHalf)).trans
          (mul_le_mul_of_nonneg_left hxHalf_bd Kε.coe_nonneg)
      have hg2 : ‖e2 - ε (x (grid (M - 1))) (grid (M - 1))‖ ≤ (Kε : ℝ) * (c₁ * h ^ 2) :=
        (lip_fst_alg4 hε_lip (grid (M - 1)) xTilde (x (grid (M - 1)))).trans
          (mul_le_mul_of_nonneg_left hxTilde_bd Kε.coe_nonneg)
      have htv := norm_taylorVelocity2_dd_sub_le_neg (g := fun t ↦ ε (x t) t) (half_pos hr) hh
        hgi0.1 hgi1.2 (by dsimp [tHalf]; linarith) (by dsimp [tHalf, hM]; linarith)
        (by dsimp [hM] at hhM_le; linarith) (htm q) hdt_abs hg0 hg1 hg2 hgeps_cd3.contDiffOn hM₃g
      rw [← hAr2_eq, ← hBr2_eq] at htv
      exact htv) hyM1
  exact hcmb.trans_eq (by rw [hC1_eq]; ring)

private lemma alg4_startup_step2_le {s : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {T : ButcherTableau s} (hExp : T.IsExplicit) (hnc : T.IsNodeConsistent)
    (hnodes : ∀ j : Fin s, T.nodes j ∈ Set.Icc (0 : ℝ) 1)
    {f g σ : ℝ → ℝ} {ε : E → ℝ → E} {v : ℝ → E → E} {x : ℝ → E} {K Kε : ℝ≥0}
    (hv_def : v = fun t y ↦ dmDrift f g σ ε y t)
    (hv_lip : LipschitzWith K (Function.uncurry v))
    (hε_lip : LipschitzWith Kε (Function.uncurry fun t x ↦ ε x t))
    (haug : LipschitzWith (max K 1) (augmentField v))
    (hx : ∀ t : ℝ, HasDerivAt x (v t (x t)) t) (hx_cd2 : ContDiff ℝ 2 x)
    (hgeps_cd3 : ContDiff ℝ 3 (fun t ↦ ε (x t) t))
    {a b r R Cloc Bf Bσ Cst M₂ M₃g Λst Λrk Camp Ar2 Br2 C1 C1' C2 : ℝ}
    (hr : 0 < r) (hCloc : 0 ≤ Cloc) (hBf : 0 ≤ Bf) (hBσ : 0 ≤ Bσ) (hCst : 0 ≤ Cst)
    (hM₃g_nn : 0 ≤ M₃g) (hC1 : 0 ≤ C1) (hC1' : 0 ≤ C1')
    (hAr2 : 0 ≤ Ar2) (hBr2 : 0 ≤ Br2) (hΛst_nn : 0 ≤ Λst) (hΛrk : 0 ≤ Λrk) (hCamp : 0 ≤ Camp)
    (hΛst_eq : Λst = (1 + 1 * T.rowSumNorm * (K : ℝ)) ^ s)
    (hΛrk_eq : Λrk = T.weightNorm * (K : ℝ) * Λst)
    (hCamp_eq : Camp = T.weightNorm * Bσ * (1 + 1 * T.rowSumNorm * Bf) ^ s)
    (hAr2_eq : Ar2 = 1 + 6 / (r / 2) + 2 / (r / 2) ^ 2)
    (hBr2_eq : Br2 = 5 / 2 + 12 / (r / 2))
    (hC1'_eq : C1' = max (M₂ / 4) C1)
    (hC2_eq : C2 = (1 + Λrk) * C1 +
      Camp * ((Ar2 + Λst) * (Kε : ℝ) * C1' + Br2 * M₃g + (Kε : ℝ) * Cst) + Cloc)
    (hM₂ : ∀ t ∈ Set.Icc a b, ‖iteratedDerivWithin 2 x (Set.Icc a b) t‖ ≤ M₂)
    (hM₃g : ∀ t ∈ Set.Icc a b, ‖iteratedDerivWithin 3 (fun t ↦ ε (x t) t) (Set.Icc a b) t‖ ≤ M₃g)
    (hstage : ∀ t₀ ∈ Set.Icc a b, ∀ hs : ℝ, |hs| ≤ 1 →
      (∀ j : Fin s, t₀ + hs * T.nodes j ∈ Set.Icc a b) → ∀ j : Fin s,
      ‖T.explicitStagesNonauto v t₀ hs (x t₀) j - x (t₀ + hs * T.nodes j)‖ ≤ Cst * |hs| ^ 2)
    (hf_bd : ∀ t ∈ Set.Icc a b, |f t| ≤ Bf)
    (hgσ_bd : ∀ t ∈ Set.Icc a b, |g t ^ 2 / (2 * σ t)| ≤ Bσ)
    (hloc : ∀ y ∈ Metric.closedBall (0 : E) R, ∀ t ∈ Metric.closedBall (0 : ℝ) R, ∀ hs : ℝ,
      |hs| ≤ 1 → ‖T.explicitStepNonauto v t hs y -
        (TauCeti.flowOfLipschitz (augmentField v) haug hs (y, t)).1‖ ≤ Cloc * |hs| ^ 3)
    {M : ℕ} {grid : ℕ → ℝ} {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (ha : a ≤ grid 0) (hb : grid M ≤ b)
    (hgrid : ∀ i < M, r * h ≤ grid (i + 1) - grid i ∧ grid (i + 1) - grid i ≤ h)
    (hgi_R : ∀ {k : ℕ}, k ≤ M → grid k ∈ Metric.closedBall (0 : ℝ) R)
    (hxi_R : ∀ {k : ℕ}, k ≤ M → x (grid k) ∈ Metric.closedBall (0 : E) R)
    (hM2 : 2 ≤ M)
    (hyM1_bd : ‖storkNoise4Alg4Rollout T f g σ ε grid M (x (grid M)) (M - 1) -
      x (grid (M - 1))‖ ≤ C1 * h ^ 2) :
    ‖storkNoise4Alg4Rollout T f g σ ε grid M (x (grid M)) (M - 2) - x (grid (M - 2))‖ ≤
      C2 * h ^ 2 := by
  have hΔ_pos : ∀ k < M, 0 < grid (k + 1) - grid k := fun k hk ↦
    lt_of_lt_of_le (mul_pos hr hh) (hgrid k hk).1
  have hgi2 := grid_mem_Icc_alg4 ha hb hΔ_pos (le_rfl : M ≤ M)
  have hgi1 := grid_mem_Icc_alg4 ha hb hΔ_pos (by omega : M - 1 ≤ M)
  have hgi0 := grid_mem_Icc_alg4 ha hb hΔ_pos (by omega : M - 2 ≤ M)
  let hM := grid M - grid (M - 1)
  let tHalf := grid M - (1 / 2 : ℝ) * hM
  let hstep := grid (M - 1) - grid (M - 2)
  have hhM_pos : 0 < hM := by
    simpa [hM, show M - 1 + 1 = M by omega] using hΔ_pos (M - 1) (by omega)
  have hhM_lo : r * h ≤ hM := by
    simpa [hM, show M - 1 + 1 = M by omega] using (hgrid (M - 1) (by omega)).1
  have hhM_le : hM ≤ h := by
    simpa [hM, show M - 1 + 1 = M by omega] using (hgrid (M - 1) (by omega)).2
  have hhs_pos : 0 < hstep := by
    simpa [hstep, show M - 2 + 1 = M - 1 by omega] using hΔ_pos (M - 2) (by omega)
  have hhs_le : hstep ≤ h := by
    simpa [hstep, show M - 2 + 1 = M - 1 by omega] using (hgrid (M - 2) (by omega)).2
  have hhs_1 : |-hstep| ≤ 1 := by rw [abs_neg, abs_of_pos hhs_pos]; exact hhs_le.trans hh1
  have htm : ∀ q : Fin s, grid (M - 1) + (-hstep) * T.nodes q ∈ Set.Icc a b := fun q ↦ by
    have hnd := hnodes q
    have h1 : grid (M - 2) = grid (M - 1) - hstep := by dsimp [hstep]; ring
    have hle : hstep * T.nodes q ≤ hstep := mul_le_of_le_one_right hhs_pos.le hnd.2
    have hge : 0 ≤ hstep * T.nodes q := mul_nonneg hhs_pos.le hnd.1
    exact ⟨by linarith [hgi0.1], by linarith [hgi1.2]⟩
  have hv_eq : (fun t x ↦ dmRhs f g σ (ε x t) x t) = v :=
    funext fun t ↦ funext fun y ↦ by rw [hv_def]; exact (dmDrift_eq_dmRhs f g σ ε y t).symm
  let xHalf := startUpHalfStep v (grid M) hM (x (grid M))
  have hxHalf_bd : ‖xHalf - x tHalf‖ ≤ C1' * h ^ 2 := by
    have hh0 := norm_startUpHalfStep_sub_sol_le hhM_pos hhM_le (by dsimp [hM]; linarith [hgi1.1])
      hgi2.2 hx_cd2.contDiffOn (fun t _ ↦ (hx t).hasDerivWithinAt) hM₂
    exact hh0.trans (mul_le_mul_of_nonneg_right (hC1'_eq ▸ le_max_left _ _) (sq_nonneg h))
  let y1 := storkNoise4Alg4Rollout T f g σ ε grid M (x (grid M)) (M - 1)
  have hyM1_bd' : ‖y1 - x (grid (M - 1))‖ ≤ C1' * h ^ 2 :=
    hyM1_bd.trans (mul_le_mul_of_nonneg_right (hC1'_eq ▸ le_max_right _ _) (sq_nonneg h))
  let e0 := ε y1 (grid (M - 1))
  let e1 := ε xHalf tHalf
  let e2 := ε (x (grid M)) (grid M)
  let epsApprox : Fin s → E := fun q ↦
    taylorVelocity2 e0 (ddDeriv1 (grid (M - 1)) tHalf (grid M) e0 e1 e2)
      (ddDeriv2 (grid (M - 1)) tHalf (grid M) e0 e1 e2) ((-hstep) * T.nodes q)
  have hyM2 : storkNoise4Alg4Rollout T f g σ ε grid M (x (grid M)) (M - 2) =
      ButcherTableau.dmNoiseStepNonauto T f g σ ε epsApprox (grid (M - 1)) (-hstep) y1 := by
    have hst := storkNoise4Alg4Rollout_step_two T f g σ ε grid (M := M) (i := M - 2)
      (by omega) (x (grid M))
    have hdiff : grid (M - 2) - grid (M - 1) = -hstep := by dsimp [hstep]; ring
    rw [hst]
    dsimp only
    rw [hv_eq, hdiff]
  have hcmb := alg4_startup_dm_combine hExp hnc hv_def hv_lip hε_lip haug hx hCloc hBf
    hBσ hCst hM₃g_nn hC1 hC1' hAr2 hBr2 hΛst_nn hΛrk hCamp hΛst_eq hΛrk_eq hCamp_eq hgi1 htm
    hh1 hhs_pos hhs_le hhs_1 (hxi_R (by omega)) (hgi_R (by omega)) (t0 := grid (M - 2))
    (by dsimp [hstep]; ring) hyM1_bd hyM1_bd' hf_bd hgσ_bd hstage hloc (fun q ↦ by
      have hdt_abs : |-hstep * T.nodes q| ≤ h := by
        rw [abs_mul, abs_neg, abs_of_pos hhs_pos]
        exact (mul_le_mul hhs_le (abs_le.mpr ⟨(neg_nonpos.mpr zero_le_one).trans (hnodes q).1,
          (hnodes q).2⟩) (abs_nonneg _) hh.le).trans_eq (mul_one h)
      have hg0 : ‖e0 - ε (x (grid (M - 1))) (grid (M - 1))‖ ≤ (Kε : ℝ) * (C1' * h ^ 2) :=
        (lip_fst_alg4 hε_lip (grid (M - 1)) y1 (x (grid (M - 1)))).trans
          (mul_le_mul_of_nonneg_left hyM1_bd' Kε.coe_nonneg)
      have hg1 : ‖e1 - ε (x tHalf) tHalf‖ ≤ (Kε : ℝ) * (C1' * h ^ 2) :=
        (lip_fst_alg4 hε_lip tHalf xHalf (x tHalf)).trans
          (mul_le_mul_of_nonneg_left hxHalf_bd Kε.coe_nonneg)
      have hg2 : ‖e2 - ε (x (grid M)) (grid M)‖ ≤ (Kε : ℝ) * (C1' * h ^ 2) := by
        simp only [e2, sub_self, norm_zero]
        exact mul_nonneg Kε.coe_nonneg (mul_nonneg hC1' (sq_nonneg h))
      have htv := norm_taylorVelocity2_dd_sub_le (g := fun t ↦ ε (x t) t) (half_pos hr) hh
        hgi1.1 hgi2.2 (by dsimp [tHalf, hM]; linarith) (by dsimp [tHalf]; linarith)
        (by dsimp [hM] at hhM_le; linarith) (htm q) hdt_abs hg0 hg1 hg2 hgeps_cd3.contDiffOn hM₃g
      rw [← hAr2_eq, ← hBr2_eq] at htv
      exact htv) hyM2
  exact hcmb.trans_eq (by rw [hC2_eq])

private lemma alg4_startup_step3_le {s : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {T : ButcherTableau s} (hExp : T.IsExplicit) (hnc : T.IsNodeConsistent)
    (hnodes : ∀ j : Fin s, T.nodes j ∈ Set.Icc (0 : ℝ) 1)
    {f g σ : ℝ → ℝ} {ε : E → ℝ → E} {v : ℝ → E → E} {x : ℝ → E} {K Kε : ℝ≥0}
    (hv_def : v = fun t y ↦ dmDrift f g σ ε y t)
    (hv_lip : LipschitzWith K (Function.uncurry v))
    (hε_lip : LipschitzWith Kε (Function.uncurry fun t x ↦ ε x t))
    (haug : LipschitzWith (max K 1) (augmentField v))
    (hx : ∀ t : ℝ, HasDerivAt x (v t (x t)) t)
    (hgeps_cd3 : ContDiff ℝ 3 (fun t ↦ ε (x t) t))
    {a b r R Cloc Bf Bσ Cst M₃g Λst Λrk Camp Ar2 Br2 C1 C2 C2' C3 : ℝ}
    (hr : 0 < r) (hCloc : 0 ≤ Cloc) (hBf : 0 ≤ Bf) (hBσ : 0 ≤ Bσ) (hCst : 0 ≤ Cst)
    (hM₃g_nn : 0 ≤ M₃g) (hC2 : 0 ≤ C2) (hC2' : 0 ≤ C2')
    (hAr2 : 0 ≤ Ar2) (hBr2 : 0 ≤ Br2) (hΛst_nn : 0 ≤ Λst) (hΛrk : 0 ≤ Λrk) (hCamp : 0 ≤ Camp)
    (hΛst_eq : Λst = (1 + 1 * T.rowSumNorm * (K : ℝ)) ^ s)
    (hΛrk_eq : Λrk = T.weightNorm * (K : ℝ) * Λst)
    (hCamp_eq : Camp = T.weightNorm * Bσ * (1 + 1 * T.rowSumNorm * Bf) ^ s)
    (hAr2_eq : Ar2 = 1 + 6 / (r / 2) + 2 / (r / 2) ^ 2)
    (hBr2_eq : Br2 = 5 / 2 + 12 / (r / 2))
    (hC2'_eq : C2' = max C1 C2)
    (hC3_eq : C3 = (1 + Λrk) * C2 +
      Camp * ((Ar2 + Λst) * (Kε : ℝ) * C2' + Br2 * M₃g + (Kε : ℝ) * Cst) + Cloc)
    (hM₃g : ∀ t ∈ Set.Icc a b, ‖iteratedDerivWithin 3 (fun t ↦ ε (x t) t) (Set.Icc a b) t‖ ≤ M₃g)
    (hstage : ∀ t₀ ∈ Set.Icc a b, ∀ hs : ℝ, |hs| ≤ 1 →
      (∀ j : Fin s, t₀ + hs * T.nodes j ∈ Set.Icc a b) → ∀ j : Fin s,
      ‖T.explicitStagesNonauto v t₀ hs (x t₀) j - x (t₀ + hs * T.nodes j)‖ ≤ Cst * |hs| ^ 2)
    (hf_bd : ∀ t ∈ Set.Icc a b, |f t| ≤ Bf)
    (hgσ_bd : ∀ t ∈ Set.Icc a b, |g t ^ 2 / (2 * σ t)| ≤ Bσ)
    (hloc : ∀ y ∈ Metric.closedBall (0 : E) R, ∀ t ∈ Metric.closedBall (0 : ℝ) R, ∀ hs : ℝ,
      |hs| ≤ 1 → ‖T.explicitStepNonauto v t hs y -
        (TauCeti.flowOfLipschitz (augmentField v) haug hs (y, t)).1‖ ≤ Cloc * |hs| ^ 3)
    {M : ℕ} {grid : ℕ → ℝ} {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (ha : a ≤ grid 0) (hb : grid M ≤ b)
    (hgrid : ∀ i < M, r * h ≤ grid (i + 1) - grid i ∧ grid (i + 1) - grid i ≤ h)
    (hgi_R : ∀ {k : ℕ}, k ≤ M → grid k ∈ Metric.closedBall (0 : ℝ) R)
    (hxi_R : ∀ {k : ℕ}, k ≤ M → x (grid k) ∈ Metric.closedBall (0 : E) R)
    (hM3 : 3 ≤ M)
    (hyM1_bd : ‖storkNoise4Alg4Rollout T f g σ ε grid M (x (grid M)) (M - 1) -
      x (grid (M - 1))‖ ≤ C1 * h ^ 2)
    (hyM2_bd : ‖storkNoise4Alg4Rollout T f g σ ε grid M (x (grid M)) (M - 2) -
      x (grid (M - 2))‖ ≤ C2 * h ^ 2) :
    ‖storkNoise4Alg4Rollout T f g σ ε grid M (x (grid M)) (M - 3) - x (grid (M - 3))‖ ≤
      C3 * h ^ 2 := by
  have hΔ_pos : ∀ k < M, 0 < grid (k + 1) - grid k := fun k hk ↦
    lt_of_lt_of_le (mul_pos hr hh) (hgrid k hk).1
  have hgi3 := grid_mem_Icc_alg4 ha hb hΔ_pos (le_rfl : M ≤ M)
  have hgi1 := grid_mem_Icc_alg4 ha hb hΔ_pos (by omega : M - 2 ≤ M)
  have hgi0 := grid_mem_Icc_alg4 ha hb hΔ_pos (by omega : M - 3 ≤ M)
  let hstep := grid (M - 2) - grid (M - 3)
  have hhs_pos : 0 < hstep := by
    simpa [hstep, show M - 3 + 1 = M - 2 by omega] using hΔ_pos (M - 3) (by omega)
  have hhs_le : hstep ≤ h := by
    simpa [hstep, show M - 3 + 1 = M - 2 by omega] using (hgrid (M - 3) (by omega)).2
  have hhs_1 : |-hstep| ≤ 1 := by rw [abs_neg, abs_of_pos hhs_pos]; exact hhs_le.trans hh1
  have htm : ∀ q : Fin s, grid (M - 2) + (-hstep) * T.nodes q ∈ Set.Icc a b := fun q ↦ by
    have hnd := hnodes q
    have h1 : grid (M - 3) = grid (M - 2) - hstep := by dsimp [hstep]; ring
    have hle : hstep * T.nodes q ≤ hstep := mul_le_of_le_one_right hhs_pos.le hnd.2
    have hge : 0 ≤ hstep * T.nodes q := mul_nonneg hhs_pos.le hnd.1
    exact ⟨by linarith [hgi0.1], by linarith [hgi1.2]⟩
  let y1 := storkNoise4Alg4Rollout T f g σ ε grid M (x (grid M)) (M - 2)
  let y2 := storkNoise4Alg4Rollout T f g σ ε grid M (x (grid M)) (M - 1)
  have hyM1_bd' : ‖y2 - x (grid (M - 1))‖ ≤ C2' * h ^ 2 :=
    hyM1_bd.trans (mul_le_mul_of_nonneg_right (hC2'_eq ▸ le_max_left _ _) (sq_nonneg h))
  have hyM2_bd' : ‖y1 - x (grid (M - 2))‖ ≤ C2' * h ^ 2 :=
    hyM2_bd.trans (mul_le_mul_of_nonneg_right (hC2'_eq ▸ le_max_right _ _) (sq_nonneg h))
  let e0 := ε y1 (grid (M - 2))
  let e1 := ε y2 (grid (M - 1))
  let e2 := ε (x (grid M)) (grid M)
  let epsApprox : Fin s → E := fun q ↦
    taylorVelocity2 e0 (ddDeriv1 (grid (M - 2)) (grid (M - 1)) (grid M) e0 e1 e2)
      (ddDeriv2 (grid (M - 2)) (grid (M - 1)) (grid M) e0 e1 e2) ((-hstep) * T.nodes q)
  have hyM3 : storkNoise4Alg4Rollout T f g σ ε grid M (x (grid M)) (M - 3) =
      ButcherTableau.dmNoiseStepNonauto T f g σ ε epsApprox (grid (M - 2)) (-hstep) y1 := by
    have hst := storkNoise4Alg4Rollout_step_three T f g σ ε grid (M := M) (i := M - 3)
      (by omega) (x (grid M))
    have hdiff : grid (M - 3) - grid (M - 2) = -hstep := by dsimp [hstep]; ring
    rw [hst]
    dsimp only
    rw [hdiff]
  have hcmb := alg4_startup_dm_combine hExp hnc hv_def hv_lip hε_lip haug hx hCloc hBf
    hBσ hCst hM₃g_nn hC2 hC2' hAr2 hBr2 hΛst_nn hΛrk hCamp hΛst_eq hΛrk_eq hCamp_eq hgi1 htm
    hh1 hhs_pos hhs_le hhs_1 (hxi_R (by omega)) (hgi_R (by omega)) (t0 := grid (M - 3))
    (by dsimp [hstep]; ring) hyM2_bd hyM2_bd' hf_bd hgσ_bd hstage hloc (fun q ↦ by
      have hdt_abs : |-hstep * T.nodes q| ≤ h := by
        rw [abs_mul, abs_neg, abs_of_pos hhs_pos]
        exact (mul_le_mul hhs_le (abs_le.mpr ⟨(neg_nonpos.mpr zero_le_one).trans (hnodes q).1,
          (hnodes q).2⟩) (abs_nonneg _) hh.le).trans_eq (mul_one h)
      have hg0 : ‖e0 - ε (x (grid (M - 2))) (grid (M - 2))‖ ≤ (Kε : ℝ) * (C2' * h ^ 2) :=
        (lip_fst_alg4 hε_lip (grid (M - 2)) y1 (x (grid (M - 2)))).trans
          (mul_le_mul_of_nonneg_left hyM2_bd' Kε.coe_nonneg)
      have hg1 : ‖e1 - ε (x (grid (M - 1))) (grid (M - 1))‖ ≤ (Kε : ℝ) * (C2' * h ^ 2) :=
        (lip_fst_alg4 hε_lip (grid (M - 1)) y2 (x (grid (M - 1)))).trans
          (mul_le_mul_of_nonneg_left hyM1_bd' Kε.coe_nonneg)
      have hg2 : ‖e2 - ε (x (grid M)) (grid M)‖ ≤ (Kε : ℝ) * (C2' * h ^ 2) := by
        simp only [e2, sub_self, norm_zero]
        exact mul_nonneg Kε.coe_nonneg (mul_nonneg hC2' (sq_nonneg h))
      have hg12 := (hgrid (M - 2) (by omega)).1
      have hg23 := (hgrid (M - 1) (by omega)).1
      have hg12_le := (hgrid (M - 2) (by omega)).2
      have hg23_le := (hgrid (M - 1) (by omega)).2
      rw [show M - 2 + 1 = M - 1 by omega] at hg12 hg12_le
      rw [show M - 1 + 1 = M by omega] at hg23 hg23_le
      have hr_half : (r / 2) * h ≤ r * h := by nlinarith
      have htv := norm_taylorVelocity2_dd_sub_le (g := fun t ↦ ε (x t) t) (half_pos hr) hh
        hgi1.1 hgi3.2 (hr_half.trans hg12) (hr_half.trans hg23) (by linarith) (htm q) hdt_abs
        hg0 hg1 hg2 hgeps_cd3.contDiffOn hM₃g
      rw [← hAr2_eq, ← hBr2_eq] at htv
      exact htv) hyM3
  exact hcmb.trans_eq (by rw [hC3_eq])

private lemma alg4_main_step_le {s : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {T : ButcherTableau s} (hExp : T.IsExplicit) (hnc : T.IsNodeConsistent)
    (hnodes : ∀ j : Fin s, T.nodes j ∈ Set.Icc (0 : ℝ) 1)
    {f g σ : ℝ → ℝ} {ε : E → ℝ → E} {v : ℝ → E → E} {x : ℝ → E} {K Kε : ℝ≥0}
    (hv_def : v = fun t y ↦ dmDrift f g σ ε y t)
    (hv_lip : LipschitzWith K (Function.uncurry v))
    (hε_lip : LipschitzWith Kε (Function.uncurry fun t x ↦ ε x t))
    (haug : LipschitzWith (max K 1) (augmentField v))
    (hx : ∀ t : ℝ, HasDerivAt x (v t (x t)) t)
    (hgeps_cd4 : ContDiff ℝ 4 (fun t ↦ ε (x t) t))
    {a b r R Cloc Bf Bσ Cst M₄ Λst Λrk Camp Ar3 Br3 Λtot Dtot : ℝ}
    (hr : 0 < r) (hCloc : 0 ≤ Cloc) (hBf : 0 ≤ Bf) (hBσ : 0 ≤ Bσ) (hCst : 0 ≤ Cst)
    (hM₄_nn : 0 ≤ M₄) (hBr3 : 0 ≤ Br3)
    (hΛst_eq : Λst = (1 + 1 * T.rowSumNorm * (K : ℝ)) ^ s)
    (hΛrk_eq : Λrk = T.weightNorm * (K : ℝ) * Λst)
    (hCamp_eq : Camp = T.weightNorm * Bσ * (1 + 1 * T.rowSumNorm * Bf) ^ s)
    (hAr3_eq : Ar3 = 1 + 6 / r + 2 / r ^ 2 + 22 / r ^ 3)
    (hBr3_eq : Br3 = 14 / 3 + 36 / r + 48 / r ^ 2 + 144 / r ^ 3)
    (hΛtot_eq : Λtot = Λrk + Camp * ((Ar3 + Λst) * (Kε : ℝ)))
    (hDtot_eq : Dtot = Cloc + Camp * (Br3 * M₄ + (Kε : ℝ) * Cst))
    (hM₄ : ∀ t ∈ Set.Icc a b, ‖iteratedDerivWithin 4 (fun t ↦ ε (x t) t) (Set.Icc a b) t‖ ≤ M₄)
    (hstage : ∀ t₀ ∈ Set.Icc a b, ∀ hs : ℝ, |hs| ≤ 1 →
      (∀ j : Fin s, t₀ + hs * T.nodes j ∈ Set.Icc a b) → ∀ j : Fin s,
      ‖T.explicitStagesNonauto v t₀ hs (x t₀) j - x (t₀ + hs * T.nodes j)‖ ≤ Cst * |hs| ^ 2)
    (hf_bd : ∀ t ∈ Set.Icc a b, |f t| ≤ Bf)
    (hgσ_bd : ∀ t ∈ Set.Icc a b, |g t ^ 2 / (2 * σ t)| ≤ Bσ)
    (hloc : ∀ y ∈ Metric.closedBall (0 : E) R, ∀ t ∈ Metric.closedBall (0 : ℝ) R, ∀ hs : ℝ,
      |hs| ≤ 1 → ‖T.explicitStepNonauto v t hs y -
        (TauCeti.flowOfLipschitz (augmentField v) haug hs (y, t)).1‖ ≤ Cloc * |hs| ^ 3)
    {M : ℕ} {grid : ℕ → ℝ} {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (ha : a ≤ grid 0) (hb : grid M ≤ b)
    (hgrid : ∀ i < M, r * h ≤ grid (i + 1) - grid i ∧ grid (i + 1) - grid i ≤ h)
    (hgi_R : ∀ {k : ℕ}, k ≤ M → grid k ∈ Metric.closedBall (0 : ℝ) R)
    (hxi_R : ∀ {k : ℕ}, k ≤ M → x (grid k) ∈ Metric.closedBall (0 : E) R)
    {m : ℕ} (hm : 3 ≤ m) (hmM : m < M) :
    ‖storkNoise4Alg4Rollout T f g σ ε grid M (x (grid M)) (M - (m + 1)) -
        x (grid (M - (m + 1)))‖ ≤
      (1 + h * Λtot) * maxBackErrAlg4
        (storkNoise4Alg4Rollout T f g σ ε grid M (x (grid M))) x grid M m + Dtot * h ^ 3 := by
  let y := storkNoise4Alg4Rollout T f g σ ε grid M (x (grid M))
  let i := M - (m + 1)
  have hi4 : i + 4 ≤ M := by omega
  have hΔ_pos : ∀ k < M, 0 < grid (k + 1) - grid k := fun k hk ↦
    lt_of_lt_of_le (mul_pos hr hh) (hgrid k hk).1
  have hgi1 : grid (i + 1) ∈ Set.Icc a b := grid_mem_Icc_alg4 ha hb hΔ_pos (by omega)
  have hgi0 : grid i ∈ Set.Icc a b := grid_mem_Icc_alg4 ha hb hΔ_pos (by omega)
  let hstep_i := grid (i + 1) - grid i
  have hh_i_pos : 0 < hstep_i := hΔ_pos i (by omega)
  have hh_i_le : hstep_i ≤ h := (hgrid i (by omega)).2
  have hh_i_1 : |-hstep_i| ≤ 1 := by rw [abs_neg, abs_of_pos hh_i_pos]; exact hh_i_le.trans hh1
  have htm : ∀ q : Fin s, grid (i + 1) + (-hstep_i) * T.nodes q ∈ Set.Icc a b := fun q ↦ by
    have hnd := hnodes q
    have h1 : grid i = grid (i + 1) - hstep_i := by dsimp [hstep_i]; ring
    have hle : hstep_i * T.nodes q ≤ hstep_i := mul_le_of_le_one_right hh_i_pos.le hnd.2
    have hge : 0 ≤ hstep_i * T.nodes q := mul_nonneg hh_i_pos.le hnd.1
    exact ⟨by linarith [hgi0.1], by linarith [hgi1.2]⟩
  have he1 : ‖y (i + 1) - x (grid (i + 1))‖ ≤ maxBackErrAlg4 y x grid M m := by
    simpa [i, show M - m = i + 1 by omega] using le_maxBackErrAlg4 y x grid M (k := m) le_rfl
  have he2 : ‖y (i + 2) - x (grid (i + 2))‖ ≤ maxBackErrAlg4 y x grid M m := by
    simpa [i, show M - (m - 1) = i + 2 by omega] using
      le_maxBackErrAlg4 y x grid M (k := m - 1) (Nat.sub_le m 1)
  have he3 : ‖y (i + 3) - x (grid (i + 3))‖ ≤ maxBackErrAlg4 y x grid M m := by
    simpa [i, show M - (m - 2) = i + 3 by omega] using
      le_maxBackErrAlg4 y x grid M (k := m - 2) (Nat.sub_le m 2)
  have he4 : ‖y (i + 4) - x (grid (i + 4))‖ ≤ maxBackErrAlg4 y x grid M m := by
    simpa [i, show M - (m - 3) = i + 4 by omega] using
      le_maxBackErrAlg4 y x grid M (k := m - 3) (Nat.sub_le m 3)
  let epsApprox : Fin s → E := fun q ↦ taylorVelocity3 (ε (y (i + 1)) (grid (i + 1)))
    (ddDeriv1FourPt (grid (i + 1)) (grid (i + 2)) (grid (i + 3)) (grid (i + 4))
      (ε (y (i + 1)) (grid (i + 1))) (ε (y (i + 2)) (grid (i + 2)))
      (ε (y (i + 3)) (grid (i + 3))) (ε (y (i + 4)) (grid (i + 4))))
    (ddDeriv2FourPt (grid (i + 1)) (grid (i + 2)) (grid (i + 3)) (grid (i + 4))
      (ε (y (i + 1)) (grid (i + 1))) (ε (y (i + 2)) (grid (i + 2)))
      (ε (y (i + 3)) (grid (i + 3))) (ε (y (i + 4)) (grid (i + 4))))
    (ddDeriv3FourPt (grid (i + 1)) (grid (i + 2)) (grid (i + 3)) (grid (i + 4))
      (ε (y (i + 1)) (grid (i + 1))) (ε (y (i + 2)) (grid (i + 2)))
      (ε (y (i + 3)) (grid (i + 3))) (ε (y (i + 4)) (grid (i + 4))))
    ((-hstep_i) * T.nodes q)
  have hAr3_nn : 0 ≤ Ar3 := by rw [hAr3_eq]; positivity
  have hΛst_nn : 0 ≤ Λst := by
    rw [hΛst_eq]
    exact pow_nonneg (add_nonneg zero_le_one
      (mul_nonneg (mul_nonneg zero_le_one T.rowSumNorm_nonneg) K.coe_nonneg)) _
  let δ : ℝ := (Ar3 + Λst) * (Kε : ℝ) * maxBackErrAlg4 y x grid M m +
    (Br3 * M₄ + (Kε : ℝ) * Cst) * h ^ 2
  have hδ_nn : 0 ≤ δ := add_nonneg
    (mul_nonneg (mul_nonneg (add_nonneg hAr3_nn hΛst_nn) Kε.coe_nonneg)
      (maxBackErrAlg4_nonneg y x grid M m))
    (mul_nonneg (add_nonneg (mul_nonneg hBr3 hM₄_nn) (mul_nonneg Kε.coe_nonneg hCst))
      (sq_nonneg h))
  have hh2_le1 : h ^ 2 ≤ 1 := pow_le_one₀ hh.le hh1
  have hh4_le2 : h ^ 4 ≤ h ^ 2 := by
    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add]
    simpa using mul_le_mul_of_nonneg_left hh2_le1 (sq_nonneg h)
  have hyi : y i = ButcherTableau.dmNoiseStepNonauto T f g σ ε epsApprox (grid (i + 1))
      (-hstep_i) (y (i + 1)) := by
    have hst := storkNoise4Alg4Rollout_step T f g σ ε grid hi4 (x (grid M))
    have hdiff : grid i - grid (i + 1) = -hstep_i := by dsimp [hstep_i]; ring
    dsimp only [y]
    rw [hst]
    dsimp only
    rw [hdiff]
  have hcmb := alg4_dm_step_combine_le hExp hnc hv_def hv_lip haug hx hCloc hBf hBσ hδ_nn hloc
    (hxi_R (by omega)) (hgi_R (by omega)) hh_i_pos hh_i_le hh_i_1 (t0 := grid i)
    (by dsimp [hstep_i]; ring) he1 (fun q ↦ hf_bd _ (htm q)) (fun q ↦ hgσ_bd _ (htm q))
    (fun q _ ↦ by
      have hdt_abs : |-hstep_i * T.nodes q| ≤ h := by
        rw [abs_mul, abs_neg, abs_of_pos hh_i_pos]
        exact (mul_le_mul hh_i_le (abs_le.mpr ⟨(neg_nonpos.mpr zero_le_one).trans (hnodes q).1,
          (hnodes q).2⟩) (abs_nonneg _) hh.le).trans_eq (mul_one h)
      have h30 : grid (i + 4) - grid (i + 1) ≤ 3 * h := by
        have ha1 := (hgrid (i + 1) (by omega)).2
        have ha2 := (hgrid (i + 2) (by omega)).2
        have ha3 := (hgrid (i + 3) (by omega)).2
        linarith
      have hg1 : ‖ε (y (i + 1)) (grid (i + 1)) - ε (x (grid (i + 1))) (grid (i + 1))‖ ≤
          (Kε : ℝ) * maxBackErrAlg4 y x grid M m :=
        (lip_fst_alg4 hε_lip (grid (i + 1)) (y (i + 1)) (x (grid (i + 1)))).trans
          (mul_le_mul_of_nonneg_left he1 Kε.coe_nonneg)
      have hg2 : ‖ε (y (i + 2)) (grid (i + 2)) - ε (x (grid (i + 2))) (grid (i + 2))‖ ≤
          (Kε : ℝ) * maxBackErrAlg4 y x grid M m :=
        (lip_fst_alg4 hε_lip (grid (i + 2)) (y (i + 2)) (x (grid (i + 2)))).trans
          (mul_le_mul_of_nonneg_left he2 Kε.coe_nonneg)
      have hg3 : ‖ε (y (i + 3)) (grid (i + 3)) - ε (x (grid (i + 3))) (grid (i + 3))‖ ≤
          (Kε : ℝ) * maxBackErrAlg4 y x grid M m :=
        (lip_fst_alg4 hε_lip (grid (i + 3)) (y (i + 3)) (x (grid (i + 3)))).trans
          (mul_le_mul_of_nonneg_left he3 Kε.coe_nonneg)
      have hg4 : ‖ε (y (i + 4)) (grid (i + 4)) - ε (x (grid (i + 4))) (grid (i + 4))‖ ≤
          (Kε : ℝ) * maxBackErrAlg4 y x grid M m :=
        (lip_fst_alg4 hε_lip (grid (i + 4)) (y (i + 4)) (x (grid (i + 4)))).trans
          (mul_le_mul_of_nonneg_left he4 Kε.coe_nonneg)
      have htv := norm_taylorVelocity3_dd_sub_le (g := fun t ↦ ε (x t) t) hr hh hgi1.1
        (grid_mem_Icc_alg4 ha hb hΔ_pos (by omega : i + 4 ≤ M)).2
        (hgrid (i + 1) (by omega)).1 (hgrid (i + 2) (by omega)).1
        (hgrid (i + 3) (by omega)).1 h30 (htm q) hdt_abs hg1 hg2 hg3 hg4
        hgeps_cd4.contDiffOn hM₄
      have hbr : Br3 * M₄ * h ^ 4 ≤ Br3 * M₄ * h ^ 2 :=
        mul_le_mul_of_nonneg_left hh4_le2 (mul_nonneg hBr3 hM₄_nn)
      have htv' : ‖epsApprox q - ε (x (grid (i + 1) + (-hstep_i) * T.nodes q))
          (grid (i + 1) + (-hstep_i) * T.nodes q)‖ ≤
          Ar3 * (Kε : ℝ) * maxBackErrAlg4 y x grid M m + Br3 * M₄ * h ^ 2 := by
        have hle : (1 + 6 / r + 2 / r ^ 2 + 22 / r ^ 3) *
              ((Kε : ℝ) * maxBackErrAlg4 y x grid M m) +
            (14 / 3 + 36 / r + 48 / r ^ 2 + 144 / r ^ 3) * M₄ * h ^ 4 ≤
            Ar3 * (Kε : ℝ) * maxBackErrAlg4 y x grid M m + Br3 * M₄ * h ^ 2 := by
          rw [← hAr3_eq, ← hBr3_eq]
          linarith
        exact htv.trans hle
      have hst := alg4_stage_eps_err_le hv_lip hε_lip hCst hstage hgi1 htm hh_i_pos hh_i_le hh_i_1
        he1 q htv'
      exact hst.trans_eq (by dsimp only [δ]; rw [hΛst_eq]; ring))
    hyi
  exact hcmb.trans_eq (by
    dsimp only [δ, i]
    rw [← hΛst_eq, ← hΛrk_eq, ← hCamp_eq, hΛtot_eq, hDtot_eq]
    ring)

/-! ### Global Convergence Theorem for Literal Algorithm 4 (`thm:STORK_convergence`) -/

/-- **Theorem 1 (`thm:STORK_convergence`, literal Algorithm 4 noise-DM STORK-4)**:
for any explicit, node-consistent order-`4` Butcher tableau `T` with nodes in `[0, 1]`, globally
Lipschitz `C^5` drift `dmDrift f g σ ε` with `C^5` components (`σ ≠ 0`) and globally Lipschitz `ε`,
non-Taylor `storkExactRollout T` converges with order `O(h^4)` on arbitrary variable backward
meshes, while the repaired Algorithm 4 rollout `storkNoise4Alg4Rollout T` converges with order
`O(h^2)` both to `x (grid 0)` and to `storkExactRollout T` on quasi-uniform backward meshes
(`r * h ≤ grid (i + 1) - grid i ≤ h`, `h ≤ 1`). -/
theorem stork4_alg4_noise_dm_convergence {s : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E] {T : ButcherTableau s}
    (hExp : T.IsExplicit) (hnc : T.IsNodeConsistent)
    (hnodes : ∀ j : Fin s, T.nodes j ∈ Set.Icc (0 : ℝ) 1) (hord : T.IsOrder 4)
    {f g σ : ℝ → ℝ} {ε : E → ℝ → E} {x : ℝ → E} {K Kε : ℝ≥0} {a b r : ℝ}
    (hab : a < b) (hr : 0 < r)
    (hv_lip : LipschitzWith K (Function.uncurry fun t x ↦ dmDrift f g σ ε x t))
    (hε_lip : LipschitzWith Kε (Function.uncurry fun t x ↦ ε x t))
    (hf_cd : ContDiff ℝ 5 f) (hg_cd : ContDiff ℝ 5 g) (hσ_cd : ContDiff ℝ 5 σ)
    (hσ_ne : ∀ t : ℝ, σ t ≠ 0)
    (hε_cd : ContDiff ℝ 5 (Function.uncurry fun t x ↦ ε x t))
    (hx : ∀ t : ℝ, HasDerivAt x (dmDrift f g σ ε (x t) t) t) :
    (∃ Cex ≥ 0, ∀ (M : ℕ) (grid : ℕ → ℝ) (h : ℝ), 0 < h → h ≤ 1 → a ≤ grid 0 → grid M ≤ b →
      (∀ i < M, 0 < grid (i + 1) - grid i ∧ grid (i + 1) - grid i ≤ h) →
      ‖storkExactRollout T (fun t y ↦ dmDrift f g σ ε y t) grid M (x (grid M)) 0 -
          x (grid 0)‖ ≤ Cex * h ^ 4) ∧
    (∃ Cnoise ≥ 0, ∀ (M : ℕ) (grid : ℕ → ℝ) (h : ℝ), 0 < h → h ≤ 1 → a ≤ grid 0 → grid M ≤ b →
      (∀ i < M, r * h ≤ grid (i + 1) - grid i ∧ grid (i + 1) - grid i ≤ h) →
      ‖storkNoise4Alg4Rollout T f g σ ε grid M (x (grid M)) 0 - x (grid 0)‖ ≤ Cnoise * h ^ 2 ∧
        ‖storkNoise4Alg4Rollout T f g σ ε grid M (x (grid M)) 0 -
            storkExactRollout T (fun t y ↦ dmDrift f g σ ε y t) grid M (x (grid M)) 0‖ ≤
          Cnoise * h ^ 2) := by
  let v : ℝ → E → E := fun t y ↦ dmDrift f g σ ε y t
  have hv_def : v = fun t y ↦ dmDrift f g σ ε y t := rfl
  have hv_lip' : LipschitzWith K (Function.uncurry v) := hv_lip
  have hx' : ∀ t : ℝ, HasDerivAt x (v t (x t)) t := hx
  have hv_cd : ContDiff ℝ 5 (Function.uncurry v) :=
    contDiff_dmDrift hf_cd hg_cd hσ_cd hσ_ne hε_cd
  have hcd3 : ContDiff ℝ ((2 + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry v) :=
    hv_cd.of_le (by norm_num)
  have haug := lipschitzWith_augmentField hv_lip'
  have hx_cd5 : ContDiff ℝ ((4 + 1 : ℕ) : WithTop ℕ∞) x :=
    contDiff_integralCurve_alg4 (m := 4) hv_lip' (hv_cd.of_le (by norm_num)) hx'
  have hx_cd4 : ContDiff ℝ 4 x := hx_cd5.of_le (by norm_num)
  have hx_cd3 : ContDiff ℝ 3 x := hx_cd5.of_le (by norm_num)
  have hx_cd2 : ContDiff ℝ 2 x := hx_cd5.of_le (by norm_num)
  let gv : ℝ → E := fun t ↦ v t (x t)
  have hgv_cd3 : ContDiff ℝ 3 gv := hcd3.comp (contDiff_id.prodMk hx_cd3)
  let geps : ℝ → E := fun t ↦ ε (x t) t
  have hgeps_cd4 : ContDiff ℝ 4 geps :=
    (hε_cd.of_le (by norm_num)).comp (contDiff_id.prodMk hx_cd4)
  have hgeps_cd3 : ContDiff ℝ 3 geps := hgeps_cd4.of_le (by norm_num)
  obtain ⟨M₀, -, hM₀⟩ :=
    exists_bound_derivWithin_Icc_alg4 (n := 3) (k := 0) (by decide) hgv_cd3 a b hab
  have hM₀' : ∀ t ∈ Set.Icc a b, ‖v t (x t)‖ ≤ M₀ := fun t ht ↦ by
    simpa [gv, iteratedDerivWithin_zero] using hM₀ t ht
  have hM₀_nn : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀' a ⟨le_rfl, hab.le⟩)
  obtain ⟨M₂, hM₂_nn, hM₂⟩ :=
    exists_bound_derivWithin_Icc_alg4 (n := 3) (k := 2) (by decide) hx_cd3 a b hab
  obtain ⟨M₃, hM₃_nn, hM₃⟩ :=
    exists_bound_derivWithin_Icc_alg4 (n := 3) (k := 3) (by decide) hx_cd3 a b hab
  obtain ⟨M₃g, hM₃g_nn, hM₃g⟩ :=
    exists_bound_derivWithin_Icc_alg4 (n := 3) (k := 3) (by decide) hgeps_cd3 a b hab
  obtain ⟨M₄, hM₄_nn, hM₄⟩ :=
    exists_bound_derivWithin_Icc_alg4 (n := 4) (k := 4) (by decide) hgeps_cd4 a b hab
  obtain ⟨Cst, hCst, hstage⟩ := alg4_stage_consistency_bound hExp hnc hnodes hab hv_lip' hx'
    hx_cd2 hM₀_nn hM₂_nn hM₀' hM₂
  obtain ⟨Bf, hBf, hf_bd⟩ := exists_bound_abs_Icc_alg4 a b hf_cd.continuous.continuousOn
  have hgσ_cont : ContinuousOn (fun t : ℝ ↦ g t ^ 2 / (2 * σ t)) (Set.Icc a b) :=
    ((hg_cd.continuous.pow 2).div (continuous_const.mul hσ_cd.continuous)
      fun t ↦ mul_ne_zero two_ne_zero (hσ_ne t)).continuousOn
  obtain ⟨Bσ, hBσ, hgσ_bd⟩ := exists_bound_abs_Icc_alg4 a b hgσ_cont
  have hx_cont : ContinuousOn (fun t ↦ ‖x t‖) (Set.Icc a b) := hx_cd3.continuous.continuousOn.norm
  obtain ⟨Mx, hMx⟩ := isCompact_Icc.exists_bound_of_continuousOn hx_cont
  let R : ℝ := max (max Mx 0) (max |a| |b|)
  have hR : 0 ≤ R := le_trans (le_max_right _ _) (le_max_left _ _)
  have hord2 : T.IsOrder 2 := hord.mono (by decide)
  obtain ⟨Cloc, hCloc, hloc⟩ :=
    exists_norm_explicitStepNonauto_sub_flow_le hExp hnc hord2 hv_lip' hcd3 0 0 hR one_pos
  have hex4 := stork_exact_convergence_order hExp hnc hord hab one_pos hv_lip' hv_cd hx'
  have hex2 := stork_exact_convergence_order hExp hnc hord2 hab one_pos hv_lip' hcd3 hx'
  obtain ⟨Cex2, hCex2, hexact2⟩ := hex2
  have hWN := T.weightNorm_nonneg
  have hTN := T.rowSumNorm_nonneg
  let Λst : ℝ := (1 + 1 * T.rowSumNorm * (K : ℝ)) ^ s
  have hΛst_nn : 0 ≤ Λst := pow_nonneg (add_nonneg zero_le_one
    (mul_nonneg (mul_nonneg zero_le_one hTN) K.coe_nonneg)) _
  let Λrk : ℝ := T.weightNorm * (K : ℝ) * Λst
  have hΛrk : 0 ≤ Λrk := mul_nonneg (mul_nonneg hWN K.coe_nonneg) hΛst_nn
  let Camp : ℝ := T.weightNorm * Bσ * (1 + 1 * T.rowSumNorm * Bf) ^ s
  have hCamp : 0 ≤ Camp := mul_nonneg (mul_nonneg hWN hBσ)
    (pow_nonneg (add_nonneg zero_le_one (mul_nonneg (mul_nonneg zero_le_one hTN) hBf)) _)
  let Ar2 : ℝ := 1 + 6 / (r / 2) + 2 / (r / 2) ^ 2
  let Br2 : ℝ := 5 / 2 + 12 / (r / 2)
  have hAr2 : 0 ≤ Ar2 := by positivity
  have hBr2 : 0 ≤ Br2 := by positivity
  let Ar3 : ℝ := 1 + 6 / r + 2 / r ^ 2 + 22 / r ^ 3
  let Br3 : ℝ := 14 / 3 + 36 / r + 48 / r ^ 2 + 144 / r ^ 3
  have hAr3 : 0 ≤ Ar3 := by positivity
  have hBr3 : 0 ≤ Br3 := by positivity
  let c₁ : ℝ := (1 + (3 / 4 : ℝ) * (K : ℝ)) * (M₂ / 4) + M₃ / 8
  have hc₁ : 0 ≤ c₁ := by dsimp [c₁]; positivity
  let C1 : ℝ := Camp * ((Ar2 + Λst) * (Kε : ℝ) * c₁ + Br2 * M₃g + (Kε : ℝ) * Cst) + Cloc
  have hC1 : 0 ≤ C1 := by positivity
  let C1' : ℝ := max (M₂ / 4) C1
  have hC1' : 0 ≤ C1' := le_max_of_le_right hC1
  let C2 : ℝ := (1 + Λrk) * C1 +
    Camp * ((Ar2 + Λst) * (Kε : ℝ) * C1' + Br2 * M₃g + (Kε : ℝ) * Cst) + Cloc
  have hC2 : 0 ≤ C2 := by positivity
  let C2' : ℝ := max C1 C2
  have hC2' : 0 ≤ C2' := le_max_of_le_left hC1
  let C3 : ℝ := (1 + Λrk) * C2 +
    Camp * ((Ar2 + Λst) * (Kε : ℝ) * C2' + Br2 * M₃g + (Kε : ℝ) * Cst) + Cloc
  have hC3 : 0 ≤ C3 := by positivity
  let C0 : ℝ := max C1' (max C2 C3)
  have hC0 : 0 ≤ C0 := le_max_of_le_left hC1'
  let Λtot : ℝ := Λrk + Camp * ((Ar3 + Λst) * (Kε : ℝ))
  let Dtot : ℝ := Cloc + Camp * (Br3 * M₄ + (Kε : ℝ) * Cst)
  have hΛtot : 0 ≤ Λtot := add_nonneg hΛrk
    (mul_nonneg hCamp (mul_nonneg (add_nonneg hAr3 hΛst_nn) Kε.coe_nonneg))
  have hDtot : 0 ≤ Dtot := add_nonneg hCloc
    (mul_nonneg hCamp (add_nonneg (mul_nonneg hBr3 hM₄_nn) (mul_nonneg Kε.coe_nonneg hCst)))
  let Cnoise : ℝ := Real.exp (Λtot * (b - a) / r) * (C0 + (b - a) / r * Dtot)
  have hCnoise : 0 ≤ Cnoise := mul_nonneg (Real.exp_nonneg _)
    (add_nonneg hC0 (mul_nonneg (div_nonneg (sub_nonneg.mpr hab.le) hr.le) hDtot))
  refine ⟨hex4, Cnoise + Cex2, add_nonneg hCnoise hCex2, fun M grid h hh hh1 ha hb hgrid ↦ ?_⟩
  let y := storkNoise4Alg4Rollout T f g σ ε grid M (x (grid M))
  have hΔ_pos : ∀ k < M, 0 < grid (k + 1) - grid k := fun k hk ↦
    lt_of_lt_of_le (mul_pos hr hh) (hgrid k hk).1
  have hgi_R : ∀ {k : ℕ}, k ≤ M → grid k ∈ Metric.closedBall (0 : ℝ) R := fun hk ↦ by
    have hmem := grid_mem_Icc_alg4 ha hb hΔ_pos hk
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    exact (abs_le.mpr ⟨(neg_le_neg (le_max_left |a| |b|)).trans ((neg_abs_le a).trans hmem.1),
      hmem.2.trans ((le_abs_self b).trans (le_max_right |a| |b|))⟩).trans (le_max_right _ _)
  have hxi_R : ∀ {k : ℕ}, k ≤ M → x (grid k) ∈ Metric.closedBall (0 : E) R := fun {k} hk ↦ by
    have hmem := grid_mem_Icc_alg4 ha hb hΔ_pos hk
    rw [Metric.mem_closedBall, dist_zero_right]
    have hbx := hMx (grid k) hmem
    rw [Real.norm_eq_abs, abs_norm] at hbx
    exact hbx.trans ((le_max_left Mx 0).trans (le_max_left _ _))
  have h1 : ∀ (hM1 : 1 ≤ M), ‖y (M - 1) - x (grid (M - 1))‖ ≤ C1 * h ^ 2 := fun hM1 ↦
    alg4_startup_step1_le hExp hnc hnodes hv_def hv_lip' hε_lip haug hx' hx_cd2 hx_cd3
      hgeps_cd3 hr hCloc hBf hBσ hCst hM₃g_nn hc₁ hAr2 hBr2 hΛst_nn hΛrk hCamp rfl rfl rfl rfl
      rfl rfl rfl hM₂ hM₃ hM₃g hstage hf_bd hgσ_bd hloc hh hh1 ha hb hgrid hgi_R hxi_R hM1
  have h2 : ∀ (hM2 : 2 ≤ M), ‖y (M - 2) - x (grid (M - 2))‖ ≤ C2 * h ^ 2 := fun hM2 ↦
    alg4_startup_step2_le hExp hnc hnodes hv_def hv_lip' hε_lip haug hx' hx_cd2 hgeps_cd3 hr
      hCloc hBf hBσ hCst hM₃g_nn hC1 hC1' hAr2 hBr2 hΛst_nn hΛrk hCamp rfl rfl rfl rfl rfl rfl rfl
      hM₂ hM₃g hstage hf_bd hgσ_bd hloc hh hh1 ha hb hgrid hgi_R hxi_R hM2 (h1 (by omega))
  have h3 : ∀ (hM3 : 3 ≤ M), ‖y (M - 3) - x (grid (M - 3))‖ ≤ C3 * h ^ 2 := fun hM3 ↦
    alg4_startup_step3_le hExp hnc hnodes hv_def hv_lip' hε_lip haug hx' hgeps_cd3 hr hCloc hBf
      hBσ hCst hM₃g_nn hC2 hC2' hAr2 hBr2 hΛst_nn hΛrk hCamp rfl rfl rfl rfl rfl rfl rfl hM₃g
      hstage hf_bd hgσ_bd hloc hh hh1 ha hb hgrid hgi_R hxi_R hM3 (h1 (by omega)) (h2 (by omega))
  have hinit : ∀ k ≤ 3, ‖y (M - min k M) - x (grid (M - min k M))‖ ≤ C0 * h ^ 2 := by
    intro k hk
    set j := min k M
    have hj3 : j ≤ 3 := le_trans (min_le_left _ _) hk
    have hjM : j ≤ M := min_le_right k M
    interval_cases j
    · simp only [y, Nat.sub_zero, storkNoise4Alg4Rollout_of_le T f g σ ε grid M (x (grid M)) le_rfl,
        sub_self, norm_zero]
      exact mul_nonneg hC0 (sq_nonneg h)
    · exact (h1 hjM).trans (mul_le_mul_of_nonneg_right
        ((le_max_right (M₂ / 4) C1).trans (le_max_left _ _)) (sq_nonneg h))
    · exact (h2 hjM).trans (mul_le_mul_of_nonneg_right
        ((le_max_left C2 C3).trans (le_max_right _ _)) (sq_nonneg h))
    · exact (h3 hjM).trans (mul_le_mul_of_nonneg_right
        ((le_max_right C2 C3).trans (le_max_right _ _)) (sq_nonneg h))
  have hstep : ∀ m, 3 ≤ m → m < M →
      ‖y (M - (m + 1)) - x (grid (M - (m + 1)))‖ ≤
        (1 + h * Λtot) * maxBackErrAlg4 y x grid M m + Dtot * h ^ 3 := fun m hm hmM ↦
    alg4_main_step_le hExp hnc hnodes hv_def hv_lip' hε_lip haug hx' hgeps_cd4 hr hCloc hBf hBσ
      hCst hM₄_nn hBr3 rfl rfl rfl rfl rfl rfl rfl hM₄ hstage hf_bd hgσ_bd hloc hh hh1 ha hb
      hgrid hgi_R hxi_R hm hmM
  have hglobal : ‖y 0 - x (grid 0)‖ ≤ Cnoise * h ^ 2 :=
    maxBackErrAlg4_gronwall_le y x grid hr hh ha hb (fun i hi ↦ (hgrid i hi).1) hC0 hΛtot hDtot
      hinit hstep
  have hex : ‖storkExactRollout T v grid M (x (grid M)) 0 - x (grid 0)‖ ≤ Cex2 * h ^ 2 :=
    hexact2 M grid h hh hh1 ha hb fun i hi ↦ ⟨hΔ_pos i hi, (hgrid i hi).2⟩
  refine ⟨hglobal.trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCex2) (sq_nonneg h)), ?_⟩
  rw [← sub_add_sub_cancel (y 0) (x (grid 0)) (storkExactRollout T v grid M (x (grid M)) 0)]
  refine (norm_add_le _ _).trans ?_
  rw [norm_sub_rev (x (grid 0)) _]
  exact (add_le_add hglobal hex).trans_eq (by ring)

/-- Concrete Algorithm 4 **Theorem 1 (`thm:STORK_convergence`)** instantiation for `rock4Tableau5`.
-/
theorem stork4_rock4Tableau5_alg4_noise_dm_convergence {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E] {f g σ : ℝ → ℝ} {ε : E → ℝ → E}
    {x : ℝ → E} {K Kε : ℝ≥0} {a b r : ℝ} (hab : a < b) (hr : 0 < r)
    (hv_lip : LipschitzWith K (Function.uncurry fun t x ↦ dmDrift f g σ ε x t))
    (hε_lip : LipschitzWith Kε (Function.uncurry fun t x ↦ ε x t))
    (hf_cd : ContDiff ℝ 5 f) (hg_cd : ContDiff ℝ 5 g) (hσ_cd : ContDiff ℝ 5 σ)
    (hσ_ne : ∀ t : ℝ, σ t ≠ 0) (hε_cd : ContDiff ℝ 5 (Function.uncurry fun t x ↦ ε x t))
    (hx : ∀ t : ℝ, HasDerivAt x (dmDrift f g σ ε (x t) t) t) :
    (∃ Cex ≥ 0, ∀ (M : ℕ) (grid : ℕ → ℝ) (h : ℝ), 0 < h → h ≤ 1 → a ≤ grid 0 → grid M ≤ b →
      (∀ i < M, 0 < grid (i + 1) - grid i ∧ grid (i + 1) - grid i ≤ h) →
      ‖storkExactRollout rock4Tableau5 (fun t y ↦ dmDrift f g σ ε y t) grid M (x (grid M)) 0 -
          x (grid 0)‖ ≤ Cex * h ^ 4) ∧
    (∃ Cnoise ≥ 0, ∀ (M : ℕ) (grid : ℕ → ℝ) (h : ℝ), 0 < h → h ≤ 1 → a ≤ grid 0 → grid M ≤ b →
      (∀ i < M, r * h ≤ grid (i + 1) - grid i ∧ grid (i + 1) - grid i ≤ h) →
      ‖storkNoise4Alg4Rollout rock4Tableau5 f g σ ε grid M (x (grid M)) 0 - x (grid 0)‖ ≤
          Cnoise * h ^ 2 ∧
        ‖storkNoise4Alg4Rollout rock4Tableau5 f g σ ε grid M (x (grid M)) 0 -
            storkExactRollout rock4Tableau5 (fun t y ↦ dmDrift f g σ ε y t) grid M
              (x (grid M)) 0‖ ≤
          Cnoise * h ^ 2) :=
  stork4_alg4_noise_dm_convergence rock4Tableau5_isExplicit rock4Tableau5_isNodeConsistent
    rock4Tableau5_nodes_mem_Icc rock4Tableau5_isOrder_four hab hr hv_lip hε_lip hf_cd hg_cd hσ_cd
    hσ_ne hε_cd hx

/-! ### Joint 2D Non-Vacuity Witness for Algorithm 4 (`EuclideanSpace ℝ (Fin 2)`) -/

private lemma unitCircle2D_alg4_deriv (t : ℝ) :
    HasDerivAt unitCircle2D
      (dmDrift (fun _ ↦ -2) (fun _ ↦ 2) (fun _ ↦ 1) dmNoiseNonlin2D (unitCircle2D t) t) t := by
  have hd : HasDerivAt
      (fun u ↦ Real.cos u • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        Real.sin u • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
      (-Real.sin t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        Real.cos t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) t :=
    ((Real.hasDerivAt_cos t).smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add
      ((Real.hasDerivAt_sin t).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
  have huc : unitCircle2D = fun u ↦ Real.cos u • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      Real.sin u • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := funext unitCircle2D_def
  rw [huc]
  refine hd.congr_deriv ?_
  rw [dmDrift_apply, dmNoiseNonlin2D_def]
  have h0' : (Real.cos t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      Real.sin t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 = Real.cos t := by simp
  have h1' : (Real.cos t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      Real.sin t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 = Real.sin t := by simp
  dsimp only
  rw [h0', h1']
  simp only [sub_self, Real.sin_zero, add_zero, smul_add, smul_smul]
  norm_num
  module

private lemma dmNoiseNonlin2D_alg4_contDiff :
    ContDiff ℝ 5 (Function.uncurry fun t x ↦ dmNoiseNonlin2D x t) := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hp0 : ContDiff ℝ 5 (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦ q.2 0) :=
    p0.contDiff.comp contDiff_snd
  have hp1 : ContDiff ℝ 5 (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦ q.2 1) :=
    p1.contDiff.comp contDiff_snd
  have hcos : ContDiff ℝ 5 (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦ Real.cos q.1) :=
    (Real.contDiff_cos.of_le le_top).comp contDiff_fst
  have hsin : ContDiff ℝ 5 (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦ Real.sin q.1) :=
    (Real.contDiff_sin.of_le le_top).comp contDiff_fst
  have hc0 : ContDiff ℝ 5 (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      (2 * Real.cos q.1 - Real.sin q.1 + Real.sin (q.2 1 - Real.sin q.1)) / 2) :=
    (((contDiff_const.mul hcos).sub hsin).add
      ((Real.contDiff_sin.of_le le_top).comp (hp1.sub hsin))).div_const 2
  have hc1 : ContDiff ℝ 5 (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      (Real.cos q.1 + 2 * Real.sin q.1 + Real.sin (q.2 0 - Real.cos q.1)) / 2) :=
    ((hcos.add (contDiff_const.mul hsin)).add
      ((Real.contDiff_sin.of_le le_top).comp (hp0.sub hcos))).div_const 2
  have hfun : (Function.uncurry fun t x ↦ dmNoiseNonlin2D x t) =
      fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        ((2 * Real.cos q.1 - Real.sin q.1 + Real.sin (q.2 1 - Real.sin q.1)) / 2) •
            EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          ((Real.cos q.1 + 2 * Real.sin q.1 + Real.sin (q.2 0 - Real.cos q.1)) / 2) •
            EuclideanSpace.single (1 : Fin 2) (1 : ℝ) :=
    funext fun q ↦ dmNoiseNonlin2D_def q.2 q.1
  rw [hfun]
  exact (hc0.smul contDiff_const).add (hc1.smul contDiff_const)

private lemma dmNoiseNonlin2D_alg4_lipschitz :
    LipschitzWith 6 (Function.uncurry fun t x ↦ dmNoiseNonlin2D x t) := by
  refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
  rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair, dist_eq_norm, dist_eq_norm,
    Prod.norm_def, Real.norm_eq_abs]
  change ‖dmNoiseNonlin2D p.2 p.1 - dmNoiseNonlin2D q.2 q.1‖ ≤
    (6 : ℝ≥0) * max |p.1 - q.1| ‖p.2 - q.2‖
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  have hb0 : ‖e0‖ ≤ 1 := by simp [e0, PiLp.norm_single]
  have hb1 : ‖e1‖ ≤ 1 := by simp [e1, PiLp.norm_single]
  have hp0 : |p.2 0 - q.2 0| ≤ ‖p.2 - q.2‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p.2 - q.2) 0
  have hp1 : |p.2 1 - q.2 1| ≤ ‖p.2 - q.2‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p.2 - q.2) 1
  have hcos : |Real.cos p.1 - Real.cos q.1| ≤ |p.1 - q.1| := by
    simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul p.1 q.1
  have hsin : |Real.sin p.1 - Real.sin q.1| ≤ |p.1 - q.1| := by
    simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul p.1 q.1
  have hs0 : |Real.sin (p.2 1 - Real.sin p.1) - Real.sin (q.2 1 - Real.sin q.1)| ≤
      ‖p.2 - q.2‖ + |p.1 - q.1| := by
    have h1 := Real.lipschitzWith_sin.dist_le_mul (p.2 1 - Real.sin p.1) (q.2 1 - Real.sin q.1)
    simp only [Real.dist_eq, NNReal.coe_one, one_mul] at h1
    have h2 : |(p.2 1 - Real.sin p.1) - (q.2 1 - Real.sin q.1)| ≤ |p.2 1 - q.2 1| +
        |Real.sin p.1 - Real.sin q.1| := by
      rw [show (p.2 1 - Real.sin p.1) - (q.2 1 - Real.sin q.1) =
        (p.2 1 - q.2 1) - (Real.sin p.1 - Real.sin q.1) by ring]
      exact abs_sub _ _
    exact h1.trans (h2.trans (add_le_add hp1 hsin))
  have hs1 : |Real.sin (p.2 0 - Real.cos p.1) - Real.sin (q.2 0 - Real.cos q.1)| ≤
      ‖p.2 - q.2‖ + |p.1 - q.1| := by
    have h1 := Real.lipschitzWith_sin.dist_le_mul (p.2 0 - Real.cos p.1) (q.2 0 - Real.cos q.1)
    simp only [Real.dist_eq, NNReal.coe_one, one_mul] at h1
    have h2 : |(p.2 0 - Real.cos p.1) - (q.2 0 - Real.cos q.1)| ≤ |p.2 0 - q.2 0| +
        |Real.cos p.1 - Real.cos q.1| := by
      rw [show (p.2 0 - Real.cos p.1) - (q.2 0 - Real.cos q.1) =
        (p.2 0 - q.2 0) - (Real.cos p.1 - Real.cos q.1) by ring]
      exact abs_sub _ _
    exact h1.trans (h2.trans (add_le_add hp0 hcos))
  let a0 := (2 * Real.cos p.1 - Real.sin p.1 + Real.sin (p.2 1 - Real.sin p.1)) / 2 -
    (2 * Real.cos q.1 - Real.sin q.1 + Real.sin (q.2 1 - Real.sin q.1)) / 2
  let a1 := (Real.cos p.1 + 2 * Real.sin p.1 + Real.sin (p.2 0 - Real.cos p.1)) / 2 -
    (Real.cos q.1 + 2 * Real.sin q.1 + Real.sin (q.2 0 - Real.cos q.1)) / 2
  have hsplit : dmNoiseNonlin2D p.2 p.1 - dmNoiseNonlin2D q.2 q.1 = a0 • e0 + a1 • e1 := by
    rw [dmNoiseNonlin2D_def, dmNoiseNonlin2D_def]
    dsimp only [a0, a1, e0, e1]
    module
  have htwo : |(2 : ℝ)| = 2 := by norm_num
  have ha0 : |a0| ≤ 2 * |p.1 - q.1| + ‖p.2 - q.2‖ / 2 := by
    have hrew : a0 = ((Real.cos p.1 - Real.cos q.1) - ((Real.sin p.1 - Real.sin q.1) / 2)) +
        (Real.sin (p.2 1 - Real.sin p.1) - Real.sin (q.2 1 - Real.sin q.1)) / 2 := by
      dsimp [a0]; ring
    have h1 : |(Real.cos p.1 - Real.cos q.1) - ((Real.sin p.1 - Real.sin q.1) / 2)| ≤
        |p.1 - q.1| + |p.1 - q.1| / 2 := by
      refine (abs_sub _ _).trans (add_le_add hcos ?_)
      rw [abs_div, htwo]; exact div_le_div_of_nonneg_right hsin zero_le_two
    have h2 : |(Real.sin (p.2 1 - Real.sin p.1) - Real.sin (q.2 1 - Real.sin q.1)) / 2| ≤
        ‖p.2 - q.2‖ / 2 + |p.1 - q.1| / 2 := by
      rw [abs_div, htwo]; exact (div_le_div_of_nonneg_right hs0 zero_le_two).trans_eq (by ring)
    rw [hrew]; exact ((abs_add_le _ _).trans (add_le_add h1 h2)).trans_eq (by ring)
  have ha1 : |a1| ≤ 2 * |p.1 - q.1| + ‖p.2 - q.2‖ / 2 := by
    have hrew : a1 = (((Real.cos p.1 - Real.cos q.1) / 2) + (Real.sin p.1 - Real.sin q.1)) +
        (Real.sin (p.2 0 - Real.cos p.1) - Real.sin (q.2 0 - Real.cos q.1)) / 2 := by
      dsimp [a1]; ring
    have h1 : |((Real.cos p.1 - Real.cos q.1) / 2) + (Real.sin p.1 - Real.sin q.1)| ≤
        |p.1 - q.1| / 2 + |p.1 - q.1| := by
      refine (abs_add_le _ _).trans (add_le_add ?_ hsin)
      rw [abs_div, htwo]; exact div_le_div_of_nonneg_right hcos zero_le_two
    have h2 : |(Real.sin (p.2 0 - Real.cos p.1) - Real.sin (q.2 0 - Real.cos q.1)) / 2| ≤
        ‖p.2 - q.2‖ / 2 + |p.1 - q.1| / 2 := by
      rw [abs_div, htwo]; exact (div_le_div_of_nonneg_right hs1 zero_le_two).trans_eq (by ring)
    rw [hrew]; exact ((abs_add_le _ _).trans (add_le_add h1 h2)).trans_eq (by ring)
  rw [hsplit]; refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  calc |a0| * ‖e0‖ + |a1| * ‖e1‖ ≤ |a0| * 1 + |a1| * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left hb0 (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hb1 (abs_nonneg _))
    _ = |a0| + |a1| := by ring
    _ ≤ 4 * |p.1 - q.1| + ‖p.2 - q.2‖ := by linarith
    _ ≤ 4 * max |p.1 - q.1| ‖p.2 - q.2‖ + max |p.1 - q.1| ‖p.2 - q.2‖ := by
        linarith [le_max_left |p.1 - q.1| ‖p.2 - q.2‖, le_max_right |p.1 - q.1| ‖p.2 - q.2‖]
    _ ≤ (6 : ℝ≥0) * max |p.1 - q.1| ‖p.2 - q.2‖ := by
        norm_num; nlinarith [le_max_left |p.1 - q.1| ‖p.2 - q.2‖, abs_nonneg (p.1 - q.1)]

/-- **Joint Non-Vacuity Witness (Algorithm 4 Noise-DM STORK-4)**: instantiates
`stork4_rock4Tableau5_alg4_noise_dm_convergence` on `EuclideanSpace ℝ (Fin 2)` with `f = -2`,
`g = 2`, `σ = 1`, nonlinear `dmNoiseNonlin2D`, and exact solution `unitCircle2D` on `[0, 1]`. -/
theorem stork_alg4_noise_dm_nonvacuous_example :
    (∃ Cex ≥ 0, ∀ (M : ℕ) (grid : ℕ → ℝ) (h : ℝ), 0 < h → h ≤ 1 → 0 ≤ grid 0 → grid M ≤ 1 →
      (∀ i < M, 0 < grid (i + 1) - grid i ∧ grid (i + 1) - grid i ≤ h) →
      ‖storkExactRollout rock4Tableau5
          (fun t y ↦ dmDrift (fun _ ↦ -2) (fun _ ↦ 2) (fun _ ↦ 1) dmNoiseNonlin2D y t)
          grid M (unitCircle2D (grid M)) 0 - unitCircle2D (grid 0)‖ ≤ Cex * h ^ 4) ∧
    (∃ Cnoise ≥ 0, ∀ (M : ℕ) (grid : ℕ → ℝ) (h : ℝ), 0 < h → h ≤ 1 → 0 ≤ grid 0 → grid M ≤ 1 →
      (∀ i < M, (1 / 2 : ℝ) * h ≤ grid (i + 1) - grid i ∧ grid (i + 1) - grid i ≤ h) →
      ‖storkNoise4Alg4Rollout rock4Tableau5 (fun _ ↦ -2) (fun _ ↦ 2) (fun _ ↦ 1) dmNoiseNonlin2D
          grid M (unitCircle2D (grid M)) 0 - unitCircle2D (grid 0)‖ ≤ Cnoise * h ^ 2 ∧
        ‖storkNoise4Alg4Rollout rock4Tableau5 (fun _ ↦ -2) (fun _ ↦ 2) (fun _ ↦ 1) dmNoiseNonlin2D
            grid M (unitCircle2D (grid M)) 0 -
            storkExactRollout rock4Tableau5
              (fun t y ↦ dmDrift (fun _ ↦ -2) (fun _ ↦ 2) (fun _ ↦ 1) dmNoiseNonlin2D y t)
              grid M (unitCircle2D (grid M)) 0‖ ≤ Cnoise * h ^ 2) := by
  have hv_lip : LipschitzWith 14
      (Function.uncurry fun t x ↦
        dmDrift (fun _ ↦ -2) (fun _ ↦ 2) (fun _ ↦ 1) dmNoiseNonlin2D x t) := by
    refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
    rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair, dist_eq_norm, dist_eq_norm,
      Prod.norm_def, Real.norm_eq_abs]
    change ‖dmDrift (fun _ ↦ -2) (fun _ ↦ 2) (fun _ ↦ 1) dmNoiseNonlin2D p.2 p.1 -
        dmDrift (fun _ ↦ -2) (fun _ ↦ 2) (fun _ ↦ 1) dmNoiseNonlin2D q.2 q.1‖ ≤
      (14 : ℝ≥0) * max |p.1 - q.1| ‖p.2 - q.2‖
    have h1 : ‖(-2 : ℝ) • (p.2 - q.2)‖ ≤ 2 * max |p.1 - q.1| ‖p.2 - q.2‖ := by
      rw [norm_smul, Real.norm_eq_abs, show |(-2 : ℝ)| = 2 by norm_num]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
    have h2 := dmNoiseNonlin2D_alg4_lipschitz.dist_le_mul p q
    rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair, dist_eq_norm, dist_eq_norm,
      Prod.norm_def, Real.norm_eq_abs] at h2
    have hdiff : dmDrift (fun _ ↦ -2) (fun _ ↦ 2) (fun _ ↦ 1) dmNoiseNonlin2D p.2 p.1 -
        dmDrift (fun _ ↦ -2) (fun _ ↦ 2) (fun _ ↦ 1) dmNoiseNonlin2D q.2 q.1 =
        (-2 : ℝ) • (p.2 - q.2) +
          (2 : ℝ) • (dmNoiseNonlin2D p.2 p.1 - dmNoiseNonlin2D q.2 q.1) := by
      simp only [dmDrift_apply]
      norm_num
      module
    rw [hdiff]
    have h2' : ‖(2 : ℝ) • (dmNoiseNonlin2D p.2 p.1 - dmNoiseNonlin2D q.2 q.1)‖ ≤
        12 * max |p.1 - q.1| ‖p.2 - q.2‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos two_pos]
      norm_num at h2
      linarith
    refine (norm_add_le _ _).trans ?_
    have h14 : ((14 : ℝ≥0) : ℝ) = 2 + 12 := by norm_num
    rw [h14, add_mul]
    exact add_le_add h1 h2'
  exact stork4_rock4Tableau5_alg4_noise_dm_convergence (K := 14) (Kε := 6) (a := 0) (b := 1)
    (r := 1 / 2) zero_lt_one (by norm_num) hv_lip dmNoiseNonlin2D_alg4_lipschitz contDiff_const
    contDiff_const contDiff_const (fun _ ↦ one_ne_zero) dmNoiseNonlin2D_alg4_contDiff
    unitCircle2D_alg4_deriv

end Papers.arxiv_2505_24210
