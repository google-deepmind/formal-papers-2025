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
public import Papers.arxiv_2505_24210.AlgorithmsAndTaylor

import PaperLib.NumericalAnalysis.TimeIntegration.DiscreteGronwall
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Perturbation, Divided-Difference, and Grönwall Bounds for Noise-DM STORK-4

Auxiliary Taylor, divided-difference, stage-perturbation, one-step `dmNoiseStepNonauto`, and
backward discrete Grönwall lemmas supporting `Papers.«arxiv-2505.24210».NoiseAlg4Convergence`.

## Source correspondence

* `arXiv:2505.24210v2` (`iclr2026_conference.tex`), Appendix E (`app:alg`) and Appendix F
  (`app:proof`), supporting the initial `v1` preprint `alg:STORK_noise_main` rollout in
  `NoiseAlg4`.
-/

public section

namespace Papers.arxiv_2505_24210

open NumericalAnalysis
open scoped NNReal

/-! ### Backward Divided-Difference and Start-Up Half-Step Bounds -/

private lemma dd2_neg {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s₀ s₁ s₂ : ℝ) (g₀ g₁ g₂ : E) :
    dd2 (-s₀) (-s₁) (-s₂) g₀ g₁ g₂ = dd2 s₀ s₁ s₂ g₀ g₁ g₂ := by
  simp only [dd2_apply]
  have h1 : (-s₂) - (-s₀) = -(s₂ - s₀) := by ring
  have h2 : (-s₂) - (-s₁) = -(s₂ - s₁) := by ring
  have h3 : (-s₁) - (-s₀) = -(s₁ - s₀) := by ring
  rw [h1, h2, h3, inv_neg, inv_neg, inv_neg]
  module

private lemma ddDeriv1_neg {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s₀ s₁ s₂ : ℝ) (g₀ g₁ g₂ : E) :
    ddDeriv1 (-s₀) (-s₁) (-s₂) g₀ g₁ g₂ = -ddDeriv1 s₀ s₁ s₂ g₀ g₁ g₂ := by
  simp only [ddDeriv1_apply, dd2_neg]
  have h3 : (-s₁) - (-s₀) = -(s₁ - s₀) := by ring
  rw [h3, inv_neg]
  module

private lemma ddDeriv2_neg {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s₀ s₁ s₂ : ℝ) (g₀ g₁ g₂ : E) :
    ddDeriv2 (-s₀) (-s₁) (-s₂) g₀ g₁ g₂ = ddDeriv2 s₀ s₁ s₂ g₀ g₁ g₂ := by
  simp only [ddDeriv2_apply, dd2_neg]

open scoped Pointwise in
/-- Backward-node `O(h^3 + δ / r^2)` bound for `taylorVelocity2` built from 3-point Newton
divided differences on decreasing nodes `s₂ < s₁ < s₀` (initial `v1` `alg:STORK_noise_main`). -/
lemma norm_taylorVelocity2_dd_sub_le_neg {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : ℝ → E} {a b s₀ s₁ s₂ dt r h δ M₃ : ℝ} {g₀' g₁' g₂' : E}
    (hr : 0 < r) (hh : 0 < h) (ha : a ≤ s₂) (hb : s₀ ≤ b)
    (h01 : r * h ≤ s₀ - s₁) (h12 : r * h ≤ s₁ - s₂) (h02 : s₀ - s₂ ≤ 2 * h)
    (hdt_mem : s₀ + dt ∈ Set.Icc a b) (hdt : |dt| ≤ h)
    (hg0 : ‖g₀' - g s₀‖ ≤ δ) (hg1 : ‖g₁' - g s₁‖ ≤ δ) (hg2 : ‖g₂' - g s₂‖ ≤ δ)
    (hg : ContDiffOn ℝ 3 g (Set.Icc a b))
    (hM₃ : ∀ t ∈ Set.Icc a b, ‖iteratedDerivWithin 3 g (Set.Icc a b) t‖ ≤ M₃) :
    ‖taylorVelocity2 g₀' (ddDeriv1 s₀ s₁ s₂ g₀' g₁' g₂')
        (ddDeriv2 s₀ s₁ s₂ g₀' g₁' g₂') dt - g (s₀ + dt)‖ ≤
      (1 + 6 / r + 2 / r ^ 2) * δ + (5 / 2 + 12 / r) * M₃ * h ^ 3 := by
  let gRev : ℝ → E := fun u ↦ g (0 - u)
  have hmaps : Set.MapsTo (fun u : ℝ ↦ (0 : ℝ) - u) (Set.Icc (-b) (-a)) (Set.Icc a b) :=
    fun _ hu ↦ ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hgRev : ContDiffOn ℝ 3 gRev (Set.Icc (-b) (-a)) :=
    hg.comp (contDiff_const.sub contDiff_id).contDiffOn hmaps
  have hderiv : ∀ u ∈ Set.Icc (-b) (-a),
      ‖iteratedDerivWithin 3 gRev (Set.Icc (-b) (-a)) u‖ ≤ M₃ := fun u hu ↦ by
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin]
    change ‖(iteratedFDerivWithin ℝ 3 (fun z ↦ g (0 - z)) (Set.Icc (-b) (-a)) u)
        (fun _ ↦ 1)‖ ≤ M₃
    rw [iteratedFDerivWithin_comp_const_sub (𝕜 := ℝ) (f := g) (s := Set.Icc (-b) (-a)) 3 0,
      smul_apply,
      show (0 : ℝ) +ᵥ -Set.Icc (-b) (-a) = Set.Icc a b by
        ext x; simp only [zero_vadd, Set.mem_neg, Set.mem_Icc]
        constructor <;> intro hx <;> constructor <;> linarith [hx.1, hx.2],
      ← iteratedDerivWithin_eq_iteratedFDerivWithin, norm_smul, norm_pow, norm_neg, norm_one,
      one_pow, one_mul]
    simpa using hM₃ (0 - u) (hmaps hu)
  have hbd := norm_taylorVelocity2_dd_sub_le (g := gRev) (a := -b) (b := -a)
    (s₀ := -s₀) (s₁ := -s₁) (s₂ := -s₂) (dt := -dt) hr hh (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)
    ⟨by linarith [hdt_mem.2], by linarith [hdt_mem.1]⟩ (by simpa [abs_neg] using hdt)
    (by simpa [gRev] using hg0) (by simpa [gRev] using hg1) (by simpa [gRev] using hg2)
    hgRev hderiv
  have htv : taylorVelocity2 g₀' (ddDeriv1 (-s₀) (-s₁) (-s₂) g₀' g₁' g₂')
      (ddDeriv2 (-s₀) (-s₁) (-s₂) g₀' g₁' g₂') (-dt) =
      taylorVelocity2 g₀' (ddDeriv1 s₀ s₁ s₂ g₀' g₁' g₂')
        (ddDeriv2 s₀ s₁ s₂ g₀' g₁' g₂') dt := by
    simp only [taylorVelocity2_apply, ddDeriv1_neg, ddDeriv2_neg]
    module
  have hgev : gRev (-s₀ + -dt) = g (s₀ + dt) := by
    dsimp only [gRev]
    ring_nf
  rwa [htv, hgev] at hbd

/-- Second-order `O(h^2)` accuracy of the `v1` half-step midpoint predictor `startUpHalfStep`
(initial `v1` `alg:STORK_noise_main` / `alg:preprocessing`). -/
lemma norm_startUpHalfStep_sub_sol_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {v : ℝ → E → E} {x : ℝ → E} {a b tM hM h M₂ : ℝ}
    (hhM_pos : 0 < hM) (hhM_le : hM ≤ h) (ha : a ≤ tM - hM) (hb : tM ≤ b)
    (hx_cd : ContDiffOn ℝ 2 x (Set.Icc a b))
    (hx_ode : ∀ t ∈ Set.Icc a b, HasDerivWithinAt x (v t (x t)) (Set.Icc a b) t)
    (hM₂ : ∀ t ∈ Set.Icc a b, ‖iteratedDerivWithin 2 x (Set.Icc a b) t‖ ≤ M₂) :
    ‖startUpHalfStep v tM hM (x tM) - x (tM - (1 / 2 : ℝ) * hM)‖ ≤ (M₂ / 4) * h ^ 2 := by
  have hab : a < b := by linarith
  have htM : tM ∈ Set.Icc a b := ⟨by linarith, hb⟩
  have hM₂_nn : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ tM htM)
  have hdv := (hx_ode tM htM).derivWithin ((uniqueDiffOn_Icc hab).uniqueDiffWithinAt htM)
  have hr := norm_sub_taylorSum_one_le hx_cd htM (dt := -((1 / 2 : ℝ) * hM))
    ⟨by linarith, by linarith⟩ hM₂
  rw [norm_sub_rev, hdv, neg_smul, ← sub_eq_add_neg, ← sub_eq_add_neg, abs_neg,
    abs_of_pos (by positivity)] at hr
  rw [startUpHalfStep_apply]
  have hbd : M₂ * (1 / 2 * hM) ^ 2 ≤ (M₂ / 4) * h ^ 2 := by
    have hsq : (1 / 2 * hM) ^ 2 ≤ (1 / 2 * h) ^ 2 := by gcongr
    exact (mul_le_mul_of_nonneg_left hsq hM₂_nn).trans_eq (by ring)
  exact hr.trans hbd

/-! ### Lipschitz, Smoothness, Mesh, and Stage-Perturbation Helpers -/

/-- Spatial Lipschitz bound extracted from `LipschitzWith K (Function.uncurry v)`. -/
lemma lip_fst_alg4 {E : Type*} [NormedAddCommGroup E] {v : ℝ → E → E} {K : ℝ≥0}
    (hv : LipschitzWith K (Function.uncurry v)) (t : ℝ) (u₁ u₂ : E) :
    ‖v t u₁ - v t u₂‖ ≤ (K : ℝ) * ‖u₁ - u₂‖ := by
  simpa [Function.uncurry_apply_pair, Prod.dist_eq, dist_eq_norm] using
    hv.dist_le_mul (t, u₁) (t, u₂)

/-- `C^{m+1}` smoothness of global ODE solutions lifted via `augmentField` and
`TauCeti.contDiff_flowOfLipschitz`. -/
lemma contDiff_integralCurve_alg4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {v : ℝ → E → E} {K : ℝ≥0} {m : ℕ}
    (hv : LipschitzWith K (Function.uncurry v))
    (hv_cd : ContDiff ℝ (m + 1) (Function.uncurry v)) {x : ℝ → E}
    (hx : ∀ t : ℝ, HasDerivAt x (v t (x t)) t) : ContDiff ℝ (m + 1) x := by
  have haug := lipschitzWith_augmentField hv
  have hflow := TauCeti.contDiff_flowOfLipschitz m (augmentField v) haug
    (contDiff_augmentField hv_cd)
  have hx_eq : x = fun t ↦ (TauCeti.flowOfLipschitz (augmentField v) haug t (x 0, 0)).1 := by
    ext t
    simpa using integralCurve_eq_flowOfLipschitz_augmentField haug hx 0 t
  rw [hx_eq]
  exact contDiff_fst.comp (hflow.comp (contDiff_id.prodMk contDiff_const))

/-- Existence of a nonnegative uniform bound on `‖iteratedDerivWithin k g (Icc a b) t‖`. -/
lemma exists_bound_derivWithin_Icc_alg4 {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : ℝ → E} {n k : ℕ} (hk : k ≤ n)
    (hg : ContDiff ℝ (n : WithTop ℕ∞) g) (a b : ℝ) (hab : a < b) :
    ∃ M ≥ 0, ∀ t ∈ Set.Icc a b, ‖iteratedDerivWithin k g (Set.Icc a b) t‖ ≤ M := by
  have hcont : ContinuousOn (fun t ↦ ‖iteratedDerivWithin k g (Set.Icc a b) t‖) (Set.Icc a b) :=
    (hg.contDiffOn.continuousOn_iteratedDerivWithin (by exact_mod_cast hk)
      (uniqueDiffOn_Icc hab)).norm
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨max M 0, le_max_right _ _, fun t ht ↦ ?_⟩
  have hb := hM t ht
  rw [Real.norm_eq_abs, abs_norm] at hb
  exact hb.trans (le_max_left _ _)

/-- Existence of a nonnegative uniform bound on `|f t|` over `[a, b]`. -/
lemma exists_bound_abs_Icc_alg4 (a b : ℝ) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) : ∃ B ≥ 0, ∀ t ∈ Set.Icc a b, |f t| ≤ B := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.abs
  refine ⟨max B 0, le_max_right _ _, fun t ht ↦ ?_⟩
  have hb := hB t ht
  rw [Real.norm_eq_abs, abs_abs] at hb
  exact hb.trans (le_max_left _ _)

/-- Monotonicity of strictly increasing grid sequences on `[0, M]`. -/
lemma grid_mono_alg4 {grid : ℕ → ℝ} {M : ℕ}
    (hgrid : ∀ i < M, 0 < grid (i + 1) - grid i) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ M) :
    grid i ≤ grid j := by
  induction hij with
  | refl => exact le_rfl
  | @step m _ ih => linarith [ih (by omega), hgrid m (by omega)]

/-- Containment of grid points `grid i` (`i ≤ M`) inside `[a, b]`. -/
lemma grid_mem_Icc_alg4 {grid : ℕ → ℝ} {M : ℕ} {a b : ℝ} (ha : a ≤ grid 0)
    (hb : grid M ≤ b) (hgrid : ∀ i < M, 0 < grid (i + 1) - grid i) {i : ℕ} (hi : i ≤ M) :
    grid i ∈ Set.Icc a b :=
  ⟨ha.trans (grid_mono_alg4 hgrid (Nat.zero_le i) hi),
    (grid_mono_alg4 hgrid hi le_rfl).trans hb⟩

/-- Stage-wise Lipschitz sensitivity of `ButcherTableau.explicitStagesNonauto` with respect to the
initial state. -/
lemma norm_explicitStagesNonauto_sub_alg4 {s : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (T : ButcherTableau s) {v : ℝ → E → E} {K t₀ h : ℝ} (hK : 0 ≤ K)
    (hv : ∀ t : ℝ, ∀ u₁ u₂ : E, ‖v t u₁ - v t u₂‖ ≤ K * ‖u₁ - u₂‖) (u₁ u₂ : E) (i : Fin s) :
    ‖T.explicitStagesNonauto v t₀ h u₁ i - T.explicitStagesNonauto v t₀ h u₂ i‖ ≤
      (1 + |h| * T.rowSumNorm * K) ^ i.1 * ‖u₁ - u₂‖ := by
  let α : ℝ := |h| * T.rowSumNorm * K
  have hα : 0 ≤ α := mul_nonneg (mul_nonneg (abs_nonneg h) T.rowSumNorm_nonneg) hK
  suffices hrec : ∀ k : ℕ, ∀ m : Fin s, m.1 = k →
      ‖T.explicitStagesNonauto v t₀ h u₁ m - T.explicitStagesNonauto v t₀ h u₂ m‖ ≤
        (1 + α) ^ m.1 * ‖u₁ - u₂‖ from hrec i.1 i rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro m hm
    rcases Nat.eq_zero_or_pos m.1 with hm0 | hm_pos
    · rw [ButcherTableau.explicitStagesNonauto_apply, ButcherTableau.explicitStagesNonauto_apply,
        hm0, pow_zero, one_mul]
      simp
    · have hsub : T.explicitStagesNonauto v t₀ h u₁ m - T.explicitStagesNonauto v t₀ h u₂ m =
          (u₁ - u₂) + h • ∑ j : Fin s, if j.1 < m.1 then
            T.matrix m j • (v (t₀ + h * T.nodes j) (T.explicitStagesNonauto v t₀ h u₁ j) -
              v (t₀ + h * T.nodes j) (T.explicitStagesNonauto v t₀ h u₂ j)) else 0 := by
        rw [ButcherTableau.explicitStagesNonauto_apply, ButcherTableau.explicitStagesNonauto_apply,
          add_sub_add_comm, ← smul_sub, ← Finset.sum_sub_distrib]
        congr 2
        exact Finset.sum_congr rfl fun j _ ↦ by by_cases hj : j.1 < m.1 <;> simp [hj, smul_sub]
      have hterm : ∀ j : Fin s, ‖if j.1 < m.1 then
            T.matrix m j • (v (t₀ + h * T.nodes j) (T.explicitStagesNonauto v t₀ h u₁ j) -
              v (t₀ + h * T.nodes j) (T.explicitStagesNonauto v t₀ h u₂ j)) else 0‖ ≤
          |T.matrix m j| * (K * ((1 + α) ^ (m.1 - 1) * ‖u₁ - u₂‖)) := fun j ↦ by
        by_cases hj : j.1 < m.1
        · rw [ite_eq_left hj, norm_smul, Real.norm_eq_abs]
          refine mul_le_mul_of_nonneg_left ((hv _ _ _).trans (mul_le_mul_of_nonneg_left ?_ hK))
            (abs_nonneg _)
          have hp := pow_le_pow_right₀ (by linarith [hα] : 1 ≤ 1 + α) (Nat.le_pred_of_lt hj)
          exact (ih j.1 (hm ▸ hj) j rfl).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
        · rw [ite_eq_right hj, norm_zero]
          exact mul_nonneg (abs_nonneg _)
            (mul_nonneg hK (mul_nonneg (pow_nonneg (by linarith [hα]) _) (norm_nonneg _)))
      have hsum : ‖∑ j : Fin s, if j.1 < m.1 then
            T.matrix m j • (v (t₀ + h * T.nodes j) (T.explicitStagesNonauto v t₀ h u₁ j) -
              v (t₀ + h * T.nodes j) (T.explicitStagesNonauto v t₀ h u₂ j)) else 0‖ ≤
          T.rowSumNorm * (K * ((1 + α) ^ (m.1 - 1) * ‖u₁ - u₂‖)) := by
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ hterm j).trans ?_)
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (T.sum_abs_matrix_le_rowSumNorm m)
          (mul_nonneg hK (mul_nonneg (pow_nonneg (by linarith [hα]) _) (norm_nonneg _)))
      have htri := hsub ▸ norm_add_le (u₁ - u₂) (h • ∑ j : Fin s, if j.1 < m.1 then
        T.matrix m j • (v (t₀ + h * T.nodes j) (T.explicitStagesNonauto v t₀ h u₁ j) -
          v (t₀ + h * T.nodes j) (T.explicitStagesNonauto v t₀ h u₂ j)) else 0)
      rw [norm_smul, Real.norm_eq_abs] at htri
      have hm_succ : (1 + α) ^ m.1 = (1 + α) ^ (m.1 - 1) * (1 + α) := by
        rw [← pow_succ, Nat.sub_add_cancel hm_pos]
      have h1 : ‖u₁ - u₂‖ ≤ (1 + α) ^ (m.1 - 1) * ‖u₁ - u₂‖ :=
        le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (by linarith [hα]))
      have hbd : ‖u₁ - u₂‖ + |h| * (T.rowSumNorm * (K * ((1 + α) ^ (m.1 - 1) * ‖u₁ - u₂‖))) ≤
          (1 + α) ^ m.1 * ‖u₁ - u₂‖ := by
        rw [hm_succ]
        have hstep : ‖u₁ - u₂‖ + α * ((1 + α) ^ (m.1 - 1) * ‖u₁ - u₂‖) ≤
            (1 + α) ^ (m.1 - 1) * (1 + α) * ‖u₁ - u₂‖ := by linarith
        linarith [show |h| * (T.rowSumNorm * (K * ((1 + α) ^ (m.1 - 1) * ‖u₁ - u₂‖))) =
          α * ((1 + α) ^ (m.1 - 1) * ‖u₁ - u₂‖) by dsimp only [α]; ring]
      exact htri.trans
        ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum (abs_nonneg h))).trans hbd)

/-- One-step Lipschitz stability of `ButcherTableau.explicitStepNonauto` with respect to the
initial state. -/
lemma norm_explicitStepNonauto_sub_alg4 {s : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (T : ButcherTableau s) {v : ℝ → E → E} {K : ℝ} (t₀ : ℝ) {h h₀ : ℝ}
    (hK : 0 ≤ K) (hh : |h| ≤ h₀) (hv : ∀ t : ℝ, ∀ u₁ u₂ : E, ‖v t u₁ - v t u₂‖ ≤ K * ‖u₁ - u₂‖)
    (u₁ u₂ : E) :
    ‖T.explicitStepNonauto v t₀ h u₁ - T.explicitStepNonauto v t₀ h u₂‖ ≤
      (1 + |h| * (T.weightNorm * K * (1 + h₀ * T.rowSumNorm * K) ^ s)) * ‖u₁ - u₂‖ := by
  have hh₀ : 0 ≤ h₀ := (abs_nonneg h).trans hh
  have hTN := T.rowSumNorm_nonneg
  have hα_le : 1 + |h| * T.rowSumNorm * K ≤ 1 + h₀ * T.rowSumNorm * K := by
    have : |h| * T.rowSumNorm * K ≤ h₀ * T.rowSumNorm * K :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh hTN) hK
    linarith
  have hα_nn : 0 ≤ 1 + |h| * T.rowSumNorm * K :=
    add_nonneg zero_le_one (mul_nonneg (mul_nonneg (abs_nonneg h) hTN) hK)
  have hα₀_ge : 1 ≤ 1 + h₀ * T.rowSumNorm * K := by
    linarith [mul_nonneg (mul_nonneg hh₀ hTN) hK]
  have hsub : T.explicitStepNonauto v t₀ h u₁ - T.explicitStepNonauto v t₀ h u₂ =
      (u₁ - u₂) + h • ∑ i : Fin s, T.weights i •
        (v (t₀ + h * T.nodes i) (T.explicitStagesNonauto v t₀ h u₁ i) -
          v (t₀ + h * T.nodes i) (T.explicitStagesNonauto v t₀ h u₂ i)) := by
    rw [ButcherTableau.explicitStepNonauto_eq_add_smul,
      ButcherTableau.explicitStepNonauto_eq_add_smul, add_sub_add_comm, ← smul_sub,
      ← Finset.sum_sub_distrib]
    congr 2
    exact Finset.sum_congr rfl fun i _ ↦ (smul_sub _ _ _).symm
  have hsum : ‖∑ i : Fin s, T.weights i •
        (v (t₀ + h * T.nodes i) (T.explicitStagesNonauto v t₀ h u₁ i) -
          v (t₀ + h * T.nodes i) (T.explicitStagesNonauto v t₀ h u₂ i))‖ ≤
      T.weightNorm * K * (1 + h₀ * T.rowSumNorm * K) ^ s * ‖u₁ - u₂‖ := by
    calc
      ‖∑ i : Fin s, T.weights i •
          (v (t₀ + h * T.nodes i) (T.explicitStagesNonauto v t₀ h u₁ i) -
            v (t₀ + h * T.nodes i) (T.explicitStagesNonauto v t₀ h u₂ i))‖
          ≤ ∑ i : Fin s, |T.weights i| *
              ‖v (t₀ + h * T.nodes i) (T.explicitStagesNonauto v t₀ h u₁ i) -
                v (t₀ + h * T.nodes i) (T.explicitStagesNonauto v t₀ h u₂ i)‖ := by
            refine (norm_sum_le _ _).trans_eq ?_; simp [norm_smul]
      _ ≤ ∑ i : Fin s, |T.weights i| * (K * ((1 + h₀ * T.rowSumNorm * K) ^ s * ‖u₁ - u₂‖)) := by
            refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            refine (hv _ _ _).trans (mul_le_mul_of_nonneg_left ?_ hK)
            refine (norm_explicitStagesNonauto_sub_alg4 T hK hv u₁ u₂ i).trans
              (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
            exact (pow_le_pow_left₀ hα_nn hα_le i.1).trans (pow_le_pow_right₀ hα₀_ge i.2.le)
      _ = T.weightNorm * K * (1 + h₀ * T.rowSumNorm * K) ^ s * ‖u₁ - u₂‖ := by
            rw [← Finset.sum_mul, ButcherTableau.weightNorm_def]; ring
  have htri := hsub ▸ norm_add_le (u₁ - u₂) (h • ∑ i : Fin s, T.weights i •
    (v (t₀ + h * T.nodes i) (T.explicitStagesNonauto v t₀ h u₁ i) -
      v (t₀ + h * T.nodes i) (T.explicitStagesNonauto v t₀ h u₂ i)))
  rw [norm_smul, Real.norm_eq_abs] at htri
  exact htri.trans (by linarith [mul_le_mul_of_nonneg_left hsum (abs_nonneg h)])

private noncomputable def alg4StageRel {s : ℕ} (T : ButcherTableau s) (K M₀ : ℝ) : ℕ → ℝ
  | 0 => 0
  | m + 1 => T.rowSumNorm * ((K + M₀) + K * alg4StageRel T K M₀ m)

private lemma alg4StageRel_nonneg {s : ℕ} (T : ButcherTableau s) {K M₀ : ℝ}
    (hK : 0 ≤ K) (hM₀ : 0 ≤ M₀) (m : ℕ) : 0 ≤ alg4StageRel T K M₀ m := by
  induction m with
  | zero => exact le_rfl
  | succ _ ih =>
    exact mul_nonneg T.rowSumNorm_nonneg (add_nonneg (add_nonneg hK hM₀) (mul_nonneg hK ih))

private lemma alg4StageRel_mono {s : ℕ} (T : ButcherTableau s) {K M₀ : ℝ}
    (hK : 0 ≤ K) (hM₀ : 0 ≤ M₀) : Monotone (alg4StageRel T K M₀) := by
  refine monotone_nat_of_le_succ fun m ↦ ?_
  induction m with
  | zero => exact alg4StageRel_nonneg T hK hM₀ 1
  | succ _ ih =>
    dsimp [alg4StageRel]
    exact mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left ih hK)) T.rowSumNorm_nonneg

/-- Stage-wise `O(|hs|^2)` consistency between explicit RK stages from `x t₀` and `x` at the
stage abscissas. -/
lemma alg4_stage_consistency_bound {s : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ButcherTableau s} (hExp : T.IsExplicit) (hnc : T.IsNodeConsistent)
    (hnodes : ∀ j : Fin s, T.nodes j ∈ Set.Icc (0 : ℝ) 1)
    {v : ℝ → E → E} {x : ℝ → E} {K : ℝ≥0} {a b M₀ M₂ : ℝ} (hab : a < b)
    (hv_lip : LipschitzWith K (Function.uncurry v))
    (hx : ∀ t : ℝ, HasDerivAt x (v t (x t)) t)
    (hx_cd2 : ContDiff ℝ 2 x) (hM₀_nn : 0 ≤ M₀) (hM₂_nn : 0 ≤ M₂)
    (hM₀' : ∀ t ∈ Set.Icc a b, ‖v t (x t)‖ ≤ M₀)
    (hM₂ : ∀ t ∈ Set.Icc a b, ‖iteratedDerivWithin 2 x (Set.Icc a b) t‖ ≤ M₂) :
    ∃ Cst ≥ 0, ∀ t₀ ∈ Set.Icc a b, ∀ hs : ℝ, |hs| ≤ 1 →
      (∀ j : Fin s, t₀ + hs * T.nodes j ∈ Set.Icc a b) → ∀ j : Fin s,
      ‖T.explicitStagesNonauto v t₀ hs (x t₀) j - x (t₀ + hs * T.nodes j)‖ ≤ Cst * |hs| ^ 2 := by
  have hdv_all : ∀ t₀ ∈ Set.Icc a b, derivWithin x (Set.Icc a b) t₀ = v t₀ (x t₀) := fun t₀ ht₀ ↦
    (hx t₀).hasDerivWithinAt.derivWithin ((uniqueDiffOn_Icc hab).uniqueDiffWithinAt ht₀)
  let stageRel := alg4StageRel T (K : ℝ) M₀
  have hsr_nn : ∀ m : ℕ, 0 ≤ stageRel m := alg4StageRel_nonneg T K.coe_nonneg hM₀_nn
  have hsr_mono : Monotone stageRel := alg4StageRel_mono T K.coe_nonneg hM₀_nn
  refine ⟨M₂ + T.rowSumNorm * (K : ℝ) * (1 + stageRel s),
    add_nonneg hM₂_nn (mul_nonneg (mul_nonneg T.rowSumNorm_nonneg K.coe_nonneg)
      (add_nonneg zero_le_one (hsr_nn s))),
    fun t₀ ht₀ hstep hh1 htm j ↦ ?_⟩
  have hYbd : ∀ k : ℕ, ∀ i : Fin s, i.1 = k →
      ‖T.explicitStagesNonauto v t₀ hstep (x t₀) i - x t₀‖ ≤ stageRel i.1 * |hstep| := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro i hi
      rcases Nat.eq_zero_or_pos i.1 with hi0 | hi_pos
      · rw [ButcherTableau.explicitStagesNonauto_apply, hi0]; simp [stageRel, alg4StageRel]
      · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hi_pos.ne'
        rw [ButcherTableau.explicitStagesNonauto_apply, add_sub_cancel_left, norm_smul,
          Real.norm_eq_abs]
        have hterm : ∀ l : Fin s, ‖if l.1 < i.1 then T.matrix i l •
              v (t₀ + hstep * T.nodes l) (T.explicitStagesNonauto v t₀ hstep (x t₀) l) else 0‖ ≤
            |T.matrix i l| * ((K : ℝ) + M₀ + (K : ℝ) * stageRel m) := fun l ↦ by
          by_cases hl : l.1 < i.1
          · rw [ite_eq_left hl, norm_smul, Real.norm_eq_abs]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            have hyl : ‖T.explicitStagesNonauto v t₀ hstep (x t₀) l - x t₀‖ ≤ stageRel m :=
              (ih l.1 (hi ▸ hl) l rfl).trans ((mul_le_mul_of_nonneg_right
                (hsr_mono (by omega)) (abs_nonneg _)).trans
                ((mul_le_mul_of_nonneg_left hh1 (hsr_nn m)).trans_eq (mul_one _)))
            have hnd : |T.nodes l| ≤ 1 :=
              abs_le.mpr ⟨(neg_nonpos.mpr zero_le_one).trans (hnodes l).1, (hnodes l).2⟩
            have ht_diff : |t₀ + hstep * T.nodes l - t₀| ≤ 1 := by
              rw [add_sub_cancel_left, abs_mul]
              exact (mul_le_mul hh1 hnd (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
            have hvdiff : ‖v (t₀ + hstep * T.nodes l)
                (T.explicitStagesNonauto v t₀ hstep (x t₀) l) - v t₀ (x t₀)‖ ≤
                (K : ℝ) * (1 + stageRel m) := by
              have hd := hv_lip.dist_le_mul
                (t₀ + hstep * T.nodes l, T.explicitStagesNonauto v t₀ hstep (x t₀) l) (t₀, x t₀)
              rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair, dist_eq_norm,
                dist_eq_norm, Prod.norm_def, Real.norm_eq_abs] at hd
              exact hd.trans (mul_le_mul_of_nonneg_left (max_le (ht_diff.trans
                (le_add_of_nonneg_right (hsr_nn m))) (hyl.trans (le_add_of_nonneg_left
                zero_le_one))) K.coe_nonneg)
            calc ‖v (t₀ + hstep * T.nodes l) (T.explicitStagesNonauto v t₀ hstep (x t₀) l)‖
                = ‖(v (t₀ + hstep * T.nodes l) (T.explicitStagesNonauto v t₀ hstep (x t₀) l) -
                    v t₀ (x t₀)) + v t₀ (x t₀)‖ := by rw [sub_add_cancel]
              _ ≤ ‖v (t₀ + hstep * T.nodes l) (T.explicitStagesNonauto v t₀ hstep (x t₀) l) -
                    v t₀ (x t₀)‖ + ‖v t₀ (x t₀)‖ := norm_add_le _ _
              _ ≤ (K : ℝ) * (1 + stageRel m) + M₀ := add_le_add hvdiff (hM₀' t₀ ht₀)
              _ = (K : ℝ) + M₀ + (K : ℝ) * stageRel m := by ring
          · rw [ite_eq_right hl, norm_zero]
            exact mul_nonneg (abs_nonneg _) (add_nonneg (add_nonneg K.coe_nonneg hM₀_nn)
              (mul_nonneg K.coe_nonneg (hsr_nn m)))
        have hsum : ‖∑ l : Fin s, if l.1 < i.1 then T.matrix i l •
              v (t₀ + hstep * T.nodes l) (T.explicitStagesNonauto v t₀ hstep (x t₀) l) else 0‖ ≤
            T.rowSumNorm * ((K : ℝ) + M₀ + (K : ℝ) * stageRel m) := by
          refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun l _ ↦ hterm l).trans ?_)
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (T.sum_abs_matrix_le_rowSumNorm i)
            (add_nonneg (add_nonneg K.coe_nonneg hM₀_nn) (mul_nonneg K.coe_nonneg (hsr_nn m)))
        refine (mul_le_mul_of_nonneg_left hsum (abs_nonneg hstep)).trans_eq ?_
        rw [hm]; dsimp only [stageRel, alg4StageRel]; ring
  have hrem := norm_sub_taylorSum_one_le hx_cd2.contDiffOn ht₀ (htm j) hM₂
  rw [hdv_all t₀ ht₀, norm_sub_rev] at hrem
  have hndj_abs : |T.nodes j| ≤ 1 :=
    abs_le.mpr ⟨(neg_nonpos.mpr zero_le_one).trans (hnodes j).1, (hnodes j).2⟩
  have hrem' : ‖(x t₀ + (hstep * T.nodes j) • v t₀ (x t₀)) - x (t₀ + hstep * T.nodes j)‖ ≤
      M₂ * |hstep| ^ 2 := by
    refine hrem.trans (mul_le_mul_of_nonneg_left ?_ hM₂_nn)
    rw [abs_mul]
    exact pow_le_pow_left₀ (by positivity)
      (by simpa using mul_le_mul_of_nonneg_left hndj_abs (abs_nonneg hstep)) 2
  have hsum_eq : ∑ l : Fin s, (if l.1 < j.1 then T.matrix j l else 0) = T.nodes j := by
    rw [ButcherTableau.isNodeConsistent_iff.mp hnc j]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases hl : l.1 < j.1
    · simp [hl]
    · simp [hl,
        (ButcherTableau.isExplicit_iff.mp hExp) j l (Fin.le_def.mpr (Nat.le_of_not_lt hl))]
  have hlin : (hstep * T.nodes j) • v t₀ (x t₀) = hstep • ∑ l : Fin s, if l.1 < j.1 then
      T.matrix j l • v t₀ (x t₀) else 0 := by
    rw [← hsum_eq, mul_smul, Finset.sum_smul]
    exact congrArg (hstep • ·) (Finset.sum_congr rfl fun l _ ↦ by
      by_cases hl : l.1 < j.1 <;> simp [hl])
  have hstage_diff : T.explicitStagesNonauto v t₀ hstep (x t₀) j -
      (x t₀ + (hstep * T.nodes j) • v t₀ (x t₀)) = hstep • ∑ l : Fin s, if l.1 < j.1 then
        T.matrix j l • (v (t₀ + hstep * T.nodes l) (T.explicitStagesNonauto v t₀ hstep (x t₀) l) -
          v t₀ (x t₀)) else 0 := by
    rw [ButcherTableau.explicitStagesNonauto_apply, hlin, add_sub_add_left_eq_sub, ← smul_sub,
      ← Finset.sum_sub_distrib]
    exact congrArg (hstep • ·) (Finset.sum_congr rfl fun l _ ↦ by
      by_cases hl : l.1 < j.1 <;> simp [hl, smul_sub])
  have hstage_bd : ‖T.explicitStagesNonauto v t₀ hstep (x t₀) j -
      (x t₀ + (hstep * T.nodes j) • v t₀ (x t₀))‖ ≤
      T.rowSumNorm * (K : ℝ) * (1 + stageRel s) * |hstep| ^ 2 := by
    rw [hstage_diff, norm_smul, Real.norm_eq_abs]
    have hterm : ∀ l : Fin s, ‖if l.1 < j.1 then T.matrix j l •
          (v (t₀ + hstep * T.nodes l) (T.explicitStagesNonauto v t₀ hstep (x t₀) l) -
            v t₀ (x t₀)) else 0‖ ≤
        |T.matrix j l| * ((K : ℝ) * (1 + stageRel s) * |hstep|) := fun l ↦ by
      by_cases hl : l.1 < j.1
      · rw [ite_eq_left hl, norm_smul, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have hyl := (hYbd l.1 l rfl).trans (mul_le_mul_of_nonneg_right
          (hsr_mono l.2.le) (abs_nonneg _))
        have hnd_l : |T.nodes l| ≤ 1 :=
          abs_le.mpr ⟨(neg_nonpos.mpr zero_le_one).trans (hnodes l).1, (hnodes l).2⟩
        have htl : |t₀ + hstep * T.nodes l - t₀| ≤ |hstep| := by
          rw [add_sub_cancel_left, abs_mul]
          simpa using mul_le_mul_of_nonneg_left hnd_l (abs_nonneg hstep)
        have hd := hv_lip.dist_le_mul
          (t₀ + hstep * T.nodes l, T.explicitStagesNonauto v t₀ hstep (x t₀) l) (t₀, x t₀)
        rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair, dist_eq_norm, dist_eq_norm,
          Prod.norm_def, Real.norm_eq_abs] at hd
        have hmax_le :
            max |t₀ + hstep * T.nodes l - t₀|
                ‖T.explicitStagesNonauto v t₀ hstep (x t₀) l - x t₀‖ ≤
              (1 + stageRel s) * |hstep| :=
          max_le
            (htl.trans (le_mul_of_one_le_left (abs_nonneg hstep)
              (le_add_of_nonneg_right (hsr_nn s))))
            (hyl.trans (mul_le_mul_of_nonneg_right
              (le_add_of_nonneg_left (zero_le_one : (0 : ℝ) ≤ 1)) (abs_nonneg hstep)))
        exact (hd.trans (mul_le_mul_of_nonneg_left hmax_le K.coe_nonneg)).trans_eq (by ring)
      · rw [ite_eq_right hl, norm_zero]
        exact mul_nonneg (abs_nonneg _) (mul_nonneg (mul_nonneg K.coe_nonneg
          (add_nonneg zero_le_one (hsr_nn s))) (abs_nonneg _))
    have hsum : ‖∑ l : Fin s, if l.1 < j.1 then T.matrix j l •
          (v (t₀ + hstep * T.nodes l) (T.explicitStagesNonauto v t₀ hstep (x t₀) l) -
            v t₀ (x t₀)) else 0‖ ≤
        T.rowSumNorm * ((K : ℝ) * (1 + stageRel s) * |hstep|) := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun l _ ↦ hterm l).trans ?_)
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (T.sum_abs_matrix_le_rowSumNorm j)
        (mul_nonneg (mul_nonneg K.coe_nonneg (add_nonneg zero_le_one (hsr_nn s))) (abs_nonneg _))
    exact (mul_le_mul_of_nonneg_left hsum (abs_nonneg _)).trans_eq (by ring)
  rw [← sub_add_sub_cancel _ (x t₀ + (hstep * T.nodes j) • v t₀ (x t₀)) _]
  exact ((norm_add_le _ _).trans (add_le_add hstage_bd hrem')).trans_eq (by ring)

/-- Triangle-inequality propagation of an `ε`-stage approximation error `Bapp` across a perturbed
Runge–Kutta stage `T.explicitStagesNonauto v t1 (-hstep_i) y1 q`. -/
lemma alg4_stage_eps_err_le {s : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ButcherTableau s} {v : ℝ → E → E} {ε : E → ℝ → E} {x : ℝ → E} {K Kε : ℝ≥0}
    {a b t1 hstep_i h Cst E_m Bapp : ℝ} {y1 eapp : E}
    (hv : LipschitzWith K (Function.uncurry v))
    (hε : LipschitzWith Kε (Function.uncurry fun t x ↦ ε x t)) (hCst : 0 ≤ Cst)
    (hstage : ∀ t₀ ∈ Set.Icc a b, ∀ hs : ℝ, |hs| ≤ 1 →
      (∀ j : Fin s, t₀ + hs * T.nodes j ∈ Set.Icc a b) → ∀ j : Fin s,
      ‖T.explicitStagesNonauto v t₀ hs (x t₀) j - x (t₀ + hs * T.nodes j)‖ ≤ Cst * |hs| ^ 2)
    (ht1 : t1 ∈ Set.Icc a b) (htm : ∀ q : Fin s, t1 + (-hstep_i) * T.nodes q ∈ Set.Icc a b)
    (hh_i_pos : 0 < hstep_i) (hh_i_le : hstep_i ≤ h) (hh_i_1 : |-hstep_i| ≤ 1)
    (he1 : ‖y1 - x t1‖ ≤ E_m) (q : Fin s)
    (heapp : ‖eapp - ε (x (t1 + (-hstep_i) * T.nodes q)) (t1 + (-hstep_i) * T.nodes q)‖ ≤ Bapp) :
    ‖eapp - ε (T.explicitStagesNonauto v t1 (-hstep_i) y1 q) (t1 + (-hstep_i) * T.nodes q)‖ ≤
      Bapp + (Kε : ℝ) * ((1 + 1 * T.rowSumNorm * (K : ℝ)) ^ s * E_m + Cst * h ^ 2) := by
  let Λst : ℝ := (1 + 1 * T.rowSumNorm * (K : ℝ)) ^ s
  have hΛst : 0 ≤ Λst := pow_nonneg (add_nonneg zero_le_one
    (mul_nonneg (mul_nonneg zero_le_one T.rowSumNorm_nonneg) K.coe_nonneg)) _
  have hst_lip := norm_explicitStagesNonauto_sub_alg4 T K.coe_nonneg
    (lip_fst_alg4 hv) y1 (x t1) (t₀ := t1) (h := -hstep_i) q
  have hst_pow : (1 + |-hstep_i| * T.rowSumNorm * (K : ℝ)) ^ q.1 ≤ Λst := by
    have hle1 : 1 + |-hstep_i| * T.rowSumNorm * (K : ℝ) ≤ 1 + 1 * T.rowSumNorm * (K : ℝ) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hh_i_1 T.rowSumNorm_nonneg) K.coe_nonneg)
    exact (pow_le_pow_left₀ (add_nonneg zero_le_one
      (mul_nonneg (mul_nonneg (abs_nonneg _) T.rowSumNorm_nonneg) K.coe_nonneg)) hle1 q.1).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_right
        (mul_nonneg (mul_nonneg zero_le_one T.rowSumNorm_nonneg) K.coe_nonneg)) q.2.le)
  have hst1 := hst_lip.trans (mul_le_mul hst_pow he1 (norm_nonneg _) hΛst)
  have hst2 : ‖T.explicitStagesNonauto v t1 (-hstep_i) (x t1) q -
      x (t1 + (-hstep_i) * T.nodes q)‖ ≤ Cst * h ^ 2 :=
    (hstage t1 ht1 (-hstep_i) hh_i_1 htm q).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _)
        (by rw [abs_neg, abs_of_pos hh_i_pos]; exact hh_i_le) 2) hCst)
  have hstage_y1 : ‖T.explicitStagesNonauto v t1 (-hstep_i) y1 q -
      x (t1 + (-hstep_i) * T.nodes q)‖ ≤ Λst * E_m + Cst * h ^ 2 := by
    rw [← sub_add_sub_cancel (T.explicitStagesNonauto v t1 (-hstep_i) y1 q)
      (T.explicitStagesNonauto v t1 (-hstep_i) (x t1) q) _]
    exact (norm_add_le _ _).trans (add_le_add hst1 hst2)
  have hlip_q := lip_fst_alg4 hε (t1 + (-hstep_i) * T.nodes q)
    (x (t1 + (-hstep_i) * T.nodes q)) (T.explicitStagesNonauto v t1 (-hstep_i) y1 q)
  have hlip_bd : ‖ε (x (t1 + (-hstep_i) * T.nodes q)) (t1 + (-hstep_i) * T.nodes q) -
      ε (T.explicitStagesNonauto v t1 (-hstep_i) y1 q) (t1 + (-hstep_i) * T.nodes q)‖ ≤
      (Kε : ℝ) * (Λst * E_m + Cst * h ^ 2) :=
    hlip_q.trans (mul_le_mul_of_nonneg_left (by rw [norm_sub_rev]; exact hstage_y1) Kε.coe_nonneg)
  rw [← sub_add_sub_cancel eapp
    (ε (x (t1 + (-hstep_i) * T.nodes q)) (t1 + (-hstep_i) * T.nodes q)) _]
  exact (norm_add_le _ _).trans (add_le_add heapp hlip_bd)

/-- One-step error bound combining `dmNoiseStepNonauto` perturbation, exact-RK stability, and
order-`2` local truncation against `x t0`. -/
lemma alg4_dm_step_combine_le {s : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {T : ButcherTableau s} (hExp : T.IsExplicit) (hnc : T.IsNodeConsistent)
    {f g σ : ℝ → ℝ} {ε : E → ℝ → E} {v : ℝ → E → E} {x : ℝ → E} {K : ℝ≥0}
    (hv_def : v = fun t y ↦ dmDrift f g σ ε y t)
    (hv_lip : LipschitzWith K (Function.uncurry v))
    (haug : LipschitzWith (max K 1) (augmentField v))
    (hx : ∀ t : ℝ, HasDerivAt x (v t (x t)) t)
    {R Cloc Bf Bσ t1 t0 h hstep_i E_m δ : ℝ} {yi y1 : E} {epsApprox : Fin s → E}
    (hCloc : 0 ≤ Cloc) (hBf : 0 ≤ Bf) (hBσ : 0 ≤ Bσ) (hδ : 0 ≤ δ)
    (hloc : ∀ y ∈ Metric.closedBall (0 : E) R, ∀ t ∈ Metric.closedBall (0 : ℝ) R, ∀ hs : ℝ,
      |hs| ≤ 1 → ‖T.explicitStepNonauto v t hs y -
        (TauCeti.flowOfLipschitz (augmentField v) haug hs (y, t)).1‖ ≤ Cloc * |hs| ^ 3)
    (hx1_R : x t1 ∈ Metric.closedBall (0 : E) R) (ht1_R : t1 ∈ Metric.closedBall (0 : ℝ) R)
    (hh_i_pos : 0 < hstep_i) (hh_i_le : hstep_i ≤ h) (hh_i_1 : |-hstep_i| ≤ 1)
    (ht0_eq : t0 = t1 - hstep_i) (he1 : ‖y1 - x t1‖ ≤ E_m)
    (hf_bd : ∀ q : Fin s, |f (t1 + (-hstep_i) * T.nodes q)| ≤ Bf)
    (hgσ_bd : ∀ q : Fin s,
      |g (t1 + (-hstep_i) * T.nodes q) ^ 2 / (2 * σ (t1 + (-hstep_i) * T.nodes q))| ≤ Bσ)
    (heps : ∀ q : Fin s, 0 < q.1 →
      ‖epsApprox q - ε (T.explicitStagesNonauto v t1 (-hstep_i) y1 q)
        (t1 + (-hstep_i) * T.nodes q)‖ ≤ δ)
    (hyi : yi = ButcherTableau.dmNoiseStepNonauto T f g σ ε epsApprox t1 (-hstep_i) y1) :
    ‖yi - x t0‖ ≤
      (1 + h * (T.weightNorm * (K : ℝ) * (1 + 1 * T.rowSumNorm * (K : ℝ)) ^ s)) * E_m +
        h * (T.weightNorm * Bσ * (1 + 1 * T.rowSumNorm * Bf) ^ s) * δ + Cloc * h ^ 3 := by
  have hWN := T.weightNorm_nonneg
  have hTN := T.rowSumNorm_nonneg
  let Λrk : ℝ := T.weightNorm * (K : ℝ) * (1 + 1 * T.rowSumNorm * (K : ℝ)) ^ s
  have hΛrk : 0 ≤ Λrk := mul_nonneg (mul_nonneg hWN K.coe_nonneg)
    (pow_nonneg (add_nonneg zero_le_one (mul_nonneg (mul_nonneg zero_le_one hTN) K.coe_nonneg)) _)
  let Camp : ℝ := T.weightNorm * Bσ * (1 + 1 * T.rowSumNorm * Bf) ^ s
  have hCamp : 0 ≤ Camp := mul_nonneg (mul_nonneg hWN hBσ)
    (pow_nonneg (add_nonneg zero_le_one (mul_nonneg (mul_nonneg zero_le_one hTN) hBf)) _)
  have hfl := hloc (x t1) hx1_R t1 ht1_R (-hstep_i) hh_i_1
  have hx_fl : x t0 = (TauCeti.flowOfLipschitz (augmentField v) haug (-hstep_i) (x t1, t1)).1 := by
    simpa [ht0_eq, sub_eq_add_neg] using integralCurve_eq_flowOfLipschitz_augmentField haug hx t1 t0
  rw [← hx_fl, abs_neg, abs_of_pos hh_i_pos] at hfl
  have hloc_exact : ‖T.explicitStepNonauto v t1 (-hstep_i) (x t1) - x t0‖ ≤ Cloc * h ^ 3 :=
    hfl.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh_i_pos.le hh_i_le 3) hCloc)
  have hstab_exact := norm_explicitStepNonauto_sub_alg4 T t1 K.coe_nonneg hh_i_1
    (lip_fst_alg4 hv_lip) y1 (x t1)
  rw [abs_neg, abs_of_pos hh_i_pos] at hstab_exact
  have hstab_bd : ‖T.explicitStepNonauto v t1 (-hstep_i) y1 -
      T.explicitStepNonauto v t1 (-hstep_i) (x t1)‖ ≤ (1 + h * Λrk) * E_m := by
    refine hstab_exact.trans (mul_le_mul ?_ he1 (norm_nonneg _)
      (add_nonneg zero_le_one (mul_nonneg (hh_i_pos.le.trans hh_i_le) hΛrk)))
    simpa [Λrk] using add_le_add (le_refl (1 : ℝ)) (mul_le_mul_of_nonneg_right hh_i_le hΛrk)
  have hdm : ‖yi - T.explicitStepNonauto v t1 (-hstep_i) y1‖ ≤ h * Camp * δ := by
    rw [hyi, hv_def]
    have hdm0 := ButcherTableau.norm_dmNoiseStepNonauto_sub_explicitStepNonauto_le hExp hnc hh_i_1
      hBf hBσ hδ hf_bd hgσ_bd fun q hq ↦ by simpa [hv_def] using heps q hq
    rw [abs_neg, abs_of_pos hh_i_pos] at hdm0
    exact (hdm0.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hh_i_le hCamp) hδ)).trans_eq (by ring)
  rw [← sub_add_sub_cancel yi (T.explicitStepNonauto v t1 (-hstep_i) y1) (x t0),
    ← sub_add_sub_cancel (T.explicitStepNonauto v t1 (-hstep_i) y1)
      (T.explicitStepNonauto v t1 (-hstep_i) (x t1)) (x t0)]
  exact ((norm_add_le _ _).trans (add_le_add hdm ((norm_add_le _ _).trans
    (add_le_add hstab_bd hloc_exact)))).trans_eq (by dsimp [Λrk, Camp]; ring)

/-! ### Backward Prefix Max-Error and Discrete Grönwall Closure -/

/-- Maximum backward error `max_{0 ≤ k ≤ m} ‖y (M - k) - x (grid (M - k))‖`. -/
noncomputable def maxBackErrAlg4 {E : Type*} [NormedAddCommGroup E] (y : ℕ → E)
    (x : ℝ → E) (grid : ℕ → ℝ) (M m : ℕ) : ℝ :=
  (Finset.range (m + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ m)⟩
    fun k ↦ ‖y (M - k) - x (grid (M - k))‖

/-- Definitional unfolding of `maxBackErrAlg4`. -/
lemma maxBackErrAlg4_def {E : Type*} [NormedAddCommGroup E] (y : ℕ → E)
    (x : ℝ → E) (grid : ℕ → ℝ) (M m : ℕ) :
    maxBackErrAlg4 y x grid M m =
      (Finset.range (m + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ m)⟩
        fun k ↦ ‖y (M - k) - x (grid (M - k))‖ := by rfl

/-- Nonnegativity of `maxBackErrAlg4`. -/
lemma maxBackErrAlg4_nonneg {E : Type*} [NormedAddCommGroup E] (y : ℕ → E)
    (x : ℝ → E) (grid : ℕ → ℝ) (M m : ℕ) : 0 ≤ maxBackErrAlg4 y x grid M m :=
  (norm_nonneg _).trans (Finset.le_sup' (fun k ↦ ‖y (M - k) - x (grid (M - k))‖)
    (Finset.mem_range.mpr (Nat.zero_lt_succ m)))

/-- Upper bound for any prefix index `k ≤ m` by `maxBackErrAlg4`. -/
lemma le_maxBackErrAlg4 {E : Type*} [NormedAddCommGroup E] (y : ℕ → E)
    (x : ℝ → E) (grid : ℕ → ℝ) (M : ℕ) {k m : ℕ} (hk : k ≤ m) :
    ‖y (M - k) - x (grid (M - k))‖ ≤ maxBackErrAlg4 y x grid M m :=
  Finset.le_sup' (fun j ↦ ‖y (M - j) - x (grid (M - j))‖)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))

/-- Backward discrete Grönwall bound turning `O(h^2)` start-up error on `k ≤ 3` and `O(h^3)`
one-step local error into `O(h^2)` global error at step `0`. -/
lemma maxBackErrAlg4_gronwall_le {E : Type*} [NormedAddCommGroup E] (y : ℕ → E)
    (x : ℝ → E) (grid : ℕ → ℝ) {a b r h C₀ Λ D : ℝ} {M : ℕ} (hr : 0 < r) (hh : 0 < h)
    (ha : a ≤ grid 0) (hb : grid M ≤ b)
    (hgrid : ∀ i < M, r * h ≤ grid (i + 1) - grid i)
    (hC₀ : 0 ≤ C₀) (hΛ : 0 ≤ Λ) (hD : 0 ≤ D)
    (hinit : ∀ k ≤ 3, ‖y (M - min k M) - x (grid (M - min k M))‖ ≤ C₀ * h ^ 2)
    (hstep : ∀ m, 3 ≤ m → m < M →
      ‖y (M - (m + 1)) - x (grid (M - (m + 1)))‖ ≤
        (1 + h * Λ) * maxBackErrAlg4 y x grid M m + D * h ^ 3) :
    ‖y 0 - x (grid 0)‖ ≤ (Real.exp (Λ * (b - a) / r) * (C₀ + (b - a) / r * D)) * h ^ 2 := by
  have hsum_grid_all : ∀ k : ℕ,
      ∑ i ∈ Finset.range k, (grid (i + 1) - grid i) = grid k - grid 0 := fun k ↦ by
    induction k with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; ring
  have hsum_r : (M : ℝ) * (r * h) ≤ b - a := by
    have hle : (M : ℝ) * (r * h) ≤ ∑ i ∈ Finset.range M, (grid (i + 1) - grid i) :=
      calc (M : ℝ) * (r * h) = ∑ _i ∈ Finset.range M, r * h := by simp [nsmul_eq_mul]
        _ ≤ ∑ i ∈ Finset.range M, (grid (i + 1) - grid i) :=
          Finset.sum_le_sum fun i hi ↦ hgrid i (Finset.mem_range.mp hi)
    rw [hsum_grid_all M] at hle
    linarith
  have hba_nn : 0 ≤ b - a := (mul_nonneg (Nat.cast_nonneg M) (mul_nonneg hr.le hh.le)).trans hsum_r
  have hEn : maxBackErrAlg4 y x grid M 3 ≤ C₀ * h ^ 2 := by
    refine Finset.sup'_le _ _ fun k hk ↦ ?_
    have hk3 : k ≤ 3 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show M - k = M - min k M by omega]
    exact hinit k hk3
  by_cases hMn : M ≤ 3
  · have h0 : ‖y 0 - x (grid 0)‖ ≤ C₀ * h ^ 2 := by
      simpa [Nat.sub_self] using (le_maxBackErrAlg4 y x grid M hMn).trans hEn
    have hexp1 : 1 ≤ Real.exp (Λ * (b - a) / r) :=
      Real.one_le_exp (div_nonneg (mul_nonneg hΛ hba_nn) hr.le)
    have hD_nn : 0 ≤ (b - a) / r * D := mul_nonneg (div_nonneg hba_nn hr.le) hD
    calc ‖y 0 - x (grid 0)‖ ≤ 1 * (C₀ + 0) * h ^ 2 := by simpa using h0
      _ ≤ Real.exp (Λ * (b - a) / r) * (C₀ + (b - a) / r * D) * h ^ 2 := by gcongr
  · push Not at hMn
    have hM_h : (M : ℝ) * h ≤ (b - a) / r := by rw [le_div_iff₀ hr]; linarith
    have hMn_h : ((M - 3 : ℕ) : ℝ) * h ≤ (b - a) / r :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le M 3) hh.le).trans hM_h
    let Eseq : ℕ → ℝ := fun k ↦ maxBackErrAlg4 y x grid M (3 + k)
    have hEstep : ∀ k < M - 3, Eseq (k + 1) ≤ (1 + h * Λ) * Eseq k + D * h ^ 3 := fun k hk ↦ by
      refine Finset.sup'_le _ _ fun j hj ↦ ?_
      have hj_le : j ≤ 3 + (k + 1) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rcases eq_or_lt_of_le hj_le with rfl | hj_lt
      · exact hstep (3 + k) (Nat.le_add_right 3 k) (by omega)
      · have hprev := le_maxBackErrAlg4 y x grid M (k := j) (by omega : j ≤ 3 + k)
        have hEnn := maxBackErrAlg4_nonneg y x grid M (3 + k)
        have hinc : 0 ≤ h * Λ * maxBackErrAlg4 y x grid M (3 + k) + D * h ^ 3 :=
          add_nonneg (mul_nonneg (mul_nonneg hh.le hΛ) hEnn) (mul_nonneg hD (pow_nonneg hh.le 3))
        change ‖y (M - j) - x (grid (M - j))‖ ≤ (1 + h * Λ) * maxBackErrAlg4 y x grid M (3 + k) +
          D * h ^ 3
        linarith
    have hgron := discrete_gronwall_step_affine_exp (E := Eseq) (a := h * Λ) (b := D * h ^ 3)
      (M := M - 3) (maxBackErrAlg4_nonneg y x grid M 3) (mul_nonneg hh.le hΛ)
      (mul_nonneg hD (pow_nonneg hh.le 3)) hEstep (M - 3) le_rfl
    have hEM : ‖y 0 - x (grid 0)‖ ≤ Eseq (M - 3) := by
      simpa [Eseq, show 3 + (M - 3) = M by omega, Nat.sub_self] using
        le_maxBackErrAlg4 y x grid M (m := M) le_rfl
    have hexp_le : Real.exp (((M - 3 : ℕ) : ℝ) * (h * Λ)) ≤ Real.exp (Λ * (b - a) / r) := by
      refine Real.exp_le_exp.mpr ?_
      calc ((M - 3 : ℕ) : ℝ) * (h * Λ) = (((M - 3 : ℕ) : ℝ) * h) * Λ := by ring
        _ ≤ ((b - a) / r) * Λ := mul_le_mul_of_nonneg_right hMn_h hΛ
        _ = Λ * (b - a) / r := by ring
    have hadd_le : Eseq 0 + ((M - 3 : ℕ) : ℝ) * (D * h ^ 3) ≤ (C₀ + (b - a) / r * D) * h ^ 2 := by
      have h1 : Eseq 0 ≤ C₀ * h ^ 2 := hEn
      have h2 : ((M - 3 : ℕ) : ℝ) * (D * h ^ 3) ≤ ((b - a) / r * D) * h ^ 2 := by
        calc ((M - 3 : ℕ) : ℝ) * (D * h ^ 3) = (((M - 3 : ℕ) : ℝ) * h) * D * h ^ 2 := by ring
          _ ≤ ((b - a) / r) * D * h ^ 2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMn_h hD) (sq_nonneg h)
          _ = ((b - a) / r * D) * h ^ 2 := by ring
      linarith
    calc ‖y 0 - x (grid 0)‖ ≤ Eseq (M - 3) := hEM
      _ ≤ Real.exp (((M - 3 : ℕ) : ℝ) * (h * Λ)) * (Eseq 0 + ((M - 3 : ℕ) : ℝ) * (D * h ^ 3)) :=
          hgron
      _ ≤ Real.exp (Λ * (b - a) / r) * ((C₀ + (b - a) / r * D) * h ^ 2) :=
          mul_le_mul hexp_le hadd_le (add_nonneg (maxBackErrAlg4_nonneg y x grid M 3)
            (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hD (pow_nonneg hh.le 3))))
            (Real.exp_nonneg _)
      _ = (Real.exp (Λ * (b - a) / r) * (C₀ + (b - a) / r * D)) * h ^ 2 := by ring

end Papers.arxiv_2505_24210
