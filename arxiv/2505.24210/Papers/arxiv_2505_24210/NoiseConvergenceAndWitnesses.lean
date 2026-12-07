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
public import Papers.arxiv_2505_24210.AlgorithmsAndTaylor
public import Papers.arxiv_2505_24210.NoiseAlg4
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Papers.arxiv_2505_24210.ConvergenceTheorem
import PaperLib.NumericalAnalysis.TimeIntegration.DiscreteGronwall
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Noise-DM STORK-4 Convergence and 2D Non-Vacuity Witnesses

Formalization of the noise-predicting diffusion model STORK-4 convergence theorem and joint 2D
nonlinear non-autonomous non-vacuity witnesses from Tan–Wang–Bertozzi–Ryu (`arXiv:2505.24210v2`,
`iclr2026_conference.tex`):
1. Global `O(h^4)` (exact) and `O(h^2)` (Taylor) convergence (`thm:STORK_convergence`, Section 3.2
   and Appendix F `app:proof`) for noise-predicting diffusion model STORK-4 (`storkNoise4Rollout`),
   specialized to `rock4Tableau5`.
2. Concrete 2D non-autonomous nonlinear joint non-vacuity examples on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `Papers.«arxiv-2505.24210».contDiff_dmDrift`,
  `Papers.«arxiv-2505.24210».stork_noise_dm_convergence_order_two`,
  `Papers.«arxiv-2505.24210».stork4_rock4Tableau5_noise_dm_convergence`:
  smoothness and order-`2` convergence of noise-DM STORK-4 (`v2` Appendix E prose; `v1`
  `alg:STORK_noise_main` / `alg:stork_4_noise_step`).
* `Papers.«arxiv-2505.24210».unitCircle2D`, `Papers.«arxiv-2505.24210».dmNoiseNonlin2D`,
  `Papers.«arxiv-2505.24210».nonautoVec2D`,
  `Papers.«arxiv-2505.24210».stork_convergence_nonvacuous_example`,
  `Papers.«arxiv-2505.24210».stork_noise_dm_nonvacuous_example`:
  2D non-autonomous nonlinear non-vacuity witnesses on `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence (`arXiv:2505.24210v2`, `iclr2026_conference.tex`)

* Section 3.2 (`thm:STORK_convergence`), Appendix E (`app:alg`), and Appendix F (`app:proof`).
-/

public section

namespace Papers.arxiv_2505_24210

open NumericalAnalysis
open scoped NNReal

/-! ### Smoothness and Global Convergence of Noise-DM STORK-4 (`Alg 4–5`) -/

/-- Smoothness preservation for the noise-predicting diffusion ODE drift `dmDrift f g σ ε`:
if `f`, `g`, `σ` are `C^m` with `σ t ≠ 0` everywhere and `(t, x) ↦ ε x t` is `C^m` on `ℝ × E`,
then `(t, x) ↦ dmDrift f g σ ε x t` is `C^m` on `ℝ × E`. -/
theorem contDiff_dmDrift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g σ : ℝ → ℝ} {ε : E → ℝ → E} {m : WithTop ℕ∞}
    (hf : ContDiff ℝ m f) (hg : ContDiff ℝ m g) (hσ : ContDiff ℝ m σ) (hσ_ne : ∀ t : ℝ, σ t ≠ 0)
    (hε : ContDiff ℝ m (Function.uncurry fun t x ↦ ε x t)) :
    ContDiff ℝ m (Function.uncurry fun t x ↦ dmDrift f g σ ε x t) := by
  have h1 : ContDiff ℝ m (fun p : ℝ × E ↦ f p.1 • p.2) :=
    (hf.comp contDiff_fst).smul contDiff_snd
  have hcoeff : ContDiff ℝ m (fun t : ℝ ↦ g t ^ 2 / (2 * σ t)) :=
    (hg.pow 2).div (contDiff_const.mul hσ) fun t ↦ mul_ne_zero two_ne_zero (hσ_ne t)
  have h2 : ContDiff ℝ m (fun p : ℝ × E ↦ (g p.1 ^ 2 / (2 * σ p.1)) • ε p.2 p.1) :=
    (hcoeff.comp contDiff_fst).smul hε
  simpa [Function.uncurry_def, dmDrift_apply] using h1.add h2

private lemma lip_uncurry_fst {E : Type*} [NormedAddCommGroup E]
    {v : ℝ → E → E} {K : ℝ≥0} (hv : LipschitzWith K (Function.uncurry v))
    (t : ℝ) (u₁ u₂ : E) : ‖v t u₁ - v t u₂‖ ≤ (K : ℝ) * ‖u₁ - u₂‖ := by
  simpa [Function.uncurry_apply_pair, Prod.dist_eq, dist_eq_norm] using
    hv.dist_le_mul (t, u₁) (t, u₂)

private lemma contDiff_integralCurve_local {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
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

private lemma exists_bound_derivWithin_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : ℝ → E} {n k : ℕ} (hk : k ≤ n)
    (hg : ContDiff ℝ (n : WithTop ℕ∞) g) {a b : ℝ} (hab : a < b) :
    ∃ M ≥ 0, ∀ t ∈ Set.Icc a b, ‖iteratedDerivWithin k g (Set.Icc a b) t‖ ≤ M := by
  have hcont : ContinuousOn (fun t ↦ ‖iteratedDerivWithin k g (Set.Icc a b) t‖) (Set.Icc a b) :=
    (hg.contDiffOn.continuousOn_iteratedDerivWithin (by exact_mod_cast hk)
      (uniqueDiffOn_Icc hab)).norm
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨max M 0, le_max_right _ _, fun t ht ↦ ?_⟩
  have hb := hM t ht
  rw [Real.norm_eq_abs, abs_norm] at hb
  exact hb.trans (le_max_left _ _)

private lemma exists_bound_abs_Icc {a b : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b)) :
    ∃ B ≥ 0, ∀ t ∈ Set.Icc a b, |f t| ≤ B := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.abs
  refine ⟨max B 0, le_max_right _ _, fun t ht ↦ ?_⟩
  have hb := hB t ht
  rw [Real.norm_eq_abs, abs_abs] at hb
  exact hb.trans (le_max_left _ _)

private lemma grid_mono_local {grid : ℕ → ℝ} {M : ℕ}
    (hgrid : ∀ i < M, 0 < grid (i + 1) - grid i) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ M) :
    grid i ≤ grid j := by
  induction hij with
  | refl => exact le_rfl
  | @step m _ ih => linarith [ih (by omega), hgrid m (by omega)]

private lemma grid_mem_Icc_local {grid : ℕ → ℝ} {M : ℕ} {a b : ℝ} (ha : a ≤ grid 0)
    (hb : grid M ≤ b) (hgrid : ∀ i < M, 0 < grid (i + 1) - grid i) {i : ℕ} (hi : i ≤ M) :
    grid i ∈ Set.Icc a b :=
  ⟨ha.trans (grid_mono_local hgrid (Nat.zero_le i) hi),
    (grid_mono_local hgrid hi le_rfl).trans hb⟩

private noncomputable def maxBackErrNoise {E : Type*} [NormedAddCommGroup E] (y : ℕ → E)
    (x : ℝ → E) (grid : ℕ → ℝ) (M m : ℕ) : ℝ :=
  (Finset.range (m + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ m)⟩
    fun k ↦ ‖y (M - k) - x (grid (M - k))‖

private lemma maxBackErrNoise_nonneg {E : Type*} [NormedAddCommGroup E] (y : ℕ → E)
    (x : ℝ → E) (grid : ℕ → ℝ) (M m : ℕ) : 0 ≤ maxBackErrNoise y x grid M m :=
  (norm_nonneg _).trans (Finset.le_sup' (fun k ↦ ‖y (M - k) - x (grid (M - k))‖)
    (Finset.mem_range.mpr (Nat.zero_lt_succ m)))

private lemma le_maxBackErrNoise {E : Type*} [NormedAddCommGroup E] (y : ℕ → E)
    (x : ℝ → E) (grid : ℕ → ℝ) (M : ℕ) {k m : ℕ} (hk : k ≤ m) :
    ‖y (M - k) - x (grid (M - k))‖ ≤ maxBackErrNoise y x grid M m :=
  Finset.le_sup' (fun j ↦ ‖y (M - j) - x (grid (M - j))‖)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))

private lemma maxBackErrNoise_gronwall_le {E : Type*} [NormedAddCommGroup E] (y : ℕ → E)
    (x : ℝ → E) (grid : ℕ → ℝ) {a b r h C₀ Λ D : ℝ} {M : ℕ} (hr : 0 < r) (hh : 0 < h)
    (ha : a ≤ grid 0) (hb : grid M ≤ b)
    (hgrid : ∀ i < M, r * h ≤ grid (i + 1) - grid i)
    (hC₀ : 0 ≤ C₀) (hΛ : 0 ≤ Λ) (hD : 0 ≤ D)
    (hinit : ∀ k ≤ 3, ‖y (M - min k M) - x (grid (M - min k M))‖ ≤ C₀ * h ^ 2)
    (hstep : ∀ m, 3 ≤ m → m < M →
      ‖y (M - (m + 1)) - x (grid (M - (m + 1)))‖ ≤
        (1 + h * Λ) * maxBackErrNoise y x grid M m + D * h ^ 3) :
    ‖y 0 - x (grid 0)‖ ≤ (Real.exp (Λ * (b - a) / r) * (C₀ + (b - a) / r * D)) * h ^ 2 := by
  have hsum_grid_all : ∀ k : ℕ,
      ∑ i ∈ Finset.range k, (grid (i + 1) - grid i) = grid k - grid 0 := by
    intro k
    induction k with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; ring
  have hsum_grid := hsum_grid_all M
  have hsum_r : (M : ℝ) * (r * h) ≤ b - a := by
    have hle : (M : ℝ) * (r * h) ≤ ∑ i ∈ Finset.range M, (grid (i + 1) - grid i) :=
      calc
        (M : ℝ) * (r * h) = ∑ _i ∈ Finset.range M, r * h := by simp [nsmul_eq_mul]
        _ ≤ ∑ i ∈ Finset.range M, (grid (i + 1) - grid i) :=
          Finset.sum_le_sum fun i hi ↦ hgrid i (Finset.mem_range.mp hi)
    rw [hsum_grid] at hle
    linarith
  have hba_nn : 0 ≤ b - a := (mul_nonneg (Nat.cast_nonneg M) (mul_nonneg hr.le hh.le)).trans hsum_r
  have hEn : maxBackErrNoise y x grid M 3 ≤ C₀ * h ^ 2 := by
    refine Finset.sup'_le _ _ fun k hk ↦ ?_
    have hk3 : k ≤ 3 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show M - k = M - min k M by omega]
    exact hinit k hk3
  by_cases hMn : M ≤ 3
  · have h0 : ‖y 0 - x (grid 0)‖ ≤ C₀ * h ^ 2 := by
      simpa [Nat.sub_self] using (le_maxBackErrNoise y x grid M hMn).trans hEn
    have hexp1 : 1 ≤ Real.exp (Λ * (b - a) / r) :=
      Real.one_le_exp (div_nonneg (mul_nonneg hΛ hba_nn) hr.le)
    have hD_nn : 0 ≤ (b - a) / r * D := mul_nonneg (div_nonneg hba_nn hr.le) hD
    calc
      ‖y 0 - x (grid 0)‖ ≤ 1 * (C₀ + 0) * h ^ 2 := by simpa using h0
      _ ≤ Real.exp (Λ * (b - a) / r) * (C₀ + (b - a) / r * D) * h ^ 2 := by gcongr
  · push Not at hMn
    have hM_h : (M : ℝ) * h ≤ (b - a) / r := by rw [le_div_iff₀ hr]; linarith
    have hMn_h : ((M - 3 : ℕ) : ℝ) * h ≤ (b - a) / r :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le M 3) hh.le).trans hM_h
    let Eseq : ℕ → ℝ := fun k ↦ maxBackErrNoise y x grid M (3 + k)
    have hEstep : ∀ k < M - 3, Eseq (k + 1) ≤ (1 + h * Λ) * Eseq k + D * h ^ 3 := by
      intro k hk
      refine Finset.sup'_le _ _ fun j hj ↦ ?_
      have hj_le : j ≤ 3 + (k + 1) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rcases eq_or_lt_of_le hj_le with rfl | hj_lt
      · exact hstep (3 + k) (Nat.le_add_right 3 k) (by omega)
      · have hprev := le_maxBackErrNoise y x grid M (k := j) (by omega : j ≤ 3 + k)
        have hEnn := maxBackErrNoise_nonneg y x grid M (3 + k)
        have hinc : 0 ≤ h * Λ * maxBackErrNoise y x grid M (3 + k) + D * h ^ 3 :=
          add_nonneg (mul_nonneg (mul_nonneg hh.le hΛ) hEnn) (mul_nonneg hD (pow_nonneg hh.le 3))
        change ‖y (M - j) - x (grid (M - j))‖ ≤ (1 + h * Λ) * maxBackErrNoise y x grid M (3 + k) +
          D * h ^ 3
        linarith
    have hgron := discrete_gronwall_step_affine_exp (E := Eseq) (a := h * Λ) (b := D * h ^ 3)
      (M := M - 3) (maxBackErrNoise_nonneg y x grid M 3) (mul_nonneg hh.le hΛ)
      (mul_nonneg hD (pow_nonneg hh.le 3)) hEstep (M - 3) le_rfl
    have hEM : ‖y 0 - x (grid 0)‖ ≤ Eseq (M - 3) := by
      simpa [Eseq, show 3 + (M - 3) = M by omega, Nat.sub_self] using
        le_maxBackErrNoise y x grid M (m := M) le_rfl
    have hexp_le : Real.exp (((M - 3 : ℕ) : ℝ) * (h * Λ)) ≤ Real.exp (Λ * (b - a) / r) := by
      refine Real.exp_le_exp.mpr ?_
      calc
        ((M - 3 : ℕ) : ℝ) * (h * Λ) = (((M - 3 : ℕ) : ℝ) * h) * Λ := by ring
        _ ≤ ((b - a) / r) * Λ := mul_le_mul_of_nonneg_right hMn_h hΛ
        _ = Λ * (b - a) / r := by ring
    have hadd_le : Eseq 0 + ((M - 3 : ℕ) : ℝ) * (D * h ^ 3) ≤
        (C₀ + (b - a) / r * D) * h ^ 2 := by
      have h1 : Eseq 0 ≤ C₀ * h ^ 2 := hEn
      have h2 : ((M - 3 : ℕ) : ℝ) * (D * h ^ 3) ≤ ((b - a) / r * D) * h ^ 2 :=
        calc
          ((M - 3 : ℕ) : ℝ) * (D * h ^ 3) = (((M - 3 : ℕ) : ℝ) * h) * D * h ^ 2 := by ring
          _ ≤ ((b - a) / r) * D * h ^ 2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMn_h hD) (sq_nonneg h)
          _ = ((b - a) / r * D) * h ^ 2 := by ring
      linarith
    calc
      ‖y 0 - x (grid 0)‖ ≤ Eseq (M - 3) := hEM
      _ ≤ Real.exp (((M - 3 : ℕ) : ℝ) * (h * Λ)) * (Eseq 0 + ((M - 3 : ℕ) : ℝ) * (D * h ^ 3)) :=
          hgron
      _ ≤ Real.exp (Λ * (b - a) / r) * ((C₀ + (b - a) / r * D) * h ^ 2) :=
          mul_le_mul hexp_le hadd_le (add_nonneg (maxBackErrNoise_nonneg y x grid M 3)
            (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hD (pow_nonneg hh.le 3))))
            (Real.exp_nonneg _)
      _ = (Real.exp (Λ * (b - a) / r) * (C₀ + (b - a) / r * D)) * h ^ 2 := by ring

private lemma norm_explicitStagesNonauto_noise_sub_le {s : ℕ} {E : Type*} [NormedAddCommGroup E]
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
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : j.1 < m.1 <;> simp [hj, smul_sub]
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

private lemma norm_explicitStepNonauto_noise_sub_le {s : ℕ} {E : Type*} [NormedAddCommGroup E]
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
            refine (norm_explicitStagesNonauto_noise_sub_le T hK hv u₁ u₂ i).trans
              (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
            exact (pow_le_pow_left₀ hα_nn hα_le i.1).trans (pow_le_pow_right₀ hα₀_ge i.2.le)
      _ = T.weightNorm * K * (1 + h₀ * T.rowSumNorm * K) ^ s * ‖u₁ - u₂‖ := by
            rw [← Finset.sum_mul, ButcherTableau.weightNorm_def]; ring
  have htri := hsub ▸ norm_add_le (u₁ - u₂) (h • ∑ i : Fin s, T.weights i •
    (v (t₀ + h * T.nodes i) (T.explicitStagesNonauto v t₀ h u₁ i) -
      v (t₀ + h * T.nodes i) (T.explicitStagesNonauto v t₀ h u₂ i)))
  rw [norm_smul, Real.norm_eq_abs] at htri
  exact htri.trans (by linarith [mul_le_mul_of_nonneg_left hsum (abs_nonneg h)])

private lemma stork_noise_eps_approx_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ε : E → ℝ → E} {x : ℝ → E} {Kε : ℝ≥0} {a b r h s1 s2 s3 s4 dt E_m M4 : ℝ} {y1 y2 y3 y4 : E}
    (hr : 0 < r) (hh : 0 < h) (hh1 : h ≤ 1)
    (hε : LipschitzWith Kε (Function.uncurry fun t x ↦ ε x t)) (ha : a ≤ s1) (hb : s4 ≤ b)
    (h10 : r * h ≤ s2 - s1) (h21 : r * h ≤ s3 - s2) (h32 : r * h ≤ s4 - s3)
    (h30 : s4 - s1 ≤ 3 * h) (hdt_mem : s1 + dt ∈ Set.Icc a b) (hdt : |dt| ≤ h)
    (he1 : ‖y1 - x s1‖ ≤ E_m) (he2 : ‖y2 - x s2‖ ≤ E_m)
    (he3 : ‖y3 - x s3‖ ≤ E_m) (he4 : ‖y4 - x s4‖ ≤ E_m)
    (hg_cd : ContDiffOn ℝ 4 (fun t ↦ ε (x t) t) (Set.Icc a b))
    (hM4 : ∀ t ∈ Set.Icc a b, ‖iteratedDerivWithin 4 (fun t ↦ ε (x t) t) (Set.Icc a b) t‖ ≤ M4) :
    ‖taylorVelocity3 (ε y1 s1) (ddDeriv1FourPt s1 s2 s3 s4 (ε y1 s1) (ε y2 s2) (ε y3 s3) (ε y4 s4))
        (ddDeriv2FourPt s1 s2 s3 s4 (ε y1 s1) (ε y2 s2) (ε y3 s3) (ε y4 s4))
        (ddDeriv3FourPt s1 s2 s3 s4 (ε y1 s1) (ε y2 s2) (ε y3 s3) (ε y4 s4)) dt -
        ε (x (s1 + dt)) (s1 + dt)‖ ≤
      (1 + 6 / r + 2 / r ^ 2 + 22 / r ^ 3) * (Kε : ℝ) * E_m +
        (14 / 3 + 36 / r + 48 / r ^ 2 + 144 / r ^ 3) * M4 * h ^ 2 := by
  have hg1 : ‖ε y1 s1 - ε (x s1) s1‖ ≤ (Kε : ℝ) * E_m :=
    (lip_uncurry_fst hε s1 y1 (x s1)).trans (mul_le_mul_of_nonneg_left he1 Kε.coe_nonneg)
  have hg2 : ‖ε y2 s2 - ε (x s2) s2‖ ≤ (Kε : ℝ) * E_m :=
    (lip_uncurry_fst hε s2 y2 (x s2)).trans (mul_le_mul_of_nonneg_left he2 Kε.coe_nonneg)
  have hg3 : ‖ε y3 s3 - ε (x s3) s3‖ ≤ (Kε : ℝ) * E_m :=
    (lip_uncurry_fst hε s3 y3 (x s3)).trans (mul_le_mul_of_nonneg_left he3 Kε.coe_nonneg)
  have hg4 : ‖ε y4 s4 - ε (x s4) s4‖ ≤ (Kε : ℝ) * E_m :=
    (lip_uncurry_fst hε s4 y4 (x s4)).trans (mul_le_mul_of_nonneg_left he4 Kε.coe_nonneg)
  have htv3 := norm_taylorVelocity3_dd_sub_le (g := fun t ↦ ε (x t) t) hr hh ha hb h10 h21 h32 h30
    hdt_mem hdt hg1 hg2 hg3 hg4 hg_cd hM4
  have hs1 : s1 ∈ Set.Icc a b := ⟨ha, by linarith [mul_pos hr hh]⟩
  have hM4_nn : 0 ≤ M4 := (norm_nonneg _).trans (hM4 s1 hs1)
  have hh2_le1 : h ^ 2 ≤ 1 := pow_le_one₀ hh.le hh1
  have hh4_le : h ^ 4 ≤ h ^ 2 := by
    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add]
    simpa using mul_le_mul_of_nonneg_left hh2_le1 (sq_nonneg h)
  have hbr_nn : 0 ≤ (14 / 3 + 36 / r + 48 / r ^ 2 + 144 / r ^ 3) * M4 := by positivity
  have hbr4 := mul_le_mul_of_nonneg_left hh4_le hbr_nn
  linarith

private lemma stork_noise_stage_eps_err_le {s : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : ButcherTableau s} {v : ℝ → E → E} {ε : E → ℝ → E} {x : ℝ → E}
    {K Kε : ℝ≥0} {a b t1 hstep_i h Cst Ar Br M4 E_m : ℝ} {y1 eapp : E}
    (hv : LipschitzWith K (Function.uncurry v))
    (hε : LipschitzWith Kε (Function.uncurry fun t x ↦ ε x t)) (hCst : 0 ≤ Cst)
    (hstage : ∀ t₀ ∈ Set.Icc a b, ∀ hs : ℝ, |hs| ≤ 1 →
      (∀ j : Fin s, t₀ + hs * T.nodes j ∈ Set.Icc a b) → ∀ j : Fin s,
      ‖T.explicitStagesNonauto v t₀ hs (x t₀) j - x (t₀ + hs * T.nodes j)‖ ≤ Cst * |hs| ^ 2)
    (ht1 : t1 ∈ Set.Icc a b) (htm : ∀ q : Fin s, t1 + (-hstep_i) * T.nodes q ∈ Set.Icc a b)
    (hh_i_pos : 0 < hstep_i) (hh_i_le : hstep_i ≤ h) (hh_i_1 : |-hstep_i| ≤ 1)
    (he1 : ‖y1 - x t1‖ ≤ E_m) (q : Fin s)
    (heapp : ‖eapp - ε (x (t1 + (-hstep_i) * T.nodes q)) (t1 + (-hstep_i) * T.nodes q)‖ ≤
      Ar * (Kε : ℝ) * E_m + Br * M4 * h ^ 2) :
    ‖eapp - ε (T.explicitStagesNonauto v t1 (-hstep_i) y1 q) (t1 + (-hstep_i) * T.nodes q)‖ ≤
      (Ar + (1 + 1 * T.rowSumNorm * (K : ℝ)) ^ s) * (Kε : ℝ) * E_m +
        (Br * M4 + (Kε : ℝ) * Cst) * h ^ 2 := by
  let Λst : ℝ := (1 + 1 * T.rowSumNorm * (K : ℝ)) ^ s
  have hΛst : 0 ≤ Λst := pow_nonneg (add_nonneg zero_le_one
    (mul_nonneg (mul_nonneg zero_le_one T.rowSumNorm_nonneg) K.coe_nonneg)) _
  have hst_lip := norm_explicitStagesNonauto_noise_sub_le T K.coe_nonneg
    (lip_uncurry_fst hv) y1 (x t1) (t₀ := t1) (h := -hstep_i) q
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
  have hlip_q := lip_uncurry_fst hε (t1 + (-hstep_i) * T.nodes q)
    (x (t1 + (-hstep_i) * T.nodes q)) (T.explicitStagesNonauto v t1 (-hstep_i) y1 q)
  have hlip_bd : ‖ε (x (t1 + (-hstep_i) * T.nodes q)) (t1 + (-hstep_i) * T.nodes q) -
      ε (T.explicitStagesNonauto v t1 (-hstep_i) y1 q) (t1 + (-hstep_i) * T.nodes q)‖ ≤
      (Kε : ℝ) * (Λst * E_m + Cst * h ^ 2) :=
    hlip_q.trans (mul_le_mul_of_nonneg_left (by rw [norm_sub_rev]; exact hstage_y1) Kε.coe_nonneg)
  rw [← sub_add_sub_cancel eapp
    (ε (x (t1 + (-hstep_i) * T.nodes q)) (t1 + (-hstep_i) * T.nodes q)) _]
  exact ((norm_add_le _ _).trans (add_le_add heapp hlip_bd)).trans_eq (by dsimp [Λst]; ring)

private noncomputable def noiseStageRel {s : ℕ} (T : ButcherTableau s) (K M₀ : ℝ) : ℕ → ℝ
  | 0 => 0
  | m + 1 => T.rowSumNorm * ((K + M₀) + K * noiseStageRel T K M₀ m)

private lemma noiseStageRel_nonneg {s : ℕ} (T : ButcherTableau s) {K M₀ : ℝ}
    (hK : 0 ≤ K) (hM₀ : 0 ≤ M₀) (m : ℕ) : 0 ≤ noiseStageRel T K M₀ m := by
  induction m with
  | zero => exact le_rfl
  | succ k ih =>
    exact mul_nonneg T.rowSumNorm_nonneg
      (add_nonneg (add_nonneg hK hM₀) (mul_nonneg hK ih))

private lemma noiseStageRel_mono {s : ℕ} (T : ButcherTableau s) {K M₀ : ℝ}
    (hK : 0 ≤ K) (hM₀ : 0 ≤ M₀) : Monotone (noiseStageRel T K M₀) := by
  refine monotone_nat_of_le_succ fun m ↦ ?_
  induction m with
  | zero => exact noiseStageRel_nonneg T hK hM₀ 1
  | succ k ih =>
    dsimp [noiseStageRel]
    exact mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left ih hK)) T.rowSumNorm_nonneg

/-- **Theorem 1 (`thm:STORK_convergence`, noise-DM STORK-4,
`iclr2026_conference.tex:631-635,1047-1059`)**:
for any explicit, node-consistent order-`4` Butcher tableau `T` with nodes in `[0, 1]`, globally
Lipschitz `C^5` drift `dmDrift f g σ ε` with `C^5` components (`σ ≠ 0`) and globally Lipschitz `ε`,
non-Taylor `storkExactRollout T` converges with order `O(h^4)` on arbitrary variable backward
meshes, while noise-DM `storkNoise4Rollout T` converges with order `O(h^2)` both to `x (grid 0)`
and to `storkExactRollout T` on quasi-uniform backward meshes (`r * h ≤ grid (i + 1) - grid i ≤ h`,
`h ≤ 1`). -/
theorem stork_noise_dm_convergence_order_two {s : ℕ} {E : Type*} [NormedAddCommGroup E]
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
      ‖storkNoise4Rollout T f g σ ε grid M (x (grid M)) 0 - x (grid 0)‖ ≤ Cnoise * h ^ 2 ∧
        ‖storkNoise4Rollout T f g σ ε grid M (x (grid M)) 0 -
            storkExactRollout T (fun t y ↦ dmDrift f g σ ε y t) grid M (x (grid M)) 0‖ ≤
          Cnoise * h ^ 2) := by
  let v : ℝ → E → E := fun t y ↦ dmDrift f g σ ε y t
  have hv_lip' : LipschitzWith K (Function.uncurry v) := hv_lip
  have hx' : ∀ t : ℝ, HasDerivAt x (v t (x t)) t := hx
  have hv_cd : ContDiff ℝ 5 (Function.uncurry v) :=
    contDiff_dmDrift hf_cd hg_cd hσ_cd hσ_ne hε_cd
  have hcd3 : ContDiff ℝ ((2 + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry v) :=
    hv_cd.of_le (by norm_num)
  have haug := lipschitzWith_augmentField hv_lip'
  have hx_cd5 : ContDiff ℝ ((4 + 1 : ℕ) : WithTop ℕ∞) x :=
    contDiff_integralCurve_local (m := 4) hv_lip' (hv_cd.of_le (by norm_num)) hx'
  have hx_cd4 : ContDiff ℝ 4 x := hx_cd5.of_le (by norm_num)
  have hx_cd3 : ContDiff ℝ 3 x := hx_cd5.of_le (by norm_num)
  have hx_cd2 : ContDiff ℝ 2 x := hx_cd5.of_le (by norm_num)
  let gv : ℝ → E := fun t ↦ v t (x t)
  have hgv_cd3 : ContDiff ℝ 3 gv := hcd3.comp (contDiff_id.prodMk hx_cd3)
  let geps : ℝ → E := fun t ↦ ε (x t) t
  have hgeps_cd4 : ContDiff ℝ 4 geps :=
    (hε_cd.of_le (by norm_num)).comp (contDiff_id.prodMk hx_cd4)
  obtain ⟨M₀, -, hM₀⟩ := exists_bound_derivWithin_Icc (n := 3) (k := 0) (by decide) hgv_cd3 hab
  have hM₀' : ∀ t ∈ Set.Icc a b, ‖v t (x t)‖ ≤ M₀ := fun t ht ↦ by
    simpa [gv, iteratedDerivWithin_zero] using hM₀ t ht
  obtain ⟨M₂, hM₂_nn, hM₂⟩ := exists_bound_derivWithin_Icc (n := 3) (k := 2) (by decide)
    hx_cd3 hab
  obtain ⟨M₃, hM₃_nn, hM₃⟩ := exists_bound_derivWithin_Icc (n := 3) (k := 3) (by decide)
    hx_cd3 hab
  obtain ⟨M₄, hM₄_nn, hM₄⟩ := exists_bound_derivWithin_Icc (n := 4) (k := 4) (by decide)
    hgeps_cd4 hab
  have hCst_stage : ∃ Cst ≥ 0, ∀ t₀ ∈ Set.Icc a b, ∀ hs : ℝ, |hs| ≤ 1 →
      (∀ j : Fin s, t₀ + hs * T.nodes j ∈ Set.Icc a b) → ∀ j : Fin s,
      ‖T.explicitStagesNonauto v t₀ hs (x t₀) j - x (t₀ + hs * T.nodes j)‖ ≤ Cst * |hs| ^ 2 := by
    have hM₀_nn : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀' a ⟨le_rfl, hab.le⟩)
    have hdv_all : ∀ t₀ ∈ Set.Icc a b, derivWithin x (Set.Icc a b) t₀ = v t₀ (x t₀) := fun t₀ ht₀ ↦
      (hx t₀).hasDerivWithinAt.derivWithin ((uniqueDiffOn_Icc hab).uniqueDiffWithinAt ht₀)
    let stageRel := noiseStageRel T (K : ℝ) M₀
    have hsr_nn : ∀ m : ℕ, 0 ≤ stageRel m := noiseStageRel_nonneg T K.coe_nonneg hM₀_nn
    have hsr_mono : Monotone stageRel := noiseStageRel_mono T K.coe_nonneg hM₀_nn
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
        · rw [ButcherTableau.explicitStagesNonauto_apply, hi0]; simp [stageRel, noiseStageRel]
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
                have hd := hv_lip'.dist_le_mul
                  (t₀ + hstep * T.nodes l, T.explicitStagesNonauto v t₀ hstep (x t₀) l) (t₀, x t₀)
                rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair, dist_eq_norm,
                  dist_eq_norm, Prod.norm_def, Real.norm_eq_abs] at hd
                exact hd.trans (mul_le_mul_of_nonneg_left (max_le (ht_diff.trans
                  (le_add_of_nonneg_right (hsr_nn m))) (hyl.trans (le_add_of_nonneg_left
                  zero_le_one))) K.coe_nonneg)
              calc
                ‖v (t₀ + hstep * T.nodes l) (T.explicitStagesNonauto v t₀ hstep (x t₀) l)‖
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
          rw [hm]; dsimp only [stageRel, noiseStageRel]; ring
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
          have hd := hv_lip'.dist_le_mul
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
  obtain ⟨Cst, hCst, hstage⟩ := hCst_stage
  obtain ⟨Bf, hBf, hf_bd⟩ := exists_bound_abs_Icc hf_cd.continuous.continuousOn
  have hgσ_cont : ContinuousOn (fun t : ℝ ↦ g t ^ 2 / (2 * σ t)) (Set.Icc a b) :=
    ((hg_cd.continuous.pow 2).div (continuous_const.mul hσ_cd.continuous)
      fun t ↦ mul_ne_zero two_ne_zero (hσ_ne t)).continuousOn
  obtain ⟨Bσ, hBσ, hgσ_bd⟩ := exists_bound_abs_Icc hgσ_cont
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
  let Ar : ℝ := 1 + 6 / r + 2 / r ^ 2 + 22 / r ^ 3
  let Br : ℝ := 14 / 3 + 36 / r + 48 / r ^ 2 + 144 / r ^ 3
  have hAr : 0 ≤ Ar := by positivity
  have hBr : 0 ≤ Br := by positivity
  let c₁ : ℝ := (1 + (3 / 4 : ℝ) * (K : ℝ)) * (M₂ / 4) + M₃ / 8
  have hc₁ : 0 ≤ c₁ := by dsimp [c₁]; positivity
  let c₂ : ℝ := (1 + (1 / (2 * r) + 1) * (K : ℝ)) * c₁ + M₃
  have hc₂ : 0 ≤ c₂ := by dsimp [c₂]; positivity
  let c₃ : ℝ := (1 + (1 / (2 * r) + 1) * (K : ℝ)) * c₂ + (1 / (2 * r)) * (K : ℝ) * c₁ + M₃
  have hc₃ : 0 ≤ c₃ := by dsimp [c₃]; positivity
  let Λtot : ℝ := Λrk + Camp * ((Ar + Λst) * (Kε : ℝ))
  let Dtot : ℝ := Cloc + Camp * (Br * M₄ + (Kε : ℝ) * Cst)
  have hΛtot : 0 ≤ Λtot := add_nonneg hΛrk
    (mul_nonneg hCamp (mul_nonneg (add_nonneg hAr hΛst_nn) Kε.coe_nonneg))
  have hDtot : 0 ≤ Dtot := add_nonneg hCloc
    (mul_nonneg hCamp (add_nonneg (mul_nonneg hBr hM₄_nn) (mul_nonneg Kε.coe_nonneg hCst)))
  let Cnoise : ℝ := Real.exp (Λtot * (b - a) / r) * (c₃ + (b - a) / r * Dtot)
  have hCnoise : 0 ≤ Cnoise := mul_nonneg (Real.exp_nonneg _)
    (add_nonneg hc₃ (mul_nonneg (div_nonneg (sub_nonneg.mpr hab.le) hr.le) hDtot))
  refine ⟨hex4, Cnoise + Cex2, add_nonneg hCnoise hCex2, fun M grid h hh hh1 ha hb hgrid ↦ ?_⟩
  let y := storkNoise4Rollout T f g σ ε grid M (x (grid M))
  have hΔ_pos : ∀ k < M, 0 < grid (k + 1) - grid k := fun k hk ↦
    lt_of_lt_of_le (mul_pos hr hh) (hgrid k hk).1
  have hv_eq_dmRhs : (fun t y ↦ dmRhs f g σ (ε y t) y t) = v :=
    funext fun t ↦ funext fun y ↦ (dmDrift_eq_dmRhs f g σ ε y t).symm
  have hinit : ∀ k ≤ 3, ‖y (M - min k M) - x (grid (M - min k M))‖ ≤ c₃ * h ^ 2 := by
    intro k hk
    set j := min k M
    have hj3 : j ≤ 3 := le_trans (min_le_left _ _) hk
    have hjM : j ≤ M := min_le_right k M
    have hsu := storkNoise4Rollout_startUp T f g σ ε grid (M := M) (i := M - j)
      (by omega) (x (grid M))
    rw [hv_eq_dmRhs] at hsu
    have hyj : y (M - j) = startUpTraj v grid M (x (grid M)) (M - j) := hsu
    rw [hyj]
    exact norm_startUpTraj_sub_sol_le hj3 hjM hr hh hh1 ha hb hgrid K.coe_nonneg
      (fun t _ u₁ u₂ ↦ lip_uncurry_fst hv_lip' t u₁ u₂) hx_cd3.contDiffOn
      (fun t _ ↦ (hx' t).hasDerivWithinAt) hM₂ hM₃
  have hstep : ∀ m, 3 ≤ m → m < M →
      ‖y (M - (m + 1)) - x (grid (M - (m + 1)))‖ ≤
        (1 + h * Λtot) * maxBackErrNoise y x grid M m + Dtot * h ^ 3 := by
    intro m hm hmM
    let i := M - (m + 1)
    have hi4 : i + 4 ≤ M := by omega
    have hgi1 : grid (i + 1) ∈ Set.Icc a b := grid_mem_Icc_local ha hb hΔ_pos (by omega)
    have hgi_mem : grid i ∈ Set.Icc a b := grid_mem_Icc_local ha hb hΔ_pos (by omega)
    let hstep_i := grid (i + 1) - grid i
    have hh_i_pos : 0 < hstep_i := hΔ_pos i (by omega)
    have hh_i_le : hstep_i ≤ h := (hgrid i (by omega)).2
    have hh_i_1 : |-hstep_i| ≤ 1 := by
      rw [abs_neg, abs_of_pos hh_i_pos]; exact hh_i_le.trans hh1
    have htm : ∀ q : Fin s, grid (i + 1) + (-hstep_i) * T.nodes q ∈ Set.Icc a b := fun q ↦
      ⟨hgi_mem.1.trans (by
          have h1 : grid i = grid (i + 1) + (-hstep_i) := by dsimp [hstep_i]; ring
          rw [h1, add_le_add_iff_left, neg_mul]
          exact neg_le_neg (mul_le_of_le_one_right hh_i_pos.le (hnodes q).2)),
       (add_le_of_nonpos_right
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hh_i_pos.le) (hnodes q).1)).trans
          hgi1.2⟩
    have hgi1_R : grid (i + 1) ∈ Metric.closedBall (0 : ℝ) R := by
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
      refine (abs_le.mpr ⟨?_, ?_⟩).trans (le_max_right _ _)
      · exact (neg_le_neg (le_max_left |a| |b|)).trans ((neg_abs_le a).trans hgi1.1)
      · exact hgi1.2.trans ((le_abs_self b).trans (le_max_right |a| |b|))
    have hxi1_R : x (grid (i + 1)) ∈ Metric.closedBall (0 : E) R := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hbx := hMx (grid (i + 1)) hgi1
      rw [Real.norm_eq_abs, abs_norm] at hbx
      exact hbx.trans ((le_max_left Mx 0).trans (le_max_left _ _))
    have hfl := hloc (x (grid (i + 1))) hxi1_R (grid (i + 1)) hgi1_R (-hstep_i) hh_i_1
    have hx_fl : x (grid i) =
        (TauCeti.flowOfLipschitz (augmentField v) haug (-hstep_i)
          (x (grid (i + 1)), grid (i + 1))).1 := by
      simpa [hstep_i, neg_sub] using
        integralCurve_eq_flowOfLipschitz_augmentField haug hx' (grid (i + 1)) (grid i)
    rw [← hx_fl, abs_neg, abs_of_pos hh_i_pos] at hfl
    have hloc_exact : ‖T.explicitStepNonauto v (grid (i + 1)) (-hstep_i) (x (grid (i + 1))) -
        x (grid i)‖ ≤ Cloc * h ^ 3 :=
      hfl.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh_i_pos.le hh_i_le 3) hCloc)
    have hstab_exact := norm_explicitStepNonauto_noise_sub_le T (grid (i + 1)) K.coe_nonneg hh_i_1
      (lip_uncurry_fst hv_lip') (y (i + 1)) (x (grid (i + 1)))
    rw [abs_neg, abs_of_pos hh_i_pos] at hstab_exact
    have he1 : ‖y (i + 1) - x (grid (i + 1))‖ ≤ maxBackErrNoise y x grid M m := by
      simpa [i, show M - m = i + 1 by omega] using le_maxBackErrNoise y x grid M (k := m) le_rfl
    have he2 : ‖y (i + 2) - x (grid (i + 2))‖ ≤ maxBackErrNoise y x grid M m := by
      simpa [i, show M - (m - 1) = i + 2 by omega] using
        le_maxBackErrNoise y x grid M (k := m - 1) (Nat.sub_le m 1)
    have he3 : ‖y (i + 3) - x (grid (i + 3))‖ ≤ maxBackErrNoise y x grid M m := by
      simpa [i, show M - (m - 2) = i + 3 by omega] using
        le_maxBackErrNoise y x grid M (k := m - 2) (Nat.sub_le m 2)
    have he4 : ‖y (i + 4) - x (grid (i + 4))‖ ≤ maxBackErrNoise y x grid M m := by
      simpa [i, show M - (m - 3) = i + 4 by omega] using
        le_maxBackErrNoise y x grid M (k := m - 3) (Nat.sub_le m 3)
    have hstab_bd : ‖T.explicitStepNonauto v (grid (i + 1)) (-hstep_i) (y (i + 1)) -
        T.explicitStepNonauto v (grid (i + 1)) (-hstep_i) (x (grid (i + 1)))‖ ≤
        (1 + h * Λrk) * maxBackErrNoise y x grid M m := by
      refine hstab_exact.trans (mul_le_mul ?_ he1 (norm_nonneg _)
        (add_nonneg zero_le_one (mul_nonneg hh.le hΛrk)))
      simpa [Λrk, Λst] using add_le_add (le_refl (1 : ℝ)) (mul_le_mul_of_nonneg_right hh_i_le hΛrk)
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
    let δ : ℝ := (Ar + Λst) * (Kε : ℝ) * maxBackErrNoise y x grid M m +
      (Br * M₄ + (Kε : ℝ) * Cst) * h ^ 2
    have hδ_nn : 0 ≤ δ :=
      add_nonneg (mul_nonneg (mul_nonneg (add_nonneg hAr hΛst_nn) Kε.coe_nonneg)
        (maxBackErrNoise_nonneg y x grid M m))
        (mul_nonneg (add_nonneg (mul_nonneg hBr hM₄_nn) (mul_nonneg Kε.coe_nonneg hCst))
          (sq_nonneg h))
    have hh_i_neg : grid i - grid (i + 1) = -hstep_i := by dsimp [hstep_i]; ring
    have hyi : y i = ButcherTableau.dmNoiseStepNonauto T f g σ ε epsApprox (grid (i + 1))
        (-hstep_i) (y (i + 1)) := by
      have hst := storkNoise4Rollout_step T f g σ ε grid hi4 (x (grid M))
      dsimp only at hst
      rw [hh_i_neg] at hst
      exact hst
    have hdm_step : ‖y i - T.explicitStepNonauto v (grid (i + 1)) (-hstep_i) (y (i + 1))‖ ≤
        h * Camp * δ := by
      rw [hyi]
      have hdm := ButcherTableau.norm_dmNoiseStepNonauto_sub_explicitStepNonauto_le hExp hnc hh_i_1
        hBf hBσ hδ_nn (fun q ↦ hf_bd _ (htm q)) (fun q ↦ hgσ_bd _ (htm q)) fun q _ ↦ by
          refine stork_noise_stage_eps_err_le hv_lip hε_lip hCst hstage hgi1 htm hh_i_pos hh_i_le
            hh_i_1 he1 q ?_
          have hdt_abs : |-hstep_i * T.nodes q| ≤ h := by
            rw [abs_mul, abs_neg, abs_of_pos hh_i_pos]
            exact (mul_le_mul hh_i_le
              (abs_le.mpr ⟨(neg_nonpos.mpr zero_le_one).trans (hnodes q).1, (hnodes q).2⟩)
              (abs_nonneg _) hh.le).trans_eq (mul_one h)
          have h30 : grid (i + 4) - grid (i + 1) ≤ 3 * h := by
            have h1 := (hgrid (i + 1) (by omega)).2
            have h2 := (hgrid (i + 2) (by omega)).2
            have h3 := (hgrid (i + 3) (by omega)).2
            calc
              grid (i + 4) - grid (i + 1)
                  = (grid (i + 4) - grid (i + 3)) + (grid (i + 3) - grid (i + 2)) +
                    (grid (i + 2) - grid (i + 1)) := by ring
              _ ≤ h + h + h := add_le_add (add_le_add h3 h2) h1
              _ = 3 * h := by ring
          exact stork_noise_eps_approx_le hr hh hh1 hε_lip hgi1.1
            (grid_mem_Icc_local ha hb hΔ_pos (by omega)).2 (hgrid (i + 1) (by omega)).1
            (hgrid (i + 2) (by omega)).1 (hgrid (i + 3) (by omega)).1 h30
            (htm q) hdt_abs he1 he2 he3 he4 hgeps_cd4.contDiffOn hM₄
      rw [abs_neg, abs_of_pos hh_i_pos] at hdm
      exact (hdm.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hh_i_le hCamp) hδ_nn)).trans_eq (by ring)
    rw [← sub_add_sub_cancel (y i)
      (T.explicitStepNonauto v (grid (i + 1)) (-hstep_i) (y (i + 1))) (x (grid i)),
      ← sub_add_sub_cancel (T.explicitStepNonauto v (grid (i + 1)) (-hstep_i) (y (i + 1)))
      (T.explicitStepNonauto v (grid (i + 1)) (-hstep_i) (x (grid (i + 1)))) (x (grid i))]
    refine ((norm_add_le _ _).trans (add_le_add hdm_step ((norm_add_le _ _).trans
      (add_le_add hstab_bd hloc_exact)))).trans_eq ?_
    dsimp only [Λtot, Dtot, Λrk, δ]
    ring
  have hglobal : ‖y 0 - x (grid 0)‖ ≤ Cnoise * h ^ 2 :=
    maxBackErrNoise_gronwall_le y x grid hr hh ha hb (fun i hi ↦ (hgrid i hi).1) hc₃ hΛtot hDtot
      hinit hstep
  have hex : ‖storkExactRollout T v grid M (x (grid M)) 0 - x (grid 0)‖ ≤ Cex2 * h ^ 2 :=
    hexact2 M grid h hh hh1 ha hb fun i hi ↦ ⟨hΔ_pos i hi, (hgrid i hi).2⟩
  refine ⟨hglobal.trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCex2) (sq_nonneg h)), ?_⟩
  rw [← sub_add_sub_cancel (y 0) (x (grid 0)) (storkExactRollout T v grid M (x (grid M)) 0)]
  refine (norm_add_le _ _).trans ?_
  rw [norm_sub_rev (x (grid 0)) _]
  exact (add_le_add hglobal hex).trans_eq (by ring)

/-- Concrete noise-DM **Theorem 1 (`thm:STORK_convergence`)** instantiation for `rock4Tableau5`. -/
theorem stork4_rock4Tableau5_noise_dm_convergence {E : Type*} [NormedAddCommGroup E]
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
      ‖storkNoise4Rollout rock4Tableau5 f g σ ε grid M (x (grid M)) 0 - x (grid 0)‖ ≤
          Cnoise * h ^ 2 ∧
        ‖storkNoise4Rollout rock4Tableau5 f g σ ε grid M (x (grid M)) 0 -
            storkExactRollout rock4Tableau5 (fun t y ↦ dmDrift f g σ ε y t) grid M (x (grid M)) 0‖ ≤
          Cnoise * h ^ 2) :=
  stork_noise_dm_convergence_order_two rock4Tableau5_isExplicit rock4Tableau5_isNodeConsistent
    rock4Tableau5_nodes_mem_Icc rock4Tableau5_isOrder_four hab hr hv_lip hε_lip hf_cd hg_cd hσ_cd
    hσ_ne hε_cd hx

/-! ### Joint 2D Non-Vacuity Witnesses (`EuclideanSpace ℝ (Fin 2)`) -/

/-- Unit circle trajectory `t ↦ (cos t, sin t)` in `EuclideanSpace ℝ (Fin 2)` for joint
non-vacuity witnesses. -/
noncomputable def unitCircle2D (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  Real.cos t • EuclideanSpace.single 0 (1 : ℝ) + Real.sin t • EuclideanSpace.single 1 (1 : ℝ)

/-- Definitional unfolding of `unitCircle2D`. -/
lemma unitCircle2D_def (t : ℝ) :
    unitCircle2D t =
      Real.cos t • EuclideanSpace.single 0 (1 : ℝ) +
        Real.sin t • EuclideanSpace.single 1 (1 : ℝ) := by rfl

private lemma unitCircle2D_hasDerivAt (t : ℝ) :
    HasDerivAt unitCircle2D
      (-Real.sin t • EuclideanSpace.single 0 (1 : ℝ) +
        Real.cos t • EuclideanSpace.single 1 (1 : ℝ)) t :=
  ((Real.hasDerivAt_cos t).smul_const (EuclideanSpace.single 0 (1 : ℝ))).add
    ((Real.hasDerivAt_sin t).smul_const (EuclideanSpace.single 1 (1 : ℝ)))

private lemma unitCircle2D_coord0 (t : ℝ) : unitCircle2D t 0 = Real.cos t := by
  simp [unitCircle2D]

private lemma unitCircle2D_coord1 (t : ℝ) : unitCircle2D t 1 = Real.sin t := by
  simp [unitCircle2D]

/-- Coupled nonlinear `C^∞` globally Lipschitz 2D noise field used to instantiate
`stork4_rock4Tableau5_noise_dm_convergence`. -/
noncomputable def dmNoiseNonlin2D (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  ((2 * Real.cos t - Real.sin t + Real.sin (x 1 - Real.sin t)) / 2) •
      EuclideanSpace.single 0 (1 : ℝ) +
    ((Real.cos t + 2 * Real.sin t + Real.sin (x 0 - Real.cos t)) / 2) •
      EuclideanSpace.single 1 (1 : ℝ)

/-- Definitional unfolding of `dmNoiseNonlin2D`. -/
lemma dmNoiseNonlin2D_def (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    dmNoiseNonlin2D x t =
      ((2 * Real.cos t - Real.sin t + Real.sin (x 1 - Real.sin t)) / 2) •
          EuclideanSpace.single 0 (1 : ℝ) +
        ((Real.cos t + 2 * Real.sin t + Real.sin (x 0 - Real.cos t)) / 2) •
          EuclideanSpace.single 1 (1 : ℝ) := by
  rfl

private lemma dmNoiseNonlin2D_contDiff (m : WithTop ℕ∞) :
    ContDiff ℝ m (Function.uncurry fun t x ↦ dmNoiseNonlin2D x t) := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hp0 : ContDiff ℝ m (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦ q.2 0) :=
    p0.contDiff.comp contDiff_snd
  have hp1 : ContDiff ℝ m (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦ q.2 1) :=
    p1.contDiff.comp contDiff_snd
  have hcos : ContDiff ℝ m (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦ Real.cos q.1) :=
    (Real.contDiff_cos.of_le le_top).comp contDiff_fst
  have hsin : ContDiff ℝ m (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦ Real.sin q.1) :=
    (Real.contDiff_sin.of_le le_top).comp contDiff_fst
  have hc0 : ContDiff ℝ m (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      (2 * Real.cos q.1 - Real.sin q.1 + Real.sin (q.2 1 - Real.sin q.1)) / 2) :=
    (((contDiff_const.mul hcos).sub hsin).add
      ((Real.contDiff_sin.of_le le_top).comp (hp1.sub hsin))).div_const 2
  have hc1 : ContDiff ℝ m (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      (Real.cos q.1 + 2 * Real.sin q.1 + Real.sin (q.2 0 - Real.cos q.1)) / 2) :=
    ((hcos.add (contDiff_const.mul hsin)).add
      ((Real.contDiff_sin.of_le le_top).comp (hp0.sub hcos))).div_const 2
  simpa [Function.uncurry_def, dmNoiseNonlin2D] using
    (hc0.smul contDiff_const).add (hc1.smul contDiff_const)

private lemma lipschitzWith_dmNoiseNonlin2D :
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
    simp only [dmNoiseNonlin2D, a0, a1, e0, e1, sub_smul]
    abel
  have htwo : |(2 : ℝ)| = 2 := by norm_num
  have ha0 : |a0| ≤ 2 * |p.1 - q.1| + ‖p.2 - q.2‖ / 2 := by
    have hrew : a0 = ((Real.cos p.1 - Real.cos q.1) - ((Real.sin p.1 - Real.sin q.1) / 2)) +
        (Real.sin (p.2 1 - Real.sin p.1) - Real.sin (q.2 1 - Real.sin q.1)) / 2 := by
      dsimp [a0]; ring
    have h1 : |(Real.cos p.1 - Real.cos q.1) - ((Real.sin p.1 - Real.sin q.1) / 2)| ≤
        |p.1 - q.1| + |p.1 - q.1| / 2 := by
      refine (abs_sub _ _).trans (add_le_add hcos ?_)
      rw [abs_div, htwo]
      exact div_le_div_of_nonneg_right hsin zero_le_two
    have h2 : |(Real.sin (p.2 1 - Real.sin p.1) - Real.sin (q.2 1 - Real.sin q.1)) / 2| ≤
        ‖p.2 - q.2‖ / 2 + |p.1 - q.1| / 2 := by
      rw [abs_div, htwo]
      refine (div_le_div_of_nonneg_right hs0 zero_le_two).trans_eq ?_
      ring
    rw [hrew]
    exact ((abs_add_le _ _).trans (add_le_add h1 h2)).trans_eq (by ring)
  have ha1 : |a1| ≤ 2 * |p.1 - q.1| + ‖p.2 - q.2‖ / 2 := by
    have hrew : a1 = (((Real.cos p.1 - Real.cos q.1) / 2) + (Real.sin p.1 - Real.sin q.1)) +
        (Real.sin (p.2 0 - Real.cos p.1) - Real.sin (q.2 0 - Real.cos q.1)) / 2 := by
      dsimp [a1]; ring
    have h1 : |((Real.cos p.1 - Real.cos q.1) / 2) + (Real.sin p.1 - Real.sin q.1)| ≤
        |p.1 - q.1| / 2 + |p.1 - q.1| := by
      refine (abs_add_le _ _).trans (add_le_add ?_ hsin)
      rw [abs_div, htwo]
      exact div_le_div_of_nonneg_right hcos zero_le_two
    have h2 : |(Real.sin (p.2 0 - Real.cos p.1) - Real.sin (q.2 0 - Real.cos q.1)) / 2| ≤
        ‖p.2 - q.2‖ / 2 + |p.1 - q.1| / 2 := by
      rw [abs_div, htwo]
      refine (div_le_div_of_nonneg_right hs1 zero_le_two).trans_eq ?_
      ring
    rw [hrew]
    exact ((abs_add_le _ _).trans (add_le_add h1 h2)).trans_eq (by ring)
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have hm1 : |p.1 - q.1| ≤ max |p.1 - q.1| ‖p.2 - q.2‖ := le_max_left _ _
  have hm2 : ‖p.2 - q.2‖ ≤ max |p.1 - q.1| ‖p.2 - q.2‖ := le_max_right _ _
  calc
    |a0| * ‖e0‖ + |a1| * ‖e1‖ ≤ |a0| * 1 + |a1| * 1 :=
      add_le_add (mul_le_mul_of_nonneg_left hb0 (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hb1 (abs_nonneg _))
    _ = |a0| + |a1| := by ring
    _ ≤ 4 * |p.1 - q.1| + ‖p.2 - q.2‖ := by linarith
    _ ≤ 4 * max |p.1 - q.1| ‖p.2 - q.2‖ + max |p.1 - q.1| ‖p.2 - q.2‖ := by linarith
    _ ≤ (6 : ℝ≥0) * max |p.1 - q.1| ‖p.2 - q.2‖ := by
      norm_num; nlinarith [le_max_left |p.1 - q.1| ‖p.2 - q.2‖, abs_nonneg (p.1 - q.1)]

/-- Non-autonomous nonlinear 2D ODE drift `(-2) • x + 2 • dmNoiseNonlin2D x t` on
`EuclideanSpace ℝ (Fin 2)` with exact trajectory `unitCircle2D`. -/
noncomputable def nonautoVec2D (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (-2 : ℝ) • x + (2 : ℝ) • dmNoiseNonlin2D x t

/-- Definitional unfolding of `nonautoVec2D`. -/
lemma nonautoVec2D_def (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    nonautoVec2D t x = (-2 : ℝ) • x + (2 : ℝ) • dmNoiseNonlin2D x t := by rfl

private lemma nonautoVec2D_eq_dmDrift (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    nonautoVec2D t x = dmDrift (fun _ ↦ -2) (fun _ ↦ 2) (fun _ ↦ 1) dmNoiseNonlin2D x t := by
  simp only [nonautoVec2D, dmDrift_apply]
  norm_num

private lemma nonautoVec2D_lipschitz : LipschitzWith 14 (Function.uncurry nonautoVec2D) := by
  refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
  rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair, dist_eq_norm, dist_eq_norm]
  have h1 : ‖-(2 • p.2) + 2 • q.2‖ ≤ 2 * max |p.1 - q.1| ‖p.2 - q.2‖ := by
    rw [show -(2 • p.2) + 2 • q.2 = (-2 : ℝ) • (p.2 - q.2) by module,
      norm_smul, Real.norm_eq_abs, show |(-2 : ℝ)| = 2 by norm_num]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
  have h2 := lipschitzWith_dmNoiseNonlin2D.dist_le_mul p q
  rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair, dist_eq_norm, dist_eq_norm] at h2
  have hdiff : nonautoVec2D p.1 p.2 - nonautoVec2D q.1 q.2 =
      (-(2 • p.2) + 2 • q.2) +
        (2 : ℝ) • (dmNoiseNonlin2D p.2 p.1 - dmNoiseNonlin2D q.2 q.1) := by
    simp only [nonautoVec2D]
    module
  rw [hdiff, Prod.norm_def, Real.norm_eq_abs]
  rw [Prod.norm_def, Real.norm_eq_abs] at h2
  change ‖(-(2 • p.2) + 2 • q.2) +
      (2 : ℝ) • (dmNoiseNonlin2D p.2 p.1 - dmNoiseNonlin2D q.2 q.1)‖ ≤
    (14 : ℝ≥0) * max |p.1 - q.1| ‖p.2 - q.2‖
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos two_pos]
  norm_num at h2 ⊢
  linarith

private lemma nonautoVec2D_hasDerivAt (t : ℝ) :
    HasDerivAt unitCircle2D (nonautoVec2D t (unitCircle2D t)) t := by
  refine (unitCircle2D_hasDerivAt t).congr_deriv ?_
  rw [nonautoVec2D, dmNoiseNonlin2D, unitCircle2D_coord0, unitCircle2D_coord1]
  simp only [unitCircle2D, sub_self, Real.sin_zero, add_zero, smul_add, smul_smul]
  module

/-- **Joint Non-Vacuity Witness (Flow/Velocity STORK-2 and STORK-4)**: instantiates
`stork2_convergence` (`s = 4`) and `stork4_rock4Tableau5_convergence` on `EuclideanSpace ℝ (Fin 2)`
for the non-autonomous nonlinear `14`-Lipschitz `C^5` ODE `dx/dt = -2 x + 2 dmNoiseNonlin2D x t`
with exact trajectory `t ↦ (cos t, sin t)` on `[0, 1]`. -/
theorem stork_convergence_nonvacuous_example (order : TaylorOrder) :
    (∃ Cex ≥ 0, ∀ (M : ℕ) (grid : ℕ → ℝ) (h : ℝ), 0 < h → h ≤ 1 → 0 ≤ grid 0 → grid M ≤ 1 →
      (∀ i < M, 0 < grid (i + 1) - grid i ∧ grid (i + 1) - grid i ≤ h) →
      ‖storkExactRollout (rkg2Tableau 4) nonautoVec2D grid M (unitCircle2D (grid M)) 0 -
          unitCircle2D (grid 0)‖ ≤ Cex * h ^ 2) ∧
    (∃ Ctay ≥ 0, ∀ (M : ℕ) (grid : ℕ → ℝ) (h : ℝ), 0 < h → h ≤ 1 → 0 ≤ grid 0 → grid M ≤ 1 →
      (∀ i < M, (1 / 2 : ℝ) * h ≤ grid (i + 1) - grid i ∧ grid (i + 1) - grid i ≤ h) →
      ‖storkTaylorRollout (rkg2Tableau 4) order nonautoVec2D grid M
            (unitCircle2D (grid M)) 0 -
          unitCircle2D (grid 0)‖ ≤ Ctay * h ^ 2 ∧
        ‖storkTaylorRollout (rkg2Tableau 4) order nonautoVec2D grid M
            (unitCircle2D (grid M)) 0 -
            storkExactRollout (rkg2Tableau 4) nonautoVec2D grid M (unitCircle2D (grid M)) 0‖ ≤
          Ctay * h ^ 2) ∧
    (∃ C4 ≥ 0, ∀ (M : ℕ) (grid : ℕ → ℝ) (h : ℝ), 0 < h → h ≤ 1 → 0 ≤ grid 0 → grid M ≤ 1 →
      (∀ i < M, 0 < grid (i + 1) - grid i ∧ grid (i + 1) - grid i ≤ h) →
      ‖storkExactRollout rock4Tableau5 nonautoVec2D grid M (unitCircle2D (grid M)) 0 -
          unitCircle2D (grid 0)‖ ≤ C4 * h ^ 4) := by
  have hcd5 : ContDiff ℝ 5 (Function.uncurry nonautoVec2D) := by
    have heq : Function.uncurry nonautoVec2D = fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        (-2 : ℝ) • p.2 + (2 : ℝ) • (Function.uncurry fun t x ↦ dmNoiseNonlin2D x t) p := rfl
    rw [heq]
    exact ((contDiff_const (c := (-2 : ℝ))).smul contDiff_snd).add
      ((contDiff_const (c := (2 : ℝ))).smul (dmNoiseNonlin2D_contDiff 5))
  have hcd_tay : ContDiff ℝ order.minContDiff (Function.uncurry nonautoVec2D) :=
    hcd5.of_le (by exact_mod_cast order.minContDiff_le_five)
  have h2 := stork2_convergence (by decide : 2 ≤ 4) order (K := 14) (a := 0) (b := 1)
    (r := 1 / 2) zero_lt_one (by norm_num) nonautoVec2D_lipschitz hcd_tay nonautoVec2D_hasDerivAt
  have h4 := stork4_rock4Tableau5_convergence order (K := 14) (a := 0) (b := 1) (r := 1 / 2)
    zero_lt_one (by norm_num) nonautoVec2D_lipschitz hcd5 nonautoVec2D_hasDerivAt
  exact ⟨h2.1, h2.2, h4.1⟩

/-- **Joint Non-Vacuity Witness (Noise-DM STORK-4)**: instantiates
`stork4_rock4Tableau5_noise_dm_convergence` on `EuclideanSpace ℝ (Fin 2)` with `f = -2`, `g = 2`,
`σ = 1`, nonlinear `dmNoiseNonlin2D`, and exact solution `unitCircle2D` on `[0, 1]`. -/
theorem stork_noise_dm_nonvacuous_example :
    (∃ Cex ≥ 0, ∀ (M : ℕ) (grid : ℕ → ℝ) (h : ℝ), 0 < h → h ≤ 1 → 0 ≤ grid 0 → grid M ≤ 1 →
      (∀ i < M, 0 < grid (i + 1) - grid i ∧ grid (i + 1) - grid i ≤ h) →
      ‖storkExactRollout rock4Tableau5
          (fun t y ↦ dmDrift (fun _ ↦ -2) (fun _ ↦ 2) (fun _ ↦ 1) dmNoiseNonlin2D y t)
          grid M (unitCircle2D (grid M)) 0 - unitCircle2D (grid 0)‖ ≤ Cex * h ^ 4) ∧
    (∃ Cnoise ≥ 0, ∀ (M : ℕ) (grid : ℕ → ℝ) (h : ℝ), 0 < h → h ≤ 1 → 0 ≤ grid 0 → grid M ≤ 1 →
      (∀ i < M, (1 / 2 : ℝ) * h ≤ grid (i + 1) - grid i ∧ grid (i + 1) - grid i ≤ h) →
      ‖storkNoise4Rollout rock4Tableau5 (fun _ ↦ -2) (fun _ ↦ 2) (fun _ ↦ 1) dmNoiseNonlin2D
          grid M (unitCircle2D (grid M)) 0 - unitCircle2D (grid 0)‖ ≤ Cnoise * h ^ 2 ∧
        ‖storkNoise4Rollout rock4Tableau5 (fun _ ↦ -2) (fun _ ↦ 2) (fun _ ↦ 1) dmNoiseNonlin2D
            grid M (unitCircle2D (grid M)) 0 -
            storkExactRollout rock4Tableau5
              (fun t y ↦ dmDrift (fun _ ↦ -2) (fun _ ↦ 2) (fun _ ↦ 1) dmNoiseNonlin2D y t)
              grid M (unitCircle2D (grid M)) 0‖ ≤ Cnoise * h ^ 2) := by
  have hv_lip : LipschitzWith 14
      (Function.uncurry fun t x ↦
        dmDrift (fun _ ↦ -2) (fun _ ↦ 2) (fun _ ↦ 1) dmNoiseNonlin2D x t) := by
    have heq : (Function.uncurry fun t x ↦
        dmDrift (fun _ ↦ -2) (fun _ ↦ 2) (fun _ ↦ 1) dmNoiseNonlin2D x t) =
        Function.uncurry nonautoVec2D :=
      funext fun p ↦ (nonautoVec2D_eq_dmDrift p.1 p.2).symm
    rw [heq]
    exact nonautoVec2D_lipschitz
  have hx : ∀ t : ℝ, HasDerivAt unitCircle2D
      (dmDrift (fun _ ↦ -2) (fun _ ↦ 2) (fun _ ↦ 1) dmNoiseNonlin2D (unitCircle2D t) t) t := by
    intro t
    rw [← nonautoVec2D_eq_dmDrift]
    exact nonautoVec2D_hasDerivAt t
  exact stork4_rock4Tableau5_noise_dm_convergence (K := 14) (Kε := 6) (a := 0) (b := 1)
    (r := 1 / 2) zero_lt_one (by norm_num) hv_lip lipschitzWith_dmNoiseNonlin2D contDiff_const
    contDiff_const contDiff_const (fun _ ↦ one_ne_zero) (dmNoiseNonlin2D_contDiff 5) hx

end Papers.arxiv_2505_24210
