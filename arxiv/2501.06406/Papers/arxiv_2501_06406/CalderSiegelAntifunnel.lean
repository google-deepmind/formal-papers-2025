module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kashvi Srivastava, Justin Eilertsen,
   Victoria Booth, Santiago Schnell, "Accuracy versus Predominance: Reassessing the validity of
   the quasi-steady-state approximation", arXiv:2501.06406 (v2),
   https://arxiv.org/abs/2501.06406. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_06406.Defs
public import Papers.arxiv_2501_06406.PhasePlaneDynamics
public import PaperLib.Analysis.ODE.Antifunnel
public import PaperLib.Analysis.ODE.PlanarEquilibrium

import PaperLib.Analysis.ODE.PiecewiseSmooth
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Algebra.Order.Field

/-!
# Calder--Siegel Anti-Funnel, Distinguished Slow Manifold, and Rate Bounds

Formalization of the Calder--Siegel lower fence $\alpha_{cs}(s) = m e_0 s / (e_0 + m s)$, the
narrowing anti-funnel $\Gamma_{cs}$, existence and uniqueness of the distinguished slow manifold
$S_0^\varepsilon$ via the Hubbard--West anti-funnel theorem, positive invariance of
$\Gamma_{cs}$ for $a = 0$, and Proposition 1 (`\eqref{bound1}`) in Srivastava, Eilertsen, Booth,
and Schnell, *"Accuracy versus Predominance: Reassessing the validity of the quasi-steady-state
approximation"* (`arXiv:2501.06406v2`).

## Main declarations

1. **Calder--Siegel fence $\alpha_{cs}$ & ordering**: `hasDerivAt_alphaCS`, `alphaCS_zero`,
   `alphaCS_deriv_zero`, `contDiffOn_alphaCS`, `contDiffOn_gammaC`, `gammaC_lt_alphaCS_lt_gammaS`,
   `regionGammaCS_subset_regionGamma`.
2. **Reduced rate `\eqref{CSR}` & strong fence inwardness**: `mmDs_on_alphaCS`,
   `mmDs_on_alphaCS_neg`, `alphaCS_inward_eq`, `alphaCS_inward_lt_zero`,
   `alphaCS_strongLowerFence`, `gammaC_strongUpperFence`.
3. **Narrowing anti-funnel & slow manifold $S_0^\varepsilon$**: `tendsto_alphaCS_atTop`,
   `tendsto_gammaC_atTop`, `tendsto_alphaCS_sub_gammaC_atTop`, `isNarrowingAntifunnel_gammaCS`,
   `existsUnique_slowManifold_gammaCS_Ici`, `existsUnique_slowManifold_gammaCS_Ioi`,
   `tendsto_slope_slowManifold_gammaCS`.
4. **Positive invariance & Proposition 1 (`\eqref{bound1}`)**:
   `isPositivelyInvariant_regionGammaCS_zero`, `mmTraj_mem_regionGammaCS_zero_of_ge_tCross`,
   `mmTraj_mem_regionGammaCS_of_ge_tCross`, `mmDs_bound_of_mem_regionGammaCS`, `prop_bound1`,
   `prop_bound1_deriv`.

## Source correspondence

- `sm145_6-preprint.tex`, `\label{sec:preliminaries}`:
  - `\eqref{CSfence}` (`L615-626`): `hasDerivAt_alphaCS`, `alphaCS_zero`, `alphaCS_deriv_zero`,
    `gammaC_lt_alphaCS_lt_gammaS`, `isNarrowingAntifunnel_gammaCS`,
    `existsUnique_slowManifold_gammaCS_Ici`, `existsUnique_slowManifold_gammaCS_Ioi`.
  - `\eqref{CSR}` (`L628-633`): `mmDs_on_alphaCS`, `mmDs_on_alphaCS_neg`.
  - Proposition 1 & `\eqref{bound1}` (`L637-655`): `isPositivelyInvariant_regionGammaCS_zero`,
    `mmTraj_mem_regionGammaCS_zero_of_ge_tCross`, `mmTraj_mem_regionGammaCS_of_ge_tCross`,
    `prop_bound1`, `prop_bound1_deriv`.
-/

public section

namespace Papers.arxiv_2501_06406

noncomputable section

open Filter Real Set
open scoped Topology

/-! ## 1. Calder--Siegel Lower Fence $\alpha_{cs}$: Derivative, Regularity, and Ordering -/

/-- Derivative of the Calder--Siegel lower fence $\alpha_{cs}(s) = m e_0 s / (e_0 + m s)$
whenever $e_0 + m s \ne 0$. -/
theorem hasDerivAt_alphaCS {k₁ km₁ k₂ e₀ s : ℝ}
    (hden : e₀ + slowSlope k₁ km₁ k₂ e₀ * s ≠ 0) :
    HasDerivAt (alphaCS k₁ km₁ k₂ e₀)
      (slowSlope k₁ km₁ k₂ e₀ * e₀ ^ 2 / (e₀ + slowSlope k₁ km₁ k₂ e₀ * s) ^ 2) s := by
  rw [alphaCS_def]
  refine (((hasDerivAt_id s).const_mul (slowSlope k₁ km₁ k₂ e₀ * e₀)).div
    (((hasDerivAt_id s).const_mul (slowSlope k₁ km₁ k₂ e₀)).const_add e₀) hden).congr_deriv ?_
  simp only [id_eq]; ring

/-- Value $\alpha_{cs}(0) = 0$. -/
theorem alphaCS_zero (k₁ km₁ k₂ e₀ : ℝ) : alphaCS k₁ km₁ k₂ e₀ 0 = 0 := by simp

/-- Origin tangency slope $\alpha_{cs}'(0) = m = \mathrm{slowSlope}$ (`\eqref{CSfence}`). -/
theorem alphaCS_deriv_zero {k₁ km₁ k₂ e₀ : ℝ} (he₀ : e₀ ≠ 0) :
    deriv (alphaCS k₁ km₁ k₂ e₀) 0 = slowSlope k₁ km₁ k₂ e₀ := by
  have hden : e₀ + slowSlope k₁ km₁ k₂ e₀ * 0 ≠ 0 := by simpa using he₀
  rw [(hasDerivAt_alphaCS hden).deriv]
  field_simp [he₀]
  ring

/-- Smoothness (`ContDiffOn ℝ 1`) of $\alpha_{cs}$ on `[0, ∞)` for positive parameters. -/
theorem contDiffOn_alphaCS {k₁ km₁ k₂ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (he₀ : 0 < e₀) :
    ContDiffOn ℝ 1 (alphaCS k₁ km₁ k₂ e₀) (Ici 0) := by
  have hm := slowSlope_pos hk₁ hkm₁ k₂ he₀
  rw [alphaCS_def]
  exact (contDiff_const.mul contDiff_id).contDiffOn.div
    (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffOn
    fun s hs ↦ by nlinarith [mem_Ici.mp hs]

/-- Smoothness (`ContDiffOn ℝ 1`) of $\gamma_c$ on `[0, ∞)` for positive rate constants. -/
theorem contDiffOn_gammaC {k₁ km₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂)
    (e₀ : ℝ) : ContDiffOn ℝ 1 (gammaC k₁ km₁ k₂ e₀) (Ici 0) := by
  have hkm := kmConst_pos hk₁ hkm₁ hk₂
  rw [gammaC_def]
  exact (contDiff_const.mul contDiff_id).contDiffOn.div
    (contDiff_const.add contDiff_id).contDiffOn
    fun s hs ↦ by linarith [mem_Ici.mp hs]

private lemma alphaCS_lt_e₀ {k₁ km₁ k₂ e₀ s : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (he₀ : 0 < e₀) (hs : 0 ≤ s) :
    alphaCS k₁ km₁ k₂ e₀ s < e₀ := by
  have hm := slowSlope_pos hk₁ hkm₁ k₂ he₀
  rw [alphaCS_apply, div_lt_iff₀ (by positivity)]
  nlinarith [sq_pos_of_pos he₀]

/-- Strict ordering $\gamma_c(s) < \alpha_{cs}(s) < \gamma_s(s)$ for all $s > 0$. -/
theorem gammaC_lt_alphaCS_lt_gammaS {k₁ km₁ k₂ e₀ s : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) (hs : 0 < s) :
    gammaC k₁ km₁ k₂ e₀ s < alphaCS k₁ km₁ k₂ e₀ s ∧
      alphaCS k₁ km₁ k₂ e₀ s < gammaS k₁ km₁ e₀ s := by
  set m := slowSlope k₁ km₁ k₂ e₀
  have hm : 0 < m := slowSlope_pos hk₁ hkm₁ k₂ he₀
  have hks := ksConst_pos hk₁ hkm₁
  have hkm := kmConst_pos hk₁ hkm₁ hk₂
  have h1 : e₀ < m * kmConst k₁ km₁ k₂ :=
    (div_lt_iff₀ hkm).mp (div_kmConst_lt_slowSlope hk₁ hkm₁ hk₂ he₀)
  have h2 : m * ksConst k₁ km₁ < e₀ :=
    (lt_div_iff₀ hks).mp (slowSlope_lt_div_ksConst hk₁ hkm₁ hk₂ he₀)
  refine ⟨?_, ?_⟩
  · rw [gammaC_apply, alphaCS_apply, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos he₀ hs]
  · rw [alphaCS_apply, gammaS_apply, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos he₀ hs]

/-- Inclusion $\Gamma_{cs} \subseteq \Gamma$ whenever $a \ge 0$. -/
theorem regionGammaCS_subset_regionGamma {k₁ km₁ k₂ e₀ a : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) (ha : 0 ≤ a) :
    regionGammaCS k₁ km₁ k₂ e₀ a ⊆ regionGamma k₁ km₁ k₂ e₀ := by
  intro p hp
  rw [mem_regionGammaCS_iff] at hp
  rw [mem_regionGamma_iff]
  have hs_nn : 0 ≤ p.1 := ha.trans hp.1
  rcases eq_or_lt_of_le hs_nn with hs0 | hs_pos
  · have hc0 : p.2 = 0 := by
      have h1 := hp.2.1; have h2 := hp.2.2
      rw [← hs0, gammaC_zero] at h1; rw [← hs0, alphaCS_zero] at h2; linarith
    rw [← hs0, hc0, gammaC_zero, gammaS_zero]
    exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
  · have hkm := kmConst_pos hk₁ hkm₁ hk₂
    have hgamC_nn : 0 ≤ gammaC k₁ km₁ k₂ e₀ p.1 := by
      rw [gammaC_apply]; exact div_nonneg (mul_nonneg he₀.le hs_pos.le) (by linarith)
    exact ⟨hs_pos.le, hgamC_nn.trans hp.2.1, hp.2.1,
      hp.2.2.trans (gammaC_lt_alphaCS_lt_gammaS hk₁ hkm₁ hk₂ he₀ hs_pos).2.le⟩

/-! ## 2. Calder--Siegel Reduced Rate `\eqref{CSR}` and Strong Fence Inwardness -/

/-- Exact substitution identity `\eqref{CSR}`: $\dot{s}(s, \alpha_{cs}(s)) = \mathrm{csRate}(s)$
whenever $e_0 + m s \ne 0$. -/
theorem mmDs_on_alphaCS (k₁ km₁ k₂ e₀ s : ℝ)
    (hden : e₀ + slowSlope k₁ km₁ k₂ e₀ * s ≠ 0) :
    mmDs k₁ km₁ e₀ (s, alphaCS k₁ km₁ k₂ e₀ s) = csRate k₁ km₁ k₂ e₀ s := by
  rw [mmDs_apply, alphaCS_apply, csRate_apply]
  field_simp [hden]
  ring

/-- Strict negativity of $\dot{s}$ along $\alpha_{cs}$ for $s > 0$. -/
theorem mmDs_on_alphaCS_neg {k₁ km₁ k₂ e₀ s : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) (hs : 0 < s) :
    mmDs k₁ km₁ e₀ (s, alphaCS k₁ km₁ k₂ e₀ s) < 0 := by
  have hm := slowSlope_pos hk₁ hkm₁ k₂ he₀
  have hden : 0 < e₀ + slowSlope k₁ km₁ k₂ e₀ * s := by positivity
  rw [mmDs_on_alphaCS k₁ km₁ k₂ e₀ s hden.ne', csRate_apply]
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (div_pos (mul_pos he₀ hs) hden))
    (sub_mul_slowSlope_pos hk₁ hkm₁ hk₂ he₀)

/-- Exact algebraic formula for the fence inwardness quantity
$\dot{c}(s, \alpha_{cs}(s)) - \alpha_{cs}'(s) \dot{s}(s, \alpha_{cs}(s))$. -/
theorem alphaCS_inward_eq {k₁ km₁ k₂ e₀ s : ℝ}
    (hk₁ : k₁ ≠ 0) (hkm₁ : km₁ ≠ 0) (hnn : 0 ≤ originDisc k₁ km₁ k₂ e₀)
    (hden : e₀ + slowSlope k₁ km₁ k₂ e₀ * s ≠ 0) :
    let m := slowSlope k₁ km₁ k₂ e₀
    mmDc k₁ km₁ k₂ e₀ (s, alphaCS k₁ km₁ k₂ e₀ s) -
        deriv (alphaCS k₁ km₁ k₂ e₀) s * mmDs k₁ km₁ e₀ (s, alphaCS k₁ km₁ k₂ e₀ s) =
      -e₀ * m ^ 2 * s ^ 2 * (2 * e₀ + m * s) * (k₁ * e₀ - km₁ * m) / (e₀ + m * s) ^ 3 := by
  intro m
  obtain ⟨hm_ks, _⟩ := slope_quad_ks hk₁ hkm₁ hnn
  have hq : km₁ * m ^ 2 + (km₁ + k₂ - k₁ * e₀) * m - k₁ * e₀ = 0 := by
    have hmul : k₁ * (ksConst k₁ km₁ * m ^ 2 + (kmConst k₁ km₁ k₂ - e₀) * m - e₀) = 0 := by
      dsimp only [m]; rw [hm_ks, mul_zero]
    linear_combination hmul - m ^ 2 * mul_ksConst hk₁ km₁ - m * mul_kmConst hk₁ km₁ k₂
  rw [(hasDerivAt_alphaCS hden).deriv, mmDs_on_alphaCS k₁ km₁ k₂ e₀ s hden,
    mmDc_apply, alphaCS_apply, csRate_apply]
  dsimp only [m] at hq ⊢
  field_simp [hden]
  linear_combination -e₀ * s * (e₀ + slowSlope k₁ km₁ k₂ e₀ * s) ^ 2 * hq

/-- Strict inwardness $\dot{c}(s, \alpha_{cs}(s)) - \alpha_{cs}'(s)\dot{s}(s, \alpha_{cs}(s)) < 0$
along the Calder--Siegel fence for all $s > 0$. -/
theorem alphaCS_inward_lt_zero {k₁ km₁ k₂ e₀ s : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) (hs : 0 < s) :
    mmDc k₁ km₁ k₂ e₀ (s, alphaCS k₁ km₁ k₂ e₀ s) -
        deriv (alphaCS k₁ km₁ k₂ e₀) s *
          mmDs k₁ km₁ e₀ (s, alphaCS k₁ km₁ k₂ e₀ s) < 0 := by
  have hm := slowSlope_pos hk₁ hkm₁ k₂ he₀
  have hden : 0 < e₀ + slowSlope k₁ km₁ k₂ e₀ * s := by positivity
  rw [alphaCS_inward_eq hk₁.ne' hkm₁.ne' (originDisc_pos hk₁ hkm₁ k₂ he₀).le hden.ne']
  have hsub := sub_mul_slowSlope_pos hk₁ hkm₁ hk₂ he₀
  have hnum : 0 < e₀ * slowSlope k₁ km₁ k₂ e₀ ^ 2 * s ^ 2 *
      (2 * e₀ + slowSlope k₁ km₁ k₂ e₀ * s) * (k₁ * e₀ - km₁ * slowSlope k₁ km₁ k₂ e₀) := by
    positivity
  have hneg : -e₀ * slowSlope k₁ km₁ k₂ e₀ ^ 2 * s ^ 2 *
      (2 * e₀ + slowSlope k₁ km₁ k₂ e₀ * s) * (k₁ * e₀ - km₁ * slowSlope k₁ km₁ k₂ e₀) < 0 := by
    linarith
  exact div_neg_of_neg_of_pos hneg (by positivity)

/-- $\alpha_{cs}$ is a $C^1$ strong lower fence (`ODE.IsStrongLowerFenceOn`) for `mmSlope` on
`[a, ∞)` whenever $a > 0$. -/
theorem alphaCS_strongLowerFence {k₁ km₁ k₂ e₀ a : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) (ha : 0 < a) :
    ODE.IsStrongLowerFenceOn (mmSlope k₁ km₁ k₂ e₀) (Ici a) (alphaCS k₁ km₁ k₂ e₀) := by
  have hm := slowSlope_pos hk₁ hkm₁ k₂ he₀
  refine ODE.IsStrongLowerFenceOn.of_hasDerivAt
    ((contDiffOn_alphaCS hk₁ hkm₁ he₀).mono (Ici_subset_Ici.mpr ha.le))
    (uniqueDiffOn_Ici a)
    (fun s hs ↦ hasDerivAt_alphaCS (by have := ha.trans_le (mem_Ici.mp hs); positivity))
    fun s hs ↦ ?_
  have hs_pos : 0 < s := ha.trans_le (mem_Ici.mp hs)
  have hden : 0 < e₀ + slowSlope k₁ km₁ k₂ e₀ * s := by positivity
  rw [← (hasDerivAt_alphaCS hden.ne').deriv, ← mmDc_div_mmDs_eq_mmSlope hk₁.ne',
    lt_div_iff_of_neg (mmDs_on_alphaCS_neg hk₁ hkm₁ hk₂ he₀ hs_pos)]
  exact sub_lt_zero.mp (alphaCS_inward_lt_zero hk₁ hkm₁ hk₂ he₀ hs_pos)

/-- $\gamma_c$ is a $C^1$ strong upper fence (`ODE.IsStrongUpperFenceOn`) for `mmSlope` on
`[a, ∞)` whenever $a > 0$. -/
theorem gammaC_strongUpperFence {k₁ km₁ k₂ e₀ a : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) (ha : 0 < a) :
    ODE.IsStrongUpperFenceOn (mmSlope k₁ km₁ k₂ e₀) (Ici a) (gammaC k₁ km₁ k₂ e₀) := by
  have hkm := kmConst_pos hk₁ hkm₁ hk₂
  refine ODE.IsStrongUpperFenceOn.of_hasDerivAt
    ((contDiffOn_gammaC hk₁ hkm₁ hk₂ e₀).mono (Ici_subset_Ici.mpr ha.le))
    (uniqueDiffOn_Ici a)
    (fun s hs ↦ hasDerivAt_gammaC (by have := ha.trans_le (mem_Ici.mp hs); linarith))
    fun s hs ↦ ?_
  have hs_pos : 0 < s := ha.trans_le (mem_Ici.mp hs)
  have hden : kmConst k₁ km₁ k₂ + s ≠ 0 := by linarith
  rw [← mmDc_div_mmDs_eq_mmSlope hk₁.ne', mmDc_on_gammaC hk₁.ne' e₀ hden, zero_div]
  positivity

/-! ## 3. Narrowing Anti-Funnel and Distinguished Slow Manifold $S_0^\varepsilon$ -/

/-- Horizontal asymptote $\lim_{s \to \infty} \alpha_{cs}(s) = e_0$. -/
theorem tendsto_alphaCS_atTop {k₁ km₁ k₂ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (he₀ : 0 < e₀) :
    Tendsto (alphaCS k₁ km₁ k₂ e₀) atTop (𝓝 e₀) := by
  set m := slowSlope k₁ km₁ k₂ e₀
  have hm : 0 < m := slowSlope_pos hk₁ hkm₁ k₂ he₀
  have hden_lim : Tendsto (fun s : ℝ ↦ e₀ * m⁻¹ * s⁻¹ + 1) atTop (𝓝 (e₀ * m⁻¹ * 0 + 1)) :=
    (tendsto_inv_atTop_zero.const_mul (e₀ * m⁻¹)).add_const 1
  rw [mul_zero, zero_add] at hden_lim
  simpa only [div_one] using (tendsto_const_nhds.div hden_lim one_ne_zero).congr' <| by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    dsimp only [Pi.div_apply]
    have hden : e₀ + m * s ≠ 0 := by positivity
    rw [alphaCS_apply, show e₀ * m⁻¹ * s⁻¹ + 1 = (e₀ + m * s) / (m * s) by
      field_simp [hm.ne', hs.ne'], div_div_eq_mul_div]
    ring

/-- Horizontal asymptote $\lim_{s \to \infty} \gamma_c(s) = e_0$. -/
theorem tendsto_gammaC_atTop {k₁ km₁ k₂ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (e₀ : ℝ) :
    Tendsto (gammaC k₁ km₁ k₂ e₀) atTop (𝓝 e₀) := by
  have hkm := kmConst_pos hk₁ hkm₁ hk₂
  have hden_lim : Tendsto (fun s : ℝ ↦ kmConst k₁ km₁ k₂ * s⁻¹ + 1) atTop
      (𝓝 (kmConst k₁ km₁ k₂ * 0 + 1)) :=
    (tendsto_inv_atTop_zero.const_mul (kmConst k₁ km₁ k₂)).add_const 1
  rw [mul_zero, zero_add] at hden_lim
  simpa only [div_one] using (tendsto_const_nhds.div hden_lim one_ne_zero).congr' <| by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    dsimp only [Pi.div_apply]
    rw [gammaC_apply, show kmConst k₁ km₁ k₂ * s⁻¹ + 1 = (kmConst k₁ km₁ k₂ + s) / s by
      field_simp [hs.ne'], div_div_eq_mul_div]

/-- Vanishing vertical width $|\alpha_{cs}(s) - \gamma_c(s)| \to 0$ as $s \to \infty$. -/
theorem tendsto_alphaCS_sub_gammaC_atTop {k₁ km₁ k₂ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) :
    Tendsto (fun s ↦ |alphaCS k₁ km₁ k₂ e₀ s - gammaC k₁ km₁ k₂ e₀ s|) atTop (𝓝 0) := by
  have hsub := (tendsto_alphaCS_atTop (k₂ := k₂) hk₁ hkm₁ he₀).sub
    (tendsto_gammaC_atTop hk₁ hkm₁ hk₂ e₀)
  rw [sub_self] at hsub
  simpa only [Function.comp_def, abs_zero] using continuous_abs.continuousAt.tendsto.comp hsub

/-- $(\gamma_c, \alpha_{cs})$ forms a narrowing anti-funnel (`ODE.IsNarrowingAntifunnel`) for
$c'(s) = \mathrm{mmSlope}(s, c)$ on `[a, ∞)` for every $a > 0$. -/
theorem isNarrowingAntifunnel_gammaCS {k₁ km₁ k₂ e₀ a : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) (ha : 0 < a) :
    ODE.IsNarrowingAntifunnel (mmSlope k₁ km₁ k₂ e₀) a ⊤
      (gammaC k₁ km₁ k₂ e₀) (alphaCS k₁ km₁ k₂ e₀) := by
  refine ⟨WithTop.coe_lt_top a,
    ⟨by simpa only [ODE.antifunnelInterval_top] using
        (alphaCS_strongLowerFence hk₁ hkm₁ hk₂ he₀ ha).isLowerFenceOn,
      by simpa only [ODE.antifunnelInterval_top] using
        (gammaC_strongUpperFence hk₁ hkm₁ hk₂ he₀ ha).isUpperFenceOn,
      fun s hs ↦ ?_⟩, ?_⟩
  · rw [ODE.antifunnelInterval_top] at hs
    exact (gammaC_lt_alphaCS_lt_gammaS hk₁ hkm₁ hk₂ he₀ (ha.trans_le hs)).1
  · rw [ODE.antifunnelFilter_top]
    exact tendsto_alphaCS_sub_gammaC_atTop hk₁ hkm₁ hk₂ he₀

/-- Existence and uniqueness of the Calder--Siegel slow manifold $S_0^\varepsilon$ on `[a, ∞)`
for any $a > 0$ via the Hubbard--West narrowing anti-funnel theorem. -/
theorem existsUnique_slowManifold_gammaCS_Ici {k₁ km₁ k₂ e₀ a : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) (ha : 0 < a) :
    ∃ y : ℝ → ℝ, ODE.IsScalarODESolOn (mmSlope k₁ km₁ k₂ e₀) (Ici a) y ∧
      (∀ s ∈ Ici a, gammaC k₁ km₁ k₂ e₀ s < y s ∧ y s < alphaCS k₁ km₁ k₂ e₀ s) ∧
      ∀ z : ℝ → ℝ, ODE.IsScalarODESolOn (mmSlope k₁ km₁ k₂ e₀) (Ici a) z →
        (∀ s ∈ Ici a, gammaC k₁ km₁ k₂ e₀ s ≤ z s ∧ z s ≤ alphaCS k₁ km₁ k₂ e₀ s) →
        EqOn z y (Ici a) := by
  let U : Set (ℝ × ℝ) := {p : ℝ × ℝ | e₀ * p.1 - (ksConst k₁ km₁ + p.1) * p.2 ≠ 0}
  have hU_open : IsOpen U := isOpen_ne_fun
    ((continuous_const.mul continuous_fst).sub
      ((continuous_const.add continuous_fst).mul continuous_snd))
    continuous_const
  have hU_sub : ODE.antifunnelRegion (ODE.antifunnelInterval a ⊤)
      (gammaC k₁ km₁ k₂ e₀) (alphaCS k₁ km₁ k₂ e₀) ⊆ U := by
    intro p hp
    rw [ODE.mem_antifunnelRegion_iff, ODE.antifunnelInterval_top] at hp
    have hs_pos : 0 < p.1 := ha.trans_le hp.1
    have hp_lt := hp.2.2.trans_lt (gammaC_lt_alphaCS_lt_gammaS hk₁ hkm₁ hk₂ he₀ hs_pos).2
    exact (phaseDen_pos_of_lt_gammaS hk₁ hkm₁ hs_pos hp_lt).ne'
  have hnarrow := isNarrowingAntifunnel_gammaCS hk₁ hkm₁ hk₂ he₀ ha
  simpa only [ODE.antifunnelInterval_top] using
    ODE.existsUnique_narrowing_antifunnel_solution (WithTop.coe_lt_top a)
      (by simpa only [ODE.antifunnelInterval_top] using
        alphaCS_strongLowerFence hk₁ hkm₁ hk₂ he₀ ha)
      (by simpa only [ODE.antifunnelInterval_top] using
        gammaC_strongUpperFence hk₁ hkm₁ hk₂ he₀ ha)
      hnarrow.2.1.2.2 hnarrow.2.2 hU_open hU_sub contDiffOn_mmSlope
      fun s hs c hc ↦ by
        rw [ODE.antifunnelInterval_top] at hs
        have hs_pos : 0 < s := ha.trans_le hs
        exact deriv_mmSlope_nonneg hk₁ hkm₁ hk₂ he₀.le hs_pos
          (hc.2.trans (gammaC_lt_alphaCS_lt_gammaS hk₁ hkm₁ hk₂ he₀ hs_pos).2)

/-- Global existence and uniqueness of the Calder--Siegel slow manifold $S_0^\varepsilon$ on
`(0, ∞)` by exhausting $(0, \infty) = \bigcup_{a > 0} [a, \infty)$. -/
theorem existsUnique_slowManifold_gammaCS_Ioi {k₁ km₁ k₂ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) :
    ∃ y : ℝ → ℝ, (∀ s ∈ Ioi 0, HasDerivAt y (mmSlope k₁ km₁ k₂ e₀ s (y s)) s) ∧
      (∀ s ∈ Ioi 0, gammaC k₁ km₁ k₂ e₀ s < y s ∧ y s < alphaCS k₁ km₁ k₂ e₀ s) ∧
      ∀ z : ℝ → ℝ, (∀ s ∈ Ioi 0, HasDerivAt z (mmSlope k₁ km₁ k₂ e₀ s (z s)) s) →
        (∀ s ∈ Ioi 0, gammaC k₁ km₁ k₂ e₀ s ≤ z s ∧ z s ≤ alphaCS k₁ km₁ k₂ e₀ s) →
        EqOn z y (Ioi 0) := by
  let U : Set (ℝ × ℝ) := {p : ℝ × ℝ | e₀ * p.1 - (ksConst k₁ km₁ + p.1) * p.2 ≠ 0}
  have hU_open : IsOpen U := isOpen_ne_fun
    ((continuous_const.mul continuous_fst).sub
      ((continuous_const.add continuous_fst).mul continuous_snd))
    continuous_const
  have hU_sub : ODE.antifunnelRegion (Ioi 0) (gammaC k₁ km₁ k₂ e₀) (alphaCS k₁ km₁ k₂ e₀) ⊆ U := by
    intro p hp
    rw [ODE.mem_antifunnelRegion_iff] at hp
    have hp_lt := hp.2.2.trans_lt (gammaC_lt_alphaCS_lt_gammaS hk₁ hkm₁ hk₂ he₀ hp.1).2
    exact (phaseDen_pos_of_lt_gammaS hk₁ hkm₁ hp.1 hp_lt).ne'
  refine ODE.existsUnique_Ioi_antifunnel_solution
    ((contDiffOn_alphaCS hk₁ hkm₁ he₀).mono Ioi_subset_Ici_self)
    ((contDiffOn_gammaC hk₁ hkm₁ hk₂ e₀).mono Ioi_subset_Ici_self)
    (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    (fun s hs ↦ (gammaC_lt_alphaCS_lt_gammaS hk₁ hkm₁ hk₂ he₀ hs).1)
    (tendsto_alphaCS_sub_gammaC_atTop hk₁ hkm₁ hk₂ he₀) hU_open hU_sub contDiffOn_mmSlope
    fun s hs c hc ↦ deriv_mmSlope_nonneg hk₁ hkm₁ hk₂ he₀.le hs
      (hc.2.trans_lt (gammaC_lt_alphaCS_lt_gammaS hk₁ hkm₁ hk₂ he₀ hs).2)
  · have hs_pos : 0 < s := hs
    rw [← mmDc_div_mmDs_eq_mmSlope hk₁.ne',
      lt_div_iff_of_neg (mmDs_on_alphaCS_neg hk₁ hkm₁ hk₂ he₀ hs_pos)]
    exact sub_lt_zero.mp (alphaCS_inward_lt_zero hk₁ hkm₁ hk₂ he₀ hs_pos)
  · have hs_pos : 0 < s := hs
    have hkm := kmConst_pos hk₁ hkm₁ hk₂
    have hden : kmConst k₁ km₁ k₂ + s ≠ 0 := by linarith
    rw [← mmDc_div_mmDs_eq_mmSlope hk₁.ne', mmDc_on_gammaC hk₁.ne' e₀ hden, zero_div,
      (hasDerivAt_gammaC hden).deriv]
    positivity

/-- Any scalar ODE solution trapped in the Calder--Siegel anti-funnel on `(0, sMax)` (in
particular the distinguished slow manifold $S_0^\varepsilon$) approaches `(0, 0)` tangentially
with slope `slowSlope k₁ km₁ k₂ e₀` as $s \to 0^+$. -/
theorem tendsto_slope_slowManifold_gammaCS {k₁ km₁ k₂ e₀ sMax : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) (hsMax : 0 < sMax)
    {y : ℝ → ℝ} (hy_sol : ∀ s ∈ Ioo 0 sMax, HasDerivAt y (mmSlope k₁ km₁ k₂ e₀ s (y s)) s)
    (hy_mem : ∀ s ∈ Ioo 0 sMax, gammaC k₁ km₁ k₂ e₀ s ≤ y s ∧ y s ≤ alphaCS k₁ km₁ k₂ e₀ s) :
    Tendsto (fun s ↦ y s / s) (𝓝[>] 0) (𝓝 (slowSlope k₁ km₁ k₂ e₀)) ∧
      Tendsto (deriv y) (𝓝[>] 0) (𝓝 (slowSlope k₁ km₁ k₂ e₀)) :=
  tendsto_slope_phaseCurve_of_hasDerivAt hk₁ hkm₁ hk₂ he₀ hsMax hy_sol fun s hs ↦
    regionGammaCS_subset_regionGamma hk₁ hkm₁ hk₂ he₀ le_rfl
      (mem_regionGammaCS_iff.mpr ⟨hs.1.le, (hy_mem s hs).1, (hy_mem s hs).2⟩)

/-! ## 4. Positive Invariance of $\Gamma_{cs}$ ($a = 0$) and Proposition 1 (`\eqref{bound1}`) -/

private lemma le_alphaCS_of_init {k₁ km₁ k₂ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) {x : ℝ → ℝ × ℝ}
    (hx : ODE.IsGlobalForwardODESol (mmField k₁ km₁ k₂ e₀) univ (x 0) x)
    (hs_pos : ∀ t ≥ 0, 0 < (x t).1) (hinit : (x 0).2 ≤ alphaCS k₁ km₁ k₂ e₀ (x 0).1) :
    ∀ t ≥ 0, (x t).2 ≤ alphaCS k₁ km₁ k₂ e₀ (x t).1 := by
  intro t ht
  set m := slowSlope k₁ km₁ k₂ e₀
  have hm : 0 < m := slowSlope_pos hk₁ hkm₁ k₂ he₀
  have hks := ksConst_pos hk₁ hkm₁
  have hkm := kmConst_pos hk₁ hkm₁ hk₂
  let g : ℝ → ℝ := fun τ ↦ alphaCS k₁ km₁ k₂ e₀ (x τ).1 - (x τ).2
  have hg_cont : ContinuousOn g (Icc 0 t) :=
    ((contDiffOn_alphaCS hk₁ hkm₁ he₀).continuousOn.comp
      (continuous_fst.comp_continuousOn (hx.continuousOn.mono Icc_subset_Ici_self))
      fun τ hτ ↦ (hs_pos τ hτ.1).le).fun_sub
      (continuous_snd.comp_continuousOn (hx.continuousOn.mono Icc_subset_Ici_self))
  have hg_deriv : ∀ τ ∈ Ico 0 t, HasDerivWithinAt g
      ((m * e₀ ^ 2 / (e₀ + m * (x τ).1) ^ 2) *
        mmDs k₁ km₁ e₀ (x τ) - mmDc k₁ km₁ k₂ e₀ (x τ)) (Ici τ) τ := fun τ hτ ↦ by
    have hd1 : HasDerivWithinAt (fun u ↦ (x u).1) (mmDs k₁ km₁ e₀ (x τ)) (Ici τ) τ :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt τ
        (hx.hasDerivWithinAt_Ici hτ.1)).congr_deriv (mmField_fst k₁ km₁ k₂ e₀ (x τ))
    have hd2 : HasDerivWithinAt (fun u ↦ (x u).2) (mmDc k₁ km₁ k₂ e₀ (x τ)) (Ici τ) τ :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt τ
        (hx.hasDerivWithinAt_Ici hτ.1)).congr_deriv (mmField_snd k₁ km₁ k₂ e₀ (x τ))
    have hden : e₀ + m * (x τ).1 ≠ 0 := by have := hs_pos τ hτ.1; positivity
    exact ((hasDerivAt_alphaCS hden).comp_hasDerivWithinAt τ hd1).fun_sub hd2
  have hg_sign : ∀ τ ∈ Ico 0 t, g τ < 0 →
      0 ≤ (m * e₀ ^ 2 / (e₀ + m * (x τ).1) ^ 2) *
        mmDs k₁ km₁ e₀ (x τ) - mmDc k₁ km₁ k₂ e₀ (x τ) := fun τ hτ hlt ↦ by
    have hsτ := hs_pos τ hτ.1
    have hden : 0 < e₀ + m * (x τ).1 := by positivity
    have hinw := alphaCS_inward_lt_zero hk₁ hkm₁ hk₂ he₀ hsτ
    rw [(hasDerivAt_alphaCS hden.ne').deriv] at hinw
    have hc_gt : alphaCS k₁ km₁ k₂ e₀ (x τ).1 < (x τ).2 := sub_lt_zero.mp hlt
    have hdiff : ((m * e₀ ^ 2 / (e₀ + m * (x τ).1) ^ 2) *
          mmDs k₁ km₁ e₀ (x τ) - mmDc k₁ km₁ k₂ e₀ (x τ)) -
        ((m * e₀ ^ 2 / (e₀ + m * (x τ).1) ^ 2) *
          mmDs k₁ km₁ e₀ ((x τ).1, alphaCS k₁ km₁ k₂ e₀ (x τ).1) -
          mmDc k₁ km₁ k₂ e₀ ((x τ).1, alphaCS k₁ km₁ k₂ e₀ (x τ).1)) =
        ((x τ).2 - alphaCS k₁ km₁ k₂ e₀ (x τ).1) *
          ((m * e₀ ^ 2 / (e₀ + m * (x τ).1) ^ 2) * (k₁ * (ksConst k₁ km₁ + (x τ).1)) +
            k₁ * (kmConst k₁ km₁ k₂ + (x τ).1)) := by
      rw [show x τ = ((x τ).1, (x τ).2) from rfl]
      simp only [mmDs_eq_ks hk₁.ne', mmDc_eq_km hk₁.ne']
      ring
    have hpos : 0 < ((x τ).2 - alphaCS k₁ km₁ k₂ e₀ (x τ).1) *
        ((m * e₀ ^ 2 / (e₀ + m * (x τ).1) ^ 2) * (k₁ * (ksConst k₁ km₁ + (x τ).1)) +
          k₁ * (kmConst k₁ km₁ k₂ + (x τ).1)) := by
      have h1 : 0 < (x τ).2 - alphaCS k₁ km₁ k₂ e₀ (x τ).1 := sub_pos.mpr hc_gt
      have h2 : 0 < m * e₀ ^ 2 / (e₀ + m * (x τ).1) ^ 2 := by positivity
      have h3 : 0 < ksConst k₁ km₁ + (x τ).1 := by linarith
      have h4 : 0 < kmConst k₁ km₁ k₂ + (x τ).1 := by linarith
      positivity
    linarith
  have hres := ODE.nonneg_of_hasDerivWithinAt_nonneg_when_neg_Icc hg_cont (sub_nonneg.mpr hinit)
    hg_deriv hg_sign t ⟨ht, le_rfl⟩
  exact sub_nonneg.mp hres

/-- Positive invariance of $\Gamma_{cs}$ at $a = 0$,
$\{(s, c) : 0 \le s,\; \gamma_c(s) \le c \le \alpha_{cs}(s)\}$, under the Michaelis--Menten
vector field `mmField`. -/
theorem isPositivelyInvariant_regionGammaCS_zero {k₁ km₁ k₂ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) :
    ODE.IsPositivelyInvariant (mmField k₁ km₁ k₂ e₀) (regionGammaCS k₁ km₁ k₂ e₀ 0) := by
  intro x hx hx0 t ht
  rw [mem_regionGammaCS_iff] at hx0 ⊢
  rcases eq_or_lt_of_le hx0.1 with hs0 | hs0_pos
  · have hc0 : (x 0).2 = 0 := by
      have h1 := hx0.2.1; have h2 := hx0.2.2
      rw [← hs0, gammaC_zero] at h1; rw [← hs0, alphaCS_zero] at h2; linarith
    have hx0_eq : x 0 = (0, 0) := Prod.ext hs0.symm hc0
    have hconst : ODE.IsGlobalForwardODESol (mmField k₁ km₁ k₂ e₀) univ (0, 0) (fun _ ↦ (0, 0)) :=
      ⟨rfl, fun _ _ ↦ mem_univ _, fun τ _ ↦ by
        rw [show mmField k₁ km₁ k₂ e₀ (0, 0) = (0, 0) by
          simp [mmField_apply, mmDs_apply, mmDc_apply]]
        exact hasDerivWithinAt_const τ (Ici 0) (0, 0)⟩
    have h1 := mmTraj_eq_of_isGlobalForwardODESol hk₁.le hkm₁.le hk₂.le le_rfl le_rfl he₀.le
      (hx0_eq ▸ hx) ht
    have h2 := mmTraj_eq_of_isGlobalForwardODESol hk₁.le hkm₁.le hk₂.le le_rfl le_rfl he₀.le
      hconst ht
    have hxt : x t = (0, 0) := h1.trans h2.symm
    rw [hxt, gammaC_zero, alphaCS_zero]
    exact ⟨le_rfl, le_rfl, le_rfl⟩
  · have hx0_gam : x 0 ∈ regionGamma k₁ km₁ k₂ e₀ :=
      regionGammaCS_subset_regionGamma hk₁ hkm₁ hk₂ he₀ le_rfl (mem_regionGammaCS_iff.mpr hx0)
    have hgam_t := mem_regionGamma_iff.mp
      (isPositivelyInvariant_regionGamma hk₁ hkm₁ hk₂ he₀ x hx hx0_gam t ht)
    have hc0_nn : 0 ≤ (x 0).2 := (mem_regionGamma_iff.mp hx0_gam).2.1
    have hce₀ : (x 0).2 ≤ e₀ := hx0.2.2.trans (alphaCS_lt_e₀ hk₁ hkm₁ he₀ hx0.1).le
    have htraj_eq := mmTraj_eq_of_isGlobalForwardODESol hk₁.le hkm₁.le hk₂.le
      hx0.1 hc0_nn hce₀ hx
    have hs_pos : ∀ τ ≥ 0, 0 < (x τ).1 := fun τ hτ ↦ by
      rw [htraj_eq hτ]
      exact (mmTraj_pos_of_pos hk₁ hkm₁ hk₂.le he₀ hs0_pos hc0_nn hce₀).1 τ hτ
    exact ⟨hgam_t.1, hgam_t.2.2.1, le_alphaCS_of_init hk₁ hkm₁ hk₂ he₀ hx hs_pos hx0.2.2 t ht⟩

/-- Any trajectory `mmTraj` starting at `(s₀, 0)` with `s₀ > 0` enters and remains in
`regionGammaCS k₁ km₁ k₂ e₀ 0` for all `t ≥ tCross k₁ km₁ k₂ e₀ s₀`. -/
theorem mmTraj_mem_regionGammaCS_zero_of_ge_tCross {k₁ km₁ k₂ e₀ s₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) (hs₀ : 0 < s₀) :
    ∀ t ≥ tCross k₁ km₁ k₂ e₀ s₀,
      mmTraj k₁ km₁ k₂ e₀ s₀ 0 t ∈ regionGammaCS k₁ km₁ k₂ e₀ 0 := by
  let traj := mmTraj k₁ km₁ k₂ e₀ s₀ 0
  let tc := tCross k₁ km₁ k₂ e₀ s₀
  have hx := isGlobalForwardODESol_mmTraj hk₁.le hkm₁.le hk₂.le hs₀.le le_rfl he₀.le
  have hcross := tCross_spec hk₁ hkm₁ hk₂ he₀ hs₀
  have hpos := mmTraj_pos_of_pos hk₁ hkm₁ hk₂.le he₀ hs₀ le_rfl he₀.le
  have htc_mem : traj tc ∈ regionGammaCS k₁ km₁ k₂ e₀ 0 := by
    have hstc_pos : 0 < (traj tc).1 := hpos.1 tc hcross.1.le
    rw [mem_regionGammaCS_iff]
    exact ⟨hstc_pos.le, hcross.2.1.symm.le,
      hcross.2.1.le.trans (gammaC_lt_alphaCS_lt_gammaS hk₁ hkm₁ hk₂ he₀ hstc_pos).1.le⟩
  have hsh : ODE.IsGlobalForwardODESol (mmField k₁ km₁ k₂ e₀) univ (traj (0 + tc))
      (fun u ↦ traj (u + tc)) := by simpa only [zero_add] using hx.shift hcross.1.le
  intro t ht
  simpa [traj, tc, sub_add_cancel] using
    isPositivelyInvariant_regionGammaCS_zero hk₁ hkm₁ hk₂ he₀ (fun u ↦ traj (u + tc)) hsh
      (by simpa only [zero_add] using htc_mem) (t - tc) (sub_nonneg.mpr ht)

/-- For any threshold $a \in \mathbb{R}$, `mmTraj` belongs to `regionGammaCS k₁ km₁ k₂ e₀ a` for
all `t ≥ tCross` while $a \le s(t)$. -/
theorem mmTraj_mem_regionGammaCS_of_ge_tCross {k₁ km₁ k₂ e₀ s₀ a : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) (hs₀ : 0 < s₀)
    {t : ℝ} (ht : tCross k₁ km₁ k₂ e₀ s₀ ≤ t)
    (ha : a ≤ (mmTraj k₁ km₁ k₂ e₀ s₀ 0 t).1) :
    mmTraj k₁ km₁ k₂ e₀ s₀ 0 t ∈ regionGammaCS k₁ km₁ k₂ e₀ a := by
  have h0 := mem_regionGammaCS_iff.mp
    (mmTraj_mem_regionGammaCS_zero_of_ge_tCross hk₁ hkm₁ hk₂ he₀ hs₀ t ht)
  exact mem_regionGammaCS_iff.mpr ⟨ha, h0.2.1, h0.2.2⟩

/-- Pointwise rate bound `sQSSARate(s) ≤ mmDs(s, c) ≤ csRate(s)` at any point `(s, c) ∈ Γ_{cs}`
with $s \ge 0$. -/
theorem mmDs_bound_of_mem_regionGammaCS {k₁ km₁ k₂ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀)
    {p : ℝ × ℝ} (hp : p ∈ regionGammaCS k₁ km₁ k₂ e₀ 0) :
    sQSSARate k₁ km₁ k₂ e₀ p.1 ≤ (mmField k₁ km₁ k₂ e₀ p).1 ∧
      (mmField k₁ km₁ k₂ e₀ p).1 ≤ csRate k₁ km₁ k₂ e₀ p.1 := by
  rw [mem_regionGammaCS_iff] at hp
  have hp1 : 0 ≤ p.1 := hp.1
  have hm := slowSlope_pos hk₁ hkm₁ k₂ he₀
  have hks := ksConst_pos hk₁ hkm₁
  have hkm := kmConst_pos hk₁ hkm₁ hk₂
  have hkm_den : kmConst k₁ km₁ k₂ + p.1 ≠ 0 := by linarith
  have hcs_den : e₀ + slowSlope k₁ km₁ k₂ e₀ * p.1 ≠ 0 := by positivity
  have hcoeff : 0 < k₁ * (ksConst k₁ km₁ + p.1) := by positivity
  rw [mmField_fst, ← mmDs_on_gammaC hk₁.ne' e₀ hkm_den, ← mmDs_on_alphaCS k₁ km₁ k₂ e₀ p.1 hcs_den]
  have hmono : ∀ c₁ c₂ : ℝ, c₁ ≤ c₂ →
      mmDs k₁ km₁ e₀ (p.1, c₁) ≤ mmDs k₁ km₁ e₀ (p.1, c₂) := fun c₁ c₂ hle ↦ by
    rw [mmDs_eq_ks hk₁.ne', mmDs_eq_ks hk₁.ne']
    nlinarith
  exact ⟨hmono _ _ hp.2.1, by simpa using hmono _ _ hp.2.2⟩

/-- **Proposition 1** (`sm145_6-preprint.tex`, `\eqref{bound1}`): for the Michaelis--Menten system
with initial condition `(s, c)(0) = (s₀, 0)` and `s₀ > 0`, the substrate depletion rate satisfies
$$-\frac{k_2 e_0 s}{K_M + s} \le \dot{s} \le -\frac{e_0 s}{e_0 + m s} (k_1 e_0 - k_{-1} m)$$
for all $t \ge t_{\mathrm{cross}}$. -/
theorem prop_bound1 {k₁ km₁ k₂ e₀ s₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) (hs₀ : 0 < s₀) :
    let traj := mmTraj k₁ km₁ k₂ e₀ s₀ 0
    ∀ t ≥ tCross k₁ km₁ k₂ e₀ s₀,
      sQSSARate k₁ km₁ k₂ e₀ (traj t).1 ≤ (mmField k₁ km₁ k₂ e₀ (traj t)).1 ∧
        (mmField k₁ km₁ k₂ e₀ (traj t)).1 ≤ csRate k₁ km₁ k₂ e₀ (traj t).1 :=
  fun t ht ↦ mmDs_bound_of_mem_regionGammaCS hk₁ hkm₁ hk₂ he₀
    (mmTraj_mem_regionGammaCS_zero_of_ge_tCross hk₁ hkm₁ hk₂ he₀ hs₀ t ht)

/-- Derivative form of Proposition 1 (`\eqref{bound1}`) directly bounding
$\frac{d}{dt} s(t)$ for all $t \ge t_{\mathrm{cross}}$. -/
theorem prop_bound1_deriv {k₁ km₁ k₂ e₀ s₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) (hs₀ : 0 < s₀) :
    let traj := mmTraj k₁ km₁ k₂ e₀ s₀ 0
    ∀ t ≥ tCross k₁ km₁ k₂ e₀ s₀,
      sQSSARate k₁ km₁ k₂ e₀ (traj t).1 ≤ deriv (fun τ ↦ (traj τ).1) t ∧
        deriv (fun τ ↦ (traj τ).1) t ≤ csRate k₁ km₁ k₂ e₀ (traj t).1 := by
  intro traj t ht
  have hx := isGlobalForwardODESol_mmTraj hk₁.le hkm₁.le hk₂.le hs₀.le le_rfl he₀.le
  have ht_pos : 0 < t := (tCross_spec hk₁ hkm₁ hk₂ he₀ hs₀).1.trans_le ht
  have hd : HasDerivAt (fun τ ↦ (traj τ).1) (mmField k₁ km₁ k₂ e₀ (traj t)).1 t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hx.hasDerivAt ht_pos)
  rw [hd.deriv]
  exact prop_bound1 hk₁ hkm₁ hk₂ he₀ hs₀ t ht

end

end Papers.arxiv_2501_06406

end
