module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Rubin, Sahil Loomba, Nick S.
   Jones, "Limits of message passing for node classification: How class-bottlenecks restrict
   signal-to-noise ratio", arXiv:2508.17822 (v1), https://arxiv.org/abs/2508.17822. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.SparseGeodesic
public import Papers.arxiv_2508_17822.Defs
public import Papers.arxiv_2508_17822.PoissonAndEnsembles
import Papers.arxiv_2508_17822.OptimalConnectivity
public import Papers.arxiv_2508_17822.SbmHomophily
import Papers.arxiv_2508_17822.SbmBounds

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# First-Order SBM Homophily Bound and SBM Degree/Damping Helpers

This module provides shared helper lemmas and formalizes the first-order (`r = 1`) bound of
`lemma:sbm_homophily` (`main.tex:1337`, `L1850–1854`, `L1905–1911`) from Rubin, Loomba, and Jones,
*Limits of message passing for node classification: How class-bottlenecks restrict signal-to-noise
ratio* (`arXiv:2508.17822v1`), proved unconditionally under standard Lean axioms:

1. **Degree-ratio, inverse-sqrt, and damped-diagonal monotonicity helpers**:
   - `sbm_eventually_nonneg_one_add`, `sbm_tendsto_card_mul_abs`, `sbm_degree_diag_ratio`,
     `sbm_deg_lb_aux`, `sbm_inv_sqrt_le`, `one_sub_exp_neg_div_antitone`,
     `damped_diag_le_one_add_mul`, `damped_diag_le_one_add_two_mul`,
     `expectedAdj_mul_damped_mul_expectedAdj_apply`,
     `pow_expectedAdjMatrix_nonneg_aux`, `offdiag_sum_weighted_le_aux`.
2. **First-order bound (`sbm_homophily_order_one_le`)**:
   - Combines `setIntegral_pow_moorePenroseSymmAdj_boundary_le` (`r = 1`) and degree comparison
     `(d_u - B_{uu}/n)⁻¹ ≤ (1 + θ_n) d_u⁻¹` to bound
     `E[higherOrderHomophily G.moorePenroseSymmAdj 1 (y n)]` by
     `(1 + ε n) (1 + θ n) Tr(C_nᵀ D_n⁻¹/² B_n D_n⁻¹/² C_n)` with `ε, θ → 0`.

## Source correspondence

`main.tex`:
- `lemma:sbm_homophily` (`L1333–1342`), proof (`L1846–1943`), `eq:expect_adj1_final` (`L1852`).
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory SimpleGraph
open scoped BigOperators NNReal Topology unitInterval

namespace Papers.arxiv_2508_17822

section Helpers

theorem sbm_eventually_nonneg_one_add {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) :
    ∀ᶠ n in atTop, 0 ≤ 1 + ε n := by
  have hlt := hε.eventually (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
  exact hlt.mono fun n hn ↦ by
    change ε n ∈ Metric.ball (0 : ℝ) 1 at hn
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hn
    linarith

theorem sbm_tendsto_card_mul_abs {V : ℕ → Type*} [∀ n, Fintype (V n)]
    {f : ℕ → ℝ} (hf : f =o[atTop] fun n ↦ (Fintype.card (V n) : ℝ)⁻¹)
    (hcard_pos : ∀ᶠ n in atTop, 0 < Fintype.card (V n)) :
    Tendsto (fun n ↦ (Fintype.card (V n) : ℝ) * |f n|) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n ↦ f n / (Fintype.card (V n) : ℝ)⁻¹) atTop (𝓝 0) :=
    hf.tendsto_div_nhds_zero
  have heq : (fun n ↦ (Fintype.card (V n) : ℝ) * |f n|) =ᶠ[atTop]
      fun n ↦ |f n / (Fintype.card (V n) : ℝ)⁻¹| := by
    filter_upwards [hcard_pos] with n hn
    have hp : 0 < (Fintype.card (V n) : ℝ) := Nat.cast_pos.mpr hn
    rw [abs_div, abs_of_pos (inv_pos.mpr hp), div_inv_eq_mul, mul_comm]
  exact (by simpa [abs_zero] using h1.abs :
    Tendsto (fun n ↦ |f n / (Fintype.card (V n) : ℝ)⁻¹|) atTop (𝓝 0)).congr' heq.symm

theorem sbm_degree_diag_ratio {C_B : ℝ} (hCB : 0 ≤ C_B) :
    ∀ {n : ℕ}, 0 < n → ∀ {d_u : ℝ}, 0 < d_u → (2 * C_B / (n : ℝ)) ≤ d_u →
      ∀ {b_uu : ℝ}, 0 ≤ b_uu → b_uu ≤ C_B →
        0 < d_u - b_uu / (n : ℝ) ∧
          d_u ≤ (1 + 2 * (C_B / (n : ℝ)) / d_u) * (d_u - b_uu / (n : ℝ)) := by
  intro n hn d_u hdu0 hdu b_uu hb0 hbCB
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hbuu_le : b_uu / (n : ℝ) ≤ C_B / (n : ℝ) := div_le_div_of_nonneg_right hbCB hn_pos.le
  have hc_half : C_B / (n : ℝ) ≤ d_u / 2 := by
    have : 2 * (C_B / (n : ℝ)) ≤ d_u := by simpa [mul_div_assoc] using hdu
    linarith
  have hsub_pos : 0 < d_u - b_uu / (n : ℝ) := by linarith
  refine ⟨hsub_pos, ?_⟩
  have hrhs : (1 + 2 * (C_B / (n : ℝ)) / d_u) * (d_u - b_uu / (n : ℝ)) =
      d_u - b_uu / (n : ℝ) + 2 * (C_B / (n : ℝ)) * ((d_u - b_uu / (n : ℝ)) / d_u) := by
    field_simp [hdu0.ne']
  have hfrac : (1 / 2 : ℝ) ≤ (d_u - b_uu / (n : ℝ)) / d_u :=
    (le_div_iff₀ hdu0).mpr (by linarith)
  have hmul : C_B / (n : ℝ) ≤ 2 * (C_B / (n : ℝ)) * ((d_u - b_uu / (n : ℝ)) / d_u) := by
    have hnn : 0 ≤ 2 * (C_B / (n : ℝ)) := by positivity
    calc
      C_B / (n : ℝ) = 2 * (C_B / (n : ℝ)) * (1 / 2) := by ring
      _ ≤ 2 * (C_B / (n : ℝ)) * ((d_u - b_uu / (n : ℝ)) / d_u) :=
            mul_le_mul_of_nonneg_left hfrac hnn
  linarith

theorem sbm_deg_lb_aux {κ : Type*} [Fintype κ] {B : Matrix κ κ ℝ} {π : κ → ℝ}
    {n : ℕ} (hn_pos : 0 < n) {C c₁ θ : ℝ} (hC : 0 < C) (hc₁ : 0 < c₁)
    (hdpos : 0 < sbmMeanDegree B π) (hCs : 2 * C / (n : ℝ) ≤ c₁)
    (hθ : θ = (2 * C / c₁) * (n : ℝ)⁻¹)
    (hBnn : ∀ u, 0 ≤ B u u) (hBC : ∀ u, B u u ≤ C * sbmMeanDegree B π)
    (hcev : ∀ u, c₁ * sbmMeanDegree B π ≤ sbmDegreeVec B π u) (u : κ) :
    0 < sbmDegreeVec B π u - B u u / (n : ℝ) ∧
      sbmDegreeVec B π u ≤ (1 + θ) * (sbmDegreeVec B π u - B u u / (n : ℝ)) := by
  let C_B : ℝ := C * sbmMeanDegree B π
  have hd_u_pos : 0 < sbmDegreeVec B π u := by
    have := hcev u; have : 0 < c₁ * sbmMeanDegree B π := mul_pos hc₁ hdpos; linarith
  have hdu_bd : 2 * C_B / (n : ℝ) ≤ sbmDegreeVec B π u := calc
    2 * C_B / (n : ℝ) = (2 * C / (n : ℝ)) * sbmMeanDegree B π := by dsimp [C_B]; ring
    _ ≤ c₁ * sbmMeanDegree B π := mul_le_mul_of_nonneg_right hCs hdpos.le
    _ ≤ sbmDegreeVec B π u := hcev u
  have hrat := sbm_degree_diag_ratio (mul_nonneg hC.le hdpos.le) hn_pos hd_u_pos hdu_bd
    (hBnn u) (hBC u)
  have hθ_ge : 2 * (C_B / (n : ℝ)) / sbmDegreeVec B π u ≤ θ := calc
    2 * (C_B / (n : ℝ)) / sbmDegreeVec B π u
        ≤ 2 * (C_B / (n : ℝ)) / (c₁ * sbmMeanDegree B π) :=
          div_le_div_of_nonneg_left (by positivity) (mul_pos hc₁ hdpos) (hcev u)
    _ = θ := by rw [hθ]; dsimp [C_B]; field_simp [hdpos.ne', hc₁.ne']
  exact ⟨hrat.1, hrat.2.trans (mul_le_mul_of_nonneg_right (by linarith) hrat.1.le)⟩

private lemma sbm_inv_sqrt_le {d d' θ : ℝ} (hd : 0 < d) (hd' : 0 < d')
    (hle : d ≤ (1 + θ) * d') (h1θ : 0 ≤ 1 + θ) :
    (Real.sqrt d')⁻¹ ≤ Real.sqrt (1 + θ) * (Real.sqrt d)⁻¹ := by
  have hs := Real.sqrt_le_sqrt hle
  rw [Real.sqrt_mul h1θ] at hs
  rw [inv_le_iff_one_le_mul₀ (Real.sqrt_pos.mpr hd')]
  have : Real.sqrt (1 + θ) * (Real.sqrt d)⁻¹ * Real.sqrt d' =
      (Real.sqrt (1 + θ) * Real.sqrt d') / Real.sqrt d := by ring
  rw [this, one_le_div (Real.sqrt_pos.mpr hd)]
  exact hs

private lemma one_sub_exp_neg_div_antitone {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    (1 - Real.exp (-y)) / y ≤ (1 - Real.exp (-x)) / x := by
  let g : ℝ → ℝ := fun t ↦ (1 - Real.exp (-t)) / t
  have hg_cont : ContinuousOn g (Set.Icc x y) := by
    refine ContinuousOn.div
      (continuous_const.sub (Real.continuous_exp.comp continuous_neg)).continuousOn
      continuous_id.continuousOn fun t ht ↦ (lt_of_lt_of_le hx ht.1).ne'
  have hg_diff : DifferentiableOn ℝ g (interior (Set.Icc x y)) := by
    rw [interior_Icc]
    intro t ht
    have ht0 : t ≠ 0 := (lt_of_lt_of_le hx ht.1.le).ne'
    have h1 : HasDerivAt (fun u : ℝ ↦ 1 - Real.exp (-u)) (Real.exp (-t)) t := by
      have h0 := (hasDerivAt_const t (1 : ℝ)).sub (((hasDerivAt_id' t).neg).exp)
      convert h0 using 1; simp
    exact ((h1.div (hasDerivAt_id' t) ht0).differentiableAt).differentiableWithinAt
  have hderiv_nonpos : ∀ t ∈ Set.Ioo x y, deriv g t ≤ 0 := fun t ht ↦ by
    have ht0 : 0 < t := lt_of_lt_of_le hx ht.1.le
    have h1 : HasDerivAt (fun u : ℝ ↦ 1 - Real.exp (-u)) (Real.exp (-t)) t := by
      have h0 := (hasDerivAt_const t (1 : ℝ)).sub (((hasDerivAt_id' t).neg).exp)
      convert h0 using 1; simp
    have hd := h1.div (hasDerivAt_id' t) ht0.ne'
    change HasDerivAt g _ t at hd
    rw [hd.deriv]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
    have hmul : Real.exp (-t) * Real.exp t = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hnum_eq : Real.exp (-t) * t - (1 - Real.exp (-t)) * 1 =
        Real.exp (-t) * (t + 1 - Real.exp t) := by
      calc
        Real.exp (-t) * t - (1 - Real.exp (-t)) * 1
            = Real.exp (-t) * t - 1 + Real.exp (-t) := by ring
        _ = Real.exp (-t) * t - Real.exp (-t) * Real.exp t + Real.exp (-t) := by rw [hmul]
        _ = Real.exp (-t) * (t + 1 - Real.exp t) := by ring
    rw [hnum_eq]
    have hneg : t + 1 - Real.exp t ≤ 0 := by linarith [Real.add_one_le_exp t]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hneg
  exact antitoneOn_of_deriv_nonpos (convex_Icc x y) hg_cont hg_diff
    (fun t ht ↦ hderiv_nonpos t (by simpa [interior_Icc] using ht)) ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩ hxy

theorem damped_diag_le_one_add_mul {d d' θ : ℝ} (hd : 0 < d) (hd'0 : 0 < d')
    (hd'_le : d' ≤ d) (hinv : d ≤ (1 + θ) * d') :
    d'⁻¹ - d'⁻¹ ^ 2 * (1 - Real.exp (-d')) ≤
      (1 + θ) * (d⁻¹ - d⁻¹ ^ 2 * (1 - Real.exp (-d))) := by
  have h1 : (1 - Real.exp (-d)) / d ≤ (1 - Real.exp (-d')) / d' :=
    one_sub_exp_neg_div_antitone hd'0 hd'_le
  have hmul_mono : d' * (d'⁻¹ - d'⁻¹ ^ 2 * (1 - Real.exp (-d'))) ≤
      d * (d⁻¹ - d⁻¹ ^ 2 * (1 - Real.exp (-d))) := by
    have hL : d' * (d'⁻¹ - d'⁻¹ ^ 2 * (1 - Real.exp (-d'))) = 1 - (1 - Real.exp (-d')) / d' := by
      field_simp [hd'0.ne']
    have hR : d * (d⁻¹ - d⁻¹ ^ 2 * (1 - Real.exp (-d))) = 1 - (1 - Real.exp (-d)) / d := by
      field_simp [hd.ne']
    rw [hL, hR]
    linarith
  have hd_nonneg : 0 ≤ d⁻¹ - d⁻¹ ^ 2 * (1 - Real.exp (-d)) := by
    have hle : 1 - Real.exp (-d) ≤ d := by linarith [Real.add_one_le_exp (-d)]
    have hdiv : (1 - Real.exp (-d)) / d ≤ 1 := (div_le_one hd).mpr hle
    have hsq : d⁻¹ ^ 2 * (1 - Real.exp (-d)) ≤ d⁻¹ := by
      have hmul := mul_le_mul_of_nonneg_left hdiv (inv_nonneg.mpr hd.le)
      have heq : d⁻¹ * ((1 - Real.exp (-d)) / d) = d⁻¹ ^ 2 * (1 - Real.exp (-d)) := by
        rw [div_eq_mul_inv, sq]; ring
      rwa [heq, mul_one] at hmul
    linarith
  have hstep : d' * (d'⁻¹ - d'⁻¹ ^ 2 * (1 - Real.exp (-d'))) ≤
      d' * ((1 + θ) * (d⁻¹ - d⁻¹ ^ 2 * (1 - Real.exp (-d)))) := by
    calc
      d' * (d'⁻¹ - d'⁻¹ ^ 2 * (1 - Real.exp (-d')))
          ≤ d * (d⁻¹ - d⁻¹ ^ 2 * (1 - Real.exp (-d))) := hmul_mono
      _ ≤ ((1 + θ) * d') * (d⁻¹ - d⁻¹ ^ 2 * (1 - Real.exp (-d))) :=
            mul_le_mul_of_nonneg_right hinv hd_nonneg
      _ = d' * ((1 + θ) * (d⁻¹ - d⁻¹ ^ 2 * (1 - Real.exp (-d)))) := by ring
  exact (mul_le_mul_iff_right₀ hd'0).mp hstep

theorem damped_diag_le_one_add_two_mul {d d' θ : ℝ} (hd : 0 < d) (hθ : 0 ≤ θ)
    (hd'0 : 0 < d') (hd'_le : d' ≤ d) (hinv : d ≤ (1 + θ) * d') :
    d'⁻¹ - d'⁻¹ ^ 2 * (1 - Real.exp (-d')) ≤
      (1 + 2 * θ) * (d⁻¹ - d⁻¹ ^ 2 * (1 - Real.exp (-d))) := by
  have hd_nonneg : 0 ≤ d⁻¹ - d⁻¹ ^ 2 * (1 - Real.exp (-d)) := by
    have hle : 1 - Real.exp (-d) ≤ d := by linarith [Real.add_one_le_exp (-d)]
    have hdiv : (1 - Real.exp (-d)) / d ≤ 1 := (div_le_one hd).mpr hle
    have hsq : d⁻¹ ^ 2 * (1 - Real.exp (-d)) ≤ d⁻¹ := by
      have hmul := mul_le_mul_of_nonneg_left hdiv (inv_nonneg.mpr hd.le)
      have heq : d⁻¹ * ((1 - Real.exp (-d)) / d) = d⁻¹ ^ 2 * (1 - Real.exp (-d)) := by
        rw [div_eq_mul_inv, sq]; ring
      rwa [heq, mul_one] at hmul
    linarith
  exact (damped_diag_le_one_add_mul hd hd'0 hd'_le hinv).trans
    (mul_le_mul_of_nonneg_right (by linarith) hd_nonneg)

theorem expectedAdj_mul_damped_mul_expectedAdj_apply {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) (i j : V) :
    (expectedInvSqrtDegMatrix p * expectedAdjMatrix p *
        (dampedInvDegMatrix p * expectedAdjMatrix p) ^ 1 * expectedInvSqrtDegMatrix p) i j =
      (Real.sqrt (expectedDegreeVec p i))⁻¹ *
        (∑ l : V, expectedAdjMatrix p i l * dampedInvDegMatrix p l l * expectedAdjMatrix p l j) *
        (Real.sqrt (expectedDegreeVec p j))⁻¹ := by
  rw [pow_one, Matrix.mul_assoc (expectedInvSqrtDegMatrix p) _ _,
    Matrix.mul_assoc (expectedInvSqrtDegMatrix p) _ _,
    expectedInvSqrtDegMatrix_def, Matrix.diagonal_mul, Matrix.mul_diagonal, ← mul_assoc]
  refine congrArg (· * (Real.sqrt (expectedDegreeVec p j))⁻¹) ?_
  refine congrArg ((Real.sqrt (expectedDegreeVec p i))⁻¹ * ·) ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Matrix.mul_apply, Finset.sum_eq_single l
    (fun k _ hk ↦ by rw [dampedInvDegMatrix_apply_of_ne p hk.symm, zero_mul])
    (fun h ↦ absurd (Finset.mem_univ l) h)]
  ring

theorem pow_expectedAdjMatrix_nonneg_aux {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) :
    ∀ (t : ℕ) (u v : V), 0 ≤ (expectedAdjMatrix p ^ t) u v
  | 0, u, v => by rw [pow_zero]; by_cases h : u = v <;> simp [Matrix.one_apply, h]
  | t + 1, u, v => by
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun w _ ↦
        mul_nonneg (pow_expectedAdjMatrix_nonneg_aux p t u w) (expectedAdjMatrix_nonneg p w v)

theorem offdiag_sum_weighted_le_aux {V κ : Type*} [Fintype V] [DecidableEq κ]
    (f : SimpleGraph V → Matrix V V ℝ)
    (μ : Measure (SimpleGraph V)) [IsProbabilityMeasure μ]
    (g : V → V → ℝ) (hg_nn : ∀ i j, 0 ≤ g i j) (err : ℝ) (herr_nn : 0 ≤ err)
    (h_off : ∀ i j : V, i ≠ j → ∫ G, f G i j ∂μ ≤ g i j + err)
    (y : V → κ) :
    ∫ G, weightedHomophily (f G) y ∂μ ≤
      weightedHomophily (Matrix.of g) y +
        (Fintype.card V : ℝ)⁻¹ * (∑ i : V, ∫ G, f G i i ∂μ) +
        (Fintype.card V : ℝ) * err := by
  classical
  by_cases hV : Fintype.card V = 0
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hV
    simp [weightedHomophily_def]
  · have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hV)
    have hV_ne : (Fintype.card V : ℝ) ≠ 0 := hV_pos.ne'
    have hweighted_eq :
        (fun G : SimpleGraph V ↦ weightedHomophily (f G) y) =
          fun G ↦ (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ∑ j : V,
            f G i j * kroneckerDelta (y i) (y j) := by
      funext G; exact weightedHomophily_def (f G) y
    rw [hweighted_eq, integral_const_mul]
    have hsum_int :
        ∫ G, (∑ i : V, ∑ j : V, f G i j * kroneckerDelta (y i) (y j)) ∂μ =
          ∑ i : V, ∑ j : V, (∫ G, f G i j ∂μ) * kroneckerDelta (y i) (y j) := by
      rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
      refine Finset.sum_congr rfl fun j _ ↦ integral_mul_const _ _
    rw [hsum_int]
    have hpair_le : ∀ i j : V,
        (∫ G, f G i j ∂μ) * kroneckerDelta (y i) (y j) ≤
          (g i j + err) * kroneckerDelta (y i) (y j) +
            if i = j then ∫ G, f G i i ∂μ else 0 := fun i j ↦ by
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, kroneckerDelta_apply_eq, mul_one, mul_one]
        linarith [hg_nn i i, herr_nn]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij, add_zero]
        exact mul_le_mul_of_nonneg_right (h_off i j hij) (kroneckerDelta_nonneg _ _)
    have hsum1 :
        ∑ i : V, ∑ j : V, ((g i j + err) * kroneckerDelta (y i) (y j) +
            if i = j then ∫ G, f G i i ∂μ else 0) =
          (∑ i : V, ∑ j : V, g i j * kroneckerDelta (y i) (y j)) +
            (∑ i : V, ∑ j : V, err * kroneckerDelta (y i) (y j)) +
            (∑ i : V, ∑ j : V, if i = j then ∫ G, f G i i ∂μ else 0) := by
      simp_rw [Finset.sum_add_distrib, add_mul, Finset.sum_add_distrib]
    have herr_sum :
        ∑ i : V, ∑ j : V, err * kroneckerDelta (y i) (y j) ≤ (Fintype.card V : ℝ) ^ 2 * err := by
      calc
        ∑ i : V, ∑ j : V, err * kroneckerDelta (y i) (y j)
            ≤ ∑ _i : V, ∑ _j : V, err := by
              refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
              have hkd1 : kroneckerDelta (y i) (y j) ≤ 1 := by
                rw [kroneckerDelta_def]; split_ifs <;> norm_num
              exact mul_le_of_le_one_right herr_nn hkd1
        _ = (Fintype.card V : ℝ) ^ 2 * err := by simp [sq, mul_assoc]
    have hdiag_sum :
        (∑ i : V, ∑ j : V, if i = j then ∫ G, f G i i ∂μ else 0) =
          ∑ i : V, ∫ G, f G i i ∂μ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_ite_eq, ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ i) h]
    have hsum_le :
        ∑ i : V, ∑ j : V, (∫ G, f G i j ∂μ) * kroneckerDelta (y i) (y j) ≤
          (∑ i : V, ∑ j : V, g i j * kroneckerDelta (y i) (y j)) +
            (∑ i : V, ∫ G, f G i i ∂μ) +
            ((Fintype.card V : ℝ) ^ 2 * err) := by
      have h1 :
          ∑ i : V, ∑ j : V, (∫ G, f G i j ∂μ) * kroneckerDelta (y i) (y j) ≤
            ∑ i : V, ∑ j : V, ((g i j + err) * kroneckerDelta (y i) (y j) +
              if i = j then ∫ G, f G i i ∂μ else 0) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpair_le i j
      rw [hsum1, hdiag_sum] at h1
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hV_pos.le)
    refine hmul.trans_eq ?_
    rw [weightedHomophily_def]
    have hof : (∑ i : V, ∑ j : V, (Matrix.of g) i j * kroneckerDelta (y i) (y j)) =
        ∑ i : V, ∑ j : V, g i j * kroneckerDelta (y i) (y j) := rfl
    rw [hof]
    field_simp [hV_ne]

end Helpers

/-! ### First-Order SBM Homophily Bound (`lemma:sbm_homophily`, `r = 1`) -/

section FirstOrder

/-- First-order bound in `lemma:sbm_homophily` (`main.tex:1337`, `L1850–1854`, `L1905–1911`):
for a sparse SBM sequence, unconditionally,
`E[higherOrderHomophily G.moorePenroseSymmAdj 1 (y n)] ≤ (1 + ε n) (1 + θ n) Tr(C_nᵀ D_n⁻¹/² B_n
D_n⁻¹/² C_n)` asymptotically with `ε, θ → 0`. -/
theorem sbm_homophily_order_one_le {V κ : ℕ → Type*}
    [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)] [∀ n, Nonempty (V n)]
    [∀ n, Fintype (κ n)] [∀ n, DecidableEq (κ n)]
    {B : ∀ n, Matrix (κ n) (κ n) ℝ} (hB : ∀ n, (B n).IsSymm)
    (π : ∀ n, κ n → ℝ) (y yHat : ∀ n, V n → κ n)
    (hcard : Tendsto (fun n ↦ (Fintype.card (V n) : ℝ)) atTop atTop)
    (hB_nn : ∀ᶠ n in atTop, ∀ u v : κ n, 0 ≤ B n u v)
    (hB_le_n : ∀ᶠ n in atTop, ∀ u v : κ n, B n u v ≤ (Fintype.card (V n) : ℝ))
    (hπ_pos : ∀ᶠ n in atTop, ∀ u : κ n, 0 < π n u)
    (hπ_emp : ∀ᶠ n in atTop, ∀ u : κ n, empClassProp (yHat n) u = π n u)
    (hd_pos : ∀ᶠ n in atTop, 0 < sbmMeanDegree (B n) (π n))
    (hB_deg : ∃ C > (0 : ℝ), ∀ᶠ n in atTop, ∀ u v : κ n,
      B n u v ≤ C * sbmMeanDegree (B n) (π n))
    (hdeg_cmp : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ᶠ n in atTop, ∀ u : κ n,
      c₁ * sbmMeanDegree (B n) (π n) ≤ sbmDegreeVec (B n) (π n) u ∧
      sbmDegreeVec (B n) (π n) u ≤ c₂ * sbmMeanDegree (B n) (π n))
    (hmean_o : (fun n ↦ sbmMeanDegree (B n) (π n)) =o[atTop]
      fun n ↦ (Fintype.card (V n) : ℝ)) :
    let p := fun n ↦ sbmEdgeProb (B n) (hB n) (yHat n) (Fintype.card (V n))
    ∃ (ε θ : ℕ → ℝ),
      Tendsto ε atTop (𝓝 0) ∧ Tendsto θ atTop (𝓝 0) ∧ (∀ n, 0 ≤ θ n) ∧
      ∀ᶠ n in atTop,
        ∫ G, higherOrderHomophily G.moorePenroseSymmAdj 1 (y n)
            ∂(inhomogeneousRandomMeasure (V n) (p n)) ≤
          (1 + ε n) * (1 + θ n) *
            ((confusionMatrix (y n) (yHat n))ᵀ * sbmDegInvSqrtMat (B n) (π n) *
              B n * sbmDegInvSqrtMat (B n) (π n) *
              confusionMatrix (y n) (yHat n)).trace := by
  intro p
  have hsp : IsSparseEnsemble V p :=
    isSparseEnsemble_sbmEdgeProb hB π yHat hcard hB_nn hB_le_n hπ_pos hπ_emp hd_pos hB_deg
      hdeg_cmp hmean_o
  obtain ⟨εb, hεb, hbd_ev⟩ := setIntegral_pow_moorePenroseSymmAdj_boundary_le le_rfl hsp
  rcases hB_deg with ⟨C, hC, hB_C⟩
  rcases hdeg_cmp with ⟨c₁, c₂, hc₁, _, hc_ev⟩
  let θ : ℕ → ℝ := fun n ↦ (2 * C / c₁) * (Fintype.card (V n) : ℝ)⁻¹
  have hθ_nn : ∀ n, 0 ≤ θ n := fun n ↦ by
    dsimp [θ]; exact mul_nonneg (by positivity) (inv_nonneg.mpr (Nat.cast_nonneg _))
  have hθ_lim : Tendsto θ atTop (𝓝 0) := by
    dsimp [θ]; simpa using (tendsto_inv_atTop_zero.comp hcard).const_mul (2 * C / c₁)
  have hcard_pos : ∀ᶠ n in atTop, 0 < Fintype.card (V n) :=
    (hcard.eventually_gt_atTop 0).mono fun n hn ↦ Nat.pos_of_ne_zero (fun h0 ↦ by simp [h0] at hn)
  refine ⟨εb, θ, hεb, hθ_lim, hθ_nn, ?_⟩
  have hC_small : ∀ᶠ n in atTop, 2 * C / (Fintype.card (V n) : ℝ) ≤ c₁ := by
    have h0 : Tendsto (fun n ↦ 2 * C / (Fintype.card (V n) : ℝ)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := 2 * C)).div_atTop hcard
    exact (h0.eventually (Iio_mem_nhds hc₁)).mono fun _ h ↦ h.le
  filter_upwards [hbd_ev, sbm_eventually_nonneg_one_add hεb, hcard_pos,
    hB_nn, hB_le_n, hπ_emp, hd_pos, hB_C, hc_ev, hC_small] with
    n hn_b h1ε hn_pos hBnn hB1 hπemp hdpos hBC hcev hCs
  have h0' : ∀ u v, 0 ≤ B n u v / (Fintype.card (V n) : ℝ) := fun u v ↦
    div_nonneg (hBnn u v) (Nat.cast_nonneg _)
  have h1' : ∀ u v, B n u v / (Fintype.card (V n) : ℝ) ≤ 1 := fun u v ↦
    (div_le_one (Nat.cast_pos.mpr hn_pos)).mpr (hB1 u v)
  have hd_u_pos : ∀ u : κ n, 0 < sbmDegreeVec (B n) (π n) u := fun u ↦ by
    have := (hcev u).1; have : 0 < c₁ * sbmMeanDegree (B n) (π n) := mul_pos hc₁ hdpos; linarith
  have hdeg_lb : ∀ u : κ n,
      0 < sbmDegreeVec (B n) (π n) u - B n u u / (Fintype.card (V n) : ℝ) ∧
      sbmDegreeVec (B n) (π n) u ≤
        (1 + θ n) * (sbmDegreeVec (B n) (π n) u - B n u u / (Fintype.card (V n) : ℝ)) := fun u ↦
    sbm_deg_lb_aux hn_pos hC hc₁ hdpos hCs rfl (fun w ↦ hBnn w w) (fun w ↦ hBC w w)
      (fun w ↦ (hcev w).1) u
  let Mblk : Matrix (κ n) (κ n) ℝ :=
    sbmDegInvSqrtMat (B n) (π n) * B n * sbmDegInvSqrtMat (B n) (π n)
  let cscale : ℝ := (1 + εb n) * (1 + θ n)
  have hcscale_nn : 0 ≤ cscale := mul_nonneg h1ε (by linarith [hθ_nn n])
  have hMblk_nn : ∀ u v, 0 ≤ Mblk u v := fun u v ↦ by
    dsimp [Mblk]
    rw [Matrix.mul_assoc, sbmDegInvSqrtMat_def, Matrix.diagonal_mul, Matrix.mul_diagonal]
    exact mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
      (mul_nonneg (hBnn u v) (inv_nonneg.mpr (Real.sqrt_nonneg _)))
  have hsymm_le : ∀ i j : V n, i ≠ j →
      expectedSymmNormAdjMatrix (p n) i j ≤ (1 + θ n) * liftBlockMatrix Mblk (yHat n) i j :=
    fun i j hij ↦ by
      rw [expectedSymmNormAdjMatrix_apply,
        expectedDegreeVec_sbmEdgeProb_apply (hB n) (π n) (yHat n) rfl h0' h1' hπemp i,
        expectedDegreeVec_sbmEdgeProb_apply (hB n) (π n) (yHat n) rfl h0' h1' hπemp j,
        expectedAdjMatrix_sbmEdgeProb_apply_of_ne (hB n) (yHat n) rfl h0' h1' hij,
        sbmBlockExpectedAdj_apply, liftBlockMatrix_apply]
      dsimp [Mblk]
      rw [Matrix.mul_assoc, sbmDegInvSqrtMat_def, Matrix.diagonal_mul, Matrix.mul_diagonal]
      have hsq_a := sbm_inv_sqrt_le (hd_u_pos _) (hdeg_lb (yHat n i)).1
        (hdeg_lb (yHat n i)).2 (by linarith [hθ_nn n])
      have hsq_b := sbm_inv_sqrt_le (hd_u_pos _) (hdeg_lb (yHat n j)).1
        (hdeg_lb (yHat n j)).2 (by linarith [hθ_nn n])
      have hB_inv_nn : 0 ≤ (Fintype.card (V n) : ℝ)⁻¹ * B n (yHat n i) (yHat n j) :=
        mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (hBnn _ _)
      calc
        (Real.sqrt (sbmDegreeVec (B n) (π n) (yHat n i) -
              B n (yHat n i) (yHat n i) / (Fintype.card (V n) : ℝ)))⁻¹ *
            ((Fintype.card (V n) : ℝ)⁻¹ * B n (yHat n i) (yHat n j)) *
            (Real.sqrt (sbmDegreeVec (B n) (π n) (yHat n j) -
              B n (yHat n j) (yHat n j) / (Fintype.card (V n) : ℝ)))⁻¹
            ≤ (Real.sqrt (1 + θ n) * (Real.sqrt (sbmDegreeVec (B n) (π n) (yHat n i)))⁻¹) *
                ((Fintype.card (V n) : ℝ)⁻¹ * B n (yHat n i) (yHat n j)) *
                (Real.sqrt (1 + θ n) * (Real.sqrt (sbmDegreeVec (B n) (π n) (yHat n j)))⁻¹) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hsq_a hB_inv_nn) hsq_b (by positivity)
                (by positivity)
        _ = (Real.sqrt (1 + θ n) * Real.sqrt (1 + θ n)) *
              ((Fintype.card (V n) : ℝ)⁻¹ *
                ((Real.sqrt (sbmDegreeVec (B n) (π n) (yHat n i)))⁻¹ *
                  (B n (yHat n i) (yHat n j) *
                    (Real.sqrt (sbmDegreeVec (B n) (π n) (yHat n j)))⁻¹))) := by ring
        _ = (1 + θ n) *
              ((Fintype.card (V n) : ℝ)⁻¹ *
                ((Real.sqrt (sbmDegreeVec (B n) (π n) (yHat n i)))⁻¹ *
                  (B n (yHat n i) (yHat n j) *
                    (Real.sqrt (sbmDegreeVec (B n) (π n) (yHat n j)))⁻¹))) := by
              rw [Real.mul_self_sqrt (by linarith [hθ_nn n])]
  have hoff_step : ∀ i j : V n, i ≠ j →
      ∫ G, (G.moorePenroseSymmAdj ^ 1) i j ∂(inhomogeneousRandomMeasure (V n) (p n)) ≤
        cscale * liftBlockMatrix Mblk (yHat n) i j + 0 := fun i j hij ↦ by
    rw [add_zero, expect_pow_moorePenroseSymmAdj_eq_sum_edist (p n) hij 1]
    have hIcc1 : Finset.Icc 1 1 = {1} := rfl
    rw [hIcc1, Finset.sum_singleton]
    let μ := inhomogeneousRandomMeasure (V n) (p n)
    let S : Set (SimpleGraph (V n)) :=
      {G : SimpleGraph (V n) | G.edist i j = ((1 : ℕ) : ℕ∞)}
    have hset_eq :
        μ.real S * ∫ G, (G.moorePenroseSymmAdj ^ 1) i j ∂(μ[| S]) =
          ∫ G in S, (G.moorePenroseSymmAdj ^ 1) i j ∂μ := by
      by_cases h0 : μ S = 0
      · have hm : μ.real S = 0 := by simp [measureReal_def, h0]
        have hres : μ.restrict S = 0 := Measure.restrict_eq_zero.mpr h0
        simp [hm, hres]
      · have hne : μ.real S ≠ 0 := by
          rw [measureReal_def]
          exact ENNReal.toReal_ne_zero.mpr ⟨h0, measure_ne_top μ S⟩
        rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
          ← measureReal_def, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    have hbd_raw := hn_b i j hij
    have hcond_eq :
        (expectedInvSqrtDegMatrix (p n) * expectedAdjMatrix (p n) *
            (dampedInvDegMatrix (p n) * expectedAdjMatrix (p n)) ^ (1 - 1) *
            expectedInvSqrtDegMatrix (p n)) i j =
          expectedSymmNormAdjMatrix (p n) i j := by
      rw [Nat.sub_self, pow_zero, Matrix.mul_one, expectedSymmNormAdjMatrix_def]
    rw [hcond_eq] at hbd_raw
    have h12 : (1 + εb n) * expectedSymmNormAdjMatrix (p n) i j ≤
        cscale * liftBlockMatrix Mblk (yHat n) i j := by
      dsimp [cscale]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hsymm_le i j hij) h1ε
    exact (hset_eq.trans_le hbd_raw).trans h12
  let g : V n → V n → ℝ := fun i j ↦ cscale * liftBlockMatrix Mblk (yHat n) i j
  have hg_nn : ∀ i j : V n, 0 ≤ g i j := fun i j ↦ by
    dsimp [g]
    rw [liftBlockMatrix_apply]
    exact mul_nonneg hcscale_nn (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (hMblk_nn _ _))
  have hg_mat : Matrix.of g = cscale • liftBlockMatrix Mblk (yHat n) := by
    ext i j; simp [g, Matrix.smul_apply, smul_eq_mul]
  have hbound := offdiag_sum_weighted_le_aux (fun G ↦ G.moorePenroseSymmAdj ^ 1)
    (inhomogeneousRandomMeasure (V n) (p n)) g hg_nn 0 le_rfl hoff_step (y n)
  have hdiag0 : (∑ i : V n, ∫ G, (G.moorePenroseSymmAdj ^ 1) i i
      ∂(inhomogeneousRandomMeasure (V n) (p n))) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp [pow_one]
  have hwh : weightedHomophily (cscale • liftBlockMatrix Mblk (yHat n)) (y n) =
      cscale * weightedHomophily (liftBlockMatrix Mblk (yHat n)) (y n) := by
    simp_rw [weightedHomophily_def, Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    ring
  have hhom : (fun G : SimpleGraph (V n) ↦ higherOrderHomophily G.moorePenroseSymmAdj 1 (y n)) =
      fun G ↦ weightedHomophily (G.moorePenroseSymmAdj ^ 1) (y n) := by
    funext G; exact higherOrderHomophily_def _ _ _
  rw [hhom]
  rw [hg_mat, hwh, weightedHomophily_liftBlockMatrix_eq_trace Mblk (y n) (yHat n),
    hdiag0, mul_zero, add_zero, mul_zero, add_zero] at hbound
  dsimp [Mblk, cscale] at hbound
  refine hbound.trans_eq ?_
  simp only [Matrix.mul_assoc]

end FirstOrder

end Papers.arxiv_2508_17822
