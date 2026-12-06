module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zepeng Wang, Juan Peypouquet, "Adaptive
   Accelerated Gradient Method for Smooth Convex Optimization", arXiv:2512.20478,
   https://arxiv.org/abs/2512.20478. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_20478.Energy
public import TauCeti.Topology.Algebra.Module.WeakSpace

import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.PSeries
import PaperLib.Optimization.FirstOrder.StrongSmooth
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.LocallyConvex.WeakSpace
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact

/-!
# Adaptive Accelerated Gradient Method (AdaAGM): Convex Convergence Analysis

Formalization of Section 4 of Zepeng Wang and Juan Peypouquet,
*Adaptive Accelerated Gradient Method for Smooth Convex Optimization* (`arXiv:2512.20478v1`).

## Main declarations

* `Papers.arxiv_2512_20478.convexConstD`,
  `Papers.arxiv_2512_20478.convex_func_value_rate`,
  `Papers.arxiv_2512_20478.convex_func_value_rate_inv_sq`,
  `Papers.arxiv_2512_20478.isMinOn_of_weakClusterPt`: `O(1 / t_k^2) = O(1 / k^2)` function-value
  convergence rate and optimality of weak cluster points (Theorem 4.1, `main.tex:504-510`).
* `Papers.arxiv_2512_20478.convexConstD_le_of_nonneg`,
  `Papers.arxiv_2512_20478.not_convexConstD_le_of_neg`: upper bound on `D` under the sign
  condition `(1 + β) * γ * s₀ * t₀ * L ≥ 1` (Remark 4, `main.tex:535-541`) and a counterexample
  when `(1 + β) * γ * s₀ * t₀ * L < 1`.
* `Papers.arxiv_2512_20478.convex_rate_case_one`,
  `Papers.arxiv_2512_20478.convex_rate_case_two`: explicit convergence rates for
  `(γ, β, t₀) = (1/2, 1, 2)` (Corollary 4.2, `main.tex:548-553`) and `(γ, β, t₀) = (1, 1/3, 3)`
  (Corollary 4.3, `main.tex:558-562`).
* `Papers.arxiv_2512_20478.adaAgmX_and_Y_isBounded`: boundedness of the iterate sequences
  (Lemma 4.4, `main.tex:587-590`).
* `Papers.arxiv_2512_20478.tendsto_of_weighted_diff_tendsto`: real sequence convergence lemma
  (Lemma 4.5, `main.tex:624-629`).
* `Papers.arxiv_2512_20478.exists_isMinOn_tendsto_weakSpace`: weak convergence of both `(x_k)`
  and `(y_k)` in a real Hilbert space to the same global minimizer of `f` (Theorem 4.6,
  `main.tex:634-636`).

## Source correspondence

Anchored to `main.tex` (`arXiv:2512.20478v1`, Section 4):
* Eq. (4.1) (`main.tex:517-528`): `energySeq_zero_le`.
* Theorem 4.1 (`main.tex:504-510`), Remark 4 (`main.tex:535-541`): `convexConstD`,
  `convex_func_value_rate`, `convex_func_value_rate_inv_sq`, `isMinOn_of_weakClusterPt`,
  `convexConstD_le_of_nonneg`, `not_convexConstD_le_of_neg`.
* Corollary 4.2 (`main.tex:548-553`), Corollary 4.3 (`main.tex:558-562`):
  `convex_rate_case_one`, `convex_rate_case_two`.
* Lemma 4.4 (`main.tex:587-590`): `adaAgmX_and_Y_isBounded`.
* Lemma 4.5 (`main.tex:624-629`): `tendsto_of_weighted_diff_tendsto`.
* Theorem 4.6 (`main.tex:634-636`): `exists_isMinOn_tendsto_weakSpace`.

## Formalization Notes

* Remark 4 (`main.tex:535-541`) substitutes `‖∇f(x₀)‖^2 ≤ 2L(f(x₀) - f^*)` and
  `‖∇f(x₀)‖^2 ≤ L^2 ‖x₀ - x^*‖^2` into `D`, which requires `(1 + β) * γ * s₀ * t₀ * L - 1 ≥ 0`.
  `not_convexConstD_le_of_neg` witnesses that Remark 4 fails under Hypothesis 2.3 when
  `(1 + β) * γ * s₀ * t₀ * L < 1`, and `convexConstD_le_of_nonneg` formalizes the bound with
  the sharp hypothesis `0 ≤ (1 + β) * γ * s₀ * t₀ * L - 1`.
-/

public section

noncomputable section

open Bornology Filter Metric Set Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2512_20478

/-! ### Initial energy bound and `O(1/k^2)` function-value convergence -/

section FunctionValues

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Initial energy upper bound Eq. (4.1) (`main.tex:517-528`) when `x₀ = y₀`:
`E_0(x^*) ≤ (1/2) ‖x₀ - x^*‖^2 + (1/2) γ s₀ t₀ ((1 + β) γ s₀ t₀ - 1/L) ‖g(x₀)‖^2 +
γ t₀ (t₀ - 1) s₀ (f(x₀) - f(x^*))`. -/
theorem energySeq_zero_le {L : ℝ} {f : H → ℝ} {g : H → H} (hL : 0 < L)
    (hf : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    {m t₀ ω δ β γ s₀ : ℝ} (hm : 0 ≤ m) (ht₀ : 1 ≤ t₀) (hγ : 0 ≤ γ) (hs₀ : 0 ≤ s₀)
    {x₀ y₀ xStar : H} (hxy : x₀ = y₀) (hmin : IsMinOn f univ xStar) :
    energySeq f g m t₀ ω δ β γ x₀ y₀ s₀ xStar 0 ≤
      (1 / 2 : ℝ) * ‖x₀ - xStar‖ ^ 2 +
        (1 / 2 : ℝ) * γ * s₀ * t₀ * ((1 + β) * γ * s₀ * t₀ - 1 / L) * ‖g x₀‖ ^ 2 +
        γ * t₀ * (t₀ - 1) * s₀ * (f x₀ - f xStar) := by
  have hphi0 : phiSeq f g m t₀ ω δ β γ x₀ y₀ s₀ xStar 0 =
      (-γ * s₀ * t₀) • g x₀ + (x₀ - xStar) := by
    rw [phiSeq_eq_prev f g hm ht₀, tSeq_zero, adaAgmX_zero, adaAgmY_zero, ← hxy,
      adaAgmY_succ, adaAgmX_zero, adaAgmS_zero]
    have hsub1 : x₀ - x₀ = (0 : H) := sub_self x₀
    have hsub2 : x₀ - s₀ • g x₀ - x₀ = -(s₀ • g x₀) := sub_sub_cancel_left x₀ (s₀ • g x₀)
    rw [hsub1, smul_zero, zero_add, hsub2]
    module
  have hnorm0 : (1 / 2 : ℝ) * ‖phiSeq f g m t₀ ω δ β γ x₀ y₀ s₀ xStar 0‖ ^ 2 =
      (1 / 2 : ℝ) * γ ^ 2 * s₀ ^ 2 * t₀ ^ 2 * ‖g x₀‖ ^ 2 -
        γ * s₀ * t₀ * ⟪g x₀, x₀ - xStar⟫_ℝ + (1 / 2 : ℝ) * ‖x₀ - xStar‖ ^ 2 := by
    rw [hphi0, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_left,
      RCLike.conj_to_real]
    ring
  have hbh : (1 / (2 * L)) * ‖g x₀‖ ^ 2 ≤ ⟪g x₀, x₀ - xStar⟫_ℝ - (f x₀ - f xStar) := by
    have h1 := TauCeti.div_two_mul_norm_grad_sub_sq_le_bregman hL hf hsmooth.hasFDerivAt
      hsmooth.apply_le_add_inner_add_div_norm_sq x₀ xStar
    rw [hsmooth.grad_eq_zero_of_isMin hmin, zero_sub, norm_neg] at h1
    have hin : -⟪g x₀, xStar - x₀⟫_ℝ = ⟪g x₀, x₀ - xStar⟫_ℝ := by
      rw [show xStar - x₀ = -(x₀ - xStar) by abel, inner_neg_right, neg_neg]
    linarith
  have hmul_bh : γ * s₀ * t₀ * ((1 / (2 * L)) * ‖g x₀‖ ^ 2) ≤
      γ * s₀ * t₀ * (⟪g x₀, x₀ - xStar⟫_ℝ - (f x₀ - f xStar)) :=
    mul_le_mul_of_nonneg_left hbh (by positivity)
  rw [energySeq_def, tSeq_zero, adaAgmS_zero, adaAgmX_zero, hnorm0]
  have hid : (1 / 2 : ℝ) * γ ^ 2 * s₀ ^ 2 * t₀ ^ 2 * ‖g x₀‖ ^ 2 -
      γ * s₀ * t₀ * ⟪g x₀, x₀ - xStar⟫_ℝ + (1 / 2 : ℝ) * ‖x₀ - xStar‖ ^ 2 +
      (β / 2) * γ ^ 2 * t₀ ^ 2 * s₀ ^ 2 * ‖g x₀‖ ^ 2 + γ * t₀ ^ 2 * s₀ * (f x₀ - f xStar) =
      (1 / 2 : ℝ) * ‖x₀ - xStar‖ ^ 2 +
        (1 / 2 : ℝ) * γ * s₀ * t₀ * ((1 + β) * γ * s₀ * t₀ - 1 / L) * ‖g x₀‖ ^ 2 +
        γ * t₀ * (t₀ - 1) * s₀ * (f x₀ - f xStar) -
        γ * s₀ * t₀ * ((⟪g x₀, x₀ - xStar⟫_ℝ - (f x₀ - f xStar)) -
          (1 / (2 * L)) * ‖g x₀‖ ^ 2) := by
    have hL0 : L ≠ 0 := hL.ne'
    field_simp
    ring
  linarith

/-- Constant `D` in Theorem 4.1 (`main.tex:504-510`) and
Theorem 5.3 (`main.tex:738-746`). -/
def convexConstD (L t₀ ω δ β γ s₀ : ℝ) (f : H → ℝ) (g : H → H) (x₀ xStar : H) : ℝ :=
  (1 / kappaQ t₀ ω δ β γ) *
    ((1 / (2 * γ)) * ‖x₀ - xStar‖ ^ 2 +
      (s₀ * t₀ * ((1 + β) * γ * s₀ * t₀ * L - 1) / (2 * L)) * ‖g x₀‖ ^ 2 +
      s₀ * t₀ * (t₀ - 1) * (f x₀ - f xStar))

omit [InnerProductSpace ℝ H] in
/-- Defining formula for `convexConstD`. -/
theorem convexConstD_def (L t₀ ω δ β γ s₀ : ℝ) (f : H → ℝ) (g : H → H) (x₀ xStar : H) :
    convexConstD L t₀ ω δ β γ s₀ f g x₀ xStar =
      (1 / kappaQ t₀ ω δ β γ) *
        ((1 / (2 * γ)) * ‖x₀ - xStar‖ ^ 2 +
          (s₀ * t₀ * ((1 + β) * γ * s₀ * t₀ * L - 1) / (2 * L)) * ‖g x₀‖ ^ 2 +
          s₀ * t₀ * (t₀ - 1) * (f x₀ - f xStar)) := by rfl

/-- Relation `E_0(x^*) ≤ γ * q * D` for `x₀ = y₀`. -/
theorem energySeq_zero_le_mul_convexConstD {L : ℝ} {f : H → ℝ} {g : H → H} (hL : 0 < L)
    (hf : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    {m t₀ ω δ β γ s₀ : ℝ} (hm : 0 ≤ m) (ht₀ : 1 ≤ t₀) (hω1 : ω < 1) (hδ1 : δ < 1)
    (hβ : 0 < β) (hγ : 0 < γ) (hs₀ : 0 ≤ s₀) (hB : StepParamCond t₀ β γ)
    {x₀ y₀ xStar : H} (hxy : x₀ = y₀) (hmin : IsMinOn f univ xStar) :
    energySeq f g m t₀ ω δ β γ x₀ y₀ s₀ xStar 0 ≤
      γ * kappaQ t₀ ω δ β γ * convexConstD L t₀ ω δ β γ s₀ f g x₀ xStar := by
  have hq_pos : 0 < kappaQ t₀ ω δ β γ :=
    kappaQ_pos hω1 hδ1 hβ hγ (one_lt_init_of_stepParamCond ht₀ hB)
  have h0 := energySeq_zero_le (ω := ω) (δ := δ) (β := β) hL hf hsmooth hm ht₀ hγ.le hs₀ hxy hmin
  rw [convexConstD_def]
  have hid : γ * kappaQ t₀ ω δ β γ * ((1 / kappaQ t₀ ω δ β γ) *
      ((1 / (2 * γ)) * ‖x₀ - xStar‖ ^ 2 +
        (s₀ * t₀ * ((1 + β) * γ * s₀ * t₀ * L - 1) / (2 * L)) * ‖g x₀‖ ^ 2 +
        s₀ * t₀ * (t₀ - 1) * (f x₀ - f xStar))) =
      (1 / 2 : ℝ) * ‖x₀ - xStar‖ ^ 2 +
        (1 / 2 : ℝ) * γ * s₀ * t₀ * ((1 + β) * γ * s₀ * t₀ - 1 / L) * ‖g x₀‖ ^ 2 +
        γ * t₀ * (t₀ - 1) * s₀ * (f x₀ - f xStar) := by
    field_simp [hq_pos.ne', hγ.ne', hL.ne']
  linarith

/-- **Theorem 4.1 (`main.tex:504-510`, rate bound):** under `AdaAgmParamHypothesis` with
`ω = δ = 0` and `x₀ = y₀`, we have `f(x_k) - f(x^*) ≤ D * L / t_k^2` for all `k ≥ 0`. -/
theorem convex_func_value_rate {L : ℝ} {f : H → ℝ} {g : H → H}
    (hf : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    {m t₀ β γ s₀ : ℝ} (hhyp : AdaAgmParamHypothesis L m t₀ 0 0 β γ s₀)
    {x₀ y₀ xStar : H} (hxy : x₀ = y₀) (hmin : IsMinOn f univ xStar) (k : ℕ) :
    f (adaAgmX f g m t₀ 0 0 β γ x₀ y₀ s₀ k) - f xStar ≤
      convexConstD L t₀ 0 0 β γ s₀ f g x₀ xStar * L / tSeq m t₀ k ^ 2 := by
  have hhyp' := hhyp
  rw [adaAgmParamHypothesis_iff] at hhyp
  rcases hhyp with ⟨hL, hm0, hm1, _, _, _, _, hβ, hγ0, hγ2, ht₀, hs₀, hB⟩
  have hsc0 : StrongConvexOn univ 0 f := strongConvexOn_zero.mpr hf
  have hq_pos : 0 < kappaQ t₀ 0 0 β γ :=
    kappaQ_pos zero_lt_one zero_lt_one hβ hγ0 (one_lt_init_of_stepParamCond ht₀ hB)
  have htk_pos : 0 < tSeq m t₀ k :=
    lt_of_lt_of_le zero_lt_one (ht₀.trans (tSeq_ge_init hm0.le (zero_le_one.trans ht₀) k))
  have hsk_ge : kappaQ t₀ 0 0 β γ / L ≤ adaAgmS f g m t₀ 0 0 β γ x₀ y₀ s₀ k :=
    adaAgmS_ge_div hL hf hsmooth hm0 hm1.le zero_lt_one zero_lt_one hβ hγ0 ht₀ hB hs₀ x₀ y₀ k
  have hsk_pos : 0 < adaAgmS f g m t₀ 0 0 β γ x₀ y₀ s₀ k :=
    lt_of_lt_of_le (div_pos hq_pos hL) hsk_ge
  have hs0_nonneg : 0 ≤ s₀ := (div_pos hq_pos hL).le.trans hs₀
  have hsub : f (adaAgmX f g m t₀ 0 0 β γ x₀ y₀ s₀ k) - f xStar ≤
      energySeq f g m t₀ 0 0 β γ x₀ y₀ s₀ xStar k /
        (γ * tSeq m t₀ k ^ 2 * adaAgmS f g m t₀ 0 0 β γ x₀ y₀ s₀ k) :=
    sub_le_energySeq_div g hm0.le ht₀ 0 0 hβ.le hγ0 x₀ y₀ hsk_pos
  have hEk_le : energySeq f g m t₀ 0 0 β γ x₀ y₀ s₀ xStar k ≤
      γ * kappaQ t₀ 0 0 β γ * convexConstD L t₀ 0 0 β γ s₀ f g x₀ xStar :=
    (energySeq_le_zero le_rfl hsc0 hsmooth hhyp' x₀ y₀ hmin k).trans
      (energySeq_zero_le_mul_convexConstD hL hf hsmooth hm0.le ht₀ zero_lt_one zero_lt_one
        hβ hγ0 hs0_nonneg hB hxy hmin)
  have hden_low : γ * tSeq m t₀ k ^ 2 * (kappaQ t₀ 0 0 β γ / L) ≤
      γ * tSeq m t₀ k ^ 2 * adaAgmS f g m t₀ 0 0 β γ x₀ y₀ s₀ k :=
    mul_le_mul_of_nonneg_left hsk_ge (by positivity)
  have hden_low_pos : 0 < γ * tSeq m t₀ k ^ 2 * (kappaQ t₀ 0 0 β γ / L) := by positivity
  have hEk_nonneg : 0 ≤ energySeq f g m t₀ 0 0 β γ x₀ y₀ s₀ xStar k :=
    energySeq_nonneg g m t₀ 0 0 hβ.le hγ0.le x₀ y₀ hmin hsk_pos.le
  calc f (adaAgmX f g m t₀ 0 0 β γ x₀ y₀ s₀ k) - f xStar
      ≤ energySeq f g m t₀ 0 0 β γ x₀ y₀ s₀ xStar k /
          (γ * tSeq m t₀ k ^ 2 * adaAgmS f g m t₀ 0 0 β γ x₀ y₀ s₀ k) := hsub
    _ ≤ energySeq f g m t₀ 0 0 β γ x₀ y₀ s₀ xStar k /
          (γ * tSeq m t₀ k ^ 2 * (kappaQ t₀ 0 0 β γ / L)) :=
        div_le_div_of_nonneg_left hEk_nonneg hden_low_pos hden_low
    _ ≤ (γ * kappaQ t₀ 0 0 β γ * convexConstD L t₀ 0 0 β γ s₀ f g x₀ xStar) /
          (γ * tSeq m t₀ k ^ 2 * (kappaQ t₀ 0 0 β γ / L)) :=
        div_le_div_of_nonneg_right hEk_le hden_low_pos.le
    _ = convexConstD L t₀ 0 0 β γ s₀ f g x₀ xStar * L / tSeq m t₀ k ^ 2 := by
        field_simp [hγ0.ne', hq_pos.ne', hL.ne', htk_pos.ne']

/-- Explicit `O(1 / k^2)` rate bound `f(x_k) - f(x^*) ≤ D * L / (m * k / 2 + t₀)^2`. -/
theorem convex_func_value_rate_inv_sq {L : ℝ} {f : H → ℝ} {g : H → H}
    (hf : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    {m t₀ β γ s₀ : ℝ} (hhyp : AdaAgmParamHypothesis L m t₀ 0 0 β γ s₀)
    {x₀ y₀ xStar : H} (hxy : x₀ = y₀) (hmin : IsMinOn f univ xStar) (k : ℕ) :
    f (adaAgmX f g m t₀ 0 0 β γ x₀ y₀ s₀ k) - f xStar ≤
      convexConstD L t₀ 0 0 β γ s₀ f g x₀ xStar * L / (m * (k : ℝ) / 2 + t₀) ^ 2 := by
  have hrate := convex_func_value_rate hf hsmooth hhyp hxy hmin k
  rw [adaAgmParamHypothesis_iff] at hhyp
  rcases hhyp with ⟨hL, hm0, _, _, _, _, _, _, _, _, ht₀, _, _⟩
  have hlow : m * (k : ℝ) / 2 + t₀ ≤ tSeq m t₀ k :=
    tSeq_lower_bound hm0.le (zero_le_one.trans ht₀) k
  have hlow_pos : 0 < (m * (k : ℝ) / 2 + t₀) ^ 2 := by positivity
  have hsq_le : (m * (k : ℝ) / 2 + t₀) ^ 2 ≤ tSeq m t₀ k ^ 2 :=
    pow_le_pow_left₀ (by positivity) hlow 2
  have hnum_nonneg : 0 ≤ convexConstD L t₀ 0 0 β γ s₀ f g x₀ xStar * L := by
    have hdiff : 0 ≤ f (adaAgmX f g m t₀ 0 0 β γ x₀ y₀ s₀ k) - f xStar :=
      sub_nonneg.mpr (hmin (mem_univ _))
    have htk_pos : 0 < tSeq m t₀ k :=
      zero_lt_one.trans_le (ht₀.trans (tSeq_ge_init hm0.le (zero_le_one.trans ht₀) k))
    have htk_sq_pos : 0 < tSeq m t₀ k ^ 2 := sq_pos_of_pos htk_pos
    have h1 := hdiff.trans hrate
    rw [le_div_iff₀ htk_sq_pos] at h1
    linarith
  exact hrate.trans (div_le_div_of_nonneg_left hnum_nonneg hlow_pos hsq_le)

/-- **Remark 4 (`main.tex:535-541`):** upper bounds on `D` when
`(1 + β) * γ * s₀ * t₀ * L ≥ 1`. -/
theorem convexConstD_le_of_nonneg {L : ℝ} {f : H → ℝ} {g : H → H} (hL : 0 < L)
    (hsmooth : TauCeti.HasLipschitzGrad L f g)
    {t₀ ω δ β γ s₀ : ℝ} (ht₀ : 1 < t₀) (hω1 : ω < 1) (hδ1 : δ < 1)
    (hβ : 0 < β) (hγ : 0 < γ) (hs₀ : 0 ≤ s₀)
    (hcoeff : 0 ≤ (1 + β) * γ * s₀ * t₀ * L - 1)
    {x₀ xStar : H} (hmin : IsMinOn f univ xStar) :
    convexConstD L t₀ ω δ β γ s₀ f g x₀ xStar ≤
      min ((1 / kappaQ t₀ ω δ β γ) *
            ((1 / (2 * γ)) * ‖x₀ - xStar‖ ^ 2 +
              s₀ * t₀ * (t₀ * ((1 + β) * γ * s₀ * L + 1) - 2) * (f x₀ - f xStar)))
          ((1 / kappaQ t₀ ω δ β γ) *
            ((1 / (2 * γ)) * (1 + γ * s₀ * t₀ * L * ((1 + β) * γ * s₀ * t₀ * L - 1)) *
                ‖x₀ - xStar‖ ^ 2 +
              s₀ * t₀ * (t₀ - 1) * (f x₀ - f xStar))) := by
  have hq_pos : 0 < kappaQ t₀ ω δ β γ := kappaQ_pos hω1 hδ1 hβ hγ ht₀
  have hpre : 0 ≤ s₀ * t₀ * ((1 + β) * γ * s₀ * t₀ * L - 1) / (2 * L) := by positivity
  refine le_min ?_ ?_
  · have hg1 : ‖g x₀‖ ^ 2 ≤ 2 * L * (f x₀ - f xStar) :=
      hsmooth.norm_grad_sq_le_two_mul_sub_of_isMin hmin x₀
    have hmul := mul_le_mul_of_nonneg_left hg1 hpre
    rw [convexConstD_def]
    refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.mpr hq_pos.le)
    have hid : (s₀ * t₀ * ((1 + β) * γ * s₀ * t₀ * L - 1) / (2 * L)) * (2 * L * (f x₀ - f xStar)) +
        s₀ * t₀ * (t₀ - 1) * (f x₀ - f xStar) =
        s₀ * t₀ * (t₀ * ((1 + β) * γ * s₀ * L + 1) - 2) * (f x₀ - f xStar) := by
      field_simp [hL.ne']
      ring
    linarith
  · have hg2 : ‖g x₀‖ ^ 2 ≤ L ^ 2 * ‖x₀ - xStar‖ ^ 2 := by
      have hlip := hsmooth.lipschitz x₀ xStar
      rw [hsmooth.grad_eq_zero_of_isMin hmin, sub_zero] at hlip
      have hnn : 0 ≤ L * ‖x₀ - xStar‖ := mul_nonneg hL.le (norm_nonneg _)
      nlinarith [norm_nonneg (g x₀)]
    have hmul := mul_le_mul_of_nonneg_left hg2 hpre
    rw [convexConstD_def]
    refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.mpr hq_pos.le)
    have hid : (1 / (2 * γ)) * ‖x₀ - xStar‖ ^ 2 +
        (s₀ * t₀ * ((1 + β) * γ * s₀ * t₀ * L - 1) / (2 * L)) * (L ^ 2 * ‖x₀ - xStar‖ ^ 2) =
        (1 / (2 * γ)) * (1 + γ * s₀ * t₀ * L * ((1 + β) * γ * s₀ * t₀ * L - 1)) *
          ‖x₀ - xStar‖ ^ 2 := by
      field_simp [hγ.ne', hL.ne']
    linarith

/-- **Counterexample to Remark 4 (`main.tex:535-541`) without `(1 + β) * γ * s₀ * t₀ * L ≥ 1`:**
on `ℝ` with `f(x) = (max 0 (x - 1))^2 / 2` (`L = 1`), `m = 1 / 2`, `t₀ = 2`, `ω = 0`, `δ = 0`,
`β = 1`, `γ = 1 / 2`, `s₀ = 1 / 4`, `x₀ = 1`, and `x^* = 0`, all standing hypotheses of
Theorem 4.1 (`Hypothesis 2.3` with `ω = δ = 0`) hold, yet
`(1 + β) * γ * s₀ * t₀ * L - 1 = -1 / 2 < 0` and `D = 4 > 7 / 2`, violating the second branch of
Remark 4. -/
theorem not_convexConstD_le_of_neg :
    ∃ (f : ℝ → ℝ) (g : ℝ → ℝ) (x₀ xStar : ℝ),
      ConvexOn ℝ univ f ∧
      TauCeti.HasLipschitzGrad 1 f g ∧
      AdaAgmParamHypothesis 1 (1 / 2) 2 0 0 1 (1 / 2) (1 / 4) ∧
      IsMinOn f univ xStar ∧
      ¬ (convexConstD 1 2 0 0 1 (1 / 2) (1 / 4) f g x₀ xStar ≤
        min ((1 / kappaQ 2 0 0 1 (1 / 2)) *
              ((1 / (2 * (1 / 2))) * ‖x₀ - xStar‖ ^ 2 +
                (1 / 4) * 2 * (2 * ((1 + 1) * (1 / 2) * (1 / 4) * 1 + 1) - 2) *
                  (f x₀ - f xStar)))
            ((1 / kappaQ 2 0 0 1 (1 / 2)) *
              ((1 / (2 * (1 / 2))) *
                  (1 + (1 / 2) * (1 / 4) * 2 * 1 *
                    ((1 + 1) * (1 / 2) * (1 / 4) * (2 : ℝ) * 1 - 1)) * ‖x₀ - xStar‖ ^ 2 +
                (1 / 4) * 2 * (2 - 1) * (f x₀ - f xStar)))) := by
  let f : ℝ → ℝ := fun x ↦ (max 0 (x - 1)) ^ 2 / 2
  let g : ℝ → ℝ := fun x ↦ max 0 (x - 1)
  have hf_conv : ConvexOn ℝ univ f := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have h1 : 0 ≤ max (0 : ℝ) (a * x + b * y - 1) := le_max_left _ _
    have h2 : max (0 : ℝ) (a * x + b * y - 1) ≤ a * max 0 (x - 1) + b * max 0 (y - 1) := by
      refine max_le (by positivity) ?_
      have hx : x - 1 ≤ max 0 (x - 1) := le_max_right _ _
      have hy : y - 1 ≤ max 0 (y - 1) := le_max_right _ _
      nlinarith
    have hsq : max (0 : ℝ) (a * x + b * y - 1) ^ 2 ≤
        (a * max 0 (x - 1) + b * max 0 (y - 1)) ^ 2 :=
      pow_le_pow_left₀ h1 h2 2
    have hid : (a + b) * (a * max (0 : ℝ) (x - 1) ^ 2 + b * max 0 (y - 1) ^ 2) -
        (a * max 0 (x - 1) + b * max 0 (y - 1)) ^ 2 =
        a * b * (max (0 : ℝ) (x - 1) - max 0 (y - 1)) ^ 2 := by ring
    rw [hab, one_mul] at hid
    have hnn : 0 ≤ a * b * (max (0 : ℝ) (x - 1) - max 0 (y - 1)) ^ 2 := by positivity
    simp only [smul_eq_mul] at *
    dsimp only [f]
    linarith
  have hsmooth : TauCeti.HasLipschitzGrad 1 f g := by
    refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
    · have hc : Continuous (fun y : ℝ ↦ (1 / 2 : ℝ) * ‖y - x‖) :=
        continuous_const.mul (continuous_id.sub continuous_const).norm
      have h0 : Tendsto (fun y : ℝ ↦ (1 / 2 : ℝ) * ‖y - x‖) (𝓝 x) (𝓝 0) := by
        simpa using hc.tendsto x
      refine hasFDerivAt_iff_tendsto.mpr
        (squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ h0)
      rcases lt_trichotomy x 1 with hx | rfl | hx
      · filter_upwards [Iio_mem_nhds hx] with y hy
        have hy1 : y < 1 := hy
        have hfy : f y = 0 := by dsimp only [f]; rw [max_eq_left (by linarith)]; norm_num
        have hfx : f x = 0 := by dsimp only [f]; rw [max_eq_left (by linarith)]; norm_num
        have hgx : g x = 0 := by dsimp only [g]; exact max_eq_left (by linarith)
        rw [hfy, hfx, hgx, map_zero, zero_apply, sub_zero, sub_zero, norm_zero, mul_zero]
        positivity
      · filter_upwards with y
        have hf1 : f 1 = 0 := by dsimp only [f]; norm_num
        have hg1 : g 1 = 0 := by dsimp only [g]; norm_num
        rw [hf1, hg1, map_zero, zero_apply, sub_zero, sub_zero]
        by_cases hy : y ≤ 1
        · have hfy : f y = 0 := by dsimp only [f]; rw [max_eq_left (by linarith)]; norm_num
          rw [hfy, norm_zero, mul_zero]
          positivity
        · have hy1 : 1 < y := lt_of_not_ge hy
          have hfy : f y = (y - 1) ^ 2 / 2 := by dsimp only [f]; rw [max_eq_right (by linarith)]
          have hnorm1 : ‖y - 1‖ = y - 1 := Real.norm_of_nonneg (sub_pos.mpr hy1).le
          have hnorm2 : ‖(y - 1) ^ 2 / 2‖ = (y - 1) ^ 2 / 2 := Real.norm_of_nonneg (by positivity)
          rw [hfy, hnorm1, hnorm2]
          have hne : y - 1 ≠ 0 := (sub_pos.mpr hy1).ne'
          field_simp [hne]
          linarith
      · filter_upwards [Ioi_mem_nhds hx] with y hy
        have hy1 : 1 < y := hy
        have hfy : f y = (y - 1) ^ 2 / 2 := by dsimp only [f]; rw [max_eq_right (by linarith)]
        have hfx : f x = (x - 1) ^ 2 / 2 := by dsimp only [f]; rw [max_eq_right (by linarith)]
        have hgx : g x = x - 1 := by dsimp only [g]; exact max_eq_right (by linarith)
        have hid : f y - f x - (innerSL ℝ (g x)) (y - x) = (y - x) ^ 2 / 2 := by
          rw [hfy, hfx, hgx, innerSL_apply_apply, Real.inner_apply]
          ring
        have hnorm1 : ‖y - x‖ = |y - x| := Real.norm_eq_abs _
        have hnorm2 : ‖(y - x) ^ 2 / 2‖ = |y - x| ^ 2 / 2 := by
          rw [Real.norm_of_nonneg (by positivity), ← sq_abs]
        rw [hid, hnorm1, hnorm2]
        by_cases hyx : y = x
        · simp [hyx]
        · have hne : |y - x| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hyx)
          field_simp [hne]
          linarith
    · rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      dsimp only [g]
      by_cases hx : x ≤ 1 <;> by_cases hy : y ≤ 1
      · rw [max_eq_left (by linarith), max_eq_left (by linarith), sub_zero, abs_zero]
        exact abs_nonneg _
      · rw [max_eq_left (by linarith), max_eq_right (by linarith), zero_sub, abs_neg,
          abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
        linarith
      · rw [max_eq_right (by linarith), max_eq_left (by linarith), sub_zero,
          abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        linarith
      · rw [max_eq_right (by linarith), max_eq_right (by linarith)]
        simp [sub_sub_sub_cancel_right]
  refine ⟨f, g, 1, 0, hf_conv, hsmooth, ?_, fun x _ ↦ ?_, ?_⟩
  · rw [adaAgmParamHypothesis_iff]
    refine ⟨zero_lt_one, by norm_num, by norm_num, le_rfl, zero_lt_one, le_rfl, zero_lt_one,
      zero_lt_one, by norm_num, by norm_num, by norm_num, ?_, by rw [stepParamCond_iff]; norm_num⟩
    rw [kappaQ_def]; norm_num
  · have hf0 : f 0 = 0 := by dsimp only [f]; norm_num
    change f 0 ≤ f x
    rw [hf0]
    exact div_nonneg (sq_nonneg _) two_pos.le
  · have hf1 : f 1 = 0 := by dsimp only [f]; norm_num
    have hf0 : f 0 = 0 := by dsimp only [f]; norm_num
    have hg1 : g 1 = 0 := by dsimp only [g]; norm_num
    rw [convexConstD_def, kappaQ_def, hf1, hf0, hg1]
    norm_num

/-- Function values `f(x_k) → f(x^*)` as `k → ∞` under `AdaAgmParamHypothesis`. -/
theorem tendsto_f_adaAgmX {L : ℝ} {f : H → ℝ} {g : H → H}
    (hf : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    {m t₀ ω δ β γ s₀ : ℝ} (hhyp : AdaAgmParamHypothesis L m t₀ ω δ β γ s₀)
    (x₀ y₀ : H) {xStar : H} (hmin : IsMinOn f univ xStar) :
    Tendsto (fun k ↦ f (adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ k)) atTop (𝓝 (f xStar)) := by
  have hhyp' := hhyp
  rw [adaAgmParamHypothesis_iff] at hhyp
  rcases hhyp with ⟨hL, hm0, hm1, hω0, hω1, hδ0, hδ1, hβ, hγ0, hγ2, ht₀, hs₀, hB⟩
  have hsc0 : StrongConvexOn univ 0 f := strongConvexOn_zero.mpr hf
  have hq_pos : 0 < kappaQ t₀ ω δ β γ :=
    kappaQ_pos hω1 hδ1 hβ hγ0 (one_lt_init_of_stepParamCond ht₀ hB)
  have hE0_nonneg : 0 ≤ energySeq f g m t₀ ω δ β γ x₀ y₀ s₀ xStar 0 :=
    energySeq_nonneg g m t₀ ω δ hβ.le hγ0.le x₀ y₀ hmin
      (adaAgmS_pos hL hf hsmooth hm0 hm1.le hω1 hδ1 hβ hγ0 ht₀ hB hs₀ x₀ y₀ 0).le
  set C : ℝ := energySeq f g m t₀ ω δ β γ x₀ y₀ s₀ xStar 0 * L / (γ * kappaQ t₀ ω δ β γ)
  have hupper : ∀ k : ℕ,
      f (adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ k) ≤ f xStar + C / tSeq m t₀ k ^ 2 := by
    intro k
    have htk_pos : 0 < tSeq m t₀ k :=
      lt_of_lt_of_le zero_lt_one (ht₀.trans (tSeq_ge_init hm0.le (zero_le_one.trans ht₀) k))
    have hsk_ge : kappaQ t₀ ω δ β γ / L ≤ adaAgmS f g m t₀ ω δ β γ x₀ y₀ s₀ k :=
      adaAgmS_ge_div hL hf hsmooth hm0 hm1.le hω1 hδ1 hβ hγ0 ht₀ hB hs₀ x₀ y₀ k
    have hsk_pos : 0 < adaAgmS f g m t₀ ω δ β γ x₀ y₀ s₀ k :=
      lt_of_lt_of_le (div_pos hq_pos hL) hsk_ge
    have hsub := sub_le_energySeq_div g hm0.le ht₀ ω δ hβ.le hγ0 x₀ y₀ (xStar := xStar) hsk_pos
    have hEk := energySeq_le_zero le_rfl hsc0 hsmooth hhyp' x₀ y₀ hmin k
    have hden_low : γ * tSeq m t₀ k ^ 2 * (kappaQ t₀ ω δ β γ / L) ≤
        γ * tSeq m t₀ k ^ 2 * adaAgmS f g m t₀ ω δ β γ x₀ y₀ s₀ k :=
      mul_le_mul_of_nonneg_left hsk_ge (by positivity)
    have hden_pos : 0 < γ * tSeq m t₀ k ^ 2 * (kappaQ t₀ ω δ β γ / L) := by positivity
    have hEk_nonneg : 0 ≤ energySeq f g m t₀ ω δ β γ x₀ y₀ s₀ xStar k :=
      energySeq_nonneg g m t₀ ω δ hβ.le hγ0.le x₀ y₀ hmin hsk_pos.le
    have h1 : energySeq f g m t₀ ω δ β γ x₀ y₀ s₀ xStar k /
        (γ * tSeq m t₀ k ^ 2 * adaAgmS f g m t₀ ω δ β γ x₀ y₀ s₀ k) ≤ C / tSeq m t₀ k ^ 2 := by
      calc energySeq f g m t₀ ω δ β γ x₀ y₀ s₀ xStar k /
            (γ * tSeq m t₀ k ^ 2 * adaAgmS f g m t₀ ω δ β γ x₀ y₀ s₀ k)
          ≤ energySeq f g m t₀ ω δ β γ x₀ y₀ s₀ xStar k /
              (γ * tSeq m t₀ k ^ 2 * (kappaQ t₀ ω δ β γ / L)) :=
            div_le_div_of_nonneg_left hEk_nonneg hden_pos hden_low
        _ ≤ energySeq f g m t₀ ω δ β γ x₀ y₀ s₀ xStar 0 /
              (γ * tSeq m t₀ k ^ 2 * (kappaQ t₀ ω δ β γ / L)) :=
            div_le_div_of_nonneg_right hEk hden_pos.le
        _ = C / tSeq m t₀ k ^ 2 := by
            dsimp only [C]
            field_simp [hγ0.ne', hq_pos.ne', hL.ne', htk_pos.ne']
    linarith
  have ht_sq : Tendsto (fun k ↦ tSeq m t₀ k ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp (tendsto_tSeq_atTop hm0 (zero_le_one.trans ht₀))
  have hrhs : Tendsto (fun k ↦ f xStar + C / tSeq m t₀ k ^ 2) atTop (𝓝 (f xStar)) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop ht_sq)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
    (fun k ↦ hmin (mem_univ _)) hupper

/-- **Theorem 4.1 (`main.tex:504-510`, weak cluster optimality):** every weak cluster point
of `(x_k)` in `WeakSpace ℝ H` is a global minimizer of `f`. -/
theorem isMinOn_of_weakClusterPt {L : ℝ} {f : H → ℝ} {g : H → H}
    (hf : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    {m t₀ ω δ β γ s₀ : ℝ} (hhyp : AdaAgmParamHypothesis L m t₀ ω δ β γ s₀)
    {x₀ y₀ xStar zStar : H} (hmin : IsMinOn f univ xStar)
    (hcl : MapClusterPt (toWeakSpace ℝ H zStar) atTop
      (fun k ↦ toWeakSpace ℝ H (adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ k))) :
    IsMinOn f univ zStar := by
  intro w _
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hlsc_weak :
      LowerSemicontinuous fun u : WeakSpace ℝ H ↦ f ((toWeakSpace ℝ H).symm u) :=
    hf.quasiconvexOn.lowerSemicontinuous_comp_toWeakSpace_symm
      hsmooth.continuous.lowerSemicontinuous
  have hclosed : IsClosed {u : WeakSpace ℝ H | f ((toWeakSpace ℝ H).symm u) ≤ f xStar + ε} :=
    lowerSemicontinuous_iff_isClosed_preimage.mp hlsc_weak (f xStar + ε)
  have hev : ∀ᶠ k : ℕ in atTop,
      toWeakSpace ℝ H (adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ k) ∈
        {u : WeakSpace ℝ H | f ((toWeakSpace ℝ H).symm u) ≤ f xStar + ε} := by
    have ht := (tendsto_order.mp (tendsto_f_adaAgmX hf hsmooth hhyp x₀ y₀ hmin)).2
      (f xStar + ε) (by linarith)
    filter_upwards [ht] with k hk
    simpa only [mem_ofPred_eq, LinearEquiv.symm_apply_apply] using hk.le
  have hmem : toWeakSpace ℝ H zStar ∈
      {u : WeakSpace ℝ H | f ((toWeakSpace ℝ H).symm u) ≤ f xStar + ε} :=
    hclosed.mem_of_mapClusterPt hcl hev
  simp only [mem_ofPred_eq, LinearEquiv.symm_apply_apply] at hmem
  have hxw : f xStar ≤ f w := hmin (mem_univ w)
  linarith

/-! ### Concrete convex parameter specializations
(Corollary 4.2, `main.tex:548-553`; Corollary 4.3, `main.tex:558-562`) -/

/-- Parameter specialization `(γ, β, t₀) = (1/2, 1, 2)` with `ω = δ = 0` gives `q = 1 / 4`. -/
theorem kappaQ_cvx_case_one : kappaQ 2 0 0 1 (1 / 2) = 1 / 4 := by
  rw [kappaQ_def]; norm_num

/-- Parameter specialization `(γ, β, t₀) = (1/2, 1, 2)` satisfies `StepParamCond`. -/
theorem stepParamCond_cvx_case_one : StepParamCond 2 1 (1 / 2) := by
  rw [stepParamCond_iff]; norm_num

/-- **Corollary 4.2 (`main.tex:548-553`):** for `γ = 1/2`, `β = 1`, `t₀ = 2`, `ω = δ = 0`,
`m ∈ (0, 1)`, `s₀ ≥ 1 / (4 * L)`, and `x₀ = y₀`, we have `s_k ≥ 1 / (4 * L)` and
`f(x_k) - f(x^*) ≤ 4 * D_1 * L / t_k^2`. -/
theorem convex_rate_case_one {L : ℝ} {f : H → ℝ} {g : H → H} (hL : 0 < L)
    (hf : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    {m s₀ : ℝ} (hm0 : 0 < m) (hm1 : m < 1) (hs₀ : 1 / (4 * L) ≤ s₀)
    {x₀ y₀ xStar : H} (hxy : x₀ = y₀) (hmin : IsMinOn f univ xStar) (k : ℕ) :
    1 / (4 * L) ≤ adaAgmS f g m 2 0 0 1 (1 / 2) x₀ y₀ s₀ k ∧
      f (adaAgmX f g m 2 0 0 1 (1 / 2) x₀ y₀ s₀ k) - f xStar ≤
        4 * (‖x₀ - xStar‖ ^ 2 + s₀ * (2 * s₀ - 1 / L) * ‖g x₀‖ ^ 2 +
          2 * s₀ * (f x₀ - f xStar)) * L / tSeq m 2 k ^ 2 := by
  have hq : kappaQ 2 0 0 1 (1 / 2) / L = 1 / (4 * L) := by
    rw [kappaQ_cvx_case_one]; ring
  have hhyp : AdaAgmParamHypothesis L m 2 0 0 1 (1 / 2) s₀ := by
    rw [adaAgmParamHypothesis_iff]
    refine ⟨hL, hm0, hm1, le_rfl, zero_lt_one, le_rfl, zero_lt_one, zero_lt_one, by norm_num,
      by norm_num, by norm_num, ?_, stepParamCond_cvx_case_one⟩
    rw [hq]; exact hs₀
  refine ⟨?_, ?_⟩
  · have h := adaAgmS_ge_div hL hf hsmooth hm0 hm1.le zero_lt_one zero_lt_one zero_lt_one
      (by norm_num) (by norm_num) stepParamCond_cvx_case_one
      (s₀ := s₀) (by rw [hq]; exact hs₀) x₀ y₀ k
    rwa [hq] at h
  · have hrate := convex_func_value_rate hf hsmooth hhyp hxy hmin k
    have hD : convexConstD L 2 0 0 1 (1 / 2) s₀ f g x₀ xStar =
        4 * (‖x₀ - xStar‖ ^ 2 + s₀ * (2 * s₀ - 1 / L) * ‖g x₀‖ ^ 2 +
          2 * s₀ * (f x₀ - f xStar)) := by
      rw [convexConstD_def, kappaQ_cvx_case_one]
      field_simp [hL.ne']
      ring
    rwa [hD] at hrate

/-- Parameter specialization `(γ, β, t₀) = (1, 1/3, 3)` with `ω = δ = 0` gives `q = 1 / 5`. -/
theorem kappaQ_cvx_case_two : kappaQ 3 0 0 (1 / 3) 1 = 1 / 5 := by
  rw [kappaQ_def]; norm_num

/-- Parameter specialization `(γ, β, t₀) = (1, 1/3, 3)` satisfies `StepParamCond`. -/
theorem stepParamCond_cvx_case_two : StepParamCond 3 (1 / 3) 1 := by
  rw [stepParamCond_iff]; norm_num

/-- **Corollary 4.3 (`main.tex:558-562`):** for `γ = 1`, `β = 1/3`, `t₀ = 3`, `ω = δ = 0`,
`m ∈ (0, 1)`, `s₀ ≥ 1 / (5 * L)`, and `x₀ = y₀`, we have `s_k ≥ 1 / (5 * L)` and
`f(x_k) - f(x^*) ≤ 5 * D_2 * L / (2 * t_k^2)`. -/
theorem convex_rate_case_two {L : ℝ} {f : H → ℝ} {g : H → H} (hL : 0 < L)
    (hf : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    {m s₀ : ℝ} (hm0 : 0 < m) (hm1 : m < 1) (hs₀ : 1 / (5 * L) ≤ s₀)
    {x₀ y₀ xStar : H} (hxy : x₀ = y₀) (hmin : IsMinOn f univ xStar) (k : ℕ) :
    1 / (5 * L) ≤ adaAgmS f g m 3 0 0 (1 / 3) 1 x₀ y₀ s₀ k ∧
      f (adaAgmX f g m 3 0 0 (1 / 3) 1 x₀ y₀ s₀ k) - f xStar ≤
        5 * (‖x₀ - xStar‖ ^ 2 + 3 * s₀ * (4 * s₀ - 1 / L) * ‖g x₀‖ ^ 2 +
          12 * s₀ * (f x₀ - f xStar)) * L / (2 * tSeq m 3 k ^ 2) := by
  have hq : kappaQ 3 0 0 (1 / 3) 1 / L = 1 / (5 * L) := by
    rw [kappaQ_cvx_case_two]; ring
  have hhyp : AdaAgmParamHypothesis L m 3 0 0 (1 / 3) 1 s₀ := by
    rw [adaAgmParamHypothesis_iff]
    refine ⟨hL, hm0, hm1, le_rfl, zero_lt_one, le_rfl, zero_lt_one, by norm_num, zero_lt_one,
      by norm_num, by norm_num, ?_, stepParamCond_cvx_case_two⟩
    rw [hq]; exact hs₀
  refine ⟨?_, ?_⟩
  · have h := adaAgmS_ge_div hL hf hsmooth hm0 hm1.le zero_lt_one zero_lt_one (by norm_num)
      zero_lt_one (by norm_num) stepParamCond_cvx_case_two
      (s₀ := s₀) (by rw [hq]; exact hs₀) x₀ y₀ k
    rwa [hq] at h
  · have hrate := convex_func_value_rate hf hsmooth hhyp hxy hmin k
    have hD : convexConstD L 3 0 0 (1 / 3) 1 s₀ f g x₀ xStar =
        (5 / 2 : ℝ) * (‖x₀ - xStar‖ ^ 2 + 3 * s₀ * (4 * s₀ - 1 / L) * ‖g x₀‖ ^ 2 +
          12 * s₀ * (f x₀ - f xStar)) := by
      rw [convexConstD_def, kappaQ_cvx_case_two]
      field_simp [hL.ne']
      ring
    rw [hD] at hrate
    calc f (adaAgmX f g m 3 0 0 (1 / 3) 1 x₀ y₀ s₀ k) - f xStar
        ≤ (5 / 2 : ℝ) * (‖x₀ - xStar‖ ^ 2 + 3 * s₀ * (4 * s₀ - 1 / L) * ‖g x₀‖ ^ 2 +
            12 * s₀ * (f x₀ - f xStar)) * L / tSeq m 3 k ^ 2 := hrate
      _ = 5 * (‖x₀ - xStar‖ ^ 2 + 3 * s₀ * (4 * s₀ - 1 / L) * ‖g x₀‖ ^ 2 +
            12 * s₀ * (f x₀ - f xStar)) * L / (2 * tSeq m 3 k ^ 2) := by ring

end FunctionValues

/-! ### Boundedness of iterates (Lemma 4.4, `main.tex:587-590`) and weak convergence -/

section IterateConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Auxiliary sequence `z_k = t_k • (x_k - y_k) + y_k` (`z_{k+1} = \phi_k(x^*) + x^*`). -/
def zSeq (f : H → ℝ) (g : H → H) (m t₀ ω δ β γ : ℝ) (x₀ y₀ : H) (s₀ : ℝ) (k : ℕ) : H :=
  tSeq m t₀ k • (adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ k - adaAgmY f g m t₀ ω δ β γ x₀ y₀ s₀ k) +
    adaAgmY f g m t₀ ω δ β γ x₀ y₀ s₀ k

/-- Defining formula for `zSeq`. -/
theorem zSeq_def (f : H → ℝ) (g : H → H) (m t₀ ω δ β γ : ℝ) (x₀ y₀ : H) (s₀ : ℝ) (k : ℕ) :
    zSeq f g m t₀ ω δ β γ x₀ y₀ s₀ k =
      tSeq m t₀ k • (adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ k - adaAgmY f g m t₀ ω δ β γ x₀ y₀ s₀ k) +
        adaAgmY f g m t₀ ω δ β γ x₀ y₀ s₀ k := by rfl

/-- Relation `z_{k+1} = \phi_k(x^*) + x^*`. -/
theorem zSeq_succ_eq_phiSeq_add (f : H → ℝ) (g : H → H) (m t₀ ω δ β γ : ℝ) (x₀ y₀ : H) (s₀ : ℝ)
    (xStar : H) (k : ℕ) :
    zSeq f g m t₀ ω δ β γ x₀ y₀ s₀ (k + 1) =
      phiSeq f g m t₀ ω δ β γ x₀ y₀ s₀ xStar k + xStar := by
  rw [zSeq_def, phiSeq_def]
  abel

/-- Difference identity Eq. (4.2) (`main.tex:601-603`):
`z_{k+1} - z_k = (γ * t_k) • (y_{k+1} - x_k)`. -/
theorem zSeq_succ_sub (f : H → ℝ) (g : H → H) {m t₀ : ℝ} (hm : 0 ≤ m) (ht₀ : 1 ≤ t₀)
    (ω δ β γ : ℝ) (x₀ y₀ : H) (s₀ : ℝ) (k : ℕ) :
    zSeq f g m t₀ ω δ β γ x₀ y₀ s₀ (k + 1) - zSeq f g m t₀ ω δ β γ x₀ y₀ s₀ k =
      (γ * tSeq m t₀ k) •
        (adaAgmY f g m t₀ ω δ β γ x₀ y₀ s₀ (k + 1) -
          adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ k) := by
  rw [zSeq_def, zSeq_def, adaAgm_inertial_identity f g hm ht₀]
  abel

/-- **Lemma 4.4 (`main.tex:587-590`):** under `AdaAgmParamHypothesis`, the sequences
`(x_k)_{k ≥ 0}` and `(y_k)_{k ≥ 0}` are bounded. -/
theorem adaAgmX_and_Y_isBounded {L : ℝ} {f : H → ℝ} {g : H → H}
    (hf : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    {m t₀ ω δ β γ s₀ : ℝ} (hhyp : AdaAgmParamHypothesis L m t₀ ω δ β γ s₀)
    {x₀ y₀ xStar : H} (hmin : IsMinOn f univ xStar) :
    IsBounded (range (adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀)) ∧
      IsBounded (range (adaAgmY f g m t₀ ω δ β γ x₀ y₀ s₀)) := by
  have hhyp' := hhyp
  rw [adaAgmParamHypothesis_iff] at hhyp
  rcases hhyp with ⟨hL, hm0, hm1, hω0, hω1, hδ0, hδ1, hβ, hγ0, hγ2, ht₀, hs₀, hB⟩
  have hsc0 : StrongConvexOn univ 0 f := strongConvexOn_zero.mpr hf
  have hE0_nonneg : 0 ≤ energySeq f g m t₀ ω δ β γ x₀ y₀ s₀ xStar 0 :=
    energySeq_nonneg g m t₀ ω δ hβ.le hγ0.le x₀ y₀ hmin
      (adaAgmS_pos hL hf hsmooth hm0 hm1.le hω1 hδ1 hβ hγ0 ht₀ hB hs₀ x₀ y₀ 0).le
  set M : ℝ := max (‖zSeq f g m t₀ ω δ β γ x₀ y₀ s₀ 0‖ + 1)
    (‖xStar‖ + Real.sqrt (2 * energySeq f g m t₀ ω δ β γ x₀ y₀ s₀ xStar 0))
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hz_bound : ∀ k : ℕ, ‖zSeq f g m t₀ ω δ β γ x₀ y₀ s₀ k‖ ≤ M := by
    intro k
    cases k with
    | zero => exact (by linarith : ‖zSeq f g m t₀ ω δ β γ x₀ y₀ s₀ 0‖ ≤
        ‖zSeq f g m t₀ ω δ β γ x₀ y₀ s₀ 0‖ + 1).trans (le_max_left _ _)
    | succ n =>
      have hphi_sq : ‖phiSeq f g m t₀ ω δ β γ x₀ y₀ s₀ xStar n‖ ^ 2 ≤
          2 * energySeq f g m t₀ ω δ β γ x₀ y₀ s₀ xStar 0 := by
        have h1 : (1 / 2 : ℝ) * ‖phiSeq f g m t₀ ω δ β γ x₀ y₀ s₀ xStar n‖ ^ 2 ≤
            energySeq f g m t₀ ω δ β γ x₀ y₀ s₀ xStar n := by
          rw [energySeq_def]
          have hsn : 0 ≤ adaAgmS f g m t₀ ω δ β γ x₀ y₀ s₀ n :=
            (adaAgmS_pos hL hf hsmooth hm0 hm1.le hω1 hδ1 hβ hγ0 ht₀ hB hs₀ x₀ y₀ n).le
          have hfmin : 0 ≤ f (adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ n) - f xStar :=
            sub_nonneg.mpr (hmin (mem_univ _))
          have h2 : 0 ≤ (β / 2) * γ ^ 2 * tSeq m t₀ n ^ 2 *
              adaAgmS f g m t₀ ω δ β γ x₀ y₀ s₀ n ^ 2 *
              ‖g (adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ n)‖ ^ 2 := by positivity
          have h3 : 0 ≤ γ * tSeq m t₀ n ^ 2 * adaAgmS f g m t₀ ω δ β γ x₀ y₀ s₀ n *
              (f (adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ n) - f xStar) := by positivity
          linarith
        linarith [energySeq_le_zero le_rfl hsc0 hsmooth hhyp' x₀ y₀ hmin n]
      have hphi_norm : ‖phiSeq f g m t₀ ω δ β γ x₀ y₀ s₀ xStar n‖ ≤
          Real.sqrt (2 * energySeq f g m t₀ ω δ β γ x₀ y₀ s₀ xStar 0) :=
        Real.le_sqrt_of_sq_le hphi_sq
      have hM_right : ‖xStar‖ + Real.sqrt (2 * energySeq f g m t₀ ω δ β γ x₀ y₀ s₀ xStar 0) ≤ M :=
        le_max_right _ _
      rw [zSeq_succ_eq_phiSeq_add f g m t₀ ω δ β γ x₀ y₀ s₀ xStar n]
      exact (norm_add_le _ _).trans
        ((add_le_add_left hphi_norm ‖xStar‖).trans (by linarith))
  set R : ℝ := max ‖y₀‖ ((1 + 2 / γ) * M)
  have hR_nonneg : 0 ≤ R := (norm_nonneg y₀).trans (le_max_left _ _)
  have hx_le_y : ∀ k : ℕ, ‖adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ k‖ ≤
      (1 - 1 / tSeq m t₀ k) * ‖adaAgmY f g m t₀ ω δ β γ x₀ y₀ s₀ k‖ + M / tSeq m t₀ k := by
    intro k
    have htk : 1 ≤ tSeq m t₀ k := ht₀.trans (tSeq_ge_init hm0.le (zero_le_one.trans ht₀) k)
    have htk_pos : 0 < tSeq m t₀ k := zero_lt_one.trans_le htk
    have hcomb : adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ k =
        (1 - 1 / tSeq m t₀ k) • adaAgmY f g m t₀ ω δ β γ x₀ y₀ s₀ k +
          (1 / tSeq m t₀ k) • zSeq f g m t₀ ω δ β γ x₀ y₀ s₀ k := by
      rw [zSeq_def, smul_add, smul_smul, one_div_mul_cancel htk_pos.ne', one_smul, sub_smul,
        one_smul]
      abel
    have h1 : 0 ≤ 1 - 1 / tSeq m t₀ k := sub_nonneg.mpr ((div_le_one htk_pos).mpr htk)
    rw [hcomb]
    calc ‖(1 - 1 / tSeq m t₀ k) • adaAgmY f g m t₀ ω δ β γ x₀ y₀ s₀ k +
            (1 / tSeq m t₀ k) • zSeq f g m t₀ ω δ β γ x₀ y₀ s₀ k‖
        ≤ ‖(1 - 1 / tSeq m t₀ k) • adaAgmY f g m t₀ ω δ β γ x₀ y₀ s₀ k‖ +
            ‖(1 / tSeq m t₀ k) • zSeq f g m t₀ ω δ β γ x₀ y₀ s₀ k‖ := norm_add_le _ _
      _ = (1 - 1 / tSeq m t₀ k) * ‖adaAgmY f g m t₀ ω δ β γ x₀ y₀ s₀ k‖ +
            (1 / tSeq m t₀ k) * ‖zSeq f g m t₀ ω δ β γ x₀ y₀ s₀ k‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg h1,
            Real.norm_of_nonneg (one_div_nonneg.mpr htk_pos.le)]
      _ ≤ (1 - 1 / tSeq m t₀ k) * ‖adaAgmY f g m t₀ ω δ β γ x₀ y₀ s₀ k‖ + M / tSeq m t₀ k := by
          rw [one_div_mul_eq_div]
          exact add_le_add_right (div_le_div_of_nonneg_right (hz_bound k) htk_pos.le) _
  have hy_bound : ∀ k : ℕ, ‖adaAgmY f g m t₀ ω δ β γ x₀ y₀ s₀ k‖ ≤ R := by
    intro k
    induction k with
    | zero => rw [adaAgmY_zero]; exact le_max_left _ _
    | succ n ih =>
      have htn : 1 ≤ tSeq m t₀ n := ht₀.trans (tSeq_ge_init hm0.le (zero_le_one.trans ht₀) n)
      have htn_pos : 0 < tSeq m t₀ n := zero_lt_one.trans_le htn
      have hdiff_z : ‖zSeq f g m t₀ ω δ β γ x₀ y₀ s₀ (n + 1) -
          zSeq f g m t₀ ω δ β γ x₀ y₀ s₀ n‖ ≤ 2 * M :=
        (norm_sub_le _ _).trans (by linarith [hz_bound (n + 1), hz_bound n])
      rw [zSeq_succ_sub f g hm0.le ht₀, norm_smul,
        Real.norm_of_nonneg (mul_nonneg hγ0.le htn_pos.le)] at hdiff_z
      have hy_step : ‖adaAgmY f g m t₀ ω δ β γ x₀ y₀ s₀ (n + 1)‖ ≤
          ‖adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ n‖ + 2 * M / (γ * tSeq m t₀ n) := by
        have htri : ‖adaAgmY f g m t₀ ω δ β γ x₀ y₀ s₀ (n + 1)‖ ≤
            ‖adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ n‖ +
              ‖adaAgmY f g m t₀ ω δ β γ x₀ y₀ s₀ (n + 1) -
                adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ n‖ := by
          have : adaAgmY f g m t₀ ω δ β γ x₀ y₀ s₀ (n + 1) =
              adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ n +
                (adaAgmY f g m t₀ ω δ β γ x₀ y₀ s₀ (n + 1) -
                  adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ n) := by abel
          conv_lhs => rw [this]
          exact norm_add_le _ _
        have hdiv : ‖adaAgmY f g m t₀ ω δ β γ x₀ y₀ s₀ (n + 1) -
            adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ n‖ ≤ 2 * M / (γ * tSeq m t₀ n) := by
          rw [le_div_iff₀ (by positivity)]
          linarith
        linarith
      have h1 : 0 ≤ 1 - 1 / tSeq m t₀ n := sub_nonneg.mpr ((div_le_one htn_pos).mpr htn)
      have hconvex : (1 - 1 / tSeq m t₀ n) * ‖adaAgmY f g m t₀ ω δ β γ x₀ y₀ s₀ n‖ +
          (1 / tSeq m t₀ n) * ((1 + 2 / γ) * M) ≤ R := by
        have hR2 : (1 + 2 / γ) * M ≤ R := le_max_right _ _
        calc (1 - 1 / tSeq m t₀ n) * ‖adaAgmY f g m t₀ ω δ β γ x₀ y₀ s₀ n‖ +
              (1 / tSeq m t₀ n) * ((1 + 2 / γ) * M)
            ≤ (1 - 1 / tSeq m t₀ n) * R + (1 / tSeq m t₀ n) * R :=
              add_le_add (mul_le_mul_of_nonneg_left ih h1)
                (mul_le_mul_of_nonneg_left hR2 (one_div_nonneg.mpr htn_pos.le))
          _ = R := by ring
      have hid : M / tSeq m t₀ n + 2 * M / (γ * tSeq m t₀ n) =
          (1 / tSeq m t₀ n) * ((1 + 2 / γ) * M) := by
        field_simp [hγ0.ne', htn_pos.ne']
      linarith [hx_le_y n]
  have hx_bound : ∀ k : ℕ, ‖adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ k‖ ≤ R := by
    intro k
    have htk : 1 ≤ tSeq m t₀ k := ht₀.trans (tSeq_ge_init hm0.le (zero_le_one.trans ht₀) k)
    have htk_pos : 0 < tSeq m t₀ k := zero_lt_one.trans_le htk
    have h1 : 0 ≤ 1 - 1 / tSeq m t₀ k := sub_nonneg.mpr ((div_le_one htk_pos).mpr htk)
    have hM_le_R : M ≤ R := by
      have h1 : M ≤ (1 + 2 / γ) * M := by nlinarith [div_pos two_pos hγ0]
      exact h1.trans (le_max_right _ _)
    calc ‖adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ k‖
        ≤ (1 - 1 / tSeq m t₀ k) * ‖adaAgmY f g m t₀ ω δ β γ x₀ y₀ s₀ k‖ + M / tSeq m t₀ k :=
          hx_le_y k
      _ ≤ (1 - 1 / tSeq m t₀ k) * R + (1 / tSeq m t₀ k) * R := by
          rw [one_div_mul_eq_div]
          exact add_le_add (mul_le_mul_of_nonneg_left (hy_bound k) h1)
            (div_le_div_of_nonneg_right hM_le_R htk_pos.le)
      _ = R := by ring
  refine ⟨isBounded_iff_forall_norm_le.mpr ⟨R, ?_⟩, isBounded_iff_forall_norm_le.mpr ⟨R, ?_⟩⟩
  · rintro _ ⟨k, rfl⟩; exact hx_bound k
  · rintro _ ⟨k, rfl⟩; exact hy_bound k

private lemma tendsto_prod_one_sub_zero {α : ℕ → ℝ} (hα0 : ∀ k, 0 ≤ α k) (hα1 : ∀ k, α k < 1)
    (hdiv : ¬Summable α) (K : ℕ) :
    Tendsto (fun N : ℕ ↦ ∏ j ∈ Finset.Ico K N, (1 - α j)) atTop (𝓝 0) := by
  have hsum_top : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.Ico K N, α j) atTop atTop := by
    have h0 : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, α j) atTop atTop :=
      not_summable_iff_tendsto_nat_atTop_of_nonneg hα0 |>.mp hdiv
    have hsplit : ∀ N ≥ K, ∑ j ∈ Finset.range N, α j =
        ∑ j ∈ Finset.range K, α j + ∑ j ∈ Finset.Ico K N, α j :=
      fun N hKN ↦ (Finset.sum_range_add_sum_Ico α hKN).symm
    refine tendsto_atTop_atTop.mpr fun B ↦ ?_
    obtain ⟨N₀, hN₀⟩ := tendsto_atTop_atTop.mp h0 (B + ∑ j ∈ Finset.range K, α j)
    refine ⟨max K N₀, fun N hN ↦ ?_⟩
    have h1 := hN₀ N ((le_max_right K N₀).trans hN)
    rw [hsplit N ((le_max_left K N₀).trans hN)] at h1
    linarith
  have hexp : Tendsto (fun N : ℕ ↦ Real.exp (-(∑ j ∈ Finset.Ico K N, α j))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hsum_top)
  refine squeeze_zero (fun N ↦ Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (hα1 j).le) ?_ hexp
  intro N
  have h1 : ∏ j ∈ Finset.Ico K N, (1 - α j) ≤ ∏ j ∈ Finset.Ico K N, Real.exp (-α j) := by
    induction Finset.Ico K N using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (by linarith [Real.add_one_le_exp (-α a)]) ih
        (Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (hα1 j).le)
        (Real.exp_nonneg _)
  rwa [← Real.exp_sum, Finset.sum_neg_distrib] at h1

/-- **Lemma 4.5 (`main.tex:624-629`):** if `ζ_k > 0`, `∑_{k=0}^∞ 1 / ζ_k = ∞`, and
`lim_{k → ∞} (u_{k+1} + ζ_k * (u_{k+1} - u_k)) = b`, then `lim_{k → ∞} u_k = b`. -/
theorem tendsto_of_weighted_diff_tendsto {u ζ : ℕ → ℝ} {b : ℝ} (hζ : ∀ k, 0 < ζ k)
    (hdiv : ¬Summable (fun k ↦ 1 / ζ k))
    (hlim : Tendsto (fun k ↦ u (k + 1) + ζ k * (u (k + 1) - u k)) atTop (𝓝 b)) :
    Tendsto u atTop (𝓝 b) := by
  let α : ℕ → ℝ := fun k ↦ 1 / (1 + ζ k)
  have hα0 : ∀ k, 0 < α k := fun k ↦ one_div_pos.mpr (by linarith [hζ k])
  have hα1 : ∀ k, α k < 1 := fun k ↦ (div_lt_one (by linarith [hζ k])).mpr (by linarith [hζ k])
  have hα_div : ¬Summable α := by
    intro hsum
    have hsum2 : Summable (fun k ↦ 2 * α k) := hsum.mul_left 2
    have hα_half : ∀ᶠ k : ℕ in atTop, α k < 1 / 2 :=
      (tendsto_order.mp hsum.tendsto_atTop_zero).2 (1 / 2) (by norm_num)
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hα_half
    have hfin : Summable (fun k : ℕ ↦ if k < N₀ then 1 / ζ k else 0) :=
      summable_of_ne_finset_zero (s := Finset.range N₀) fun k hk ↦ by
        simp only [Finset.mem_range, not_lt] at hk
        simp [hk]
    refine hdiv (Summable.of_nonneg_of_le (fun k ↦ one_div_nonneg.mpr (hζ k).le) (fun k ↦ ?_)
      (hsum2.add hfin))
    by_cases hkN : k < N₀
    · simp only [hkN, ↓reduceIte]
      exact le_add_of_nonneg_of_le (mul_nonneg two_pos.le (hα0 k).le) le_rfl
    · have hgt1 : 1 < ζ k := by
        have hk_half := hN₀ k (not_lt.mp hkN)
        dsimp only [α] at hk_half
        rw [div_lt_div_iff₀ (by linarith [hζ k]) two_pos] at hk_half
        linarith
      have hden : 1 + ζ k ≤ 2 * ζ k := by linarith
      have hq : 1 / (2 * ζ k) ≤ 1 / (1 + ζ k) :=
        one_div_le_one_div_of_le (by linarith [hζ k]) hden
      have hmul : 1 / ζ k ≤ 2 * α k := by
        dsimp only [α]
        have : 2 * (1 / (2 * ζ k)) = 1 / ζ k := by field_simp [(hζ k).ne']
        linarith
      exact le_add_of_le_of_nonneg hmul (by split_ifs; positivity)
  rw [Metric.tendsto_atTop] at hlim ⊢
  intro ε hε
  obtain ⟨K, hK⟩ := hlim (ε / 2) (half_pos hε)
  let e : ℕ → ℝ := fun k ↦ max 0 (|u k - b| - ε / 2)
  have he_step : ∀ k ≥ K, e (k + 1) ≤ (1 - α k) * e k := by
    intro k hk
    have hv : |(u (k + 1) + ζ k * (u (k + 1) - u k)) - b| < ε / 2 := by
      simpa [Real.dist_eq] using hK k hk
    have hzk : 0 < ζ k := hζ k
    have h1zk : 1 + ζ k ≠ 0 := by linarith
    have hid : u (k + 1) - b =
        (1 - α k) * (u k - b) + α k * ((u (k + 1) + ζ k * (u (k + 1) - u k)) - b) := by
      dsimp only [α]
      field_simp [h1zk]
      ring
    have habs : |u (k + 1) - b| ≤ (1 - α k) * |u k - b| + α k * (ε / 2) := by
      calc |u (k + 1) - b|
          ≤ |(1 - α k) * (u k - b)| + |α k * ((u (k + 1) + ζ k * (u (k + 1) - u k)) - b)| := by
            rw [hid]; exact abs_add_le _ _
        _ = (1 - α k) * |u k - b| + α k * |(u (k + 1) + ζ k * (u (k + 1) - u k)) - b| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr (hα1 k).le),
              abs_of_pos (hα0 k)]
        _ ≤ (1 - α k) * |u k - b| + α k * (ε / 2) :=
            add_le_add_right (mul_le_mul_of_nonneg_left hv.le (hα0 k).le) _
    dsimp only [e]
    refine max_le (mul_nonneg (sub_nonneg.mpr (hα1 k).le) (le_max_left _ _)) ?_
    have h2 : |u (k + 1) - b| - ε / 2 ≤ (1 - α k) * (|u k - b| - ε / 2) := by linarith
    exact h2.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (sub_nonneg.mpr (hα1 k).le))
  have he_prod : ∀ N ≥ K, e N ≤ (∏ j ∈ Finset.Ico K N, (1 - α j)) * e K := by
    intro N hKN
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hKN
    induction d with
    | zero => simp
    | succ n ih =>
      rw [← add_assoc, Finset.prod_Ico_succ_top (Nat.le_add_right K n)]
      calc e (K + n + 1)
          ≤ (1 - α (K + n)) * e (K + n) := he_step (K + n) (Nat.le_add_right K n)
        _ ≤ (1 - α (K + n)) * ((∏ j ∈ Finset.Ico K (K + n), (1 - α j)) * e K) :=
            mul_le_mul_of_nonneg_left (ih (Nat.le_add_right K n)) (sub_nonneg.mpr (hα1 _).le)
        _ = ((∏ j ∈ Finset.Ico K (K + n), (1 - α j)) * (1 - α (K + n))) * e K := by ring
  by_cases heK : e K = 0
  · refine ⟨K, fun N hKN ↦ ?_⟩
    have h1 : e N ≤ 0 := by simpa [heK] using he_prod N hKN
    have h2 : |u N - b| - ε / 2 ≤ 0 := (le_max_right _ _).trans h1
    rw [Real.dist_eq]
    linarith
  · have heK_pos : 0 < e K := lt_of_le_of_ne (le_max_left _ _) (Ne.symm heK)
    have hprod_tendsto : Tendsto (fun N : ℕ ↦ (∏ j ∈ Finset.Ico K N, (1 - α j)) * e K)
        atTop (𝓝 0) := by
      simpa using (tendsto_prod_one_sub_zero (fun k ↦ (hα0 k).le) hα1 hα_div K).mul_const (e K)
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hprod_tendsto (ε / 2) (half_pos hε)
    refine ⟨max K N₁, fun N hN ↦ ?_⟩
    have hKN : K ≤ N := (le_max_left K N₁).trans hN
    have hN1N : N₁ ≤ N := (le_max_right K N₁).trans hN
    have hp_lt : (∏ j ∈ Finset.Ico K N, (1 - α j)) * e K < ε / 2 := by
      have hdist := hN₁ N hN1N
      rw [Real.dist_eq, sub_zero, abs_of_nonneg
        (mul_nonneg (Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (hα1 j).le) heK_pos.le)] at hdist
      exact hdist
    have h2 : |u N - b| - ε / 2 ≤ e N := le_max_right _ _
    rw [Real.dist_eq]
    linarith [he_prod N hKN]

/-- **Main Convex Convergence Theorem (`main.tex:634-636`):** on a real Hilbert space `H`, if
`f : H → ℝ` is convex and `L`-smooth with a nonempty set of global minimizers, and
`AdaAgmParamHypothesis L m t₀ ω δ β γ s₀` holds, then there exists a global minimizer
`xInf : H` such that both `(x_k)_{k ≥ 0}` and `(y_k)_{k ≥ 0}` converge weakly in
`WeakSpace ℝ H` to `toWeakSpace ℝ H xInf` as `k → ∞`. -/
theorem exists_isMinOn_tendsto_weakSpace [CompleteSpace H] {L : ℝ} {f : H → ℝ} {g : H → H}
    (hf : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    {m t₀ ω δ β γ s₀ : ℝ} (hhyp : AdaAgmParamHypothesis L m t₀ ω δ β γ s₀)
    (x₀ y₀ : H) (hex : ∃ xStar : H, IsMinOn f univ xStar) :
    ∃ xInf : H, IsMinOn f univ xInf ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ k))
        atTop (𝓝 (toWeakSpace ℝ H xInf)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (adaAgmY f g m t₀ ω δ β γ x₀ y₀ s₀ k))
        atTop (𝓝 (toWeakSpace ℝ H xInf)) := by
  obtain ⟨xStar, hmin⟩ := hex
  have hhyp' := hhyp
  rw [adaAgmParamHypothesis_iff] at hhyp
  rcases hhyp with ⟨hL, hm0, hm1, hω0, hω1, hδ0, hδ1, hβ, hγ0, hγ2, ht₀, hs₀, hB⟩
  have hsc0 : StrongConvexOn univ 0 f := strongConvexOn_zero.mpr hf
  -- Extract a uniform norm bound `R` so `x k ∈ closedBall 0 R`.
  have hbdd := adaAgmX_and_Y_isBounded (x₀ := x₀) (y₀ := y₀) hf hsmooth hhyp' hmin
  obtain ⟨R, hRx⟩ := isBounded_iff_forall_norm_le.mp hbdd.1
  let K : Set (WeakSpace ℝ H) := toWeakSpace ℝ H '' closedBall (0 : H) R
  have hK_comp : IsCompact K :=
    TauCeti.isCompact_toWeakSpace_closedBall
      (TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace (𝕜 := ℝ) (E := H)) 0 R
  have hmem_K : ∀ k : ℕ, toWeakSpace ℝ H (adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ k) ∈ K := fun k ↦
    mem_image_of_mem _ (by
      simpa only [mem_closedBall, dist_zero_right] using hRx _ ⟨k, rfl⟩)
  -- Since `K` is compact and `atTop` is `NeBot`, extract at least one weak cluster point `zStar`.
  obtain ⟨w₀, hw₀_mem, hw₀_cl⟩ := hK_comp.exists_mapClusterPt (f := atTop)
    (u := fun k ↦ toWeakSpace ℝ H (adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ k))
    (tendsto_principal.mpr (Eventually.of_forall hmem_K))
  rcases hw₀_mem with ⟨zStar, hzStar_ball, rfl⟩
  have hzStar_min : IsMinOn f univ zStar := isMinOn_of_weakClusterPt hf hsmooth hhyp' hmin hw₀_cl
  -- Uniqueness of weak cluster points of `(x_k)` in `K`:
  -- any weak cluster point `zTilde` equals `zStar`.
  have huniq : ∀ w ∈ K,
      MapClusterPt w atTop (fun k ↦ toWeakSpace ℝ H (adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ k)) →
        w = toWeakSpace ℝ H zStar := by
    rintro _ ⟨zTilde, _, rfl⟩ hcl2
    have hzTilde_min : IsMinOn f univ zTilde :=
      isMinOn_of_weakClusterPt hf hsmooth hhyp' hmin hcl2
    let x := adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀
    let y := adaAgmY f g m t₀ ω δ β γ x₀ y₀ s₀
    let z := zSeq f g m t₀ ω δ β γ x₀ y₀ s₀
    let U : ℕ → ℝ := fun k ↦
      energySeq f g m t₀ ω δ β γ x₀ y₀ s₀ zStar k -
        energySeq f g m t₀ ω δ β γ x₀ y₀ s₀ zTilde k
    obtain ⟨E1, hE1⟩ := tendsto_energySeq le_rfl hsc0 hsmooth hhyp' x₀ y₀ hzStar_min
    obtain ⟨E2, hE2⟩ := tendsto_energySeq le_rfl hsc0 hsmooth hhyp' x₀ y₀ hzTilde_min
    have hU_lim : Tendsto U atTop (𝓝 (E1 - E2)) := hE1.sub hE2
    have hfz_eq : f zStar = f zTilde :=
      le_antisymm (hzStar_min (mem_univ zTilde)) (hzTilde_min (mem_univ zStar))
    have hU_inner : ∀ k : ℕ, U k =
        -⟪tSeq m t₀ (k + 1) • x (k + 1) - (tSeq m t₀ (k + 1) - 1) • y (k + 1),
          zStar - zTilde⟫_ℝ + (1 / 2 : ℝ) * ‖zStar‖ ^ 2 - (1 / 2 : ℝ) * ‖zTilde‖ ^ 2 := by
      intro k
      have hzk1_1 : z (k + 1) - zStar = phiSeq f g m t₀ ω δ β γ x₀ y₀ s₀ zStar k := by
        dsimp only [z]
        rw [zSeq_succ_eq_phiSeq_add]; abel
      have hzk1_2 : z (k + 1) - zTilde = phiSeq f g m t₀ ω δ β γ x₀ y₀ s₀ zTilde k := by
        dsimp only [z]
        rw [zSeq_succ_eq_phiSeq_add]; abel
      have hzk1_comb : z (k + 1) =
          tSeq m t₀ (k + 1) • x (k + 1) - (tSeq m t₀ (k + 1) - 1) • y (k + 1) := by
        dsimp only [z, x, y]
        rw [zSeq_def, sub_smul, one_smul]
        module
      have hsq_diff : (1 / 2 : ℝ) * ‖z (k + 1) - zStar‖ ^ 2 -
          (1 / 2 : ℝ) * ‖z (k + 1) - zTilde‖ ^ 2 =
          -⟪z (k + 1), zStar - zTilde⟫_ℝ +
            (1 / 2 : ℝ) * ‖zStar‖ ^ 2 - (1 / 2 : ℝ) * ‖zTilde‖ ^ 2 := by
        rw [norm_sub_sq_real, norm_sub_sq_real, inner_sub_right]
        ring
      dsimp only [U]
      rw [energySeq_def, energySeq_def, ← hzk1_1, ← hzk1_2, hfz_eq]
      linarith [hsq_diff, congrArg (fun v ↦ ⟪v, zStar - zTilde⟫_ℝ) hzk1_comb]
    let u : ℕ → ℝ := fun k ↦ -2 * ⟪x (k + 1), zStar - zTilde⟫_ℝ + ‖zStar‖ ^ 2 - ‖zTilde‖ ^ 2
    let ζ : ℕ → ℝ := fun k ↦ tSeq m t₀ (k + 2) - 1
    have hζ_pos : ∀ k : ℕ, 0 < ζ k := fun k ↦ by
      dsimp only [ζ]
      linarith [ht₀, tSeq_ge_init hm0.le (zero_le_one.trans ht₀) (k + 1),
        tSeq_lt_succ hm0 (zero_le_one.trans ht₀) (k + 1)]
    have hζ_div : ¬Summable (fun k ↦ 1 / ζ k) := by
      intro hsum
      have hcomp : Summable (fun k : ℕ ↦ (1 / m) * (1 / ((k : ℝ) + 2 + t₀ / m))) := by
        refine Summable.of_nonneg_of_le (fun k ↦ by
          have : 0 < (k : ℝ) + 2 + t₀ / m := by positivity
          exact mul_nonneg (one_div_nonneg.mpr hm0.le) (one_div_nonneg.mpr this.le))
          (fun k ↦ ?_) hsum
        have hup : ζ k ≤ m * ((k : ℝ) + 2 + t₀ / m) := by
          dsimp only [ζ]
          have h1 := tSeq_upper_bound hm0.le (zero_le_one.trans ht₀) (k + 2)
          push_cast at h1
          have hid : m * ((k : ℝ) + 2 + t₀ / m) = m * ((k : ℝ) + 2) + t₀ := by
            field_simp [hm0.ne']
          linarith
        have hq : 1 / (m * ((k : ℝ) + 2 + t₀ / m)) ≤ 1 / ζ k :=
          one_div_le_one_div_of_le (hζ_pos k) hup
        have hid : (1 / m) * (1 / ((k : ℝ) + 2 + t₀ / m)) =
            1 / (m * ((k : ℝ) + 2 + t₀ / m)) :=
          one_div_mul_one_div m ((k : ℝ) + 2 + t₀ / m)
        linarith
      let c : ℕ := ⌈t₀ / m⌉₊ + 2
      have hc_ge : t₀ / m ≤ (c : ℝ) :=
        (Nat.le_ceil (t₀ / m)).trans (by exact_mod_cast Nat.le_add_right _ 2)
      have hshift : Summable (fun k : ℕ ↦ 1 / ((k + (2 + c) : ℕ) : ℝ)) := by
        refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) (hcomp.mul_left m)
        have hden_pos : 0 < (k : ℝ) + 2 + t₀ / m := by positivity
        have hden_le : (k : ℝ) + 2 + t₀ / m ≤ ((k + (2 + c) : ℕ) : ℝ) := by
          push_cast; linarith
        calc 1 / ((k + (2 + c) : ℕ) : ℝ)
            ≤ 1 / ((k : ℝ) + 2 + t₀ / m) := one_div_le_one_div_of_le hden_pos hden_le
          _ = m * ((1 / m) * (1 / ((k : ℝ) + 2 + t₀ / m))) := by
              field_simp [hm0.ne']
      exact Real.not_summable_one_div_natCast ((summable_nat_add_iff (2 + c)).mp hshift)
    have hu_rel : ∀ k : ℕ, u (k + 1) + ζ k * (u (k + 1) - u k) =
        2 * U (k + 1) + (2 * ζ k / (γ * tSeq m t₀ (k + 1))) * (U (k + 1) - U k) := by
      intro k
      have htk1_pos : 0 < tSeq m t₀ (k + 1) :=
        zero_lt_one.trans_le (ht₀.trans (tSeq_ge_init hm0.le (zero_le_one.trans ht₀) (k + 1)))
      have hy_eq :
          y (k + 2) = x (k + 1) + (1 / (γ * tSeq m t₀ (k + 1))) • (z (k + 2) - z (k + 1)) := by
        rw [zSeq_succ_sub f g hm0.le ht₀, smul_smul, one_div_mul_cancel (by positivity), one_smul]
        abel
      have hzk_diff_U : -2 * ⟪z (k + 2) - z (k + 1), zStar - zTilde⟫_ℝ = 2 * (U (k + 1) - U k) := by
        have h1 := hU_inner (k + 1)
        simp only [Nat.add_assoc, Nat.reduceAdd] at h1
        have h0 := hU_inner k
        have hc1 :
            z (k + 2) = tSeq m t₀ (k + 2) • x (k + 2) - (tSeq m t₀ (k + 2) - 1) • y (k + 2) := by
          dsimp only [z, x, y]; rw [zSeq_def, sub_smul, one_smul]; module
        have hc0 :
            z (k + 1) = tSeq m t₀ (k + 1) • x (k + 1) - (tSeq m t₀ (k + 1) - 1) • y (k + 1) := by
          dsimp only [z, x, y]; rw [zSeq_def, sub_smul, one_smul]; module
        rw [inner_sub_left, hc1, hc0]
        linarith
      have hU_k1 : 2 * U (k + 1) =
          tSeq m t₀ (k + 2) * u (k + 1) - (tSeq m t₀ (k + 2) - 1) *
            (-2 * ⟪y (k + 2), zStar - zTilde⟫_ℝ + ‖zStar‖ ^ 2 - ‖zTilde‖ ^ 2) := by
        dsimp only [u]
        rw [hU_inner (k + 1), inner_sub_left, inner_smul_left, inner_smul_left,
          RCLike.conj_to_real, RCLike.conj_to_real]
        ring
      have hξ_eq : -2 * ⟪y (k + 2), zStar - zTilde⟫_ℝ + ‖zStar‖ ^ 2 - ‖zTilde‖ ^ 2 =
          u k + (2 / (γ * tSeq m t₀ (k + 1))) * (U (k + 1) - U k) := by
        dsimp only [u]
        rw [hy_eq, inner_add_left, inner_smul_left, RCLike.conj_to_real]
        have hterm :
            -2 * (1 / (γ * tSeq m t₀ (k + 1)) * ⟪z (k + 2) - z (k + 1), zStar - zTilde⟫_ℝ) =
            2 / (γ * tSeq m t₀ (k + 1)) * (U (k + 1) - U k) := by
          calc -2 * (1 / (γ * tSeq m t₀ (k + 1)) * ⟪z (k + 2) - z (k + 1), zStar - zTilde⟫_ℝ)
              = (1 / (γ * tSeq m t₀ (k + 1))) *
                  (-2 * ⟪z (k + 2) - z (k + 1), zStar - zTilde⟫_ℝ) := by ring
            _ = (1 / (γ * tSeq m t₀ (k + 1))) * (2 * (U (k + 1) - U k)) := by rw [hzk_diff_U]
            _ = 2 / (γ * tSeq m t₀ (k + 1)) * (U (k + 1) - U k) := by ring
        linarith
      rw [hU_k1, hξ_eq]
      dsimp only [ζ]
      field_simp [hγ0.ne', htk1_pos.ne']
      ring
    have hrhs_tendsto : Tendsto (fun k ↦ 2 * U (k + 1) +
        (2 * ζ k / (γ * tSeq m t₀ (k + 1))) * (U (k + 1) - U k)) atTop
        (𝓝 (2 * (E1 - E2))) := by
      have hU1 : Tendsto (fun k ↦ U (k + 1)) atTop (𝓝 (E1 - E2)) :=
        hU_lim.comp (tendsto_add_atTop_nat 1)
      have hU_diff0 : Tendsto (fun k ↦ U (k + 1) - U k) atTop (𝓝 0) := by
        simpa using hU1.sub hU_lim
      have hcoeff_bound : ∀ k : ℕ, ‖2 * ζ k / (γ * tSeq m t₀ (k + 1))‖ ≤ 2 / γ := by
        intro k
        have htk1_pos : 0 < tSeq m t₀ (k + 1) :=
          zero_lt_one.trans_le (ht₀.trans (tSeq_ge_init hm0.le (zero_le_one.trans ht₀) (k + 1)))
        have hzeta_le : ζ k ≤ tSeq m t₀ (k + 1) := by
          dsimp only [ζ]
          simpa only [Nat.add_assoc, Nat.reduceAdd] using
            (tSeq_succ_sub_one_lt hm0 hm1.le ht₀ (k + 1)).le
        have hq_nonneg : 0 ≤ 2 * ζ k / (γ * tSeq m t₀ (k + 1)) := by
          have := hζ_pos k; positivity
        rw [Real.norm_of_nonneg hq_nonneg, div_le_div_iff₀ (by positivity) hγ0]
        nlinarith
      have hprod0 : Tendsto (fun k ↦ (2 * ζ k / (γ * tSeq m t₀ (k + 1))) * (U (k + 1) - U k))
          atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hrhs0 : Tendsto (fun k : ℕ ↦ (2 / γ) * ‖U (k + 1) - U k‖) atTop (𝓝 0) := by
          simpa using (tendsto_zero_iff_norm_tendsto_zero.mp hU_diff0).const_mul (2 / γ)
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hrhs0
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hcoeff_bound k) (norm_nonneg _)
      simpa using (hU1.const_mul 2).add hprod0
    have hu_lim : Tendsto u atTop (𝓝 (2 * (E1 - E2))) :=
      tendsto_of_weighted_diff_tendsto hζ_pos hζ_div (hrhs_tendsto.congr fun k ↦ (hu_rel k).symm)
    -- Evaluate the weakly continuous functional
    -- `w ↦ -2 ⟪w, zStar - zTilde⟫ + ‖zStar‖^2 - ‖zTilde‖^2` at `zStar` and `zTilde`.
    let φ : WeakSpace ℝ H → ℝ := fun w ↦
      -2 * WeakBilin.eval (topDualPairing ℝ H).flip (innerSL ℝ (zStar - zTilde)) w +
        ‖zStar‖ ^ 2 - ‖zTilde‖ ^ 2
    have hφ_cont : Continuous φ :=
      ((continuous_const.mul
        (WeakBilin.eval_continuous (topDualPairing ℝ H).flip (innerSL ℝ (zStar - zTilde)))).add
        continuous_const).sub continuous_const
    have hφ_apply : ∀ v : H, φ (toWeakSpace ℝ H v) =
        -2 * ⟪v, zStar - zTilde⟫_ℝ + ‖zStar‖ ^ 2 - ‖zTilde‖ ^ 2 := fun v ↦ by
      dsimp only [φ]
      rw [real_inner_comm]
      rfl
    have hφ_tendsto : Tendsto (fun k ↦ φ (toWeakSpace ℝ H (x (k + 1)))) atTop (𝓝 (2 * (E1 - E2))) :=
      hu_lim.congr fun k ↦ (hφ_apply (x (k + 1))).symm
    have hcl1_shift : MapClusterPt (toWeakSpace ℝ H zStar) atTop
        (fun k ↦ toWeakSpace ℝ H (x (k + 1))) := by
      change ClusterPt (toWeakSpace ℝ H zStar)
        (map ((fun k ↦ toWeakSpace ℝ H (x k)) ∘ (· + 1)) atTop)
      rw [← Filter.map_map, Filter.map_add_atTop_eq_nat]
      exact hw₀_cl
    have hcl2_shift : MapClusterPt (toWeakSpace ℝ H zTilde) atTop
        (fun k ↦ toWeakSpace ℝ H (x (k + 1))) := by
      change ClusterPt (toWeakSpace ℝ H zTilde)
        (map ((fun k ↦ toWeakSpace ℝ H (x k)) ∘ (· + 1)) atTop)
      rw [← Filter.map_map, Filter.map_add_atTop_eq_nat]
      exact hcl2
    have heq1 : φ (toWeakSpace ℝ H zStar) = 2 * (E1 - E2) := by
      have hle : map φ (map (fun k ↦ toWeakSpace ℝ H (x (k + 1))) atTop) ≤ 𝓝 (2 * (E1 - E2)) := by
        rw [Filter.map_map]
        exact hφ_tendsto
      exact eq_of_nhds_neBot ((hcl1_shift.map hφ_cont.continuousAt tendsto_map).mono hle)
    have heq2 : φ (toWeakSpace ℝ H zTilde) = 2 * (E1 - E2) := by
      have hle : map φ (map (fun k ↦ toWeakSpace ℝ H (x (k + 1))) atTop) ≤ 𝓝 (2 * (E1 - E2)) := by
        rw [Filter.map_map]
        exact hφ_tendsto
      exact eq_of_nhds_neBot ((hcl2_shift.map hφ_cont.continuousAt tendsto_map).mono hle)
    rw [hφ_apply] at heq1 heq2
    have hnorm_sq : ‖zStar - zTilde‖ ^ 2 = 0 := by
      have h1 : ⟪zStar - zTilde, zStar - zTilde⟫_ℝ = ‖zStar - zTilde‖ ^ 2 :=
        real_inner_self_eq_norm_sq _
      rw [inner_sub_left] at h1
      linarith
    have hzeq : zTilde = zStar :=
      (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq))).symm
    rw [hzeq]
  have hx_weak : Tendsto (fun k ↦ toWeakSpace ℝ H (adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ k))
      atTop (𝓝 (toWeakSpace ℝ H zStar)) :=
    hK_comp.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall hmem_K) huniq
  -- Deduce weak convergence of `(y_k)` from `y_{k+1} = x_k - s_k • g(x_k)` and `s_k * g(x_k) → 0`.
  have hy_weak : Tendsto (fun k ↦ toWeakSpace ℝ H (adaAgmY f g m t₀ ω δ β γ x₀ y₀ s₀ k))
      atTop (𝓝 (toWeakSpace ℝ H zStar)) := by
    rw [← tendsto_add_atTop_iff_nat 1, TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
    intro φ
    have hx_eval : Tendsto (fun k ↦ φ (adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ k)) atTop (𝓝 (φ zStar)) :=
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hx_weak) φ
    -- Show `s_k • g(x_k) → 0` strongly from `z_{k+1} - z_k = -γ * t_k • (s_k • g(x_k))`.
    have hq_pos : 0 < kappaQ t₀ ω δ β γ :=
      kappaQ_pos hω1 hδ1 hβ hγ0 (one_lt_init_of_stepParamCond ht₀ hB)
    have hE0_nonneg : 0 ≤ energySeq f g m t₀ ω δ β γ x₀ y₀ s₀ zStar 0 :=
      energySeq_nonneg g m t₀ ω δ hβ.le hγ0.le x₀ y₀ hzStar_min
        (adaAgmS_pos hL hf hsmooth hm0 hm1.le hω1 hδ1 hβ hγ0 ht₀ hB hs₀ x₀ y₀ 0).le
    have hsg_zero : Tendsto (fun k ↦ adaAgmS f g m t₀ ω δ β γ x₀ y₀ s₀ k •
        g (adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ k)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      set M : ℝ := max (‖zSeq f g m t₀ ω δ β γ x₀ y₀ s₀ 0‖ + 1)
        (‖zStar‖ + Real.sqrt (2 * energySeq f g m t₀ ω δ β γ x₀ y₀ s₀ zStar 0))
      have hz_bound : ∀ k : ℕ, ‖zSeq f g m t₀ ω δ β γ x₀ y₀ s₀ k‖ ≤ M := by
        intro k
        cases k with
        | zero => exact (by linarith : ‖zSeq f g m t₀ ω δ β γ x₀ y₀ s₀ 0‖ ≤
            ‖zSeq f g m t₀ ω δ β γ x₀ y₀ s₀ 0‖ + 1).trans (le_max_left _ _)
        | succ n =>
          have hphi_sq : ‖phiSeq f g m t₀ ω δ β γ x₀ y₀ s₀ zStar n‖ ^ 2 ≤
              2 * energySeq f g m t₀ ω δ β γ x₀ y₀ s₀ zStar 0 := by
            have h1 : (1 / 2 : ℝ) * ‖phiSeq f g m t₀ ω δ β γ x₀ y₀ s₀ zStar n‖ ^ 2 ≤
                energySeq f g m t₀ ω δ β γ x₀ y₀ s₀ zStar n := by
              rw [energySeq_def]
              have hsn : 0 ≤ adaAgmS f g m t₀ ω δ β γ x₀ y₀ s₀ n :=
                (adaAgmS_pos hL hf hsmooth hm0 hm1.le hω1 hδ1 hβ hγ0 ht₀ hB hs₀ x₀ y₀ n).le
              have hfmin : 0 ≤ f (adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ n) - f zStar :=
                sub_nonneg.mpr (hzStar_min (mem_univ _))
              have h2 : 0 ≤ (β / 2) * γ ^ 2 * tSeq m t₀ n ^ 2 *
                  adaAgmS f g m t₀ ω δ β γ x₀ y₀ s₀ n ^ 2 *
                  ‖g (adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ n)‖ ^ 2 := by positivity
              have h3 : 0 ≤ γ * tSeq m t₀ n ^ 2 * adaAgmS f g m t₀ ω δ β γ x₀ y₀ s₀ n *
                  (f (adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ n) - f zStar) := by positivity
              linarith
            linarith [energySeq_le_zero le_rfl hsc0 hsmooth hhyp' x₀ y₀ hzStar_min n]
          have hphi_norm : ‖phiSeq f g m t₀ ω δ β γ x₀ y₀ s₀ zStar n‖ ≤
              Real.sqrt (2 * energySeq f g m t₀ ω δ β γ x₀ y₀ s₀ zStar 0) :=
            Real.le_sqrt_of_sq_le hphi_sq
          have hM_right :
              ‖zStar‖ + Real.sqrt (2 * energySeq f g m t₀ ω δ β γ x₀ y₀ s₀ zStar 0) ≤ M :=
            le_max_right _ _
          rw [zSeq_succ_eq_phiSeq_add f g m t₀ ω δ β γ x₀ y₀ s₀ zStar n]
          exact (norm_add_le _ _).trans
            ((add_le_add_left hphi_norm ‖zStar‖).trans (by linarith))
      have hrhs : Tendsto (fun k ↦ 2 * M / (γ * tSeq m t₀ k)) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.div_atTop
          ((tendsto_tSeq_atTop hm0 (zero_le_one.trans ht₀)).const_mul_atTop hγ0)
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hrhs
      have htk_pos : 0 < tSeq m t₀ k :=
        zero_lt_one.trans_le (ht₀.trans (tSeq_ge_init hm0.le (zero_le_one.trans ht₀) k))
      have hdiff_z : ‖zSeq f g m t₀ ω δ β γ x₀ y₀ s₀ (k + 1) -
          zSeq f g m t₀ ω δ β γ x₀ y₀ s₀ k‖ ≤ 2 * M :=
        (norm_sub_le _ _).trans (by linarith [hz_bound (k + 1), hz_bound k])
      have hyx : adaAgmY f g m t₀ ω δ β γ x₀ y₀ s₀ (k + 1) -
          adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ k =
          -(adaAgmS f g m t₀ ω δ β γ x₀ y₀ s₀ k • g (adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ k)) := by
        rw [adaAgmY_succ]; abel
      rw [zSeq_succ_sub f g hm0.le ht₀, hyx, norm_smul, norm_neg,
        Real.norm_of_nonneg (mul_nonneg hγ0.le htk_pos.le)] at hdiff_z
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hphi_sg : Tendsto (fun k ↦ φ (adaAgmS f g m t₀ ω δ β γ x₀ y₀ s₀ k •
        g (adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ k))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, map_zero] using (φ.continuous.tendsto 0).comp hsg_zero
    have hcomb : Tendsto (fun k ↦ φ (adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ k) -
        φ (adaAgmS f g m t₀ ω δ β γ x₀ y₀ s₀ k • g (adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ k)))
        atTop (𝓝 (φ zStar)) := by
      simpa using hx_eval.sub hphi_sg
    exact hcomb.congr fun k ↦ by
      rw [adaAgmY_succ, map_sub]
  exact ⟨zStar, hzStar_min, hx_weak, hy_weak⟩

end IterateConvergence

end Papers.arxiv_2512_20478
