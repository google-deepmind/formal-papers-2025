module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingliang Du, Hua Wang, "Homogeneous
   fractional integral operators on weighted Lebesgue, Morrey and Campanato spaces",
   arXiv:2510.00426v1, https://arxiv.org/abs/2510.00426. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_00426.OperatorBounds

import Mathlib.Analysis.SpecificLimits.Basic
import Papers.arxiv_2510_00426.WeightLemmas

/-!
# Boundedness of $T_{\Omega,\alpha}$ from $L^p(\omega^p)$ to $\mathcal{C}^{\gamma,\ell}_\omega$

Main theorem for weighted Lebesgue spaces ($n / \alpha < p < \infty$): under the $L^{s;\beta}$-Dini
smoothness condition $\mathfrak{D}_{s;\beta}$ ($n / (n - \alpha) \le s \le \infty$,
$0 < \beta \le 1$) and the Muckenhoupt--Wheeden condition $\omega^{s'} \in A(p/s', \infty)$, the
modified homogeneous fractional integral operator $\widetilde{T}_{\Omega,\alpha}$ is bounded from
$L^p(\omega^p)$ to the Campanato space $\mathcal{C}^{\gamma,\ell}_\omega$ for
$1 \le \ell < n / (n - \alpha)$, $\gamma = \alpha - n / p < \beta$, and the unmodified operator
$T_{\Omega,\alpha}$ satisfies the same boundedness on boundedly supported inputs in
$L^p(\omega^p)$.

## Main declarations

* `Papers.arxiv_2510_00426.alpha_lt_one_add_div_of_gamma_lt_beta`,
  `Papers.arxiv_2510_00426.gamma_pos_and_eq_of_thm1`: arithmetic and exponent relations for
  Theorem 2.3.
* `Papers.arxiv_2510_00426.local_ball_weighted_estimate_le`,
  `Papers.arxiv_2510_00426.dyadicTailSum_weighted_estimate_le`,
  `Papers.arxiv_2510_00426.dyadicTailSum_lt_top_of_memWeightedLp`: weighted ball and dyadic tail
  bounds under $\omega^{s'} \in A(p / s', \infty)$ and finiteness of `dyadicTailSum`.
* `Papers.arxiv_2510_00426.modifiedHomogFracIntegral_memCampanatoRespectWeight`: Theorem 2.3
  for $\widetilde{T}_{\Omega,\alpha} : L^p(\omega^p) \to \mathcal{C}^{\gamma,\ell}_\omega$.
* `Papers.arxiv_2510_00426.homogFracIntegral_memCampanatoRespectWeight_of_support`: Theorem 2.3
  for the unmodified operator $T_{\Omega,\alpha}$ on boundedly supported $f \in L^p(\omega^p)$.

## Source correspondence

* `Yang2.tex`, Section 2 (`Yang2.tex:233--235`, Theorem 2.3) and Section 4
  (`Yang2.tex:426--619`, Eqs. (4.1), (4.3), (4.4), (4.6), (4.8), and the dyadic estimates for
  $\mathrm{I}$ and $\mathrm{II}$).

## Formalization Notes

* Theorem 2.3 (`Yang2.tex:234`) states boundedness for the unmodified integral
  $T_{\Omega,\alpha} f(x)$ on all of $L^p(\omega^p)$, which diverges everywhere on $\mathbb{R}^n$
  for $f(y) = (1 + |y|)^{-1}$ (see `README.md#formalization-notes` Item 2 and
  `counterexample_thm1_unmodified_everywhere_divergent` in `Examples.lean`). This module proves
  global $L^p(\omega^p) \to \mathcal{C}^{\gamma,\ell}_\omega$ boundedness for the Ding--Lu
  modified operator $\widetilde{T}_{\Omega,\alpha}$ and bounded-support boundedness for
  $T_{\Omega,\alpha}$, omitting the redundant condition $\alpha < 1 + n / p$ (implied by
  $\gamma = \alpha - n / p < \beta \le 1$) and allowing ambient dimension $n \ge 1$.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_2510_00426

/-! ### 1. Arithmetic and Exponent Helpers -/

private lemma nontrivial_euclideanSpace {n : ℕ} (hn : 1 ≤ n) :
    Nontrivial (EuclideanSpace ℝ (Fin n)) :=
  Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)

private lemma inv_toReal_add_inv_conjExponent_toReal {s : ℝ≥0∞} (hs : 1 < s) :
    1 / s.toReal + 1 / s.conjExponent.toReal = 1 := by
  have hc : s.HolderConjugate s.conjExponent := ENNReal.HolderConjugate.conjExponent hs.le
  have hs0 : s ≠ 0 := (zero_lt_one.trans hs).ne'
  have hs'0 : s.conjExponent ≠ 0 := hc.symm.pos.ne'
  have h := congrArg ENNReal.toReal hc.inv_add_inv_eq_one
  rw [ENNReal.toReal_add (ENNReal.inv_ne_top.mpr hs0) (ENNReal.inv_ne_top.mpr hs'0),
    ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_one] at h
  simpa only [one_div] using h

private lemma volume_ball_eq_ofReal_rpow_mul {n : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R) :
    volume (Metric.ball x₀ R) =
      ENNReal.ofReal (R ^ n * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) := by
  rw [Measure.addHaar_ball_of_pos volume x₀ hR, finrank_euclideanSpace_fin,
    ENNReal.ofReal_mul (pow_nonneg hR.le n), measureReal_def,
    ENNReal.ofReal_toReal measure_ball_lt_top.ne]

private lemma tsum_subtype_ge_two_ofReal_pow_le {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    ∑' j : {j : ℕ // 2 ≤ j}, ENNReal.ofReal (c ^ j.1) ≤ ENNReal.ofReal ((1 - c)⁻¹) := by
  have hpow : ∀ j : {j : ℕ // 2 ≤ j}, ENNReal.ofReal (c ^ j.1) = (ENNReal.ofReal c) ^ j.1 :=
    fun j ↦ ENNReal.ofReal_pow hc0 j.1
  simp_rw [hpow]
  refine (tsum_comp_le_tsum_of_injective Subtype.val_injective
    (fun k : ℕ ↦ (ENNReal.ofReal c) ^ k)).trans_eq ?_
  rw [ENNReal.tsum_geometric, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hc0,
    ENNReal.ofReal_inv_of_pos (sub_pos.mpr hc1)]

/-- If $\gamma = \alpha - n / p < \beta \le 1$, then $\alpha < 1 + n / p$. -/
theorem alpha_lt_one_add_div_of_gamma_lt_beta {n : ℕ} {α β γ p : ℝ}
    (hγ : γ = α - (n : ℝ) / p) (hγβ : γ < β) (hβ : β ≤ 1) :
    α < 1 + (n : ℝ) / p := by
  linarith

/-- For $0 < \alpha < n$ and $n / \alpha < p$, the Campanato exponent $\gamma = \alpha - n / p$
is strictly positive and satisfies $n (\alpha / n - 1 / p) = \alpha - n / p$. -/
theorem gamma_pos_and_eq_of_thm1 {n : ℕ} {α p : ℝ}
    (hα0 : 0 < α) (hαn : α < n) (hp : (n : ℝ) / α < p) :
    0 < α - (n : ℝ) / p ∧ (n : ℝ) * (α / (n : ℝ) - 1 / p) = α - (n : ℝ) / p := by
  have hn_pos : (0 : ℝ) < n := hα0.trans hαn
  have hp_pos : 0 < p := (div_pos hn_pos hα0).trans hp
  have hlt : (n : ℝ) / p < α := (div_lt_iff₀ hp_pos).mpr <| by
    simpa only [mul_comm] using (div_lt_iff₀ hα0).mp hp
  refine ⟨sub_pos.mpr hlt, ?_⟩
  field_simp [hn_pos.ne']

/-! ### 2. Weighted Ball and Dyadic Tail Estimates -/

/-- Weighted local $L^1(4B)$ ball estimate under $\omega^{s'} \in A(p / s', \infty)$: cancels
$\mathrm{ess\,sup}_B \omega$ against $\mathrm{ess\,sup}_{4B} \omega$ and matches the volume
exponent $m(B)^{-\gamma / n} m(B)^{\alpha / n - 1} m(4B)^{1 - 1/p} = 4^{n(1 - 1/p)}$. -/
theorem local_ball_weighted_estimate_le {n : ℕ} {α p : ℝ} {s : ℝ≥0∞}
    {ω : EuclideanSpace ℝ (Fin n) → ℝ} (hα0 : 0 < α) (hαn : α < n)
    (hs : ENNReal.ofReal ((n : ℝ) / ((n : ℝ) - α)) ≤ s) (hp : (n : ℝ) / α < p)
    (hω : IsWeight ω)
    (hA : IsMuckenhouptWheedenInfty (p / s.conjExponent.toReal)
      (fun x ↦ ω x ^ s.conjExponent.toReal))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : MemWeightedLp p (fun x ↦ ω x ^ p) f)
    (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    essSup (fun y ↦ ENNReal.ofReal (ω y)) (volume.restrict (Metric.ball x₀ r)) /
        (volume (Metric.ball x₀ r)) ^ ((α - (n : ℝ) / p) / (n : ℝ)) *
      ((volume (Metric.ball x₀ r)) ^ (α / (n : ℝ) - 1) *
        ∫⁻ y in Metric.ball x₀ (4 * r), ‖f y‖ₑ ∂volume) ≤
      ENNReal.ofReal ((4 : ℝ) ^ ((n : ℝ) * (1 - 1 / p))) *
        muckenhouptWheedenInftyConst (p / s.conjExponent.toReal)
          (fun x ↦ ω x ^ s.conjExponent.toReal) ^ (1 / s.conjExponent.toReal) *
        weightedLpSeminorm p (fun x ↦ ω x ^ p) f := by
  have hn : 1 ≤ n := Nat.succ_le_of_lt (Nat.cast_pos.mp (hα0.trans hαn))
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace hn
  have hn_pos : (0 : ℝ) < n := hα0.trans hαn
  obtain ⟨hs'1, hs'nα, hnp⟩ := conjExponent_toReal_le_and_lt hα0 hαn hs hp
  have hs'p : s.conjExponent.toReal < p := hs'nα.trans_lt hnp
  have hs'0 : 0 < s.conjExponent.toReal := zero_lt_one.trans_le hs'1
  have hp1 : 1 < p := ((one_lt_div hα0).mpr hαn).trans hp
  have h1p : 0 ≤ 1 - 1 / p := sub_nonneg.mpr (div_le_self zero_le_one hp1.le)
  let B := Metric.ball x₀ r
  let B4 := Metric.ball x₀ (4 * r)
  let s' := s.conjExponent.toReal
  let γ := α - (n : ℝ) / p
  have hB0 : volume B ≠ 0 := (measure_ball_pos volume x₀ hr).ne'
  have hBtop : volume B ≠ ∞ := measure_ball_lt_top.ne
  have hr4 : 0 < 4 * r := by positivity
  have hL1 := setLIntegral_enorm_ball_le_of_isMuckenhouptWheedenInfty hn hs'1 hs'p hω hA hf x₀ hr4
  have hess_mono :
      essSup (fun y ↦ ENNReal.ofReal (ω y)) (volume.restrict B) ≤
        essSup (fun y ↦ ENNReal.ofReal (ω y)) (volume.restrict B4) :=
    essSup_mono_measure' (Measure.restrict_mono (Metric.ball_subset_ball (by linarith)) le_rfl)
  have hess4_pos : 0 < essSup (fun z ↦ ENNReal.ofReal (ω z)) (volume.restrict B4) :=
    essSup_ball_pos_of_isWeight hn hω x₀ hr4
  have hess4_top : essSup (fun z ↦ ENNReal.ofReal (ω z)) (volume.restrict B4) < ∞ :=
    essSup_ball_lt_top_of_isMuckenhouptWheedenInfty hn hs'0 hs'p hω hA x₀ hr4
  have hess_ratio :
      essSup (fun y ↦ ENNReal.ofReal (ω y)) (volume.restrict B) /
          essSup (fun z ↦ ENNReal.ofReal (ω z)) (volume.restrict B4) ≤ 1 :=
    (ENNReal.div_le_iff hess4_pos.ne' hess4_top.ne).mpr
      (by simpa only [one_mul] using hess_mono)
  have hvol4 : volume B4 = ENNReal.ofReal ((4 : ℝ) ^ n) * volume B := by
    rw [show B4 = Metric.ball x₀ (4 * r) from rfl,
      Measure.addHaar_ball_mul_of_pos volume x₀ (by norm_num : (0 : ℝ) < 4) r,
      finrank_euclideanSpace_fin, Measure.addHaar_ball_center volume x₀ r]
  have hvol4_pow :
      (volume B4) ^ (1 - 1 / p) =
        ENNReal.ofReal ((4 : ℝ) ^ ((n : ℝ) * (1 - 1 / p))) * (volume B) ^ (1 - 1 / p) := by
    rw [hvol4, ENNReal.mul_rpow_of_nonneg _ _ h1p,
      ENNReal.ofReal_rpow_of_pos (pow_pos (by norm_num) n),
      ← Real.rpow_natCast (4 : ℝ) n, ← Real.rpow_mul (by norm_num)]
  have hvol_cancel :
      (volume B) ^ (-(γ / (n : ℝ))) *
          ((volume B) ^ (α / (n : ℝ) - 1) * (volume B) ^ (1 - 1 / p)) = 1 := by
    rw [← ENNReal.rpow_add _ _ hB0 hBtop, ← ENNReal.rpow_add _ _ hB0 hBtop]
    have hexp : -(γ / (n : ℝ)) + (α / (n : ℝ) - 1 + (1 - 1 / p)) = 0 := by
      dsimp [γ]; field_simp [hn_pos.ne']; ring
    rw [hexp, ENNReal.rpow_zero]
  let A_ω := muckenhouptWheedenInftyConst (p / s') (fun x ↦ ω x ^ s') ^ (1 / s')
  let L := weightedLpSeminorm p (fun x ↦ ω x ^ p) f
  calc essSup (fun y ↦ ENNReal.ofReal (ω y)) (volume.restrict B) / (volume B) ^ (γ / (n : ℝ)) *
        ((volume B) ^ (α / (n : ℝ) - 1) * ∫⁻ y in B4, ‖f y‖ₑ ∂volume)
      ≤ essSup (fun y ↦ ENNReal.ofReal (ω y)) (volume.restrict B) / (volume B) ^ (γ / (n : ℝ)) *
          ((volume B) ^ (α / (n : ℝ) - 1) *
            (A_ω * L * (volume B4) ^ (1 - 1 / p) /
              essSup (fun z ↦ ENNReal.ofReal (ω z)) (volume.restrict B4))) := by gcongr
    _ = (essSup (fun y ↦ ENNReal.ofReal (ω y)) (volume.restrict B) /
          essSup (fun z ↦ ENNReal.ofReal (ω z)) (volume.restrict B4)) *
          ((volume B) ^ (-(γ / (n : ℝ))) *
            ((volume B) ^ (α / (n : ℝ) - 1) * (volume B) ^ (1 - 1 / p))) *
          (ENNReal.ofReal ((4 : ℝ) ^ ((n : ℝ) * (1 - 1 / p))) * A_ω * L) := by
        rw [hvol4_pow, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
          ← ENNReal.rpow_neg]
        ring
    _ ≤ 1 * 1 * (ENNReal.ofReal ((4 : ℝ) ^ ((n : ℝ) * (1 - 1 / p))) * A_ω * L) := by
        rw [hvol_cancel]; gcongr
    _ = ENNReal.ofReal ((4 : ℝ) ^ ((n : ℝ) * (1 - 1 / p))) * A_ω * L := by
        rw [one_mul, one_mul]

/-- Weighted dyadic tail bound under $\omega^{s'} \in A(p / s', \infty)$ and $\gamma < \beta \le 1$:
absorbs $\mathrm{ess\,sup}_B \omega / m(B)^{\gamma / n}$ into `dyadicTailSum` to produce a uniform
multiple of $\|f\|_{L^p(\omega^p)}$ independent of $f$, $x_0$, and $r$. -/
theorem dyadicTailSum_weighted_estimate_le {n : ℕ} {α β p : ℝ} {s : ℝ≥0∞}
    {Ω ω : EuclideanSpace ℝ (Fin n) → ℝ} (hα0 : 0 < α) (hαn : α < n)
    (hs : ENNReal.ofReal ((n : ℝ) / ((n : ℝ) - α)) ≤ s) (hβ1 : β ≤ 1)
    (hp : (n : ℝ) / α < p) (hγβ : α - (n : ℝ) / p < β)
    (hΩ : SatisfiesLsBetaDini s β Ω) (hω : IsWeight ω)
    (hA : IsMuckenhouptWheedenInfty (p / s.conjExponent.toReal)
      (fun x ↦ ω x ^ s.conjExponent.toReal)) :
    ∃ C_tail : ℝ, 0 < C_tail ∧
      ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ), MemWeightedLp p (fun x ↦ ω x ^ p) f →
        ∀ (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ}, 0 < r →
          essSup (fun y ↦ ENNReal.ofReal (ω y)) (volume.restrict (Metric.ball x₀ r)) /
              (volume (Metric.ball x₀ r)) ^ ((α - (n : ℝ) / p) / (n : ℝ)) *
            dyadicTailSum α β s Ω f x₀ r ≤
            ENNReal.ofReal C_tail * weightedLpSeminorm p (fun x ↦ ω x ^ p) f := by
  have hn : 1 ≤ n := Nat.succ_le_of_lt (Nat.cast_pos.mp (hα0.trans hαn))
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace hn
  have hn_pos : (0 : ℝ) < n := hα0.trans hαn
  have hs_gt1 : 1 < s :=
    (ENNReal.one_lt_ofReal.mpr ((one_lt_div (sub_pos.mpr hαn)).mpr (by linarith))).trans_le hs
  obtain ⟨hs'1, hs'nα, hnp⟩ := conjExponent_toReal_le_and_lt hα0 hαn hs hp
  have hs'p : s.conjExponent.toReal < p := hs'nα.trans_lt hnp
  have hs'0 : 0 < s.conjExponent.toReal := zero_lt_one.trans_le hs'1
  have hsum : 1 / s.toReal + 1 / s.conjExponent.toReal = 1 :=
    inv_toReal_add_inv_conjExponent_toReal hs_gt1
  let s' := s.conjExponent.toReal
  let γ := α - (n : ℝ) / p
  let v₁ : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hv₁_pos : 0 < v₁ := ENNReal.toReal_pos
    (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin n)) one_pos).ne' measure_ball_lt_top.ne
  let A_ω := muckenhouptWheedenInftyConst (p / s') (fun x ↦ ω x ^ s') ^ (1 / s')
  have hA_lt : A_ω < ∞ := ENNReal.rpow_lt_top_of_nonneg (one_div_pos.mpr hs'0).le hA.2.ne
  let I_Ω := ∫⁻ δ in Set.Ioo (0 : ℝ) 1,
    rotationModulus s Ω δ / ENNReal.ofReal (δ ^ (1 + β)) ∂volume
  have hI_lt : I_Ω < ∞ := (satisfiesLsBetaDini_iff.mp hΩ).2.2
  let c₁ : ℝ := (2 : ℝ) ^ (γ - 1)
  let c₂ : ℝ := (2 : ℝ) ^ (γ - β)
  have hc₁_pos : 0 < c₁ := Real.rpow_pos_of_pos zero_lt_two _
  have hc₁_lt : c₁ < 1 := by
    simpa only [Real.rpow_zero] using
      Real.rpow_lt_rpow_of_exponent_lt one_lt_two (sub_neg.mpr (hγβ.trans_le hβ1))
  have hc₂_pos : 0 < c₂ := Real.rpow_pos_of_pos zero_lt_two _
  have hc₂_lt : c₂ < 1 := by
    simpa only [Real.rpow_zero] using
      Real.rpow_lt_rpow_of_exponent_lt one_lt_two (sub_neg.mpr hγβ)
  let a : ℝ := (n : ℝ) * (1 / s' - 1 / p)
  let b : ℝ := (n : ℝ) / s.toReal - ((n : ℝ) - α)
  let C_pow : ℝ := v₁ ^ (1 / s' - α / (n : ℝ)) * (2 : ℝ) ^ a
  have hC_pow_pos : 0 < C_pow := mul_pos (Real.rpow_pos_of_pos hv₁_pos _)
    (Real.rpow_pos_of_pos zero_lt_two _)
  let C_geom : ℝ := A_ω.toReal * C_pow * (2 * (1 - c₁)⁻¹ + 2 * I_Ω.toReal * (1 - c₂)⁻¹)
  have hC_geom_nonneg : 0 ≤ C_geom := by
    have h1 : 0 < (1 - c₁)⁻¹ := inv_pos.mpr (sub_pos.mpr hc₁_lt)
    have h2 : 0 < (1 - c₂)⁻¹ := inv_pos.mpr (sub_pos.mpr hc₂_lt)
    dsimp [C_geom]; positivity
  let C_tail : ℝ := C_geom + 1
  refine ⟨C_tail, by positivity, fun f hf x₀ {r} hr ↦ ?_⟩
  let B := Metric.ball x₀ r
  let L := weightedLpSeminorm p (fun x ↦ ω x ^ p) f
  have hvol_B : volume B = ENNReal.ofReal (r ^ n * v₁) := volume_ball_eq_ofReal_rpow_mul x₀ hr
  have hab : a + b = γ := by
    have h1s' : 1 / s' = 1 - 1 / s.toReal := by dsimp [s']; linarith
    dsimp [a, b, γ]
    rw [div_eq_mul_one_div (n : ℝ) s.toReal, h1s']
    ring
  have hv_exp : 1 / s' - 1 / p - γ / (n : ℝ) = 1 / s' - α / (n : ℝ) := by
    dsimp [γ]; field_simp [hn_pos.ne']; ring
  have hterm : ∀ j : {j : ℕ // 2 ≤ j},
      essSup (fun y ↦ ENNReal.ofReal (ω y)) (volume.restrict B) / (volume B) ^ (γ / (n : ℝ)) *
        (eLpNorm f (ENNReal.ofReal s') (volume.restrict (Metric.ball x₀ (2 ^ (j.1 + 1) * r))) *
          ENNReal.ofReal ((2 ^ j.1 * r) ^ b) *
          (ENNReal.ofReal ((1 : ℝ) / 2 ^ (j.1 - 1)) +
            2 * ENNReal.ofReal ((1 : ℝ) / (2 : ℝ) ^ ((j.1 : ℝ) * β)) * I_Ω)) ≤
        A_ω * L * ENNReal.ofReal C_pow *
          (ENNReal.ofReal (2 * c₁ ^ j.1) + 2 * I_Ω * ENNReal.ofReal (c₂ ^ j.1)) := by
    intro ⟨k, hk⟩
    let B_k := Metric.ball x₀ (2 ^ (k + 1) * r)
    have hr_k : 0 < 2 ^ (k + 1) * r := by positivity
    have hsub : B ⊆ B_k := Metric.ball_subset_ball <| by
      have h1 : (1 : ℝ) ≤ 2 ^ (k + 1) := one_le_pow₀ (by norm_num)
      nlinarith
    have hess_mono :
        essSup (fun y ↦ ENNReal.ofReal (ω y)) (volume.restrict B) ≤
          essSup (fun y ↦ ENNReal.ofReal (ω y)) (volume.restrict B_k) :=
      essSup_mono_measure' (Measure.restrict_mono hsub le_rfl)
    have hess_k_pos : 0 < essSup (fun z ↦ ENNReal.ofReal (ω z)) (volume.restrict B_k) :=
      essSup_ball_pos_of_isWeight hn hω x₀ hr_k
    have hess_k_top : essSup (fun z ↦ ENNReal.ofReal (ω z)) (volume.restrict B_k) < ∞ :=
      essSup_ball_lt_top_of_isMuckenhouptWheedenInfty hn hs'0 hs'p hω hA x₀ hr_k
    have hess_ratio :
        essSup (fun y ↦ ENNReal.ofReal (ω y)) (volume.restrict B) /
            essSup (fun z ↦ ENNReal.ofReal (ω z)) (volume.restrict B_k) ≤ 1 :=
      (ENNReal.div_le_iff hess_k_pos.ne' hess_k_top.ne).mpr
        (by simpa only [one_mul] using hess_mono)
    have heLp_k := eLpNorm_ball_le_of_isMuckenhouptWheedenInfty hn hs'1 hs'p hω hA hf x₀ hr_k
    have hvol_Bk : volume B_k = ENNReal.ofReal ((2 ^ (k + 1) * r) ^ n * v₁) :=
      volume_ball_eq_ofReal_rpow_mul x₀ hr_k
    have hrv_pos : 0 < r ^ n * v₁ := mul_pos (pow_pos hr n) hv₁_pos
    have hkrv_pos : 0 < (2 ^ (k + 1) * r) ^ n * v₁ := mul_pos (pow_pos hr_k n) hv₁_pos
    have h2kr_pos : 0 < 2 ^ k * r := by positivity
    have hvol_ratio :
        (volume B_k) ^ (1 / s' - 1 / p) * ENNReal.ofReal ((2 ^ k * r) ^ b) /
            (volume B) ^ (γ / (n : ℝ)) =
          ENNReal.ofReal (C_pow * (2 : ℝ) ^ ((k : ℝ) * γ)) := by
      rw [hvol_Bk, hvol_B, ENNReal.ofReal_rpow_of_pos hkrv_pos, ENNReal.ofReal_rpow_of_pos hrv_pos,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hkrv_pos.le _),
        ← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hrv_pos _)]
      congr 1
      have hnum : ((2 ^ (k + 1) * r) ^ n * v₁) ^ (1 / s' - 1 / p) * (2 ^ k * r) ^ b =
          v₁ ^ (1 / s' - 1 / p) * (2 : ℝ) ^ a * (2 : ℝ) ^ ((k : ℝ) * γ) * r ^ γ := by
        rw [Real.mul_rpow (pow_nonneg hr_k.le n) hv₁_pos.le,
          ← Real.rpow_natCast (2 ^ (k + 1) * r) n, ← Real.rpow_mul hr_k.le,
          show (n : ℝ) * (1 / s' - 1 / p) = a from rfl,
          show (2 : ℝ) ^ (k + 1) * r = 2 * (2 ^ k * r) by rw [pow_succ']; ring,
          Real.mul_rpow zero_le_two h2kr_pos.le]
        calc (2 : ℝ) ^ a * (2 ^ k * r) ^ a * v₁ ^ (1 / s' - 1 / p) * (2 ^ k * r) ^ b
            = v₁ ^ (1 / s' - 1 / p) * (2 : ℝ) ^ a *
                ((2 ^ k * r) ^ a * (2 ^ k * r) ^ b) := by ring
          _ = v₁ ^ (1 / s' - 1 / p) * (2 : ℝ) ^ a * (2 ^ k * r) ^ γ := by
              rw [← Real.rpow_add h2kr_pos, hab]
          _ = v₁ ^ (1 / s' - 1 / p) * (2 : ℝ) ^ a *
                ((2 : ℝ) ^ ((k : ℝ) * γ) * r ^ γ) := by
              rw [Real.mul_rpow (pow_nonneg zero_le_two k) hr.le,
                ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul zero_le_two]
          _ = v₁ ^ (1 / s' - 1 / p) * (2 : ℝ) ^ a * (2 : ℝ) ^ ((k : ℝ) * γ) * r ^ γ := by
              ring
      have hden : (r ^ n * v₁) ^ (γ / (n : ℝ)) = r ^ γ * v₁ ^ (γ / (n : ℝ)) := by
        rw [Real.mul_rpow (pow_nonneg hr.le n) hv₁_pos.le, ← Real.rpow_natCast r n,
          ← Real.rpow_mul hr.le, mul_div_cancel₀ _ hn_pos.ne']
      rw [hnum, hden]
      have hrγ0 : r ^ γ ≠ 0 := (Real.rpow_pos_of_pos hr γ).ne'
      have hvγ0 : v₁ ^ (γ / (n : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hv₁_pos _).ne'
      calc (v₁ ^ (1 / s' - 1 / p) * (2 : ℝ) ^ a * (2 : ℝ) ^ ((k : ℝ) * γ) * r ^ γ) /
            (r ^ γ * v₁ ^ (γ / (n : ℝ)))
          = (v₁ ^ (1 / s' - 1 / p) / v₁ ^ (γ / (n : ℝ))) * (2 : ℝ) ^ a *
              (2 : ℝ) ^ ((k : ℝ) * γ) * (r ^ γ / r ^ γ) := by ring
        _ = C_pow * (2 : ℝ) ^ ((k : ℝ) * γ) := by
            rw [← Real.rpow_sub hv₁_pos, hv_exp, div_self hrγ0, mul_one]
    have hbrack1 :
        ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * γ)) * ENNReal.ofReal ((1 : ℝ) / 2 ^ (k - 1)) =
          ENNReal.ofReal (2 * c₁ ^ k) := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _)]
      congr 1
      have hk1 : (1 : ℝ) / 2 ^ (k - 1) = 2 * ((2 : ℝ) ^ (-(k : ℝ))) := by
        have hpow : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - 1) * 2 := by
          conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), pow_succ]
        rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, hpow]
        field_simp
      rw [hk1, show (2 : ℝ) ^ ((k : ℝ) * γ) * (2 * (2 : ℝ) ^ (-(k : ℝ))) =
          2 * ((2 : ℝ) ^ ((k : ℝ) * γ) * (2 : ℝ) ^ (-(k : ℝ))) by ring,
        ← Real.rpow_add zero_lt_two,
        show (k : ℝ) * γ + -(k : ℝ) = (γ - 1) * (k : ℝ) by ring,
        Real.rpow_mul zero_le_two, Real.rpow_natCast]
    have hbrack2 :
        ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * γ)) *
            (2 * ENNReal.ofReal ((1 : ℝ) / (2 : ℝ) ^ ((k : ℝ) * β)) * I_Ω) =
          2 * I_Ω * ENNReal.ofReal (c₂ ^ k) := by
      have hmul : ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * γ)) *
            ENNReal.ofReal ((1 : ℝ) / (2 : ℝ) ^ ((k : ℝ) * β)) =
          ENNReal.ofReal (c₂ ^ k) := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _)]
        congr 1
        rw [one_div, ← Real.rpow_neg zero_le_two, ← Real.rpow_add zero_lt_two,
          show (k : ℝ) * γ + -((k : ℝ) * β) = (γ - β) * (k : ℝ) by ring,
          Real.rpow_mul zero_le_two, Real.rpow_natCast]
      calc ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * γ)) *
            (2 * ENNReal.ofReal ((1 : ℝ) / (2 : ℝ) ^ ((k : ℝ) * β)) * I_Ω)
          = 2 * I_Ω * (ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * γ)) *
              ENNReal.ofReal ((1 : ℝ) / (2 : ℝ) ^ ((k : ℝ) * β))) := by ring
        _ = 2 * I_Ω * ENNReal.ofReal (c₂ ^ k) := by rw [hmul]
    calc essSup (fun y ↦ ENNReal.ofReal (ω y)) (volume.restrict B) / (volume B) ^ (γ / (n : ℝ)) *
          (eLpNorm f (ENNReal.ofReal s') (volume.restrict B_k) * ENNReal.ofReal ((2 ^ k * r) ^ b) *
            (ENNReal.ofReal ((1 : ℝ) / 2 ^ (k - 1)) +
              2 * ENNReal.ofReal ((1 : ℝ) / (2 : ℝ) ^ ((k : ℝ) * β)) * I_Ω))
        ≤ essSup (fun y ↦ ENNReal.ofReal (ω y)) (volume.restrict B) / (volume B) ^ (γ / (n : ℝ)) *
            ((A_ω * L * (volume B_k) ^ (1 / s' - 1 / p) /
                essSup (fun z ↦ ENNReal.ofReal (ω z)) (volume.restrict B_k)) *
              ENNReal.ofReal ((2 ^ k * r) ^ b) *
              (ENNReal.ofReal ((1 : ℝ) / 2 ^ (k - 1)) +
                2 * ENNReal.ofReal ((1 : ℝ) / (2 : ℝ) ^ ((k : ℝ) * β)) * I_Ω)) := by gcongr
      _ = (essSup (fun y ↦ ENNReal.ofReal (ω y)) (volume.restrict B) /
            essSup (fun z ↦ ENNReal.ofReal (ω z)) (volume.restrict B_k)) *
            (A_ω * L *
              ((volume B_k) ^ (1 / s' - 1 / p) * ENNReal.ofReal ((2 ^ k * r) ^ b) /
                (volume B) ^ (γ / (n : ℝ)))) *
            (ENNReal.ofReal ((1 : ℝ) / 2 ^ (k - 1)) +
              2 * ENNReal.ofReal ((1 : ℝ) / (2 : ℝ) ^ ((k : ℝ) * β)) * I_Ω) := by
          simp only [ENNReal.div_eq_inv_mul]; ring
      _ ≤ 1 * (A_ω * L * ENNReal.ofReal (C_pow * (2 : ℝ) ^ ((k : ℝ) * γ))) *
            (ENNReal.ofReal ((1 : ℝ) / 2 ^ (k - 1)) +
              2 * ENNReal.ofReal ((1 : ℝ) / (2 : ℝ) ^ ((k : ℝ) * β)) * I_Ω) := by
          rw [hvol_ratio]; gcongr
      _ = A_ω * L * ENNReal.ofReal C_pow *
            (ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * γ)) * ENNReal.ofReal ((1 : ℝ) / 2 ^ (k - 1)) +
              ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * γ)) *
                (2 * ENNReal.ofReal ((1 : ℝ) / (2 : ℝ) ^ ((k : ℝ) * β)) * I_Ω)) := by
          rw [one_mul, ENNReal.ofReal_mul hC_pow_pos.le, mul_add]
          ring
      _ = A_ω * L * ENNReal.ofReal C_pow *
            (ENNReal.ofReal (2 * c₁ ^ k) + 2 * I_Ω * ENNReal.ofReal (c₂ ^ k)) := by
          rw [hbrack1, hbrack2]
  have hsum1 : ∑' j : {j : ℕ // 2 ≤ j}, ENNReal.ofReal (2 * c₁ ^ j.1) ≤
      2 * ENNReal.ofReal ((1 - c₁)⁻¹) := by
    have hmul : ∀ j : {j : ℕ // 2 ≤ j},
        ENNReal.ofReal (2 * c₁ ^ j.1) = 2 * ENNReal.ofReal (c₁ ^ j.1) := fun j ↦ by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    simp_rw [hmul, ENNReal.tsum_mul_left]
    have hle := tsum_subtype_ge_two_ofReal_pow_le hc₁_pos.le hc₁_lt
    gcongr
  have hsum2 : ∑' j : {j : ℕ // 2 ≤ j}, 2 * I_Ω * ENNReal.ofReal (c₂ ^ j.1) ≤
      2 * I_Ω * ENNReal.ofReal ((1 - c₂)⁻¹) := by
    rw [ENNReal.tsum_mul_left]
    have hle := tsum_subtype_ge_two_ofReal_pow_le hc₂_pos.le hc₂_lt
    gcongr
  have hC_eq : ENNReal.ofReal C_geom =
      A_ω * ENNReal.ofReal C_pow *
        (2 * ENNReal.ofReal ((1 - c₁)⁻¹) + 2 * I_Ω * ENNReal.ofReal ((1 - c₂)⁻¹)) := by
    have h1 : 0 ≤ (1 - c₁)⁻¹ := (inv_pos.mpr (sub_pos.mpr hc₁_lt)).le
    have h2 : 0 ≤ (1 - c₂)⁻¹ := (inv_pos.mpr (sub_pos.mpr hc₂_lt)).le
    have hsum_eq : ENNReal.ofReal (2 * (1 - c₁)⁻¹ + 2 * I_Ω.toReal * (1 - c₂)⁻¹) =
        2 * ENNReal.ofReal ((1 - c₁)⁻¹) + 2 * I_Ω * ENNReal.ofReal ((1 - c₂)⁻¹) := by
      rw [ENNReal.ofReal_add (mul_nonneg (by norm_num) h1)
          (mul_nonneg (mul_nonneg (by norm_num) ENNReal.toReal_nonneg) h2),
        ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
        ENNReal.ofReal_mul (mul_nonneg (by norm_num) ENNReal.toReal_nonneg),
        ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
        ENNReal.ofReal_toReal hI_lt.ne]
    dsimp [C_geom]
    rw [ENNReal.ofReal_mul (mul_nonneg ENNReal.toReal_nonneg hC_pow_pos.le),
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hA_lt.ne, hsum_eq]
  calc essSup (fun y ↦ ENNReal.ofReal (ω y)) (volume.restrict B) / (volume B) ^ (γ / (n : ℝ)) *
        dyadicTailSum α β s Ω f x₀ r
      = ∑' j : {j : ℕ // 2 ≤ j},
          essSup (fun y ↦ ENNReal.ofReal (ω y)) (volume.restrict B) / (volume B) ^ (γ / (n : ℝ)) *
            (eLpNorm f (ENNReal.ofReal s') (volume.restrict (Metric.ball x₀ (2 ^ (j.1 + 1) * r))) *
              ENNReal.ofReal ((2 ^ j.1 * r) ^ b) *
              (ENNReal.ofReal ((1 : ℝ) / 2 ^ (j.1 - 1)) +
                2 * ENNReal.ofReal ((1 : ℝ) / (2 : ℝ) ^ ((j.1 : ℝ) * β)) * I_Ω)) := by
        rw [dyadicTailSum_def, ← ENNReal.tsum_mul_left]
    _ ≤ ∑' j : {j : ℕ // 2 ≤ j},
          A_ω * L * ENNReal.ofReal C_pow *
            (ENNReal.ofReal (2 * c₁ ^ j.1) + 2 * I_Ω * ENNReal.ofReal (c₂ ^ j.1)) :=
        tsum_le_tsum hterm
    _ = A_ω * L * ENNReal.ofReal C_pow *
          ((∑' j : {j : ℕ // 2 ≤ j}, ENNReal.ofReal (2 * c₁ ^ j.1)) +
            ∑' j : {j : ℕ // 2 ≤ j}, 2 * I_Ω * ENNReal.ofReal (c₂ ^ j.1)) := by
        rw [ENNReal.tsum_mul_left, tsum_add]
    _ ≤ A_ω * L * ENNReal.ofReal C_pow *
          (2 * ENNReal.ofReal ((1 - c₁)⁻¹) + 2 * I_Ω * ENNReal.ofReal ((1 - c₂)⁻¹)) := by gcongr
    _ = ENNReal.ofReal C_geom * L := by rw [hC_eq]; ring
    _ ≤ ENNReal.ofReal C_tail * L := by
        gcongr; change C_geom ≤ C_geom + 1; linarith

/-- Finiteness of `dyadicTailSum` on every ball for $f \in L^p(\omega^p)$ under the weighted
fractional integral conditions (excluding $0 < \beta$ which is not needed for convergence). -/
theorem dyadicTailSum_lt_top_of_memWeightedLp {n : ℕ} {α β p : ℝ} {s : ℝ≥0∞}
    {Ω ω : EuclideanSpace ℝ (Fin n) → ℝ} (hα0 : 0 < α) (hαn : α < n)
    (hs : ENNReal.ofReal ((n : ℝ) / ((n : ℝ) - α)) ≤ s) (hβ1 : β ≤ 1)
    (hp : (n : ℝ) / α < p) (hγβ : α - (n : ℝ) / p < β)
    (hΩ : SatisfiesLsBetaDini s β Ω) (hω : IsWeight ω)
    (hA : IsMuckenhouptWheedenInfty (p / s.conjExponent.toReal)
      (fun x ↦ ω x ^ s.conjExponent.toReal))
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemWeightedLp p (fun x ↦ ω x ^ p) f)
    (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    dyadicTailSum α β s Ω f x₀ r < ∞ := by
  have hn : 1 ≤ n := Nat.succ_le_of_lt (Nat.cast_pos.mp (hα0.trans hαn))
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace hn
  obtain ⟨C_tail, _, htail_est⟩ :=
    dyadicTailSum_weighted_estimate_le hα0 hαn hs hβ1 hp hγβ hΩ hω hA
  have hle := htail_est f hf x₀ hr
  have hRHS_lt : ENNReal.ofReal C_tail * weightedLpSeminorm p (fun x ↦ ω x ^ p) f < ∞ := by
    rw [weightedLpSeminorm_def]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top
  have hB0 : volume (Metric.ball x₀ r) ≠ 0 := (measure_ball_pos volume x₀ hr).ne'
  have hBtop : volume (Metric.ball x₀ r) ≠ ∞ := measure_ball_lt_top.ne
  have hess_pos : 0 < essSup (fun y ↦ ENNReal.ofReal (ω y))
      (volume.restrict (Metric.ball x₀ r)) :=
    essSup_ball_pos_of_isWeight hn hω x₀ hr
  have hden_top : (volume (Metric.ball x₀ r)) ^ ((α - (n : ℝ) / p) / (n : ℝ)) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_ne_zero hB0 hBtop
  have hfac_pos : 0 < essSup (fun y ↦ ENNReal.ofReal (ω y)) (volume.restrict (Metric.ball x₀ r)) /
      (volume (Metric.ball x₀ r)) ^ ((α - (n : ℝ) / p) / (n : ℝ)) :=
    ENNReal.div_pos hess_pos.ne' hden_top
  by_contra hge
  rw [not_lt, top_le_iff] at hge
  rw [hge, ENNReal.mul_top hfac_pos.ne'] at hle
  exact lt_irrefl ∞ (hle.trans_lt hRHS_lt)

/-! ### 3. Main Theorem 2.3 -/

/-- **Modified Operator $\widetilde{T}_{\Omega,\alpha}$ on Weighted Lebesgue Spaces**:
Let $0 < \alpha < n$, $1 \le \ell < n / (n - \alpha)$, $n / (n - \alpha) \le s \le \infty$,
$0 < \beta \le 1$, $n / \alpha < p < \infty$, and $\gamma = \alpha - n / p < \beta$. If
$\Omega \in \mathfrak{D}_{s;\beta}$ and $\omega^{s'} \in A(p / s', \infty)$, then
$\widetilde{T}_{\Omega,\alpha}$ is bounded from $L^p(\omega^p)$ to
$\mathcal{C}^{\gamma,\ell}_\omega$. -/
theorem modifiedHomogFracIntegral_memCampanatoRespectWeight {n : ℕ} {α β ℓ p : ℝ}
    {s : ℝ≥0∞} {Ω ω : EuclideanSpace ℝ (Fin n) → ℝ}
    (hα0 : 0 < α) (hαn : α < n) (hℓ1 : 1 ≤ ℓ) (hℓn : ℓ < (n : ℝ) / ((n : ℝ) - α))
    (hs : ENNReal.ofReal ((n : ℝ) / ((n : ℝ) - α)) ≤ s) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hp : (n : ℝ) / α < p) (hγβ : α - (n : ℝ) / p < β)
    (hΩ : SatisfiesLsBetaDini s β Ω) (hω : IsWeight ω)
    (hA : IsMuckenhouptWheedenInfty (p / s.conjExponent.toReal)
      (fun x ↦ ω x ^ s.conjExponent.toReal)) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
      MemWeightedLp p (fun x ↦ ω x ^ p) f →
        (∀ᵐ x ∂volume, Integrable (fun y ↦ (Ω (x - y) / ‖x - y‖ ^ ((n : ℝ) - α) -
          (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ.indicator
            (fun z ↦ Ω (-z) / ‖z‖ ^ ((n : ℝ) - α)) y) * f y) volume) ∧
        MemCampanatoRespectWeight (α - (n : ℝ) / p) ℓ ω (modifiedHomogFracIntegral Ω α f) ∧
        campanatoRespectWeightSeminorm (α - (n : ℝ) / p) ℓ ω
            (modifiedHomogFracIntegral Ω α f) ≤
          ENNReal.ofReal C * weightedLpSeminorm p (fun x ↦ ω x ^ p) f := by
  have hn : 1 ≤ n := Nat.succ_le_of_lt (Nat.cast_pos.mp (hα0.trans hαn))
  obtain ⟨hs'1, hs'nα, hnp⟩ := conjExponent_toReal_le_and_lt hα0 hαn hs hp
  have hs'p : s.conjExponent.toReal < p := hs'nα.trans_lt hnp
  have hs'0 : 0 < s.conjExponent.toReal := zero_lt_one.trans_le hs'1
  obtain ⟨C_loc, C_ker, hC_loc, hC_ker, hosc⟩ :=
    modifiedHomogFracIntegral_wellDefined_and_ball_oscillation hα0 hαn hℓ1 hℓn hs hβ0 hΩ
  obtain ⟨C_tail, hC_tail, htail_est⟩ :=
    dyadicTailSum_weighted_estimate_le hα0 hαn hs hβ1 hp hγβ hΩ hω hA
  let s' := s.conjExponent.toReal
  let γ := α - (n : ℝ) / p
  let A_ω := muckenhouptWheedenInftyConst (p / s') (fun x ↦ ω x ^ s') ^ (1 / s')
  have hA_lt : A_ω < ∞ := ENNReal.rpow_lt_top_of_nonneg (one_div_pos.mpr hs'0).le hA.2.ne
  have hΩ_lt : eLpNorm Ω s (sphereMeasure n) < ∞ := hΩ.2.1.eLpNorm_lt_top
  let C_I : ℝ := C_loc * (eLpNorm Ω s (sphereMeasure n)).toReal *
    (4 : ℝ) ^ ((n : ℝ) * (1 - 1 / p)) * A_ω.toReal
  let C_II : ℝ := C_ker * C_tail
  let C : ℝ := C_I + C_II + 1
  have hC_I_nonneg : 0 ≤ C_I := by dsimp [C_I]; positivity
  have hC_II_pos : 0 < C_II := mul_pos hC_ker hC_tail
  have hC_pos : 0 < C := by dsimp [C]; linarith
  have hC_I_eq : ENNReal.ofReal C_I =
      ENNReal.ofReal C_loc * eLpNorm Ω s (sphereMeasure n) *
        ENNReal.ofReal ((4 : ℝ) ^ ((n : ℝ) * (1 - 1 / p))) * A_ω := by
    have h1 : 0 ≤ C_loc * (eLpNorm Ω s (sphereMeasure n)).toReal :=
      mul_nonneg hC_loc.le ENNReal.toReal_nonneg
    have h2 : 0 ≤ C_loc * (eLpNorm Ω s (sphereMeasure n)).toReal *
        (4 : ℝ) ^ ((n : ℝ) * (1 - 1 / p)) :=
      mul_nonneg h1 (by positivity)
    dsimp [C_I]
    rw [ENNReal.ofReal_mul h2, ENNReal.ofReal_mul h1, ENNReal.ofReal_mul hC_loc.le,
      ENNReal.ofReal_toReal hΩ_lt.ne, ENNReal.ofReal_toReal hA_lt.ne]
  have hC_II_eq : ENNReal.ofReal C_II = ENNReal.ofReal C_ker * ENNReal.ofReal C_tail := by
    dsimp [C_II]; exact ENNReal.ofReal_mul hC_ker.le
  refine ⟨C, hC_pos, fun f hf ↦ ?_⟩
  have hf_loc : LocallyIntegrable f volume :=
    locallyIntegrable_of_isMuckenhouptWheedenInfty hn hs'1 hs'p hω hA hf
  have htail_lt : ∀ (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ}, 0 < r →
      dyadicTailSum α β s Ω f x₀ r < ∞ :=
    fun x₀ {r} hr ↦ dyadicTailSum_lt_top_of_memWeightedLp hα0 hαn hs hβ1 hp hγβ hΩ hω hA hf x₀ hr
  obtain ⟨hae_int, hTf_loc, hTf_osc⟩ := hosc f hf_loc htail_lt
  have hsem : campanatoRespectWeightSeminorm γ ℓ ω (modifiedHomogFracIntegral Ω α f) ≤
      ENNReal.ofReal C * weightedLpSeminorm p (fun x ↦ ω x ^ p) f := by
    rw [campanatoRespectWeightSeminorm_le_iff]
    intro x₀ r hr
    let B := Metric.ball x₀ r
    let F := essSup (fun y ↦ ENNReal.ofReal (ω y)) (volume.restrict B) / (volume B) ^ (γ / (n : ℝ))
    have hloc_est := local_ball_weighted_estimate_le hα0 hαn hs hp hω hA f hf x₀ hr
    have htail_ball := htail_est f hf x₀ hr
    have h1 :
        F * (ENNReal.ofReal C_loc * eLpNorm Ω s (sphereMeasure n) *
            (volume B) ^ (α / (n : ℝ) - 1) * ∫⁻ y in Metric.ball x₀ (4 * r), ‖f y‖ₑ ∂volume) ≤
          ENNReal.ofReal C_I * weightedLpSeminorm p (fun x ↦ ω x ^ p) f := by
      calc F * (ENNReal.ofReal C_loc * eLpNorm Ω s (sphereMeasure n) *
              (volume B) ^ (α / (n : ℝ) - 1) * ∫⁻ y in Metric.ball x₀ (4 * r), ‖f y‖ₑ ∂volume)
          = ENNReal.ofReal C_loc * eLpNorm Ω s (sphereMeasure n) *
              (F * ((volume B) ^ (α / (n : ℝ) - 1) *
                ∫⁻ y in Metric.ball x₀ (4 * r), ‖f y‖ₑ ∂volume)) := by ring
        _ ≤ ENNReal.ofReal C_loc * eLpNorm Ω s (sphereMeasure n) *
              (ENNReal.ofReal ((4 : ℝ) ^ ((n : ℝ) * (1 - 1 / p))) * A_ω *
                weightedLpSeminorm p (fun x ↦ ω x ^ p) f) := by gcongr
        _ = ENNReal.ofReal C_I * weightedLpSeminorm p (fun x ↦ ω x ^ p) f := by
            rw [hC_I_eq]; ring
    have h2 : F * (ENNReal.ofReal C_ker * dyadicTailSum α β s Ω f x₀ r) ≤
        ENNReal.ofReal C_II * weightedLpSeminorm p (fun x ↦ ω x ^ p) f := by
      calc F * (ENNReal.ofReal C_ker * dyadicTailSum α β s Ω f x₀ r)
          = ENNReal.ofReal C_ker * (F * dyadicTailSum α β s Ω f x₀ r) := by ring
        _ ≤ ENNReal.ofReal C_ker *
              (ENNReal.ofReal C_tail * weightedLpSeminorm p (fun x ↦ ω x ^ p) f) := by gcongr
        _ = ENNReal.ofReal C_II * weightedLpSeminorm p (fun x ↦ ω x ^ p) f := by
            rw [hC_II_eq]; ring
    calc F * (⨍⁻ x in B, ‖modifiedHomogFracIntegral Ω α f x -
              ⨍ y in B, modifiedHomogFracIntegral Ω α f y ∂volume‖ₑ ^ ℓ ∂volume) ^ (1 / ℓ)
        ≤ F * (ENNReal.ofReal C_loc * eLpNorm Ω s (sphereMeasure n) *
              (volume B) ^ (α / (n : ℝ) - 1) *
              ∫⁻ y in Metric.ball x₀ (4 * r), ‖f y‖ₑ ∂volume +
            ENNReal.ofReal C_ker * dyadicTailSum α β s Ω f x₀ r) := by gcongr; exact hTf_osc x₀ hr
      _ = F * (ENNReal.ofReal C_loc * eLpNorm Ω s (sphereMeasure n) *
              (volume B) ^ (α / (n : ℝ) - 1) *
              ∫⁻ y in Metric.ball x₀ (4 * r), ‖f y‖ₑ ∂volume) +
            F * (ENNReal.ofReal C_ker * dyadicTailSum α β s Ω f x₀ r) := mul_add _ _ _
      _ ≤ ENNReal.ofReal C_I * weightedLpSeminorm p (fun x ↦ ω x ^ p) f +
            ENNReal.ofReal C_II * weightedLpSeminorm p (fun x ↦ ω x ^ p) f := add_le_add h1 h2
      _ = ENNReal.ofReal (C_I + C_II) * weightedLpSeminorm p (fun x ↦ ω x ^ p) f := by
          rw [ENNReal.ofReal_add hC_I_nonneg hC_II_pos.le, add_mul]
      _ ≤ ENNReal.ofReal C * weightedLpSeminorm p (fun x ↦ ω x ^ p) f := by
          gcongr; change C_I + C_II ≤ C_I + C_II + 1; linarith
  have hmem : MemCampanatoRespectWeight γ ℓ ω (modifiedHomogFracIntegral Ω α f) := by
    rw [memCampanatoRespectWeight_iff]
    refine ⟨hTf_loc, hsem.trans_lt ?_⟩
    rw [weightedLpSeminorm_def]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top
  exact ⟨hae_int, hmem, hsem⟩

/-- **Unmodified Operator $T_{\Omega,\alpha}$ on Boundedly Supported Weighted Lebesgue Functions**:
Under the hypotheses of `modifiedHomogFracIntegral_memCampanatoRespectWeight`, there is a constant
$C > 0$ independent of $f$ and $R_0$ such that for every $f \in L^p(\omega^p)$ vanishing outside
$B(0, R_0)$, $T_{\Omega,\alpha} f$ is well-defined a.e., belongs to
$\mathcal{C}^{\gamma,\ell}_\omega$, and satisfies
$\|T_{\Omega,\alpha} f\|_{\mathcal{C}^{\gamma,\ell}_\omega} \le C \|f\|_{L^p(\omega^p)}$. -/
theorem homogFracIntegral_memCampanatoRespectWeight_of_support {n : ℕ} {α β ℓ p : ℝ}
    {s : ℝ≥0∞} {Ω ω : EuclideanSpace ℝ (Fin n) → ℝ}
    (hα0 : 0 < α) (hαn : α < n) (hℓ1 : 1 ≤ ℓ) (hℓn : ℓ < (n : ℝ) / ((n : ℝ) - α))
    (hs : ENNReal.ofReal ((n : ℝ) / ((n : ℝ) - α)) ≤ s) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hp : (n : ℝ) / α < p) (hγβ : α - (n : ℝ) / p < β)
    (hΩ : SatisfiesLsBetaDini s β Ω) (hω : IsWeight ω)
    (hA : IsMuckenhouptWheedenInfty (p / s.conjExponent.toReal)
      (fun x ↦ ω x ^ s.conjExponent.toReal)) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
      MemWeightedLp p (fun x ↦ ω x ^ p) f →
      ∀ {R₀ : ℝ}, (∀ y ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R₀, f y = 0) →
        (∀ᵐ x ∂volume,
          Integrable (fun y ↦ Ω (x - y) / ‖x - y‖ ^ ((n : ℝ) - α) * f y) volume) ∧
        MemCampanatoRespectWeight (α - (n : ℝ) / p) ℓ ω (homogFracIntegral Ω α f) ∧
        campanatoRespectWeightSeminorm (α - (n : ℝ) / p) ℓ ω (homogFracIntegral Ω α f) ≤
          ENNReal.ofReal C * weightedLpSeminorm p (fun x ↦ ω x ^ p) f := by
  have hn : 1 ≤ n := Nat.succ_le_of_lt (Nat.cast_pos.mp (hα0.trans hαn))
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace hn
  obtain ⟨hs'1, hs'nα, hnp⟩ := conjExponent_toReal_le_and_lt hα0 hαn hs hp
  have hs'p : s.conjExponent.toReal < p := hs'nα.trans_lt hnp
  have hs'0 : 0 < s.conjExponent.toReal := zero_lt_one.trans_le hs'1
  have hs_gt1 : 1 < s :=
    (ENNReal.one_lt_ofReal.mpr ((one_lt_div (sub_pos.mpr hαn)).mpr (by linarith))).trans_le hs
  have hℓ0 : 0 < ℓ := zero_lt_one.trans_le hℓ1
  obtain ⟨C, hC_pos, hmod⟩ := modifiedHomogFracIntegral_memCampanatoRespectWeight
    hα0 hαn hℓ1 hℓn hs hβ0 hβ1 hp hγβ hΩ hω hA
  refine ⟨C, hC_pos, fun f hf {R₀} hsupp ↦ ?_⟩
  obtain ⟨hae_mod, hmem_mod, hsem_mod⟩ := hmod f hf
  have hf_loc : LocallyIntegrable f volume :=
    locallyIntegrable_of_isMuckenhouptWheedenInfty hn hs'1 hs'p hω hA hf
  let R₁ : ℝ := max R₀ 1
  have hR₁_pos : 0 < R₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hf_ball : eLpNorm f (ENNReal.ofReal s.conjExponent.toReal)
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R₁)) < ∞ := by
    refine (eLpNorm_ball_le_of_isMuckenhouptWheedenInfty hn hs'1 hs'p hω hA hf 0
      hR₁_pos).trans_lt ?_
    have hA_lt : muckenhouptWheedenInftyConst (p / s.conjExponent.toReal)
        (fun x ↦ ω x ^ s.conjExponent.toReal) ^ (1 / s.conjExponent.toReal) < ∞ :=
      ENNReal.rpow_lt_top_of_nonneg (one_div_pos.mpr hs'0).le hA.2.ne
    have hLp_lt : weightedLpSeminorm p (fun x ↦ ω x ^ p) f < ∞ := by
      rw [weightedLpSeminorm_def]; exact hf.eLpNorm_lt_top
    have hB0 : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R₁) ≠ 0 :=
      (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin n)) hR₁_pos).ne'
    have hBtop : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R₁) ≠ ∞ :=
      measure_ball_lt_top.ne
    have hvol_lt : (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R₁)) ^
        (1 / s.conjExponent.toReal - 1 / p) < ∞ :=
      (ENNReal.rpow_ne_top_of_ne_zero hB0 hBtop).lt_top
    have hess_pos : 0 < essSup (fun z ↦ ENNReal.ofReal (ω z))
        (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R₁)) :=
      essSup_ball_pos_of_isWeight hn hω 0 hR₁_pos
    exact ENNReal.div_lt_top
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top hA_lt hLp_lt) hvol_lt).ne hess_pos.ne'
  obtain ⟨hae_int, c, hae_eq⟩ := homogFracIntegral_ae_eq_modified_add_const
    hα0 hαn hs_gt1 hΩ.1 hΩ.2.1 hf_loc.aestronglyMeasurable hsupp hf_ball hae_mod
  have hmod_loc : LocallyIntegrable (modifiedHomogFracIntegral Ω α f) volume :=
    (memCampanatoRespectWeight_iff.mp hmem_mod).1
  obtain ⟨hloc, hsem_eq⟩ := memCampanatoRespectWeight_and_seminorm_of_ae_eq_add_const
    (α - (n : ℝ) / p) hℓ0 ω hmod_loc c hae_eq
  have hsem : campanatoRespectWeightSeminorm (α - (n : ℝ) / p) ℓ ω (homogFracIntegral Ω α f) ≤
      ENNReal.ofReal C * weightedLpSeminorm p (fun x ↦ ω x ^ p) f :=
    hsem_eq ▸ hsem_mod
  have hmem : MemCampanatoRespectWeight (α - (n : ℝ) / p) ℓ ω (homogFracIntegral Ω α f) := by
    rw [memCampanatoRespectWeight_iff]
    refine ⟨hloc, hsem.trans_lt ?_⟩
    rw [weightedLpSeminorm_def]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top
  exact ⟨hae_int, hmem, hsem⟩

end Papers.arxiv_2510_00426

end
