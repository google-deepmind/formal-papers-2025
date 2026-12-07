module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Yeon Cho, Byung-Hoon Hwang, Myeong-Su
   Lee, Seok-Bae Yun, "Relativistic BGK model for reactive gas mixtures", arXiv:2509.02037 (v1),
   https://arxiv.org/abs/2509.02037, DOI: https://doi.org/10.3934/krm.2026018. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_02037.Defs
public import Papers.arxiv_2509_02037.LorentzInvariance
public import Papers.arxiv_2509_02037.BesselMoments
public import Papers.arxiv_2509_02037.PropositionJF1
public import Papers.arxiv_2509_02037.RootLemmaAndDomain

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Strict Monotonicity, Range, and Unique Root of `Φ` (Proposition `JF2`)

This module proves Proposition 3.2 parts (ii)–(iii) and the unique-solution result Proposition
`JF2` for the reduced mass-action function `phiFun` on the feasible inverse-temperature domain
`feasibleBetaDomain` (`arXiv:2509.02037v1`, Section 3), verified under standard Lean axioms.

## Main declarations

* `bFactor`, `bFactor_pos`, `phiFun_pos`, `continuousOn_phiFun`: positivity of the species
  factors `B_i(β̃)` and positivity and continuity of `Φ(β̃)` on `D_β`.
* `hasDerivAt_phiFun`, `deriv_phiFun_pos_of_xiFun_pos`, `deriv_phiFun_neg_of_xiFun_neg`,
  `strictMonoOn_phiFun_of_xiFun_pos`, `strictAntiOn_phiFun_of_xiFun_neg`, `injOn_phiFun`:
  logarithmic derivative formula for `Φ'(β̃)` and strict monotonicity and injectivity of `Φ` on
  `D_β` (Proposition 3.2 part (ii)).
* `tendsto_phiFun_nhdsGT_sInf_of_bddAbove_pos`, `tendsto_phiFun_nhdsLT_sSup_of_bddAbove_pos`,
  `tendsto_phiFun_nhdsGT_sInf_of_bddAbove_neg`, `tendsto_phiFun_nhdsLT_sSup_of_bddAbove_neg`,
  `tendsto_phiFun_nhdsGT_sInf_of_massDefect_pos`, `tendsto_phiFun_atTop_of_massDefect_pos`,
  `tendsto_phiFun_nhdsGT_sInf_of_massDefect_neg`, `tendsto_phiFun_atTop_of_massDefect_neg`,
  `range_phiFun_eq_Ioi`: boundary limits at `sInf D_β`, `sSup D_β`, and `+∞` in both bounded
  and unbounded cases (`Δm > 0` and `Δm < 0`), establishing `Φ(D_β) = (0, ∞)` (Proposition 3.2
  part (iii)).
* `proposition_JF2`: existence and uniqueness of `β̃ ∈ D_β` solving `Φ(β̃) = g₀ g₁ / (g₂ g₃)`.

## Source correspondence

* `relativistic_BGK_model_gas_mixtures_07_04_2024.tex`:
  Proposition 3.2 (`\label{JF2}`, parts (ii)–(iii), L429–430, L511–560).

## Formalization Notes

* In Case 2 (`D_β = (β_l, ∞)`, L544–556), when `Δm < 0` (`ξ < 0` on `D_β`), `Φ(β̃) → +∞` as
  `β̃ → β_l⁺` (where `B_2 → 0⁺` or `B_3 → 0⁺`) and `Φ(β̃) → 0` as `β̃ → +∞` (`L_1 = 0`), reversing
  the `Δm > 0` endpoint limits while keeping `Φ(D_β) = (0, ∞)`. Both `Δm > 0` and `Δm < 0` cases
  are proved explicitly here so `range_phiFun_eq_Ioi` and `proposition_JF2` hold unconditionally.
-/

public section

noncomputable section

open MeasureTheory Real Set Filter
open scoped Topology

namespace Papers.arxiv_2509_02037

/-! ### Factors `B_i(β̃)`, positivity, and continuity of `Φ` -/

/-- Auxiliary species factor `B_i(β̃)` in the reduced mass-action function `Φ(β̃)` and its
logarithmic derivative: `∫ f_i / p_i⁰ + (Z - Σ) / (ν_i ξ)` for `i = 0, 1`, and
`∫ f_i / p_i⁰ - (Z - Σ) / (ν_i ξ)` for `i = 2, 3`. -/
def bFactor (c : ℝ) (m τ : Fin 4 → ℝ) (f : Fin 4 → Mom3 → ℝ) (i : Fin 4) (β : ℝ) : ℝ :=
  if i.val < 2 then
    (∫ p : Mom3, f i p / energy c (m i) p) +
      (zInvariant c m τ f - sigmaFun c m τ f β) / (nu c m τ i * xiFun c m β)
  else
    (∫ p : Mom3, f i p / energy c (m i) p) -
      (zInvariant c m τ f - sigmaFun c m τ f β) / (nu c m τ i * xiFun c m β)

/-- Unfolding formula for `bFactor`. -/
theorem bFactor_def (c : ℝ) (m τ : Fin 4 → ℝ) (f : Fin 4 → Mom3 → ℝ) (i : Fin 4) (β : ℝ) :
    bFactor c m τ f i β =
      if i.val < 2 then
        (∫ p : Mom3, f i p / energy c (m i) p) +
          (zInvariant c m τ f - sigmaFun c m τ f β) / (nu c m τ i * xiFun c m β)
      else
        (∫ p : Mom3, f i p / energy c (m i) p) -
          (zInvariant c m τ f - sigmaFun c m τ f β) / (nu c m τ i * xiFun c m β) := by rfl

/-- Coordinate evaluation of `bFactor` at species `0`. -/
@[simp]
theorem bFactor_zero (c : ℝ) (m τ : Fin 4 → ℝ) (f : Fin 4 → Mom3 → ℝ) (β : ℝ) :
    bFactor c m τ f 0 β =
      (∫ p : Mom3, f 0 p / energy c (m 0) p) +
        (zInvariant c m τ f - sigmaFun c m τ f β) / (nu c m τ 0 * xiFun c m β) := by
  rw [bFactor_def]; simp

/-- Coordinate evaluation of `bFactor` at species `1`. -/
@[simp]
theorem bFactor_one (c : ℝ) (m τ : Fin 4 → ℝ) (f : Fin 4 → Mom3 → ℝ) (β : ℝ) :
    bFactor c m τ f 1 β =
      (∫ p : Mom3, f 1 p / energy c (m 1) p) +
        (zInvariant c m τ f - sigmaFun c m τ f β) / (nu c m τ 1 * xiFun c m β) := by
  rw [bFactor_def]; simp

/-- Coordinate evaluation of `bFactor` at species `2`. -/
@[simp]
theorem bFactor_two (c : ℝ) (m τ : Fin 4 → ℝ) (f : Fin 4 → Mom3 → ℝ) (β : ℝ) :
    bFactor c m τ f 2 β =
      (∫ p : Mom3, f 2 p / energy c (m 2) p) -
        (zInvariant c m τ f - sigmaFun c m τ f β) / (nu c m τ 2 * xiFun c m β) := by
  rw [bFactor_def]; simp

/-- Coordinate evaluation of `bFactor` at species `3`. -/
@[simp]
theorem bFactor_three (c : ℝ) (m τ : Fin 4 → ℝ) (f : Fin 4 → Mom3 → ℝ) (β : ℝ) :
    bFactor c m τ f 3 β =
      (∫ p : Mom3, f 3 p / energy c (m 3) p) -
        (zInvariant c m τ f - sigmaFun c m τ f β) / (nu c m τ 3 * xiFun c m β) := by
  rw [bFactor_def]; simp

/-- Factorization of `phiFun` into `mTildeProdRatio` and `(B₀ B₁) / (B₂ B₃)`. -/
theorem phiFun_eq_mTildeProdRatio_mul_bFactor (c : ℝ) (m τ : Fin 4 → ℝ)
    (f : Fin 4 → Mom3 → ℝ) (β : ℝ) :
    phiFun c m τ f β =
      mTildeProdRatio c m β *
        ((bFactor c m τ f 0 β * bFactor c m τ f 1 β) /
          (bFactor c m τ f 2 β * bFactor c m τ f 3 β)) := by
  rw [phiFun_def, mTildeProdRatio_def, bFactor_zero, bFactor_one, bFactor_two, bFactor_three]

/-- Strict positivity of each `bFactor c m τ f i β` on `feasibleBetaDomain c m τ f`. -/
theorem bFactor_pos {c : ℝ} {m τ : Fin 4 → ℝ} {f : Fin 4 → Mom3 → ℝ} (hc : 0 < c)
    (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i) (i : Fin 4) {β : ℝ}
    (hβ : β ∈ feasibleBetaDomain c m τ f) :
    0 < bFactor c m τ f i β := by
  rcases (mem_feasibleBetaDomain c m τ f β).mp hβ with ⟨_, _, hlow, hhigh⟩
  have hdiv : ∀ j : Fin 4,
      (zInvariant c m τ f - sigmaFun c m τ f β) / (nu c m τ j * xiFun c m β) =
        ((zInvariant c m τ f - sigmaFun c m τ f β) / xiFun c m β) / nu c m τ j := fun j ↦ by
    rw [mul_comm (nu c m τ j), div_div]
  fin_cases i
  · have hnu := nu_pos hc hm hτ 0
    rw [show (⟨0, by decide⟩ : Fin 4) = 0 from rfl, bFactor_zero, hdiv 0]
    have h0 : -(nu c m τ 0 * ∫ p : Mom3, f 0 p / energy c (m 0) p) <
        (zInvariant c m τ f - sigmaFun c m τ f β) / xiFun c m β :=
      (le_max_left _ _).trans_lt hlow
    have hmul : 0 < nu c m τ 0 *
        ((∫ p : Mom3, f 0 p / energy c (m 0) p) +
          ((zInvariant c m τ f - sigmaFun c m τ f β) / xiFun c m β) / nu c m τ 0) := by
      rw [mul_add, mul_div_cancel₀ _ hnu.ne']; linarith
    exact pos_of_mul_pos_right hmul hnu.le
  · have hnu := nu_pos hc hm hτ 1
    rw [show (⟨1, by decide⟩ : Fin 4) = 1 from rfl, bFactor_one, hdiv 1]
    have h1 : -(nu c m τ 1 * ∫ p : Mom3, f 1 p / energy c (m 1) p) <
        (zInvariant c m τ f - sigmaFun c m τ f β) / xiFun c m β :=
      (le_max_right _ _).trans_lt hlow
    have hmul : 0 < nu c m τ 1 *
        ((∫ p : Mom3, f 1 p / energy c (m 1) p) +
          ((zInvariant c m τ f - sigmaFun c m τ f β) / xiFun c m β) / nu c m τ 1) := by
      rw [mul_add, mul_div_cancel₀ _ hnu.ne']; linarith
    exact pos_of_mul_pos_right hmul hnu.le
  · have hnu := nu_pos hc hm hτ 2
    rw [show (⟨2, by decide⟩ : Fin 4) = 2 from rfl, bFactor_two, hdiv 2]
    have h2 : (zInvariant c m τ f - sigmaFun c m τ f β) / xiFun c m β <
        nu c m τ 2 * ∫ p : Mom3, f 2 p / energy c (m 2) p :=
      hhigh.trans_le (min_le_left _ _)
    have hmul : 0 < nu c m τ 2 *
        ((∫ p : Mom3, f 2 p / energy c (m 2) p) -
          ((zInvariant c m τ f - sigmaFun c m τ f β) / xiFun c m β) / nu c m τ 2) := by
      rw [mul_sub, mul_div_cancel₀ _ hnu.ne']; linarith
    exact pos_of_mul_pos_right hmul hnu.le
  · have hnu := nu_pos hc hm hτ 3
    rw [show (⟨3, by decide⟩ : Fin 4) = 3 from rfl, bFactor_three, hdiv 3]
    have h3 : (zInvariant c m τ f - sigmaFun c m τ f β) / xiFun c m β <
        nu c m τ 3 * ∫ p : Mom3, f 3 p / energy c (m 3) p :=
      hhigh.trans_le (min_le_right _ _)
    have hmul : 0 < nu c m τ 3 *
        ((∫ p : Mom3, f 3 p / energy c (m 3) p) -
          ((zInvariant c m τ f - sigmaFun c m τ f β) / xiFun c m β) / nu c m τ 3) := by
      rw [mul_sub, mul_div_cancel₀ _ hnu.ne']; linarith
    exact pos_of_mul_pos_right hmul hnu.le

/-- Strict positivity of `phiFun c m τ f β` on `feasibleBetaDomain c m τ f`. -/
theorem phiFun_pos {c : ℝ} {m τ : Fin 4 → ℝ} {f : Fin 4 → Mom3 → ℝ} (hc : 0 < c)
    (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i) {β : ℝ}
    (hβ : β ∈ feasibleBetaDomain c m τ f) :
    0 < phiFun c m τ f β := by
  have hβ_pos : 0 < β := ((mem_feasibleBetaDomain c m τ f β).mp hβ).1
  rw [phiFun_eq_mTildeProdRatio_mul_bFactor]
  exact mul_pos (mTildeProdRatio_pos hc hm hβ_pos)
    (div_pos (mul_pos (bFactor_pos hc hm hτ 0 hβ) (bFactor_pos hc hm hτ 1 hβ))
      (mul_pos (bFactor_pos hc hm hτ 2 hβ) (bFactor_pos hc hm hτ 3 hβ)))

private lemma continuousOn_mTildeProdRatio {c : ℝ} {m : Fin 4 → ℝ} (hc : 0 < c)
    (hm : ∀ i, 0 < m i) : ContinuousOn (mTildeProdRatio c m) (Ioi 0) := by
  rw [show mTildeProdRatio c m = fun β ↦
      (mTildeIntegral c (m 2) β * mTildeIntegral c (m 3) β) /
        (mTildeIntegral c (m 0) β * mTildeIntegral c (m 1) β) from
      funext (mTildeProdRatio_def c m)]
  exact ((continuousOn_mTildeIntegral hc (hm 2)).mul
    (continuousOn_mTildeIntegral hc (hm 3))).div
    ((continuousOn_mTildeIntegral hc (hm 0)).mul (continuousOn_mTildeIntegral hc (hm 1)))
    fun β hβ ↦ (mul_pos (mTildeIntegral_pos hc (hm 0) hβ)
      (mTildeIntegral_pos hc (hm 1) hβ)).ne'

private lemma continuousOn_zSubSigma_div_xiFun {c : ℝ} {m τ : Fin 4 → ℝ}
    {f : Fin 4 → Mom3 → ℝ} (hc : 0 < c) (hm : ∀ i, 0 < m i) :
    ContinuousOn (fun β ↦ (zInvariant c m τ f - sigmaFun c m τ f β) / xiFun c m β)
      (feasibleBetaDomain c m τ f) :=
  ((continuousOn_const.sub (continuousOn_sigmaFun hc hm)).mono fun β hβ ↦
      ((mem_feasibleBetaDomain c m τ f β).mp hβ).1).div
    ((continuousOn_xiFun hc hm).mono fun β hβ ↦
      ((mem_feasibleBetaDomain c m τ f β).mp hβ).1)
    fun β hβ ↦ ((mem_feasibleBetaDomain c m τ f β).mp hβ).2.1

private lemma continuousOn_bFactor {c : ℝ} {m τ : Fin 4 → ℝ} {f : Fin 4 → Mom3 → ℝ}
    (hc : 0 < c) (hm : ∀ i, 0 < m i) (i : Fin 4) :
    ContinuousOn (bFactor c m τ f i) (feasibleBetaDomain c m τ f) := by
  have hq : ContinuousOn
      (fun β ↦ ((zInvariant c m τ f - sigmaFun c m τ f β) / xiFun c m β) / nu c m τ i)
      (feasibleBetaDomain c m τ f) :=
    (continuousOn_zSubSigma_div_xiFun hc hm).div_const _
  have hdiv : ∀ (j : Fin 4) (β : ℝ),
      (zInvariant c m τ f - sigmaFun c m τ f β) / (nu c m τ j * xiFun c m β) =
        ((zInvariant c m τ f - sigmaFun c m τ f β) / xiFun c m β) / nu c m τ j := fun j β ↦ by
    rw [mul_comm (nu c m τ j), div_div]
  fin_cases i
  · rw [show (⟨0, by decide⟩ : Fin 4) = 0 from rfl] at hq ⊢
    rw [show bFactor c m τ f 0 = fun β ↦ (∫ p : Mom3, f 0 p / energy c (m 0) p) +
        ((zInvariant c m τ f - sigmaFun c m τ f β) / xiFun c m β) / nu c m τ 0 from
      funext fun β ↦ by rw [bFactor_zero, hdiv 0 β]]
    exact continuousOn_const.add hq
  · rw [show (⟨1, by decide⟩ : Fin 4) = 1 from rfl] at hq ⊢
    rw [show bFactor c m τ f 1 = fun β ↦ (∫ p : Mom3, f 1 p / energy c (m 1) p) +
        ((zInvariant c m τ f - sigmaFun c m τ f β) / xiFun c m β) / nu c m τ 1 from
      funext fun β ↦ by rw [bFactor_one, hdiv 1 β]]
    exact continuousOn_const.add hq
  · rw [show (⟨2, by decide⟩ : Fin 4) = 2 from rfl] at hq ⊢
    rw [show bFactor c m τ f 2 = fun β ↦ (∫ p : Mom3, f 2 p / energy c (m 2) p) -
        ((zInvariant c m τ f - sigmaFun c m τ f β) / xiFun c m β) / nu c m τ 2 from
      funext fun β ↦ by rw [bFactor_two, hdiv 2 β]]
    exact continuousOn_const.sub hq
  · rw [show (⟨3, by decide⟩ : Fin 4) = 3 from rfl] at hq ⊢
    rw [show bFactor c m τ f 3 = fun β ↦ (∫ p : Mom3, f 3 p / energy c (m 3) p) -
        ((zInvariant c m τ f - sigmaFun c m τ f β) / xiFun c m β) / nu c m τ 3 from
      funext fun β ↦ by rw [bFactor_three, hdiv 3 β]]
    exact continuousOn_const.sub hq

/-- Continuity of `phiFun c m τ f` on `feasibleBetaDomain c m τ f`. -/
theorem continuousOn_phiFun {c : ℝ} {m τ : Fin 4 → ℝ} {f : Fin 4 → Mom3 → ℝ} (hc : 0 < c)
    (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i) :
    ContinuousOn (phiFun c m τ f) (feasibleBetaDomain c m τ f) := by
  rw [show phiFun c m τ f = fun β ↦
      mTildeProdRatio c m β *
        ((bFactor c m τ f 0 β * bFactor c m τ f 1 β) /
          (bFactor c m τ f 2 β * bFactor c m τ f 3 β)) from
      funext (phiFun_eq_mTildeProdRatio_mul_bFactor c m τ f)]
  refine ((continuousOn_mTildeProdRatio hc hm).mono fun β hβ ↦
      ((mem_feasibleBetaDomain c m τ f β).mp hβ).1).mul
    (((continuousOn_bFactor hc hm 0).mul (continuousOn_bFactor hc hm 1)).div
      ((continuousOn_bFactor hc hm 2).mul (continuousOn_bFactor hc hm 3)) fun β hβ ↦ ?_)
  exact (mul_pos (bFactor_pos hc hm hτ 2 hβ) (bFactor_pos hc hm hτ 3 hβ)).ne'

/-! ### Proposition 3.2 part (ii): derivative and strict monotonicity of `Φ` -/

private lemma hasDerivAt_mTildeProdRatio {c : ℝ} {m : Fin 4 → ℝ} (hc : 0 < c)
    (hm : ∀ i, 0 < m i) {β : ℝ} (hβ : 0 < β) :
    HasDerivAt (mTildeProdRatio c m) (mTildeProdRatio c m β * (c * xiFun c m β)) β := by
  have hd : ∀ i : Fin 4,
      HasDerivAt (mTildeIntegral c (m i)) (-c * mIntegral c (m i) β) β := fun i ↦
    hasDerivAt_mTildeIntegral hc (hm i) hβ
  have h0 : mTildeIntegral c (m 0) β ≠ 0 := (mTildeIntegral_pos hc (hm 0) hβ).ne'
  have h1 : mTildeIntegral c (m 1) β ≠ 0 := (mTildeIntegral_pos hc (hm 1) hβ).ne'
  have h2 : mTildeIntegral c (m 2) β ≠ 0 := (mTildeIntegral_pos hc (hm 2) hβ).ne'
  have h3 : mTildeIntegral c (m 3) β ≠ 0 := (mTildeIntegral_pos hc (hm 3) hβ).ne'
  have hnum : HasDerivAt (fun x ↦ mTildeIntegral c (m 2) x * mTildeIntegral c (m 3) x)
      ((-c * mIntegral c (m 2) β) * mTildeIntegral c (m 3) β +
        mTildeIntegral c (m 2) β * (-c * mIntegral c (m 3) β)) β :=
    (hd 2).mul (hd 3)
  have hden : HasDerivAt (fun x ↦ mTildeIntegral c (m 0) x * mTildeIntegral c (m 1) x)
      ((-c * mIntegral c (m 0) β) * mTildeIntegral c (m 1) β +
        mTildeIntegral c (m 0) β * (-c * mIntegral c (m 1) β)) β :=
    (hd 0).mul (hd 1)
  rw [show mTildeProdRatio c m = fun x ↦
      (mTildeIntegral c (m 2) x * mTildeIntegral c (m 3) x) /
        (mTildeIntegral c (m 0) x * mTildeIntegral c (m 1) x) from
      funext (mTildeProdRatio_def c m)]
  refine (hnum.div hden (mul_ne_zero h0 h1)).congr_deriv ?_
  dsimp only
  rw [xiFun_def, mRatio_apply, mRatio_apply, mRatio_apply, mRatio_apply]
  field_simp [h0, h1, h2, h3]
  ring

private lemma hasDerivAt_bFactor {c : ℝ} {m τ : Fin 4 → ℝ} {f : Fin 4 → Mom3 → ℝ}
    (hc : 0 < c) (hm : ∀ i, 0 < m i) {β : ℝ} (hβ : 0 < β)
    (hξ : xiFun c m β ≠ 0) (i : Fin 4) :
    HasDerivAt (bFactor c m τ f i)
      (if i.val < 2 then (kAuxFun c m τ f β / xiFun c m β) / nu c m τ i
       else -((kAuxFun c m τ f β / xiFun c m β) / nu c m τ i)) β := by
  have hq : HasDerivAt
      (fun x ↦ ((zInvariant c m τ f - sigmaFun c m τ f x) / xiFun c m x) / nu c m τ i)
      ((kAuxFun c m τ f β / xiFun c m β) / nu c m τ i) β :=
    (hasDerivAt_zSubSigma_div_xiFun hc hm hβ hξ).div_const _
  have hdiv : ∀ (j : Fin 4) (x : ℝ),
      (zInvariant c m τ f - sigmaFun c m τ f x) / (nu c m τ j * xiFun c m x) =
        ((zInvariant c m τ f - sigmaFun c m τ f x) / xiFun c m x) / nu c m τ j := fun j x ↦ by
    rw [mul_comm (nu c m τ j), div_div]
  fin_cases i
  · rw [show (⟨0, by decide⟩ : Fin 4) = 0 from rfl] at hq ⊢
    rw [show bFactor c m τ f 0 = fun x ↦ (∫ p : Mom3, f 0 p / energy c (m 0) p) +
        ((zInvariant c m τ f - sigmaFun c m τ f x) / xiFun c m x) / nu c m τ 0 from
      funext fun x ↦ by rw [bFactor_zero, hdiv 0 x]]
    simpa only [Fin.val_zero, Nat.ofNat_pos, ↓reduceIte] using
      hq.const_add (∫ p : Mom3, f 0 p / energy c (m 0) p)
  · rw [show (⟨1, by decide⟩ : Fin 4) = 1 from rfl] at hq ⊢
    rw [show bFactor c m τ f 1 = fun x ↦ (∫ p : Mom3, f 1 p / energy c (m 1) p) +
        ((zInvariant c m τ f - sigmaFun c m τ f x) / xiFun c m x) / nu c m τ 1 from
      funext fun x ↦ by rw [bFactor_one, hdiv 1 x]]
    simpa only [Fin.val_one, Nat.one_lt_ofNat, ↓reduceIte] using
      hq.const_add (∫ p : Mom3, f 1 p / energy c (m 1) p)
  · rw [show (⟨2, by decide⟩ : Fin 4) = 2 from rfl] at hq ⊢
    rw [show bFactor c m τ f 2 = fun x ↦ (∫ p : Mom3, f 2 p / energy c (m 2) p) -
        ((zInvariant c m τ f - sigmaFun c m τ f x) / xiFun c m x) / nu c m τ 2 from
      funext fun x ↦ by rw [bFactor_two, hdiv 2 x]]
    simpa only [Fin.val_two, Nat.lt_irrefl, ↓reduceIte] using
      hq.const_sub (∫ p : Mom3, f 2 p / energy c (m 2) p)
  · rw [show (⟨3, by decide⟩ : Fin 4) = 3 from rfl] at hq ⊢
    rw [show bFactor c m τ f 3 = fun x ↦ (∫ p : Mom3, f 3 p / energy c (m 3) p) -
        ((zInvariant c m τ f - sigmaFun c m τ f x) / xiFun c m x) / nu c m τ 3 from
      funext fun x ↦ by rw [bFactor_three, hdiv 3 x]]
    simpa only [show ¬ (3 : Fin 4).val < 2 by decide, ↓reduceIte] using
      hq.const_sub (∫ p : Mom3, f 3 p / energy c (m 3) p)

/-- Derivative formula for `phiFun` on `feasibleBetaDomain c m τ f`:
`Φ'(β̃) = Φ(β̃) * (c * ξ(β̃) + (K(β̃) / ξ(β̃)) * ∑ i, (ν_i B_i(β̃))⁻¹)`. -/
theorem hasDerivAt_phiFun {c : ℝ} {m τ : Fin 4 → ℝ} {f : Fin 4 → Mom3 → ℝ} (hc : 0 < c)
    (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i) {β : ℝ}
    (hβ : β ∈ feasibleBetaDomain c m τ f) :
    HasDerivAt (phiFun c m τ f)
      (phiFun c m τ f β *
        (c * xiFun c m β +
          kAuxFun c m τ f β / xiFun c m β *
            ∑ i : Fin 4, (nu c m τ i * bFactor c m τ f i β)⁻¹)) β := by
  rcases (mem_feasibleBetaDomain c m τ f β).mp hβ with ⟨hβ_pos, hξ_ne, _⟩
  have hdM := hasDerivAt_mTildeProdRatio hc hm hβ_pos
  have hdB : ∀ i : Fin 4, HasDerivAt (bFactor c m τ f i)
      (if i.val < 2 then (kAuxFun c m τ f β / xiFun c m β) / nu c m τ i
       else -((kAuxFun c m τ f β / xiFun c m β) / nu c m τ i)) β :=
    hasDerivAt_bFactor hc hm hβ_pos hξ_ne
  have hBpos : ∀ i : Fin 4, 0 < bFactor c m τ f i β := fun i ↦ bFactor_pos hc hm hτ i hβ
  have hBne : ∀ i : Fin 4, bFactor c m τ f i β ≠ 0 := fun i ↦ (hBpos i).ne'
  have hnu : ∀ i : Fin 4, nu c m τ i ≠ 0 := fun i ↦ (nu_pos hc hm hτ i).ne'
  have hBnum : HasDerivAt (fun x ↦ bFactor c m τ f 0 x * bFactor c m τ f 1 x)
      ((if (0 : Fin 4).val < 2 then (kAuxFun c m τ f β / xiFun c m β) / nu c m τ 0
        else -((kAuxFun c m τ f β / xiFun c m β) / nu c m τ 0)) * bFactor c m τ f 1 β +
        bFactor c m τ f 0 β *
          (if (1 : Fin 4).val < 2 then (kAuxFun c m τ f β / xiFun c m β) / nu c m τ 1
           else -((kAuxFun c m τ f β / xiFun c m β) / nu c m τ 1))) β :=
    (hdB 0).mul (hdB 1)
  have hBden : HasDerivAt (fun x ↦ bFactor c m τ f 2 x * bFactor c m τ f 3 x)
      ((if (2 : Fin 4).val < 2 then (kAuxFun c m τ f β / xiFun c m β) / nu c m τ 2
        else -((kAuxFun c m τ f β / xiFun c m β) / nu c m τ 2)) * bFactor c m τ f 3 β +
        bFactor c m τ f 2 β *
          (if (3 : Fin 4).val < 2 then (kAuxFun c m τ f β / xiFun c m β) / nu c m τ 3
           else -((kAuxFun c m τ f β / xiFun c m β) / nu c m τ 3))) β :=
    (hdB 2).mul (hdB 3)
  have hBratio := hBnum.div hBden (mul_ne_zero (hBne 2) (hBne 3))
  rw [show phiFun c m τ f = fun x ↦
      mTildeProdRatio c m x *
        ((bFactor c m τ f 0 x * bFactor c m τ f 1 x) /
          (bFactor c m τ f 2 x * bFactor c m τ f 3 x)) from
      funext (phiFun_eq_mTildeProdRatio_mul_bFactor c m τ f)]
  refine (hdM.mul hBratio).congr_deriv ?_
  dsimp only [Pi.div_apply]
  rw [Fin.sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue, Nat.ofNat_pos, ↓reduceIte,
    Nat.one_lt_ofNat, Nat.lt_irrefl, show ¬ (3 : Fin 4).val < 2 by decide]
  have hB0ne : bFactor c m τ f 0 β ≠ 0 := hBne 0
  have hB1ne : bFactor c m τ f 1 β ≠ 0 := hBne 1
  have hB2ne : bFactor c m τ f 2 β ≠ 0 := hBne 2
  have hB3ne : bFactor c m τ f 3 β ≠ 0 := hBne 3
  generalize bFactor c m τ f 0 β = B₀ at hB0ne ⊢
  generalize bFactor c m τ f 1 β = B₁ at hB1ne ⊢
  generalize bFactor c m τ f 2 β = B₂ at hB2ne ⊢
  generalize bFactor c m τ f 3 β = B₃ at hB3ne ⊢
  field_simp [hξ_ne, hB0ne, hB1ne, hB2ne, hB3ne, hnu 0, hnu 1, hnu 2, hnu 3]
  ring

/-- Strict positivity of `Φ'(β̃)` on `feasibleBetaDomain` when `0 < ξ(β̃)`. -/
theorem deriv_phiFun_pos_of_xiFun_pos {c : ℝ} {m τ : Fin 4 → ℝ} {f : Fin 4 → Mom3 → ℝ}
    (hc : 0 < c) (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i) {β : ℝ}
    (hβ : β ∈ feasibleBetaDomain c m τ f) (hxi : 0 < xiFun c m β) :
    0 < deriv (phiFun c m τ f) β := by
  rw [(hasDerivAt_phiFun hc hm hτ hβ).deriv]
  have hΦ : 0 < phiFun c m τ f β := phiFun_pos hc hm hτ hβ
  have hK : 0 < kAuxFun c m τ f β := kAuxFun_pos hc hm hβ
  have hsum : 0 < ∑ i : Fin 4, (nu c m τ i * bFactor c m τ f i β)⁻¹ :=
    Finset.sum_pos (fun i _ ↦
      inv_pos.mpr (mul_pos (nu_pos hc hm hτ i) (bFactor_pos hc hm hτ i hβ))) Finset.univ_nonempty
  exact mul_pos hΦ (add_pos (mul_pos hc hxi) (mul_pos (div_pos hK hxi) hsum))

/-- Strict negativity of `Φ'(β̃)` on `feasibleBetaDomain` when `ξ(β̃) < 0`. -/
theorem deriv_phiFun_neg_of_xiFun_neg {c : ℝ} {m τ : Fin 4 → ℝ} {f : Fin 4 → Mom3 → ℝ}
    (hc : 0 < c) (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i) {β : ℝ}
    (hβ : β ∈ feasibleBetaDomain c m τ f) (hxi : xiFun c m β < 0) :
    deriv (phiFun c m τ f) β < 0 := by
  rw [(hasDerivAt_phiFun hc hm hτ hβ).deriv]
  have hΦ : 0 < phiFun c m τ f β := phiFun_pos hc hm hτ hβ
  have hK : 0 < kAuxFun c m τ f β := kAuxFun_pos hc hm hβ
  have hsum : 0 < ∑ i : Fin 4, (nu c m τ i * bFactor c m τ f i β)⁻¹ :=
    Finset.sum_pos (fun i _ ↦
      inv_pos.mpr (mul_pos (nu_pos hc hm hτ i) (bFactor_pos hc hm hτ i hβ))) Finset.univ_nonempty
  exact mul_neg_of_pos_of_neg hΦ
    (add_neg (mul_neg_of_pos_of_neg hc hxi) (mul_neg_of_neg_of_pos (div_neg_of_pos_of_neg hK hxi)
      hsum))

private lemma convex_feasibleBetaDomain {c : ℝ} {m τ : Fin 4 → ℝ} {f : Fin 4 → Mom3 → ℝ}
    (hc : 0 < c) (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i) (hf_nonneg : ∀ i p, 0 ≤ f i p)
    (hf_int : ∀ i, Integrable (f i)) (hf_ne : ∀ i, ¬ f i =ᵐ[volume] 0)
    (hξ : xiFun c m (betaSharp c m τ f) ≠ 0) :
    Convex ℝ (feasibleBetaDomain c m τ f) := by
  rcases feasibleBetaDomain_eq_interval hc hm hτ hf_nonneg hf_int hf_ne hξ with
    ⟨_, heq, _⟩ | ⟨_, heq, _⟩
  · rw [heq]; exact convex_Ioo _ _
  · rw [heq]; exact convex_Ioi _

/-- Strict monotonicity of `Φ` on `D_β` when `0 < ξ` throughout `D_β`. -/
theorem strictMonoOn_phiFun_of_xiFun_pos {c : ℝ} {m τ : Fin 4 → ℝ} {f : Fin 4 → Mom3 → ℝ}
    (hc : 0 < c) (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i) (hf_nonneg : ∀ i p, 0 ≤ f i p)
    (hf_int : ∀ i, Integrable (f i)) (hf_ne : ∀ i, ¬ f i =ᵐ[volume] 0)
    (hξ : xiFun c m (betaSharp c m τ f) ≠ 0)
    (hpos : ∀ β ∈ feasibleBetaDomain c m τ f, 0 < xiFun c m β) :
    StrictMonoOn (phiFun c m τ f) (feasibleBetaDomain c m τ f) :=
  strictMonoOn_of_deriv_pos (convex_feasibleBetaDomain hc hm hτ hf_nonneg hf_int hf_ne hξ)
    (continuousOn_phiFun hc hm hτ) fun β hβ ↦
    deriv_phiFun_pos_of_xiFun_pos hc hm hτ (interior_subset hβ) (hpos β (interior_subset hβ))

/-- Strict antitonicity of `Φ` on `D_β` when `ξ < 0` throughout `D_β`. -/
theorem strictAntiOn_phiFun_of_xiFun_neg {c : ℝ} {m τ : Fin 4 → ℝ} {f : Fin 4 → Mom3 → ℝ}
    (hc : 0 < c) (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i) (hf_nonneg : ∀ i p, 0 ≤ f i p)
    (hf_int : ∀ i, Integrable (f i)) (hf_ne : ∀ i, ¬ f i =ᵐ[volume] 0)
    (hξ : xiFun c m (betaSharp c m τ f) ≠ 0)
    (hneg : ∀ β ∈ feasibleBetaDomain c m τ f, xiFun c m β < 0) :
    StrictAntiOn (phiFun c m τ f) (feasibleBetaDomain c m τ f) :=
  strictAntiOn_of_deriv_neg (convex_feasibleBetaDomain hc hm hτ hf_nonneg hf_int hf_ne hξ)
    (continuousOn_phiFun hc hm hτ) fun β hβ ↦
    deriv_phiFun_neg_of_xiFun_neg hc hm hτ (interior_subset hβ) (hneg β (interior_subset hβ))

/-- Injectivity of `phiFun c m τ f` on `feasibleBetaDomain c m τ f`. -/
theorem injOn_phiFun {c : ℝ} {m τ : Fin 4 → ℝ} {f : Fin 4 → Mom3 → ℝ} (hc : 0 < c)
    (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i) (hf_nonneg : ∀ i p, 0 ≤ f i p)
    (hf_int : ∀ i, Integrable (f i)) (hf_ne : ∀ i, ¬ f i =ᵐ[volume] 0)
    (hξ : xiFun c m (betaSharp c m τ f) ≠ 0) :
    Set.InjOn (phiFun c m τ f) (feasibleBetaDomain c m τ f) := by
  rcases xiFun_const_sign_on_feasibleBetaDomain hc hm hτ hf_nonneg hf_int hf_ne hξ with
    hpos | hneg
  · exact (strictMonoOn_phiFun_of_xiFun_pos hc hm hτ hf_nonneg hf_int hf_ne hξ hpos).injOn
  · exact (strictAntiOn_phiFun_of_xiFun_neg hc hm hτ hf_nonneg hf_int hf_ne hξ hneg).injOn

/-! ### Proposition 3.2 part (iii): boundary limits and range `(0, ∞)` -/

private def feeLo (c : ℝ) (m τ : Fin 4 → ℝ) (f : Fin 4 → Mom3 → ℝ) : ℝ :=
  max (-(nu c m τ 0 * ∫ p : Mom3, f 0 p / energy c (m 0) p))
    (-(nu c m τ 1 * ∫ p : Mom3, f 1 p / energy c (m 1) p))

private def feeHi (c : ℝ) (m τ : Fin 4 → ℝ) (f : Fin 4 → Mom3 → ℝ) : ℝ :=
  min (nu c m τ 2 * ∫ p : Mom3, f 2 p / energy c (m 2) p)
    (nu c m τ 3 * ∫ p : Mom3, f 3 p / energy c (m 3) p)

private lemma feeLo_neg {c : ℝ} {m τ : Fin 4 → ℝ} {f : Fin 4 → Mom3 → ℝ} (hc : 0 < c)
    (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i) (hf_nonneg : ∀ i p, 0 ≤ f i p)
    (hf_int : ∀ i, Integrable (f i)) (hf_ne : ∀ i, ¬ f i =ᵐ[volume] 0) :
    feeLo c m τ f < 0 :=
  max_lt
    (neg_lt_zero.mpr (mul_pos (nu_pos hc hm hτ 0)
      (integral_f_div_energy_pos hc (hm 0) (hf_nonneg 0) (hf_int 0) (hf_ne 0))))
    (neg_lt_zero.mpr (mul_pos (nu_pos hc hm hτ 1)
      (integral_f_div_energy_pos hc (hm 1) (hf_nonneg 1) (hf_int 1) (hf_ne 1))))

private lemma feeHi_pos {c : ℝ} {m τ : Fin 4 → ℝ} {f : Fin 4 → Mom3 → ℝ} (hc : 0 < c)
    (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i) (hf_nonneg : ∀ i p, 0 ≤ f i p)
    (hf_int : ∀ i, Integrable (f i)) (hf_ne : ∀ i, ¬ f i =ᵐ[volume] 0) :
    0 < feeHi c m τ f :=
  lt_min
    (mul_pos (nu_pos hc hm hτ 2)
      (integral_f_div_energy_pos hc (hm 2) (hf_nonneg 2) (hf_int 2) (hf_ne 2)))
    (mul_pos (nu_pos hc hm hτ 3)
      (integral_f_div_energy_pos hc (hm 3) (hf_nonneg 3) (hf_int 3) (hf_ne 3)))

private lemma xiFun_ne_zero_at_boundary_of_feasible {c : ℝ} {m τ : Fin 4 → ℝ}
    {f : Fin 4 → Mom3 → ℝ} (hc : 0 < c) (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i)
    (hf_nonneg : ∀ i p, 0 ≤ f i p) (hf_int : ∀ i, Integrable (f i))
    (hf_ne : ∀ i, ¬ f i =ᵐ[volume] 0) (hξ : xiFun c m (betaSharp c m τ f) ≠ 0)
    {b : ℝ} (hb_pos : 0 < b) {l : Filter ℝ} [l.NeBot] (hl_le : l ≤ 𝓝 b)
    (hl_mem : feasibleBetaDomain c m τ f ∈ l) : xiFun c m b ≠ 0 := by
  intro hb0
  have hnum_ne : zInvariant c m τ f - sigmaFun c m τ f b ≠ 0 := fun h0 ↦ hξ <|
    ((zInvariant_sub_sigmaFun_eq_zero_iff hc hm hτ hf_nonneg hf_int hf_ne hb_pos).mp h0) ▸ hb0
  let M : ℝ := max (-feeLo c m τ f) (feeHi c m τ f) + 1
  have hnum_lim : Tendsto (fun x ↦ |zInvariant c m τ f - sigmaFun c m τ f x|) l
      (𝓝 |zInvariant c m τ f - sigmaFun c m τ f b|) :=
    (((continuousOn_const.sub (continuousOn_sigmaFun hc hm)).continuousAt
      (Ioi_mem_nhds hb_pos)).abs.tendsto).mono_left hl_le
  have hxi_gt : Tendsto (fun x ↦ |xiFun c m x|) l (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa [hb0] using (((continuousOn_xiFun hc hm).continuousAt
        (Ioi_mem_nhds hb_pos)).abs.tendsto).mono_left hl_le)
      (by filter_upwards [hl_mem] with x hx
          exact abs_pos.mpr ((mem_feasibleBetaDomain c m τ f x).mp hx).2.1)
  have hq_lim : Tendsto (fun x ↦ |(zInvariant c m τ f - sigmaFun c m τ f x) / xiFun c m x|)
      l atTop :=
    ((hnum_lim.pos_mul_atTop (abs_pos.mpr hnum_ne)
      (tendsto_inv_nhdsGT_zero.comp hxi_gt)).congr fun x ↦ by
        simp only [Function.comp_apply, div_eq_mul_inv, abs_mul, abs_inv])
  obtain ⟨x, hqx, hx_mem⟩ := ((hq_lim.eventually (eventually_gt_atTop M)).and hl_mem).exists
  have hx := (mem_feasibleBetaDomain c m τ f x).mp hx_mem
  have hL := le_max_left (-feeLo c m τ f) (feeHi c m τ f)
  have hR := le_max_right (-feeLo c m τ f) (feeHi c m τ f)
  have hbound : |(zInvariant c m τ f - sigmaFun c m τ f x) / xiFun c m x| < M := by
    dsimp only [M, feeLo, feeHi] at hL hR ⊢
    exact abs_lt.mpr ⟨by linarith [hL, hx.2.2.1], by linarith [hR, hx.2.2.2]⟩
  linarith

private lemma tendsto_q_at_pos_point {c : ℝ} {m τ : Fin 4 → ℝ} {f : Fin 4 → Mom3 → ℝ}
    (hc : 0 < c) (hm : ∀ i, 0 < m i) {b : ℝ} (hb_pos : 0 < b) (hξb : xiFun c m b ≠ 0) :
    Tendsto (fun x ↦ (zInvariant c m τ f - sigmaFun c m τ f x) / xiFun c m x) (𝓝 b)
      (𝓝 ((zInvariant c m τ f - sigmaFun c m τ f b) / xiFun c m b)) :=
  (((continuousOn_const.sub (continuousOn_sigmaFun hc hm)).continuousAt
      (Ioi_mem_nhds hb_pos)).div
    ((continuousOn_xiFun hc hm).continuousAt (Ioi_mem_nhds hb_pos)) hξb).tendsto

private lemma tendsto_phiFun_of_tendsto_q_feeLo {c : ℝ} {m τ : Fin 4 → ℝ}
    {f : Fin 4 → Mom3 → ℝ} (hc : 0 < c) (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i)
    (hf_nonneg : ∀ i p, 0 ≤ f i p) (hf_int : ∀ i, Integrable (f i))
    (hf_ne : ∀ i, ¬ f i =ᵐ[volume] 0) {b : ℝ} (hb_pos : 0 < b) {l : Filter ℝ}
    (hl_le : l ≤ 𝓝 b)
    (hq : Tendsto (fun x ↦ (zInvariant c m τ f - sigmaFun c m τ f x) / xiFun c m x) l
      (𝓝 (feeLo c m τ f))) :
    Tendsto (phiFun c m τ f) l (𝓝 0) := by
  have hm_lim : Tendsto (mTildeProdRatio c m) l (𝓝 (mTildeProdRatio c m b)) :=
    (((continuousOn_mTildeProdRatio hc hm).continuousAt (Ioi_mem_nhds hb_pos)).tendsto).mono_left
      hl_le
  have hdiv : ∀ (i : Fin 4) (x : ℝ),
      (zInvariant c m τ f - sigmaFun c m τ f x) / (nu c m τ i * xiFun c m x) =
        ((zInvariant c m τ f - sigmaFun c m τ f x) / xiFun c m x) / nu c m τ i := fun i x ↦ by
    rw [mul_comm (nu c m τ i), div_div]
  have hB0 : Tendsto (bFactor c m τ f 0) l
      (𝓝 ((∫ p : Mom3, f 0 p / energy c (m 0) p) + feeLo c m τ f / nu c m τ 0)) := by
    rw [show bFactor c m τ f 0 = fun x ↦ (∫ p : Mom3, f 0 p / energy c (m 0) p) +
        ((zInvariant c m τ f - sigmaFun c m τ f x) / xiFun c m x) / nu c m τ 0 from
      funext fun x ↦ by rw [bFactor_zero, hdiv]]
    exact tendsto_const_nhds.add (hq.div_const _)
  have hB1 : Tendsto (bFactor c m τ f 1) l
      (𝓝 ((∫ p : Mom3, f 1 p / energy c (m 1) p) + feeLo c m τ f / nu c m τ 1)) := by
    rw [show bFactor c m τ f 1 = fun x ↦ (∫ p : Mom3, f 1 p / energy c (m 1) p) +
        ((zInvariant c m τ f - sigmaFun c m τ f x) / xiFun c m x) / nu c m τ 1 from
      funext fun x ↦ by rw [bFactor_one, hdiv]]
    exact tendsto_const_nhds.add (hq.div_const _)
  have hB2 : Tendsto (bFactor c m τ f 2) l
      (𝓝 ((∫ p : Mom3, f 2 p / energy c (m 2) p) - feeLo c m τ f / nu c m τ 2)) := by
    rw [show bFactor c m τ f 2 = fun x ↦ (∫ p : Mom3, f 2 p / energy c (m 2) p) -
        ((zInvariant c m τ f - sigmaFun c m τ f x) / xiFun c m x) / nu c m τ 2 from
      funext fun x ↦ by rw [bFactor_two, hdiv]]
    exact tendsto_const_nhds.sub (hq.div_const _)
  have hB3 : Tendsto (bFactor c m τ f 3) l
      (𝓝 ((∫ p : Mom3, f 3 p / energy c (m 3) p) - feeLo c m τ f / nu c m τ 3)) := by
    rw [show bFactor c m τ f 3 = fun x ↦ (∫ p : Mom3, f 3 p / energy c (m 3) p) -
        ((zInvariant c m τ f - sigmaFun c m τ f x) / xiFun c m x) / nu c m τ 3 from
      funext fun x ↦ by rw [bFactor_three, hdiv]]
    exact tendsto_const_nhds.sub (hq.div_const _)
  have h01 : ((∫ p : Mom3, f 0 p / energy c (m 0) p) + feeLo c m τ f / nu c m τ 0) *
      ((∫ p : Mom3, f 1 p / energy c (m 1) p) + feeLo c m τ f / nu c m τ 1) = 0 := by
    rcases max_choice (-(nu c m τ 0 * ∫ p : Mom3, f 0 p / energy c (m 0) p))
        (-(nu c m τ 1 * ∫ p : Mom3, f 1 p / energy c (m 1) p)) with hmax | hmax
    · have h0 : (∫ p : Mom3, f 0 p / energy c (m 0) p) + feeLo c m τ f / nu c m τ 0 = 0 := by
        dsimp only [feeLo]; rw [hmax]; field_simp [(nu_pos hc hm hτ 0).ne']; ring
      rw [h0, zero_mul]
    · have h1 : (∫ p : Mom3, f 1 p / energy c (m 1) p) + feeLo c m τ f / nu c m τ 1 = 0 := by
        dsimp only [feeLo]; rw [hmax]; field_simp [(nu_pos hc hm hτ 1).ne']; ring
      rw [h1, mul_zero]
  have hfee_neg : feeLo c m τ f < 0 := feeLo_neg hc hm hτ hf_nonneg hf_int hf_ne
  have h2_pos : 0 < (∫ p : Mom3, f 2 p / energy c (m 2) p) - feeLo c m τ f / nu c m τ 2 :=
    sub_pos.mpr ((div_neg_of_neg_of_pos hfee_neg (nu_pos hc hm hτ 2)).trans
      (integral_f_div_energy_pos hc (hm 2) (hf_nonneg 2) (hf_int 2) (hf_ne 2)))
  have h3_pos : 0 < (∫ p : Mom3, f 3 p / energy c (m 3) p) - feeLo c m τ f / nu c m τ 3 :=
    sub_pos.mpr ((div_neg_of_neg_of_pos hfee_neg (nu_pos hc hm hτ 3)).trans
      (integral_f_div_energy_pos hc (hm 3) (hf_nonneg 3) (hf_int 3) (hf_ne 3)))
  have hden_ne : ((∫ p : Mom3, f 2 p / energy c (m 2) p) - feeLo c m τ f / nu c m τ 2) *
      ((∫ p : Mom3, f 3 p / energy c (m 3) p) - feeLo c m τ f / nu c m τ 3) ≠ 0 :=
    (mul_pos h2_pos h3_pos).ne'
  have hratio := (hB0.mul hB1).div (hB2.mul hB3) hden_ne
  rw [h01, zero_div] at hratio
  simpa only [mul_zero] using
    (hm_lim.mul hratio).congr (fun x ↦ (phiFun_eq_mTildeProdRatio_mul_bFactor c m τ f x).symm)

private lemma tendsto_phiFun_of_tendsto_q_feeHi {c : ℝ} {m τ : Fin 4 → ℝ}
    {f : Fin 4 → Mom3 → ℝ} (hc : 0 < c) (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i)
    (hf_nonneg : ∀ i p, 0 ≤ f i p) (hf_int : ∀ i, Integrable (f i))
    (hf_ne : ∀ i, ¬ f i =ᵐ[volume] 0) {b : ℝ} (hb_pos : 0 < b) {l : Filter ℝ}
    (hl_le : l ≤ 𝓝 b) (hl_mem : feasibleBetaDomain c m τ f ∈ l)
    (hq : Tendsto (fun x ↦ (zInvariant c m τ f - sigmaFun c m τ f x) / xiFun c m x) l
      (𝓝 (feeHi c m τ f))) :
    Tendsto (phiFun c m τ f) l atTop := by
  have hm_lim : Tendsto (mTildeProdRatio c m) l (𝓝 (mTildeProdRatio c m b)) :=
    (((continuousOn_mTildeProdRatio hc hm).continuousAt (Ioi_mem_nhds hb_pos)).tendsto).mono_left
      hl_le
  have hdiv : ∀ (i : Fin 4) (x : ℝ),
      (zInvariant c m τ f - sigmaFun c m τ f x) / (nu c m τ i * xiFun c m x) =
        ((zInvariant c m τ f - sigmaFun c m τ f x) / xiFun c m x) / nu c m τ i := fun i x ↦ by
    rw [mul_comm (nu c m τ i), div_div]
  have hB0 : Tendsto (bFactor c m τ f 0) l
      (𝓝 ((∫ p : Mom3, f 0 p / energy c (m 0) p) + feeHi c m τ f / nu c m τ 0)) := by
    rw [show bFactor c m τ f 0 = fun x ↦ (∫ p : Mom3, f 0 p / energy c (m 0) p) +
        ((zInvariant c m τ f - sigmaFun c m τ f x) / xiFun c m x) / nu c m τ 0 from
      funext fun x ↦ by rw [bFactor_zero, hdiv]]
    exact tendsto_const_nhds.add (hq.div_const _)
  have hB1 : Tendsto (bFactor c m τ f 1) l
      (𝓝 ((∫ p : Mom3, f 1 p / energy c (m 1) p) + feeHi c m τ f / nu c m τ 1)) := by
    rw [show bFactor c m τ f 1 = fun x ↦ (∫ p : Mom3, f 1 p / energy c (m 1) p) +
        ((zInvariant c m τ f - sigmaFun c m τ f x) / xiFun c m x) / nu c m τ 1 from
      funext fun x ↦ by rw [bFactor_one, hdiv]]
    exact tendsto_const_nhds.add (hq.div_const _)
  have hB2 : Tendsto (bFactor c m τ f 2) l
      (𝓝 ((∫ p : Mom3, f 2 p / energy c (m 2) p) - feeHi c m τ f / nu c m τ 2)) := by
    rw [show bFactor c m τ f 2 = fun x ↦ (∫ p : Mom3, f 2 p / energy c (m 2) p) -
        ((zInvariant c m τ f - sigmaFun c m τ f x) / xiFun c m x) / nu c m τ 2 from
      funext fun x ↦ by rw [bFactor_two, hdiv]]
    exact tendsto_const_nhds.sub (hq.div_const _)
  have hB3 : Tendsto (bFactor c m τ f 3) l
      (𝓝 ((∫ p : Mom3, f 3 p / energy c (m 3) p) - feeHi c m τ f / nu c m τ 3)) := by
    rw [show bFactor c m τ f 3 = fun x ↦ (∫ p : Mom3, f 3 p / energy c (m 3) p) -
        ((zInvariant c m τ f - sigmaFun c m τ f x) / xiFun c m x) / nu c m τ 3 from
      funext fun x ↦ by rw [bFactor_three, hdiv]]
    exact tendsto_const_nhds.sub (hq.div_const _)
  have hfee_pos : 0 < feeHi c m τ f := feeHi_pos hc hm hτ hf_nonneg hf_int hf_ne
  have h0_pos : 0 < (∫ p : Mom3, f 0 p / energy c (m 0) p) + feeHi c m τ f / nu c m τ 0 :=
    add_pos (integral_f_div_energy_pos hc (hm 0) (hf_nonneg 0) (hf_int 0) (hf_ne 0))
      (div_pos hfee_pos (nu_pos hc hm hτ 0))
  have h1_pos : 0 < (∫ p : Mom3, f 1 p / energy c (m 1) p) + feeHi c m τ f / nu c m τ 1 :=
    add_pos (integral_f_div_energy_pos hc (hm 1) (hf_nonneg 1) (hf_int 1) (hf_ne 1))
      (div_pos hfee_pos (nu_pos hc hm hτ 1))
  have hnum_pos : 0 < mTildeProdRatio c m b *
      (((∫ p : Mom3, f 0 p / energy c (m 0) p) + feeHi c m τ f / nu c m τ 0) *
        ((∫ p : Mom3, f 1 p / energy c (m 1) p) + feeHi c m τ f / nu c m τ 1)) :=
    mul_pos (mTildeProdRatio_pos hc hm hb_pos) (mul_pos h0_pos h1_pos)
  have hnum_lim : Tendsto (fun x ↦ mTildeProdRatio c m x *
      (bFactor c m τ f 0 x * bFactor c m τ f 1 x)) l
      (𝓝 (mTildeProdRatio c m b *
        (((∫ p : Mom3, f 0 p / energy c (m 0) p) + feeHi c m τ f / nu c m τ 0) *
          ((∫ p : Mom3, f 1 p / energy c (m 1) p) + feeHi c m τ f / nu c m τ 1)))) :=
    hm_lim.mul (hB0.mul hB1)
  have h23 : ((∫ p : Mom3, f 2 p / energy c (m 2) p) - feeHi c m τ f / nu c m τ 2) *
      ((∫ p : Mom3, f 3 p / energy c (m 3) p) - feeHi c m τ f / nu c m τ 3) = 0 := by
    rcases min_choice (nu c m τ 2 * ∫ p : Mom3, f 2 p / energy c (m 2) p)
        (nu c m τ 3 * ∫ p : Mom3, f 3 p / energy c (m 3) p) with hmin | hmin
    · have h2 : (∫ p : Mom3, f 2 p / energy c (m 2) p) - feeHi c m τ f / nu c m τ 2 = 0 := by
        dsimp only [feeHi]; rw [hmin]; field_simp [(nu_pos hc hm hτ 2).ne']; ring
      rw [h2, zero_mul]
    · have h3 : (∫ p : Mom3, f 3 p / energy c (m 3) p) - feeHi c m τ f / nu c m τ 3 = 0 := by
        dsimp only [feeHi]; rw [hmin]; field_simp [(nu_pos hc hm hτ 3).ne']; ring
      rw [h3, mul_zero]
  have hden_lim : Tendsto (fun x ↦ bFactor c m τ f 2 x * bFactor c m τ f 3 x) l (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa only [h23] using hB2.mul hB3)
      (by filter_upwards [hl_mem] with x hx
          exact mul_pos (bFactor_pos hc hm hτ 2 hx) (bFactor_pos hc hm hτ 3 hx))
  refine (hnum_lim.pos_mul_atTop hnum_pos
    (tendsto_inv_nhdsGT_zero.comp hden_lim)).congr fun x ↦ ?_
  rw [Function.comp_apply, phiFun_eq_mTildeProdRatio_mul_bFactor, div_eq_mul_inv, mul_assoc]

private lemma q_monotoneOn_Icc {c : ℝ} {m τ : Fin 4 → ℝ} {f : Fin 4 → Mom3 → ℝ}
    (hc : 0 < c) (hm : ∀ i, 0 < m i) {a b : ℝ} (ha : 0 < a)
    (hIoo : Ioo a b ⊆ feasibleBetaDomain c m τ f) (hξa : xiFun c m a ≠ 0)
    (hξb : xiFun c m b ≠ 0) (hpos : ∀ x ∈ Ioo a b, 0 < xiFun c m x) :
    MonotoneOn (fun x ↦ (zInvariant c m τ f - sigmaFun c m τ f x) / xiFun c m x)
      (Icc a b) := by
  have hxi : ∀ x ∈ Icc a b, xiFun c m x ≠ 0 := fun x hx ↦
    (eq_or_lt_of_le hx.1).elim (fun h ↦ h ▸ hξa) fun h1 ↦
      (eq_or_lt_of_le hx.2).elim (fun h ↦ h ▸ hξb) fun h2 ↦ (hpos x ⟨h1, h2⟩).ne'
  have hcont : ContinuousOn (fun x ↦ (zInvariant c m τ f - sigmaFun c m τ f x) / xiFun c m x)
      (Icc a b) :=
    ((continuousOn_const.sub (continuousOn_sigmaFun hc hm)).mono
      fun _ (hx : _ ∈ Icc a b) ↦ mem_Ioi.mpr (ha.trans_le hx.1)).div
      ((continuousOn_xiFun hc hm).mono fun _ (hx : _ ∈ Icc a b) ↦
        mem_Ioi.mpr (ha.trans_le hx.1)) hxi
  refine monotoneOn_of_deriv_nonneg (convex_Icc a b) hcont ?_ ?_
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_zSubSigma_div_xiFun hc hm (ha.trans hx.1)
      (hpos x hx).ne').differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [(hasDerivAt_zSubSigma_div_xiFun hc hm (ha.trans hx.1) (hpos x hx).ne').deriv]
    exact (div_pos (kAuxFun_pos hc hm (hIoo hx)) (hpos x hx)).le

private lemma q_antitoneOn_Icc {c : ℝ} {m τ : Fin 4 → ℝ} {f : Fin 4 → Mom3 → ℝ}
    (hc : 0 < c) (hm : ∀ i, 0 < m i) {a b : ℝ} (ha : 0 < a)
    (hIoo : Ioo a b ⊆ feasibleBetaDomain c m τ f) (hξa : xiFun c m a ≠ 0)
    (hξb : xiFun c m b ≠ 0) (hneg : ∀ x ∈ Ioo a b, xiFun c m x < 0) :
    AntitoneOn (fun x ↦ (zInvariant c m τ f - sigmaFun c m τ f x) / xiFun c m x)
      (Icc a b) := by
  have hxi : ∀ x ∈ Icc a b, xiFun c m x ≠ 0 := fun x hx ↦
    (eq_or_lt_of_le hx.1).elim (fun h ↦ h ▸ hξa) fun h1 ↦
      (eq_or_lt_of_le hx.2).elim (fun h ↦ h ▸ hξb) fun h2 ↦ (hneg x ⟨h1, h2⟩).ne
  have hcont : ContinuousOn (fun x ↦ (zInvariant c m τ f - sigmaFun c m τ f x) / xiFun c m x)
      (Icc a b) :=
    ((continuousOn_const.sub (continuousOn_sigmaFun hc hm)).mono
      fun _ (hx : _ ∈ Icc a b) ↦ mem_Ioi.mpr (ha.trans_le hx.1)).div
      ((continuousOn_xiFun hc hm).mono fun _ (hx : _ ∈ Icc a b) ↦
        mem_Ioi.mpr (ha.trans_le hx.1)) hxi
  refine antitoneOn_of_deriv_nonpos (convex_Icc a b) hcont ?_ ?_
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_zSubSigma_div_xiFun hc hm (ha.trans hx.1)
      (hneg x hx).ne).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [(hasDerivAt_zSubSigma_div_xiFun hc hm (ha.trans hx.1) (hneg x hx).ne).deriv]
    exact (div_neg_of_pos_of_neg (kAuxFun_pos hc hm (hIoo hx)) (hneg x hx)).le

private lemma tendsto_q_nhdsGT_left_of_mono {c : ℝ} {m τ : Fin 4 → ℝ} {f : Fin 4 → Mom3 → ℝ}
    (hc : 0 < c) (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i) (hf_nonneg : ∀ i p, 0 ≤ f i p)
    (hf_int : ∀ i, Integrable (f i)) (hf_ne : ∀ i, ¬ f i =ᵐ[volume] 0)
    (hξ : xiFun c m (betaSharp c m τ f) ≠ 0) {βl b : ℝ} (hβl_pos : 0 < βl) (hlt : βl < b)
    (hb : b ≤ betaSharp c m τ f) (hβl_not : βl ∉ feasibleBetaDomain c m τ f)
    (hIoo : Ioo βl b ⊆ feasibleBetaDomain c m τ f) (hξb : xiFun c m b ≠ 0)
    (hpos : ∀ x ∈ Ioo βl b, 0 < xiFun c m x) :
    Tendsto (fun x ↦ (zInvariant c m τ f - sigmaFun c m τ f x) / xiFun c m x) (𝓝[>] βl)
      (𝓝 (feeLo c m τ f)) := by
  let q : ℝ → ℝ := fun x ↦ (zInvariant c m τ f - sigmaFun c m τ f x) / xiFun c m x
  have hξl : xiFun c m βl ≠ 0 := xiFun_ne_zero_at_boundary_of_feasible hc hm hτ hf_nonneg
    hf_int hf_ne hξ hβl_pos nhdsWithin_le_nhds
    (mem_of_superset (Ioo_mem_nhdsGT hlt) hIoo)
  have hmono := q_monotoneOn_Icc (τ := τ) (f := f) hc hm hβl_pos hIoo hξl hξb hpos
  have hb_nonneg : zInvariant c m τ f - sigmaFun c m τ f b ≤ 0 := by
    rcases eq_or_lt_of_le hb with rfl | hblt
    · exact (zInvariant_sub_sigmaFun_betaSharp hc hm hτ hf_nonneg hf_int hf_ne).le
    · have := (zInvariant_sub_sigmaFun_pos_iff hc hm hτ hf_nonneg hf_int hf_ne
        (hβl_pos.trans hlt)).not.mpr (not_lt.mpr hb)
      linarith
  have hqb_le : q b ≤ 0 := by
    have hqb_sign : 0 ≤ xiFun c m b := by
      have ht : Tendsto (xiFun c m) (𝓝[<] b) (𝓝 (xiFun c m b)) :=
        (((continuousOn_xiFun hc hm).continuousAt
          (Ioi_mem_nhds (hβl_pos.trans hlt))).tendsto).mono_left nhdsWithin_le_nhds
      exact ge_of_tendsto ht
        (by filter_upwards [Ioo_mem_nhdsLT hlt] with x hx; exact (hpos x hx).le)
    exact div_nonpos_of_nonpos_of_nonneg hb_nonneg hqb_sign
  have hql_lt : q βl < feeHi c m τ f :=
    (hmono ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt.le).trans_lt
      (hqb_le.trans_lt (feeHi_pos hc hm hτ hf_nonneg hf_int hf_ne))
  have hql_le : q βl ≤ feeLo c m τ f := by_contra fun hgt ↦
    hβl_not ((mem_feasibleBetaDomain c m τ f βl).mpr ⟨hβl_pos, hξl, not_le.mp hgt, hql_lt⟩)
  have hlim : Tendsto q (𝓝[>] βl) (𝓝 (q βl)) :=
    (tendsto_q_at_pos_point hc hm hβl_pos hξl).mono_left nhdsWithin_le_nhds
  have hle_ql : feeLo c m τ f ≤ q βl := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT hlt] with x hx
    exact ((mem_feasibleBetaDomain c m τ f x).mp (hIoo hx)).2.2.1.le
  have heq : q βl = feeLo c m τ f := le_antisymm hql_le hle_ql
  rwa [← heq]

private lemma tendsto_q_nhdsGT_left_of_anti {c : ℝ} {m τ : Fin 4 → ℝ} {f : Fin 4 → Mom3 → ℝ}
    (hc : 0 < c) (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i) (hf_nonneg : ∀ i p, 0 ≤ f i p)
    (hf_int : ∀ i, Integrable (f i)) (hf_ne : ∀ i, ¬ f i =ᵐ[volume] 0)
    (hξ : xiFun c m (betaSharp c m τ f) ≠ 0) {βl b : ℝ} (hβl_pos : 0 < βl) (hlt : βl < b)
    (hb : b ≤ betaSharp c m τ f) (hβl_not : βl ∉ feasibleBetaDomain c m τ f)
    (hIoo : Ioo βl b ⊆ feasibleBetaDomain c m τ f) (hξb : xiFun c m b ≠ 0)
    (hneg : ∀ x ∈ Ioo βl b, xiFun c m x < 0) :
    Tendsto (fun x ↦ (zInvariant c m τ f - sigmaFun c m τ f x) / xiFun c m x) (𝓝[>] βl)
      (𝓝 (feeHi c m τ f)) := by
  let q : ℝ → ℝ := fun x ↦ (zInvariant c m τ f - sigmaFun c m τ f x) / xiFun c m x
  have hξl : xiFun c m βl ≠ 0 := xiFun_ne_zero_at_boundary_of_feasible hc hm hτ hf_nonneg
    hf_int hf_ne hξ hβl_pos nhdsWithin_le_nhds
    (mem_of_superset (Ioo_mem_nhdsGT hlt) hIoo)
  have hanti := q_antitoneOn_Icc (τ := τ) (f := f) hc hm hβl_pos hIoo hξl hξb hneg
  have hb_nonneg : zInvariant c m τ f - sigmaFun c m τ f b ≤ 0 := by
    rcases eq_or_lt_of_le hb with rfl | hblt
    · exact (zInvariant_sub_sigmaFun_betaSharp hc hm hτ hf_nonneg hf_int hf_ne).le
    · have := (zInvariant_sub_sigmaFun_pos_iff hc hm hτ hf_nonneg hf_int hf_ne
        (hβl_pos.trans hlt)).not.mpr (not_lt.mpr hb)
      linarith
  have hqb_nonneg : 0 ≤ q b := by
    have hqb_sign : xiFun c m b ≤ 0 := by
      have ht : Tendsto (xiFun c m) (𝓝[<] b) (𝓝 (xiFun c m b)) :=
        (((continuousOn_xiFun hc hm).continuousAt
          (Ioi_mem_nhds (hβl_pos.trans hlt))).tendsto).mono_left nhdsWithin_le_nhds
      exact le_of_tendsto ht
        (by filter_upwards [Ioo_mem_nhdsLT hlt] with x hx; exact (hneg x hx).le)
    exact div_nonneg_of_nonpos hb_nonneg hqb_sign
  have hql_gt : feeLo c m τ f < q βl :=
    (feeLo_neg hc hm hτ hf_nonneg hf_int hf_ne).trans_le
      (hqb_nonneg.trans (hanti ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt.le))
  have hql_ge : feeHi c m τ f ≤ q βl := by_contra fun hlt' ↦
    hβl_not ((mem_feasibleBetaDomain c m τ f βl).mpr ⟨hβl_pos, hξl, hql_gt, not_le.mp hlt'⟩)
  have hlim : Tendsto q (𝓝[>] βl) (𝓝 (q βl)) :=
    (tendsto_q_at_pos_point hc hm hβl_pos hξl).mono_left nhdsWithin_le_nhds
  have hql_le : q βl ≤ feeHi c m τ f := by
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT hlt] with x hx
    exact ((mem_feasibleBetaDomain c m τ f x).mp (hIoo hx)).2.2.2.le
  have heq : q βl = feeHi c m τ f := le_antisymm hql_le hql_ge
  rwa [← heq]

/-- Sign positivity of `ξ` on unbounded `D_β = (sInf D_β, ∞)` when `0 < Δm`. -/
theorem xiFun_pos_on_feasibleBetaDomain_of_massDefect_pos {c : ℝ} {m τ : Fin 4 → ℝ}
    {f : Fin 4 → Mom3 → ℝ} (hc : 0 < c) (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i)
    (hf_nonneg : ∀ i p, 0 ≤ f i p) (hf_int : ∀ i, Integrable (f i))
    (hf_ne : ∀ i, ¬ f i =ᵐ[volume] 0) (hξ : xiFun c m (betaSharp c m τ f) ≠ 0)
    (hunbdd : ¬ BddAbove (feasibleBetaDomain c m τ f)) (hΔ : 0 < massDefect m) :
    ∀ β ∈ feasibleBetaDomain c m τ f, 0 < xiFun c m β := by
  rcases xiFun_const_sign_on_feasibleBetaDomain hc hm hτ hf_nonneg hf_int hf_ne hξ with
    hpos | hneg
  · exact hpos
  · exfalso
    rcases feasibleBetaDomain_eq_interval hc hm hτ hf_nonneg hf_int hf_ne hξ with
      ⟨hbdd, _⟩ | ⟨_, heq, _⟩
    · exact hunbdd hbdd
    · have hnp : c * massDefect m ≤ 0 :=
        le_of_tendsto (tendsto_xiFun_atTop hc hm) (eventually_atTop.mpr
          ⟨sInf (feasibleBetaDomain c m τ f) + 1, fun β hβ ↦
            (hneg β (by rw [heq]; exact mem_Ioi.mpr (by linarith))).le⟩)
      linarith [mul_pos hc hΔ]

/-- Sign negativity of `ξ` on unbounded `D_β = (sInf D_β, ∞)` when `Δm < 0`. -/
theorem xiFun_neg_on_feasibleBetaDomain_of_massDefect_neg {c : ℝ} {m τ : Fin 4 → ℝ}
    {f : Fin 4 → Mom3 → ℝ} (hc : 0 < c) (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i)
    (hf_nonneg : ∀ i p, 0 ≤ f i p) (hf_int : ∀ i, Integrable (f i))
    (hf_ne : ∀ i, ¬ f i =ᵐ[volume] 0) (hξ : xiFun c m (betaSharp c m τ f) ≠ 0)
    (hunbdd : ¬ BddAbove (feasibleBetaDomain c m τ f)) (hΔ : massDefect m < 0) :
    ∀ β ∈ feasibleBetaDomain c m τ f, xiFun c m β < 0 := by
  rcases xiFun_const_sign_on_feasibleBetaDomain hc hm hτ hf_nonneg hf_int hf_ne hξ with
    hpos | hneg
  · exfalso
    rcases feasibleBetaDomain_eq_interval hc hm hτ hf_nonneg hf_int hf_ne hξ with
      ⟨hbdd, _⟩ | ⟨_, heq, _⟩
    · exact hunbdd hbdd
    · have hnn : 0 ≤ c * massDefect m :=
        ge_of_tendsto (tendsto_xiFun_atTop hc hm) (eventually_atTop.mpr
          ⟨sInf (feasibleBetaDomain c m τ f) + 1, fun β hβ ↦
            (hpos β (by rw [heq]; exact mem_Ioi.mpr (by linarith))).le⟩)
      linarith [mul_neg_of_pos_of_neg hc hΔ]
  · exact hneg

/-- Left boundary limit `Φ(β̃) → 0` as `β̃ → (sInf D_β)⁺` in the bounded case with `ξ > 0`. -/
theorem tendsto_phiFun_nhdsGT_sInf_of_bddAbove_pos {c : ℝ} {m τ : Fin 4 → ℝ}
    {f : Fin 4 → Mom3 → ℝ} (hc : 0 < c) (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i)
    (hf_nonneg : ∀ i p, 0 ≤ f i p) (hf_int : ∀ i, Integrable (f i))
    (hf_ne : ∀ i, ¬ f i =ᵐ[volume] 0) (hξ : xiFun c m (betaSharp c m τ f) ≠ 0)
    (hbdd : BddAbove (feasibleBetaDomain c m τ f))
    (hpos : ∀ β ∈ feasibleBetaDomain c m τ f, 0 < xiFun c m β) :
    Tendsto (phiFun c m τ f) (𝓝[>] sInf (feasibleBetaDomain c m τ f)) (𝓝 0) := by
  rcases feasibleBetaDomain_eq_interval hc hm hτ hf_nonneg hf_int hf_ne hξ with
    ⟨_, heq, hβl_pos, hβl_lt, hβr_gt⟩ | ⟨hunbdd, _⟩
  · have hβl_not : sInf (feasibleBetaDomain c m τ f) ∉ feasibleBetaDomain c m τ f :=
      fun h ↦ lt_irrefl _ (heq.subset h).1
    have hIoo : Ioo (sInf (feasibleBetaDomain c m τ f)) (betaSharp c m τ f) ⊆
        feasibleBetaDomain c m τ f := fun _ hx ↦ heq.symm.subset ⟨hx.1, hx.2.trans hβr_gt⟩
    have hq := tendsto_q_nhdsGT_left_of_mono hc hm hτ hf_nonneg hf_int hf_ne hξ hβl_pos
      hβl_lt le_rfl hβl_not hIoo hξ (fun x hx ↦ hpos x (hIoo hx))
    exact tendsto_phiFun_of_tendsto_q_feeLo hc hm hτ hf_nonneg hf_int hf_ne hβl_pos
      nhdsWithin_le_nhds hq
  · exact absurd hbdd hunbdd

/-- Right boundary limit `Φ(β̃) → +∞` as `β̃ → (sSup D_β)⁻` in the bounded case with `ξ > 0`. -/
theorem tendsto_phiFun_nhdsLT_sSup_of_bddAbove_pos {c : ℝ} {m τ : Fin 4 → ℝ}
    {f : Fin 4 → Mom3 → ℝ} (hc : 0 < c) (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i)
    (hf_nonneg : ∀ i p, 0 ≤ f i p) (hf_int : ∀ i, Integrable (f i))
    (hf_ne : ∀ i, ¬ f i =ᵐ[volume] 0) (hξ : xiFun c m (betaSharp c m τ f) ≠ 0)
    (hbdd : BddAbove (feasibleBetaDomain c m τ f))
    (hpos : ∀ β ∈ feasibleBetaDomain c m τ f, 0 < xiFun c m β) :
    Tendsto (phiFun c m τ f) (𝓝[<] sSup (feasibleBetaDomain c m τ f)) atTop := by
  rcases feasibleBetaDomain_eq_interval hc hm hτ hf_nonneg hf_int hf_ne hξ with
    ⟨_, heq, hβl_pos, hβl_lt, hβr_gt⟩ | ⟨hunbdd, _⟩
  · let βl := sInf (feasibleBetaDomain c m τ f)
    let βr := sSup (feasibleBetaDomain c m τ f)
    have hβlr : βl < βr := hβl_lt.trans hβr_gt
    have hβr_pos : 0 < βr := hβl_pos.trans hβlr
    have hβr_not : βr ∉ feasibleBetaDomain c m τ f := fun h ↦ lt_irrefl _ (heq.subset h).2
    have hIoo : Ioo βl βr ⊆ feasibleBetaDomain c m τ f := heq.symm.subset
    have hξl : xiFun c m βl ≠ 0 := xiFun_ne_zero_at_boundary_of_feasible hc hm hτ hf_nonneg
      hf_int hf_ne hξ hβl_pos nhdsWithin_le_nhds
      (mem_of_superset (Ioo_mem_nhdsGT hβlr) hIoo)
    have hξr : xiFun c m βr ≠ 0 := xiFun_ne_zero_at_boundary_of_feasible hc hm hτ hf_nonneg
      hf_int hf_ne hξ hβr_pos nhdsWithin_le_nhds
      (mem_of_superset (Ioo_mem_nhdsLT hβlr) hIoo)
    have hmono := q_monotoneOn_Icc (τ := τ) (f := f) hc hm hβl_pos hIoo hξl hξr
      (fun x hx ↦ hpos x (hIoo hx))
    let q : ℝ → ℝ := fun x ↦ (zInvariant c m τ f - sigmaFun c m τ f x) / xiFun c m x
    have hqs : q (betaSharp c m τ f) = 0 := by
      dsimp only [q]
      rw [zInvariant_sub_sigmaFun_betaSharp hc hm hτ hf_nonneg hf_int hf_ne, zero_div]
    have hqr_gt : feeLo c m τ f < q βr := (feeLo_neg hc hm hτ hf_nonneg hf_int hf_ne).trans_le
      (hqs ▸ hmono ⟨hβl_lt.le, hβr_gt.le⟩ ⟨hβlr.le, le_rfl⟩ hβr_gt.le)
    have hqr_ge : feeHi c m τ f ≤ q βr := by_contra fun hlt ↦
      hβr_not ((mem_feasibleBetaDomain c m τ f βr).mpr ⟨hβr_pos, hξr, hqr_gt, not_le.mp hlt⟩)
    have hlim : Tendsto q (𝓝[<] βr) (𝓝 (q βr)) :=
      (tendsto_q_at_pos_point hc hm hβr_pos hξr).mono_left nhdsWithin_le_nhds
    have hqr_le : q βr ≤ feeHi c m τ f := by
      refine le_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsLT hβlr] with x hx
      exact ((mem_feasibleBetaDomain c m τ f x).mp (hIoo hx)).2.2.2.le
    have hqr_eq : q βr = feeHi c m τ f := le_antisymm hqr_le hqr_ge
    exact tendsto_phiFun_of_tendsto_q_feeHi hc hm hτ hf_nonneg hf_int hf_ne hβr_pos
      nhdsWithin_le_nhds (mem_of_superset (Ioo_mem_nhdsLT hβlr) hIoo) (hqr_eq ▸ hlim)
  · exact absurd hbdd hunbdd

/-- Left boundary limit `Φ(β̃) → +∞` as `β̃ → (sInf D_β)⁺` in the bounded case with `ξ < 0`. -/
theorem tendsto_phiFun_nhdsGT_sInf_of_bddAbove_neg {c : ℝ} {m τ : Fin 4 → ℝ}
    {f : Fin 4 → Mom3 → ℝ} (hc : 0 < c) (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i)
    (hf_nonneg : ∀ i p, 0 ≤ f i p) (hf_int : ∀ i, Integrable (f i))
    (hf_ne : ∀ i, ¬ f i =ᵐ[volume] 0) (hξ : xiFun c m (betaSharp c m τ f) ≠ 0)
    (hbdd : BddAbove (feasibleBetaDomain c m τ f))
    (hneg : ∀ β ∈ feasibleBetaDomain c m τ f, xiFun c m β < 0) :
    Tendsto (phiFun c m τ f) (𝓝[>] sInf (feasibleBetaDomain c m τ f)) atTop := by
  rcases feasibleBetaDomain_eq_interval hc hm hτ hf_nonneg hf_int hf_ne hξ with
    ⟨_, heq, hβl_pos, hβl_lt, hβr_gt⟩ | ⟨hunbdd, _⟩
  · have hβl_not : sInf (feasibleBetaDomain c m τ f) ∉ feasibleBetaDomain c m τ f :=
      fun h ↦ lt_irrefl _ (heq.subset h).1
    have hIoo : Ioo (sInf (feasibleBetaDomain c m τ f)) (betaSharp c m τ f) ⊆
        feasibleBetaDomain c m τ f := fun _ hx ↦ heq.symm.subset ⟨hx.1, hx.2.trans hβr_gt⟩
    have hq := tendsto_q_nhdsGT_left_of_anti hc hm hτ hf_nonneg hf_int hf_ne hξ hβl_pos
      hβl_lt le_rfl hβl_not hIoo hξ (fun x hx ↦ hneg x (hIoo hx))
    exact tendsto_phiFun_of_tendsto_q_feeHi hc hm hτ hf_nonneg hf_int hf_ne hβl_pos
      nhdsWithin_le_nhds (mem_of_superset (Ioo_mem_nhdsGT hβl_lt) hIoo) hq
  · exact absurd hbdd hunbdd

/-- Right boundary limit `Φ(β̃) → 0` as `β̃ → (sSup D_β)⁻` in the bounded case with `ξ < 0`. -/
theorem tendsto_phiFun_nhdsLT_sSup_of_bddAbove_neg {c : ℝ} {m τ : Fin 4 → ℝ}
    {f : Fin 4 → Mom3 → ℝ} (hc : 0 < c) (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i)
    (hf_nonneg : ∀ i p, 0 ≤ f i p) (hf_int : ∀ i, Integrable (f i))
    (hf_ne : ∀ i, ¬ f i =ᵐ[volume] 0) (hξ : xiFun c m (betaSharp c m τ f) ≠ 0)
    (hbdd : BddAbove (feasibleBetaDomain c m τ f))
    (hneg : ∀ β ∈ feasibleBetaDomain c m τ f, xiFun c m β < 0) :
    Tendsto (phiFun c m τ f) (𝓝[<] sSup (feasibleBetaDomain c m τ f)) (𝓝 0) := by
  rcases feasibleBetaDomain_eq_interval hc hm hτ hf_nonneg hf_int hf_ne hξ with
    ⟨_, heq, hβl_pos, hβl_lt, hβr_gt⟩ | ⟨hunbdd, _⟩
  · let βl := sInf (feasibleBetaDomain c m τ f)
    let βr := sSup (feasibleBetaDomain c m τ f)
    have hβlr : βl < βr := hβl_lt.trans hβr_gt
    have hβr_pos : 0 < βr := hβl_pos.trans hβlr
    have hβr_not : βr ∉ feasibleBetaDomain c m τ f := fun h ↦ lt_irrefl _ (heq.subset h).2
    have hIoo : Ioo βl βr ⊆ feasibleBetaDomain c m τ f := heq.symm.subset
    have hξl : xiFun c m βl ≠ 0 := xiFun_ne_zero_at_boundary_of_feasible hc hm hτ hf_nonneg
      hf_int hf_ne hξ hβl_pos nhdsWithin_le_nhds
      (mem_of_superset (Ioo_mem_nhdsGT hβlr) hIoo)
    have hξr : xiFun c m βr ≠ 0 := xiFun_ne_zero_at_boundary_of_feasible hc hm hτ hf_nonneg
      hf_int hf_ne hξ hβr_pos nhdsWithin_le_nhds
      (mem_of_superset (Ioo_mem_nhdsLT hβlr) hIoo)
    have hanti := q_antitoneOn_Icc (τ := τ) (f := f) hc hm hβl_pos hIoo hξl hξr
      (fun x hx ↦ hneg x (hIoo hx))
    let q : ℝ → ℝ := fun x ↦ (zInvariant c m τ f - sigmaFun c m τ f x) / xiFun c m x
    have hqs : q (betaSharp c m τ f) = 0 := by
      dsimp only [q]
      rw [zInvariant_sub_sigmaFun_betaSharp hc hm hτ hf_nonneg hf_int hf_ne, zero_div]
    have hqr_lt : q βr < feeHi c m τ f := by
      have hle : q βr ≤ q (betaSharp c m τ f) :=
        hanti ⟨hβl_lt.le, hβr_gt.le⟩ ⟨hβlr.le, le_rfl⟩ hβr_gt.le
      have h0 : q (betaSharp c m τ f) < feeHi c m τ f := by
        rw [hqs]; exact feeHi_pos hc hm hτ hf_nonneg hf_int hf_ne
      exact hle.trans_lt h0
    have hqr_le : q βr ≤ feeLo c m τ f := by_contra fun hgt ↦
      hβr_not ((mem_feasibleBetaDomain c m τ f βr).mpr ⟨hβr_pos, hξr, not_le.mp hgt, hqr_lt⟩)
    have hlim : Tendsto q (𝓝[<] βr) (𝓝 (q βr)) :=
      (tendsto_q_at_pos_point hc hm hβr_pos hξr).mono_left nhdsWithin_le_nhds
    have hqr_ge : feeLo c m τ f ≤ q βr := by
      refine ge_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsLT hβlr] with x hx
      exact ((mem_feasibleBetaDomain c m τ f x).mp (hIoo hx)).2.2.1.le
    have hqr_eq : q βr = feeLo c m τ f := le_antisymm hqr_le hqr_ge
    exact tendsto_phiFun_of_tendsto_q_feeLo hc hm hτ hf_nonneg hf_int hf_ne hβr_pos
      nhdsWithin_le_nhds (hqr_eq ▸ hlim)
  · exact absurd hbdd hunbdd

/-- Left boundary limit `Φ(β̃) → 0` as `β̃ → (sInf D_β)⁺` in the unbounded case `Δm > 0`. -/
theorem tendsto_phiFun_nhdsGT_sInf_of_massDefect_pos {c : ℝ} {m τ : Fin 4 → ℝ}
    {f : Fin 4 → Mom3 → ℝ} (hc : 0 < c) (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i)
    (hf_nonneg : ∀ i p, 0 ≤ f i p) (hf_int : ∀ i, Integrable (f i))
    (hf_ne : ∀ i, ¬ f i =ᵐ[volume] 0) (hξ : xiFun c m (betaSharp c m τ f) ≠ 0)
    (hunbdd : ¬ BddAbove (feasibleBetaDomain c m τ f)) (hΔ : 0 < massDefect m) :
    Tendsto (phiFun c m τ f) (𝓝[>] sInf (feasibleBetaDomain c m τ f)) (𝓝 0) := by
  rcases feasibleBetaDomain_eq_interval hc hm hτ hf_nonneg hf_int hf_ne hξ with
    ⟨hbdd, _⟩ | ⟨_, heq, hβl_pos, hβl_lt, _⟩
  · exact absurd hbdd hunbdd
  · have hpos := xiFun_pos_on_feasibleBetaDomain_of_massDefect_pos hc hm hτ hf_nonneg hf_int
      hf_ne hξ hunbdd hΔ
    have hβl_not : sInf (feasibleBetaDomain c m τ f) ∉ feasibleBetaDomain c m τ f :=
      fun h ↦ lt_irrefl _ (heq.subset h)
    have hIoo : Ioo (sInf (feasibleBetaDomain c m τ f)) (betaSharp c m τ f) ⊆
        feasibleBetaDomain c m τ f := fun _ hx ↦ heq.symm.subset hx.1
    have hq := tendsto_q_nhdsGT_left_of_mono hc hm hτ hf_nonneg hf_int hf_ne hξ hβl_pos
      hβl_lt le_rfl hβl_not hIoo hξ (fun x hx ↦ hpos x (hIoo hx))
    exact tendsto_phiFun_of_tendsto_q_feeLo hc hm hτ hf_nonneg hf_int hf_ne hβl_pos
      nhdsWithin_le_nhds hq

/-- Right boundary limit `Φ(β̃) → +∞` as `β̃ → +∞` in the unbounded case `Δm > 0`. -/
theorem tendsto_phiFun_atTop_of_massDefect_pos {c : ℝ} {m τ : Fin 4 → ℝ}
    {f : Fin 4 → Mom3 → ℝ} (hc : 0 < c) (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i)
    (hf_nonneg : ∀ i p, 0 ≤ f i p) (hf_int : ∀ i, Integrable (f i))
    (hf_ne : ∀ i, ¬ f i =ᵐ[volume] 0) (hξ : xiFun c m (betaSharp c m τ f) ≠ 0)
    (hunbdd : ¬ BddAbove (feasibleBetaDomain c m τ f)) (hΔ : 0 < massDefect m) :
    Tendsto (phiFun c m τ f) atTop atTop := by
  rcases feasibleBetaDomain_eq_interval hc hm hτ hf_nonneg hf_int hf_ne hξ with
    ⟨hbdd, _⟩ | ⟨_, heq, _, hβl_lt, _⟩
  · exact absurd hbdd hunbdd
  · have hpos := xiFun_pos_on_feasibleBetaDomain_of_massDefect_pos hc hm hτ hf_nonneg hf_int
      hf_ne hξ hunbdd hΔ
    let I : Fin 4 → ℝ := fun i ↦ ∫ p : Mom3, f i p / energy c (m i) p
    have hI_pos : ∀ i : Fin 4, 0 < I i := fun i ↦
      integral_f_div_energy_pos hc (hm i) (hf_nonneg i) (hf_int i) (hf_ne i)
    let C : ℝ := (I 0 * I 1) / (I 2 * I 3)
    have hC_pos : 0 < C := div_pos (mul_pos (hI_pos 0) (hI_pos 1)) (mul_pos (hI_pos 2) (hI_pos 3))
    have hlim : Tendsto (fun β ↦ C * mTildeProdRatio c m β) atTop atTop :=
      (tendsto_mTildeProdRatio_atTop_of_pos hc hm hΔ).const_mul_atTop hC_pos
    refine tendsto_atTop_mono' atTop ?_ hlim
    filter_upwards [eventually_ge_atTop (betaSharp c m τ f)] with β hβ_ge
    have hβ_mem : β ∈ feasibleBetaDomain c m τ f :=
      heq.symm.subset (mem_Ioi.mpr (hβl_lt.trans_le hβ_ge))
    have hβ_pos : 0 < β := ((mem_feasibleBetaDomain c m τ f β).mp hβ_mem).1
    have hnum_nonneg : 0 ≤ zInvariant c m τ f - sigmaFun c m τ f β := by
      rcases eq_or_lt_of_le hβ_ge with rfl | hgt
      · exact (zInvariant_sub_sigmaFun_betaSharp hc hm hτ hf_nonneg hf_int hf_ne).ge
      · exact ((zInvariant_sub_sigmaFun_pos_iff hc hm hτ hf_nonneg hf_int hf_ne hβ_pos).mpr
          hgt).le
    have hq_nonneg : 0 ≤ (zInvariant c m τ f - sigmaFun c m τ f β) / xiFun c m β :=
      div_nonneg hnum_nonneg (hpos β hβ_mem).le
    have hdiv_nonneg : ∀ i : Fin 4, 0 ≤
        (zInvariant c m τ f - sigmaFun c m τ f β) / (nu c m τ i * xiFun c m β) := fun i ↦ by
      rw [mul_comm (nu c m τ i), ← div_div]
      exact div_nonneg hq_nonneg (nu_pos hc hm hτ i).le
    have hB0 : I 0 ≤ bFactor c m τ f 0 β := by rw [bFactor_zero]; linarith [hdiv_nonneg 0]
    have hB1 : I 1 ≤ bFactor c m τ f 1 β := by rw [bFactor_one]; linarith [hdiv_nonneg 1]
    have hB2 : bFactor c m τ f 2 β ≤ I 2 := by rw [bFactor_two]; linarith [hdiv_nonneg 2]
    have hB3 : bFactor c m τ f 3 β ≤ I 3 := by rw [bFactor_three]; linarith [hdiv_nonneg 3]
    have hB2_pos : 0 < bFactor c m τ f 2 β := bFactor_pos hc hm hτ 2 hβ_mem
    have hB3_pos : 0 < bFactor c m τ f 3 β := bFactor_pos hc hm hτ 3 hβ_mem
    have hratio_le : C ≤ (bFactor c m τ f 0 β * bFactor c m τ f 1 β) /
        (bFactor c m τ f 2 β * bFactor c m τ f 3 β) :=
      div_le_div₀ (mul_pos ((hI_pos 0).trans_le hB0) ((hI_pos 1).trans_le hB1)).le
        (mul_le_mul hB0 hB1 (hI_pos 1).le ((hI_pos 0).trans_le hB0).le)
        (mul_pos hB2_pos hB3_pos)
        (mul_le_mul hB2 hB3 hB3_pos.le (hI_pos 2).le)
    rw [phiFun_eq_mTildeProdRatio_mul_bFactor, mul_comm C]
    exact mul_le_mul_of_nonneg_left hratio_le (mTildeProdRatio_pos hc hm hβ_pos).le

/-- Left boundary limit `Φ(β̃) → +∞` as `β̃ → (sInf D_β)⁺` in the unbounded case `Δm < 0`. -/
theorem tendsto_phiFun_nhdsGT_sInf_of_massDefect_neg {c : ℝ} {m τ : Fin 4 → ℝ}
    {f : Fin 4 → Mom3 → ℝ} (hc : 0 < c) (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i)
    (hf_nonneg : ∀ i p, 0 ≤ f i p) (hf_int : ∀ i, Integrable (f i))
    (hf_ne : ∀ i, ¬ f i =ᵐ[volume] 0) (hξ : xiFun c m (betaSharp c m τ f) ≠ 0)
    (hunbdd : ¬ BddAbove (feasibleBetaDomain c m τ f)) (hΔ : massDefect m < 0) :
    Tendsto (phiFun c m τ f) (𝓝[>] sInf (feasibleBetaDomain c m τ f)) atTop := by
  rcases feasibleBetaDomain_eq_interval hc hm hτ hf_nonneg hf_int hf_ne hξ with
    ⟨hbdd, _⟩ | ⟨_, heq, hβl_pos, hβl_lt, _⟩
  · exact absurd hbdd hunbdd
  · have hneg := xiFun_neg_on_feasibleBetaDomain_of_massDefect_neg hc hm hτ hf_nonneg hf_int
      hf_ne hξ hunbdd hΔ
    have hβl_not : sInf (feasibleBetaDomain c m τ f) ∉ feasibleBetaDomain c m τ f :=
      fun h ↦ lt_irrefl _ (heq.subset h)
    have hIoo : Ioo (sInf (feasibleBetaDomain c m τ f)) (betaSharp c m τ f) ⊆
        feasibleBetaDomain c m τ f := fun _ hx ↦ heq.symm.subset hx.1
    have hq := tendsto_q_nhdsGT_left_of_anti hc hm hτ hf_nonneg hf_int hf_ne hξ hβl_pos
      hβl_lt le_rfl hβl_not hIoo hξ (fun x hx ↦ hneg x (hIoo hx))
    exact tendsto_phiFun_of_tendsto_q_feeHi hc hm hτ hf_nonneg hf_int hf_ne hβl_pos
      nhdsWithin_le_nhds (mem_of_superset (Ioo_mem_nhdsGT hβl_lt) hIoo) hq

/-- Right boundary limit `Φ(β̃) → 0` as `β̃ → +∞` in the unbounded case `Δm < 0`. -/
theorem tendsto_phiFun_atTop_of_massDefect_neg {c : ℝ} {m τ : Fin 4 → ℝ}
    {f : Fin 4 → Mom3 → ℝ} (hc : 0 < c) (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i)
    (hf_nonneg : ∀ i p, 0 ≤ f i p) (hf_int : ∀ i, Integrable (f i))
    (hf_ne : ∀ i, ¬ f i =ᵐ[volume] 0) (hξ : xiFun c m (betaSharp c m τ f) ≠ 0)
    (hunbdd : ¬ BddAbove (feasibleBetaDomain c m τ f)) (hΔ : massDefect m < 0) :
    Tendsto (phiFun c m τ f) atTop (𝓝 0) := by
  rcases feasibleBetaDomain_eq_interval hc hm hτ hf_nonneg hf_int hf_ne hξ with
    ⟨hbdd, _⟩ | ⟨_, heq, _, hβl_lt, _⟩
  · exact absurd hbdd hunbdd
  · have hneg := xiFun_neg_on_feasibleBetaDomain_of_massDefect_neg hc hm hτ hf_nonneg hf_int
      hf_ne hξ hunbdd hΔ
    let I : Fin 4 → ℝ := fun i ↦ ∫ p : Mom3, f i p / energy c (m i) p
    have hI_pos : ∀ i : Fin 4, 0 < I i := fun i ↦
      integral_f_div_energy_pos hc (hm i) (hf_nonneg i) (hf_int i) (hf_ne i)
    let C : ℝ := (I 0 * I 1) / (I 2 * I 3)
    have hlim : Tendsto (fun β ↦ C * mTildeProdRatio c m β) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_mTildeProdRatio_atTop_of_neg hc hm hΔ).const_mul C
    refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards [eventually_ge_atTop (betaSharp c m τ f)] with β hβ_ge
      have hβ_mem : β ∈ feasibleBetaDomain c m τ f :=
        heq.symm.subset (mem_Ioi.mpr (hβl_lt.trans_le hβ_ge))
      exact (phiFun_pos hc hm hτ hβ_mem).le
    · filter_upwards [eventually_ge_atTop (betaSharp c m τ f)] with β hβ_ge
      have hβ_mem : β ∈ feasibleBetaDomain c m τ f :=
        heq.symm.subset (mem_Ioi.mpr (hβl_lt.trans_le hβ_ge))
      have hβ_pos : 0 < β := ((mem_feasibleBetaDomain c m τ f β).mp hβ_mem).1
      have hnum_nonneg : 0 ≤ zInvariant c m τ f - sigmaFun c m τ f β := by
        rcases eq_or_lt_of_le hβ_ge with rfl | hgt
        · exact (zInvariant_sub_sigmaFun_betaSharp hc hm hτ hf_nonneg hf_int hf_ne).ge
        · exact ((zInvariant_sub_sigmaFun_pos_iff hc hm hτ hf_nonneg hf_int hf_ne hβ_pos).mpr
            hgt).le
      have hq_nonpos : (zInvariant c m τ f - sigmaFun c m τ f β) / xiFun c m β ≤ 0 :=
        div_nonpos_of_nonneg_of_nonpos hnum_nonneg (hneg β hβ_mem).le
      have hdiv_nonpos : ∀ i : Fin 4,
          (zInvariant c m τ f - sigmaFun c m τ f β) / (nu c m τ i * xiFun c m β) ≤ 0 :=
        fun i ↦ by
          rw [mul_comm (nu c m τ i), ← div_div]
          exact div_nonpos_of_nonpos_of_nonneg hq_nonpos (nu_pos hc hm hτ i).le
      have hB0 : bFactor c m τ f 0 β ≤ I 0 := by rw [bFactor_zero]; linarith [hdiv_nonpos 0]
      have hB1 : bFactor c m τ f 1 β ≤ I 1 := by rw [bFactor_one]; linarith [hdiv_nonpos 1]
      have hB2 : I 2 ≤ bFactor c m τ f 2 β := by rw [bFactor_two]; linarith [hdiv_nonpos 2]
      have hB3 : I 3 ≤ bFactor c m τ f 3 β := by rw [bFactor_three]; linarith [hdiv_nonpos 3]
      have hB0_pos : 0 < bFactor c m τ f 0 β := bFactor_pos hc hm hτ 0 hβ_mem
      have hB1_pos : 0 < bFactor c m τ f 1 β := bFactor_pos hc hm hτ 1 hβ_mem
      have hratio_le : (bFactor c m τ f 0 β * bFactor c m τ f 1 β) /
          (bFactor c m τ f 2 β * bFactor c m τ f 3 β) ≤ C :=
        div_le_div₀ (mul_pos (hI_pos 0) (hI_pos 1)).le
          (mul_le_mul hB0 hB1 hB1_pos.le (hI_pos 0).le)
          (mul_pos (hI_pos 2) (hI_pos 3))
          (mul_le_mul hB2 hB3 (hI_pos 3).le ((hI_pos 2).trans_le hB2).le)
      rw [phiFun_eq_mTildeProdRatio_mul_bFactor, mul_comm C]
      exact mul_le_mul_of_nonneg_left hratio_le (mTildeProdRatio_pos hc hm hβ_pos).le

/-- Surjectivity onto `(0, ∞)`: the image of `feasibleBetaDomain c m τ f` under
`phiFun c m τ f` equals `(0, ∞)`. -/
theorem range_phiFun_eq_Ioi {c : ℝ} {m τ : Fin 4 → ℝ} {f : Fin 4 → Mom3 → ℝ} (hc : 0 < c)
    (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i) (hf_nonneg : ∀ i p, 0 ≤ f i p)
    (hf_int : ∀ i, Integrable (f i)) (hf_ne : ∀ i, ¬ f i =ᵐ[volume] 0)
    (hξ : xiFun c m (betaSharp c m τ f) ≠ 0) :
    phiFun c m τ f '' feasibleBetaDomain c m τ f = Ioi 0 := by
  refine Subset.antisymm (fun y hy ↦ ?_) (fun y (hy : 0 < y) ↦ ?_)
  · rcases hy with ⟨β, hβ, rfl⟩
    exact phiFun_pos hc hm hτ hβ
  · have hconv := convex_feasibleBetaDomain hc hm hτ hf_nonneg hf_int hf_ne hξ
    have hcont := continuousOn_phiFun (f := f) hc hm hτ
    rcases feasibleBetaDomain_eq_interval hc hm hτ hf_nonneg hf_int hf_ne hξ with
      ⟨hbdd, heq, _, hβl_lt, hβr_gt⟩ | ⟨hunbdd, heq, _, hβl_lt, hΔ⟩
    · let βl := sInf (feasibleBetaDomain c m τ f)
      let βr := sSup (feasibleBetaDomain c m τ f)
      have hβlr : βl < βr := hβl_lt.trans hβr_gt
      rcases xiFun_const_sign_on_feasibleBetaDomain hc hm hτ hf_nonneg hf_int hf_ne hξ with
        hpos | hneg
      · obtain ⟨a, ha_lt, ha_mem⟩ :=
          (((tendsto_phiFun_nhdsGT_sInf_of_bddAbove_pos hc hm hτ hf_nonneg hf_int hf_ne hξ hbdd
            hpos).eventually (eventually_lt_nhds hy)).and (Ioo_mem_nhdsGT hβlr)).exists
        obtain ⟨b, hb_gt, hb_mem⟩ :=
          (((tendsto_phiFun_nhdsLT_sSup_of_bddAbove_pos hc hm hτ hf_nonneg hf_int hf_ne hξ hbdd
            hpos).eventually (eventually_gt_atTop y)).and (Ioo_mem_nhdsLT hβlr)).exists
        have haD : a ∈ feasibleBetaDomain c m τ f := heq.symm.subset ha_mem
        have hbD : b ∈ feasibleBetaDomain c m τ f := heq.symm.subset hb_mem
        obtain ⟨β, hβ_mem, hβ_eq⟩ := intermediate_value_uIcc
          (hcont.mono (hconv.ordConnected.uIcc_subset haD hbD))
          ⟨min_le_of_left_le (ha_lt : phiFun c m τ f a < y).le,
            le_max_of_le_right (hb_gt : y < phiFun c m τ f b).le⟩
        exact ⟨β, hconv.ordConnected.uIcc_subset haD hbD hβ_mem, hβ_eq⟩
      · obtain ⟨a, ha_gt, ha_mem⟩ :=
          (((tendsto_phiFun_nhdsGT_sInf_of_bddAbove_neg hc hm hτ hf_nonneg hf_int hf_ne hξ hbdd
            hneg).eventually (eventually_gt_atTop y)).and (Ioo_mem_nhdsGT hβlr)).exists
        obtain ⟨b, hb_lt, hb_mem⟩ :=
          (((tendsto_phiFun_nhdsLT_sSup_of_bddAbove_neg hc hm hτ hf_nonneg hf_int hf_ne hξ hbdd
            hneg).eventually (eventually_lt_nhds hy)).and (Ioo_mem_nhdsLT hβlr)).exists
        have haD : a ∈ feasibleBetaDomain c m τ f := heq.symm.subset ha_mem
        have hbD : b ∈ feasibleBetaDomain c m τ f := heq.symm.subset hb_mem
        obtain ⟨β, hβ_mem, hβ_eq⟩ := intermediate_value_uIcc
          (hcont.mono (hconv.ordConnected.uIcc_subset haD hbD))
          ⟨min_le_of_right_le (hb_lt : phiFun c m τ f b < y).le,
            le_max_of_le_left (ha_gt : y < phiFun c m τ f a).le⟩
        exact ⟨β, hconv.ordConnected.uIcc_subset haD hbD hβ_mem, hβ_eq⟩
    · rcases lt_or_gt_of_ne hΔ with hΔ_neg | hΔ_pos
      · obtain ⟨a, ha_gt, ha_mem⟩ :=
          (((tendsto_phiFun_nhdsGT_sInf_of_massDefect_neg hc hm hτ hf_nonneg hf_int hf_ne hξ
            hunbdd hΔ_neg).eventually (eventually_gt_atTop y)).and
            (Ioo_mem_nhdsGT hβl_lt)).exists
        obtain ⟨b, hb_lt, hb_ge⟩ :=
          (((tendsto_phiFun_atTop_of_massDefect_neg hc hm hτ hf_nonneg hf_int hf_ne hξ hunbdd
            hΔ_neg).eventually (eventually_lt_nhds hy)).and (eventually_ge_atTop a)).exists
        have haD : a ∈ feasibleBetaDomain c m τ f := heq.symm.subset ha_mem.1
        have hbD : b ∈ feasibleBetaDomain c m τ f :=
          heq.symm.subset (mem_Ioi.mpr ((mem_Ioi.mp ha_mem.1).trans_le hb_ge))
        obtain ⟨β, hβ_mem, hβ_eq⟩ := intermediate_value_Icc' hb_ge
          (hcont.mono (hconv.ordConnected.out haD hbD))
          ⟨(hb_lt : phiFun c m τ f b < y).le, (ha_gt : y < phiFun c m τ f a).le⟩
        exact ⟨β, hconv.ordConnected.out haD hbD hβ_mem, hβ_eq⟩
      · obtain ⟨a, ha_lt, ha_mem⟩ :=
          (((tendsto_phiFun_nhdsGT_sInf_of_massDefect_pos hc hm hτ hf_nonneg hf_int hf_ne hξ
            hunbdd hΔ_pos).eventually (eventually_lt_nhds hy)).and
            (Ioo_mem_nhdsGT hβl_lt)).exists
        obtain ⟨b, hb_gt, hb_ge⟩ :=
          (((tendsto_phiFun_atTop_of_massDefect_pos hc hm hτ hf_nonneg hf_int hf_ne hξ hunbdd
            hΔ_pos).eventually (eventually_gt_atTop y)).and (eventually_ge_atTop a)).exists
        have haD : a ∈ feasibleBetaDomain c m τ f := heq.symm.subset ha_mem.1
        have hbD : b ∈ feasibleBetaDomain c m τ f :=
          heq.symm.subset (mem_Ioi.mpr ((mem_Ioi.mp ha_mem.1).trans_le hb_ge))
        obtain ⟨β, hβ_mem, hβ_eq⟩ := intermediate_value_Icc hb_ge
          (hcont.mono (hconv.ordConnected.out haD hbD))
          ⟨(ha_lt : phiFun c m τ f a < y).le, (hb_gt : y < phiFun c m τ f b).le⟩
        exact ⟨β, hconv.ordConnected.out haD hbD hβ_mem, hβ_eq⟩

/-! ### Proposition 3.2 -/

/-- Unique solvability in the generic case `ξ(β#) ≠ 0`: there exists a unique
`β̃ ∈ feasibleBetaDomain c m τ f` satisfying the reduced mass-action equation
`phiFun c m τ f β̃ = g₀ g₁ / (g₂ g₃)`. -/
theorem proposition_JF2 {c : ℝ} {m τ g : Fin 4 → ℝ} {f : Fin 4 → Mom3 → ℝ} (hc : 0 < c)
    (hm : ∀ i, 0 < m i) (hτ : ∀ i, 0 < τ i) (hg : ∀ i, 0 < g i)
    (hf_nonneg : ∀ i p, 0 ≤ f i p) (hf_int : ∀ i, Integrable (f i))
    (hf_ne : ∀ i, ¬ f i =ᵐ[volume] 0) (hξ : xiFun c m (betaSharp c m τ f) ≠ 0) :
    ∃! β : ℝ,
      β ∈ feasibleBetaDomain c m τ f ∧ phiFun c m τ f β = (g 0 * g 1) / (g 2 * g 3) := by
  have hy_pos : 0 < (g 0 * g 1) / (g 2 * g 3) :=
    div_pos (mul_pos (hg 0) (hg 1)) (mul_pos (hg 2) (hg 3))
  have hy_mem : (g 0 * g 1) / (g 2 * g 3) ∈ phiFun c m τ f '' feasibleBetaDomain c m τ f := by
    rw [range_phiFun_eq_Ioi hc hm hτ hf_nonneg hf_int hf_ne hξ]
    exact mem_Ioi.mpr hy_pos
  rcases hy_mem with ⟨β, hβ_mem, hβ_eq⟩
  refine ⟨β, ⟨hβ_mem, hβ_eq⟩, fun β' ⟨hβ'_mem, hβ'_eq⟩ ↦ ?_⟩
  exact injOn_phiFun hc hm hτ hf_nonneg hf_int hf_ne hξ hβ'_mem hβ_mem (hβ'_eq.trans hβ_eq.symm)

end Papers.arxiv_2509_02037

end
