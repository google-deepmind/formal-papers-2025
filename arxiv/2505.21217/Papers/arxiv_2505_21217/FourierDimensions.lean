module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenneth J. Falconer, Shuqin Zhang,
   "Frostman and Fourier characterisations of fractal dimensions", arXiv:2505.21217v2,
   https://arxiv.org/abs/2505.21217v1, DOI: https://doi.org/10.1007/s00209-026-03961-5. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Geometric.FrostmanLemma
public import PaperLib.MeasureTheory.Geometric.PackingMeasure
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Papers.arxiv_2505_21217.Defs

import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Papers.arxiv_2505_21217.BoxCounting
import Papers.arxiv_2505_21217.Correlation
import Papers.arxiv_2505_21217.ExampleUpperCorrelation
import Papers.arxiv_2505_21217.GaussianFourierMeasure
import Papers.arxiv_2505_21217.ModifiedLowerBox

/-!
# Fourier Characterisations of Fractal Dimensions

This file formalizes Section 4 (Corollaries 4.2–4.6 and the Fourier disproof of Fraser's
conjecture) of Kenneth J. Falconer and Shuqin Zhang, *Frostman and Fourier characterisations of
fractal dimensions*, expressing box-counting, modified lower box-counting, measure and set
correlation, and Hausdorff dimensions in terms of the Fourier transform `charFun μ` of Borel
measures on `EuclideanSpace ℝ (Fin d)`.

All results are proved under standard Lean axioms from the two-sided Gaussian-Fourier comparison
and Riesz-Fourier energy identity established in `GaussianFourierMeasure.lean` together with the
ball-correlation characterizations in `BoxCounting.lean`, `Correlation.lean`,
`ModifiedLowerBox.lean`, and `ExampleUpperCorrelation.lean`.

## Main declarations

* `lowerBoxDim_eq_liminf_iInf_fourier`, `upperBoxDim_eq_limsup_iInf_fourier`:
  Corollary 4.2 (`\label{fdimcor}`) expressing lower and upper box-counting dimensions of a bounded
  set $E \subseteq \mathbb{R}^d$ via $\inf_{\mu \in \mathcal{P}(E)}
  \int_{|z| \le R} |\widehat{\mu}(z)|^2\,\mathrm{d}z$.
* `modifiedLowerBoxDim_eq_iSup_iInf_iSup_limsup_fourier_prob`,
  `modifiedLowerBoxDim_eq_iSup_iInf_iSup_limsup_fourier`:
  Corollary 4.3 expressing modified lower box-counting dimension of a compact set
  $E \subseteq \mathbb{R}^d$ in both probability-measure and finite-measure forms.
* `lowerCorrelationDim_eq_liminf_fourier`, `upperCorrelationDim_eq_limsup_fourier`:
  Corollary 4.4 (`\label{corcdmes}`, `\label{intdef7}`, `\label{intdef6}`) expressing lower and
  upper correlation dimensions of any Borel probability measure $\mu$ on $\mathbb{R}^d$.
* `upperCorrelationDimSet_eq_iInf_fourier`:
  Corollary 4.5 expressing upper correlation dimension of any set $E \subseteq \mathbb{R}^d$.
* `lowerCorrelationDimSet_eq_iSup_fourier_ball`, `dimH_eq_iSup_fourier_ball_of_analyticSet`,
  `dimH_eq_iSup_fourier_ball`, `lowerCorrelationDimSet_eq_iSup_fourier_energy`,
  `dimH_eq_iSup_fourier_energy_of_analyticSet`, `dimH_eq_iSup_fourier_energy`:
  Corollary 4.6 (`\label{haudim}`, `\label{hauf1}`, `\label{hauf2}`) expressing lower correlation
  and Hausdorff dimensions via Fourier ball growth and weighted Fourier $L^2$ energy.
* `exists_compact_fourier_upperCorrelation_lt_packingDim`:
  Fourier disproof of Fraser's conjecture showing that the supremum over $\mu \in \mathcal{P}(E)$
  of the upper Fourier correlation dimension can be strictly smaller than $\dim_{\mathrm{P}} E$.

## Source correspondence

Corresponds to `FalconerZhang-MZ-05-01-26.tex`, Section 4
(`FourierSec`, lines 1004–1069).
-/

public section

namespace Papers.arxiv_2505_21217

open Bornology Filter Function MeasureTheory Metric Set
open scoped ENNReal MeasureTheory NNReal Topology

/-! ### 1. Logarithmic Scale-Ratio Comparison and Filter Helpers -/

section Helpers

private lemma scaleLogRatio_mul_ofReal_rpow_le {m : ℝ≥0∞} {c δ r : ℝ}
    (hc : 0 < c) (hr0 : 0 < r) (hr1 : r < 1) :
    scaleLogRatio (ENNReal.ofReal (c * r ^ δ) * m) r ≤
      scaleLogRatio m r + ENNReal.ofReal (δ + Real.log c / Real.log r) := by
  have hcr : 0 < c * r ^ δ := mul_pos hc (Real.rpow_pos_of_pos hr0 δ)
  have hu0 : ENNReal.ofReal (c * r ^ δ) ≠ 0 := (ENNReal.ofReal_pos.mpr hcr).ne'
  by_cases hm0 : m = 0
  · rw [hm0, mul_zero, scaleLogRatio_zero, top_add]
  by_cases hmtop : m = ⊤
  · rw [hmtop, ENNReal.mul_top hu0, scaleLogRatio_top]; exact zero_le
  have hmul0 : ENNReal.ofReal (c * r ^ δ) * m ≠ 0 := mul_ne_zero hu0 hm0
  have hmultop : ENNReal.ofReal (c * r ^ δ) * m ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hmtop
  rw [scaleLogRatio_of_ne hmul0 hmultop, scaleLogRatio_of_ne hm0 hmtop]
  have hlogr : Real.log r ≠ 0 := (Real.log_neg hr0 hr1).ne
  have hm_pos : 0 < m.toReal := ENNReal.toReal_pos hm0 hmtop
  have htoReal : (ENNReal.ofReal (c * r ^ δ) * m).toReal = c * r ^ δ * m.toReal := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hcr.le]
  have hlog_eq : Real.log (ENNReal.ofReal (c * r ^ δ) * m).toReal / Real.log r =
      Real.log m.toReal / Real.log r + (δ + Real.log c / Real.log r) := by
    rw [htoReal, Real.log_mul hcr.ne' hm_pos.ne', Real.log_mul hc.ne'
      (Real.rpow_pos_of_pos hr0 δ).ne', Real.log_rpow hr0 δ]
    field_simp [hlogr]
    ring
  rw [hlog_eq]
  exact ENNReal.ofReal_add_le

private lemma liminf_add_const_le {α : Type*} {l : Filter α} (f : α → ℝ≥0∞) (c : ℝ≥0∞) :
    Filter.liminf (fun x ↦ f x + c) l ≤ Filter.liminf f l + c := by
  by_cases htop : Filter.liminf f l = ⊤
  · rw [htop, top_add]; exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hlt : Filter.liminf f l < Filter.liminf f l + (ε : ℝ≥0∞) :=
    ENNReal.lt_add_right htop (ENNReal.coe_pos.mpr hε).ne'
  have hfreq : ∃ᶠ x in l, f x < Filter.liminf f l + (ε : ℝ≥0∞) :=
    Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hlt
  refine Filter.liminf_le_of_frequently_le' (hfreq.mono fun x hx ↦ ?_)
  calc f x + c ≤ (Filter.liminf f l + (ε : ℝ≥0∞)) + c := add_le_add_left hx.le c
    _ = Filter.liminf f l + c + (ε : ℝ≥0∞) := by ac_rfl

private lemma limsup_add_const_le {α : Type*} {l : Filter α} (f : α → ℝ≥0∞) (c : ℝ≥0∞) :
    Filter.limsup (fun x ↦ f x + c) l ≤ Filter.limsup f l + c := by
  by_cases htop : Filter.limsup f l = ⊤
  · rw [htop, top_add]; exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hlt : Filter.limsup f l < Filter.limsup f l + (ε : ℝ≥0∞) :=
    ENNReal.lt_add_right htop (ENNReal.coe_pos.mpr hε).ne'
  have hev : ∀ᶠ x in l, f x < Filter.limsup f l + (ε : ℝ≥0∞) :=
    Filter.eventually_lt_of_limsup_lt hlt (by isBoundedDefault)
  refine Filter.limsup_le_of_le (by isBoundedDefault) (hev.mono fun x hx ↦ ?_)
  calc f x + c ≤ (Filter.limsup f l + (ε : ℝ≥0∞)) + c := add_le_add_left hx.le c
    _ = Filter.limsup f l + c + (ε : ℝ≥0∞) := by ac_rfl

private lemma tendsto_log_div_log_zero {α : Type*} {l : Filter α} {r : α → ℝ}
    (hr : Tendsto r l (𝓝[>] 0)) (b : ℝ) :
    Tendsto (fun x ↦ Real.log b / Real.log (r x)) l (𝓝 0) := by
  have hlog : Tendsto (fun x ↦ Real.log (r x)) l atBot :=
    Real.tendsto_log_nhdsGT_zero.comp hr
  have hinv : Tendsto (fun x ↦ (Real.log (r x))⁻¹) l (𝓝 0) :=
    tendsto_inv_atBot_zero.comp hlog
  simpa [div_eq_mul_inv] using hinv.const_mul (Real.log b)

private lemma scaleLogRatio_liminf_limsup_le_of_lower_rpow {α : Type*} {l : Filter α} {r : α → ℝ}
    {G H : α → ℝ≥0∞} {d : ℕ} (hr : Tendsto r l (𝓝[>] 0))
    (hlo : ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ b : ℝ, 0 < b ∧
      ∀ᶠ x in l, ENNReal.ofReal (b * r x ^ ((d : ℝ) * ε)) * G x ≤ H x) :
    Filter.liminf (fun x ↦ scaleLogRatio (H x) (r x)) l ≤
      Filter.liminf (fun x ↦ scaleLogRatio (G x) (r x)) l ∧
    Filter.limsup (fun x ↦ scaleLogRatio (H x) (r x)) l ≤
      Filter.limsup (fun x ↦ scaleLogRatio (G x) (r x)) l := by
  have hstep : ∀ η : ℝ≥0, 0 < η →
      Filter.liminf (fun x ↦ scaleLogRatio (H x) (r x)) l ≤
        Filter.liminf (fun x ↦ scaleLogRatio (G x) (r x)) l + (η : ℝ≥0∞) ∧
      Filter.limsup (fun x ↦ scaleLogRatio (H x) (r x)) l ≤
        Filter.limsup (fun x ↦ scaleLogRatio (G x) (r x)) l + (η : ℝ≥0∞) := by
    intro η hη
    have hη_pos : (0 : ℝ) < (η : ℝ) := NNReal.coe_pos.mpr hη
    let ε : ℝ := min (1 / 2) ((η : ℝ) / (2 * ((d : ℝ) + 1)))
    have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
    have hε1 : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have hdε : (d : ℝ) * ε ≤ (η : ℝ) / 2 := by
      have hle : ε ≤ (η : ℝ) / (2 * ((d : ℝ) + 1)) := min_le_right _ _
      have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
      calc (d : ℝ) * ε ≤ (d : ℝ) * ((η : ℝ) / (2 * ((d : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg d)
        _ ≤ ((d : ℝ) + 1) * ((η : ℝ) / (2 * ((d : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (η : ℝ) / 2 := by field_simp [hd1.ne']
    obtain ⟨b, hb, hbound⟩ := hlo ε hε0 hε1
    have hlog_ev : ∀ᶠ x in l, Real.log b / Real.log (r x) < (η : ℝ) / 2 :=
      (tendsto_log_div_log_zero hr b).eventually (gt_mem_nhds (half_pos hη_pos))
    have hr_ev : ∀ᶠ x in l, r x ∈ Set.Ioo (0 : ℝ) 1 :=
      hr.eventually (Ioo_mem_nhdsGT zero_lt_one)
    have hev : ∀ᶠ x in l, scaleLogRatio (H x) (r x) ≤
        scaleLogRatio (G x) (r x) + (η : ℝ≥0∞) := by
      filter_upwards [hr_ev, hbound, hlog_ev] with x ⟨hr0, hr1⟩ hGH hlog
      calc scaleLogRatio (H x) (r x)
          ≤ scaleLogRatio (ENNReal.ofReal (b * r x ^ ((d : ℝ) * ε)) * G x) (r x) :=
            scaleLogRatio_anti_left hGH hr0 hr1
        _ ≤ scaleLogRatio (G x) (r x) +
              ENNReal.ofReal ((d : ℝ) * ε + Real.log b / Real.log (r x)) :=
            scaleLogRatio_mul_ofReal_rpow_le hb hr0 hr1
        _ ≤ scaleLogRatio (G x) (r x) + ENNReal.ofReal (η : ℝ) := by
            gcongr; linarith
        _ = scaleLogRatio (G x) (r x) + (η : ℝ≥0∞) := by rw [ENNReal.ofReal_coe_nnreal]
    exact ⟨(Filter.liminf_le_liminf hev (by isBoundedDefault) (by isBoundedDefault)).trans
        (liminf_add_const_le _ _),
      (Filter.limsup_le_limsup hev (by isBoundedDefault) (by isBoundedDefault)).trans
        (limsup_add_const_le _ _)⟩
  exact ⟨ENNReal.le_of_forall_pos_le_add fun η hη _ ↦ (hstep η hη).1,
    ENNReal.le_of_forall_pos_le_add fun η hη _ ↦ (hstep η hη).2⟩

private lemma scaleLogRatio_liminf_limsup_eq_of_rpow_sandwich {α : Type*} {l : Filter α}
    {r : α → ℝ} {A F : α → ℝ≥0∞} {d : ℕ} (hr : Tendsto r l (𝓝[>] 0))
    (hsand : ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ b₁ b₂ : ℝ, 0 < b₁ ∧ 0 < b₂ ∧
      ∀ᶠ x in l,
        ENNReal.ofReal (b₁ * r x ^ ((d : ℝ) * ε)) * F x ≤ A x ∧
        A x ≤ ENNReal.ofReal (b₂ * r x ^ (-((d : ℝ) * ε))) * F x) :
    Filter.liminf (fun x ↦ scaleLogRatio (A x) (r x)) l =
      Filter.liminf (fun x ↦ scaleLogRatio (F x) (r x)) l ∧
    Filter.limsup (fun x ↦ scaleLogRatio (A x) (r x)) l =
      Filter.limsup (fun x ↦ scaleLogRatio (F x) (r x)) l := by
  have hle := scaleLogRatio_liminf_limsup_le_of_lower_rpow (G := F) (H := A) (d := d) hr
    fun ε hε0 hε1 ↦ by
      obtain ⟨b₁, _, hb₁, _, h⟩ := hsand ε hε0 hε1
      exact ⟨b₁, hb₁, h.mono fun _ hx ↦ hx.1⟩
  have hge := scaleLogRatio_liminf_limsup_le_of_lower_rpow (G := A) (H := F) (d := d) hr
    fun ε hε0 hε1 ↦ by
      obtain ⟨_, b₂, _, hb₂, h⟩ := hsand ε hε0 hε1
      refine ⟨b₂⁻¹, inv_pos.mpr hb₂, ?_⟩
      filter_upwards [hr.eventually (Ioo_mem_nhdsGT zero_lt_one), h] with x ⟨hr0, _⟩ ⟨_, hhi⟩
      have hprod : ENNReal.ofReal (b₂⁻¹ * r x ^ ((d : ℝ) * ε)) *
          ENNReal.ofReal (b₂ * r x ^ (-((d : ℝ) * ε))) = 1 := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        have : b₂⁻¹ * r x ^ ((d : ℝ) * ε) * (b₂ * r x ^ (-((d : ℝ) * ε))) = 1 := by
          rw [show b₂⁻¹ * r x ^ ((d : ℝ) * ε) * (b₂ * r x ^ (-((d : ℝ) * ε))) =
            (b₂⁻¹ * b₂) * (r x ^ ((d : ℝ) * ε) * r x ^ (-((d : ℝ) * ε))) by ring,
            inv_mul_cancel₀ hb₂.ne', ← Real.rpow_add hr0, add_neg_cancel, Real.rpow_zero, mul_one]
        rw [this, ENNReal.ofReal_one]
      calc ENNReal.ofReal (b₂⁻¹ * r x ^ ((d : ℝ) * ε)) * A x
          ≤ ENNReal.ofReal (b₂⁻¹ * r x ^ ((d : ℝ) * ε)) *
              (ENNReal.ofReal (b₂ * r x ^ (-((d : ℝ) * ε))) * F x) := mul_le_mul_right hhi _
        _ = F x := by rw [← mul_assoc, hprod, one_mul]
  exact ⟨le_antisymm hle.1 hge.1, le_antisymm hle.2 hge.2⟩

private lemma map_inv_atTop_eq_nhdsGT_zero :
    Filter.map (fun R : ℝ ↦ R⁻¹) atTop = 𝓝[>] (0 : ℝ) := by
  refine le_antisymm tendsto_inv_atTop_nhdsGT_zero ?_
  have hinv : Tendsto (fun r : ℝ ↦ r⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  calc 𝓝[>] (0 : ℝ) = Filter.map (fun r : ℝ ↦ (r⁻¹)⁻¹) (𝓝[>] 0) := by simp
    _ = Filter.map (fun R : ℝ ↦ R⁻¹) (Filter.map (fun r : ℝ ↦ r⁻¹) (𝓝[>] 0)) :=
        (Filter.map_map).symm
    _ ≤ Filter.map (fun R : ℝ ↦ R⁻¹) atTop := Filter.map_mono hinv

private lemma liminf_inv_atTop (f : ℝ → ℝ≥0∞) :
    Filter.liminf (fun R : ℝ ↦ f R⁻¹) atTop = Filter.liminf f (𝓝[>] 0) := by
  rw [← map_inv_atTop_eq_nhdsGT_zero]
  rfl

private lemma limsup_inv_atTop (f : ℝ → ℝ≥0∞) :
    Filter.limsup (fun R : ℝ ↦ f R⁻¹) atTop = Filter.limsup f (𝓝[>] 0) := by
  rw [← map_inv_atTop_eq_nhdsGT_zero]
  rfl

private lemma ofReal_ballCorrelation_fourier_sandwich {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    {b₁ b₂ ε R : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hR : 0 < R)
    (hlo : b₁ * (R⁻¹) ^ ((d : ℝ) * (1 + ε)) *
        (∫ z in Metric.closedBall 0 (R⁻¹)⁻¹, ‖charFun μ z‖ ^ 2) ≤
      ∫ x, (μ (Metric.closedBall x R⁻¹)).toReal ∂μ)
    (hhi : (∫ x, (μ (Metric.closedBall x R⁻¹)).toReal ∂μ) ≤
      b₂ * (R⁻¹) ^ ((d : ℝ) * (1 - ε)) *
        (∫ z in Metric.closedBall 0 (R⁻¹)⁻¹, ‖charFun μ z‖ ^ 2)) :
    ENNReal.ofReal (b₁ * (R⁻¹) ^ ((d : ℝ) * ε)) *
        (ENNReal.ofReal (R ^ (-(d : ℝ))) *
          ENNReal.ofReal (∫ z in Metric.closedBall 0 R, ‖charFun μ z‖ ^ 2)) ≤
      ballCorrelation μ R⁻¹ ∧
    ballCorrelation μ R⁻¹ ≤
      ENNReal.ofReal (b₂ * (R⁻¹) ^ (-((d : ℝ) * ε))) *
        (ENNReal.ofReal (R ^ (-(d : ℝ))) *
          ENNReal.ofReal (∫ z in Metric.closedBall 0 R, ‖charFun μ z‖ ^ 2)) := by
  have hr0 : 0 < R⁻¹ := inv_pos.mpr hR
  have hI_nn : 0 ≤ ∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, ‖charFun μ z‖ ^ 2 :=
    setIntegral_nonneg Metric.isClosed_closedBall.measurableSet fun _ _ ↦ sq_nonneg _
  have hcorr_eq : ENNReal.ofReal (∫ x, (μ (Metric.closedBall x R⁻¹)).toReal ∂μ) =
      ballCorrelation μ R⁻¹ := by
    rw [← ballCorrelation_toReal,
      ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (ballCorrelation_le_one μ R⁻¹))]
  have hRd : (R⁻¹) ^ (d : ℝ) = R ^ (-(d : ℝ)) := by
    rw [Real.inv_rpow hR.le, Real.rpow_neg hR.le]
  have hpow1 : (R⁻¹) ^ ((d : ℝ) * (1 + ε)) = (R⁻¹) ^ ((d : ℝ) * ε) * R ^ (-(d : ℝ)) := by
    rw [← hRd, ← Real.rpow_add hr0]; congr 1; ring
  have hpow2 : (R⁻¹) ^ ((d : ℝ) * (1 - ε)) = (R⁻¹) ^ (-((d : ℝ) * ε)) * R ^ (-(d : ℝ)) := by
    rw [← hRd, ← Real.rpow_add hr0]; congr 1; ring
  rw [inv_inv] at hlo hhi
  constructor
  · rw [← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hR _).le,
      ← ENNReal.ofReal_mul (by positivity), ← hcorr_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    calc b₁ * (R⁻¹) ^ ((d : ℝ) * ε) *
            (R ^ (-(d : ℝ)) * ∫ z in Metric.closedBall 0 R, ‖charFun μ z‖ ^ 2)
        = b₁ * (R⁻¹) ^ ((d : ℝ) * (1 + ε)) *
            ∫ z in Metric.closedBall 0 R, ‖charFun μ z‖ ^ 2 := by rw [hpow1]; ring
      _ ≤ ∫ x, (μ (Metric.closedBall x R⁻¹)).toReal ∂μ := hlo
  · rw [← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hR _).le,
      ← ENNReal.ofReal_mul (by positivity), ← hcorr_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ∫ x, (μ (Metric.closedBall x R⁻¹)).toReal ∂μ
        ≤ b₂ * (R⁻¹) ^ ((d : ℝ) * (1 - ε)) *
            ∫ z in Metric.closedBall 0 R, ‖charFun μ z‖ ^ 2 := hhi
      _ = b₂ * (R⁻¹) ^ (-((d : ℝ) * ε)) *
            (R ^ (-(d : ℝ)) * ∫ z in Metric.closedBall 0 R, ‖charFun μ z‖ ^ 2) := by
          rw [hpow2]; ring

end Helpers

/-! ### 2. Corollary 4.2: Fourier Expressions for Box-Counting Dimensions -/

section BoxDimFourier

private lemma boxDim_eq_liminf_limsup_iInf_fourier {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : IsBounded E) :
    lowerBoxDim E = Filter.liminf (fun R : ℝ ↦
      scaleLogRatio
        (ENNReal.ofReal (R ^ (-(d : ℝ))) *
          ⨅ μ ∈ probMeasuresOn E,
            ENNReal.ofReal (∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
              ‖charFun μ z‖ ^ 2))
        R⁻¹) atTop ∧
    upperBoxDim E = Filter.limsup (fun R : ℝ ↦
      scaleLogRatio
        (ENNReal.ofReal (R ^ (-(d : ℝ))) *
          ⨅ μ ∈ probMeasuresOn E,
            ENNReal.ofReal (∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
              ‖charFun μ z‖ ^ 2))
        R⁻¹) atTop := by
  rw [lowerBoxDim_eq_liminf_iInf_ballCorrelation E, upperBoxDim_eq_limsup_iInf_ballCorrelation E,
    ← liminf_inv_atTop, ← limsup_inv_atTop]
  obtain ⟨ρ, hρ_sub⟩ := hE.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  let ρ' : ℝ := max ρ 1
  have hρ' : 0 < ρ' := lt_of_lt_of_le zero_lt_one (le_max_right ρ 1)
  have hE_sub : E ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ' :=
    hρ_sub.trans (Metric.closedBall_subset_closedBall (le_max_left ρ 1))
  refine scaleLogRatio_liminf_limsup_eq_of_rpow_sandwich (d := d)
    tendsto_inv_atTop_nhdsGT_zero fun ε hε0 hε1 ↦ ?_
  obtain ⟨b₁, b₂, r₀, hb₁, hb₂, hr₀, _, hmain⟩ :=
    exists_measure_closedBall_fourier_bounds d hε0 hε1 hρ'
  refine ⟨b₁, b₂, hb₁, hb₂, ?_⟩
  filter_upwards [eventually_ge_atTop r₀⁻¹] with R hR
  have hR_pos : 0 < R := (inv_pos.mpr hr₀).trans_le hR
  have hR_inv_pos : 0 < R⁻¹ := inv_pos.mpr hR_pos
  have hR_inv_le : R⁻¹ ≤ r₀ := (inv_le_comm₀ hR_pos hr₀).mpr hR
  have hu₁ : ENNReal.ofReal (b₁ * (R⁻¹) ^ ((d : ℝ) * ε)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hu₂ : ENNReal.ofReal (b₂ * (R⁻¹) ^ (-((d : ℝ) * ε))) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hRd0 : ENNReal.ofReal (R ^ (-(d : ℝ))) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hR_pos _)).ne'
  have hmul_inf : ∀ (c : ℝ≥0∞), c ≠ 0 → c ≠ ⊤ →
      c * (⨅ μ ∈ probMeasuresOn E,
        ENNReal.ofReal (∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
          ‖charFun μ z‖ ^ 2)) =
      ⨅ μ ∈ probMeasuresOn E, c *
        ENNReal.ofReal (∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
          ‖charFun μ z‖ ^ 2) := fun c hc0 hctop ↦ by
    simp_rw [ENNReal.mul_iInf_of_ne hc0 hctop]
  constructor
  · rw [hmul_inf _ hRd0 ENNReal.ofReal_ne_top,
      ENNReal.mul_iInf_of_ne hu₁ ENNReal.ofReal_ne_top]
    refine iInf_mono fun μ ↦ ?_
    rw [ENNReal.mul_iInf_of_ne hu₁ ENNReal.ofReal_ne_top]
    refine iInf_mono fun hμ ↦ ?_
    have : IsProbabilityMeasure μ := hμ.1
    have hμ_ball : μ (Metric.closedBall 0 ρ')ᶜ = 0 :=
      measure_mono_null (Set.compl_subset_compl.mpr hE_sub) hμ.2
    obtain ⟨hlo, hhi⟩ := hmain μ hμ_ball hR_inv_pos hR_inv_le
    exact (ofReal_ballCorrelation_fourier_sandwich μ hb₁ hb₂ hR_pos hlo hhi).1
  · rw [hmul_inf _ hRd0 ENNReal.ofReal_ne_top,
      ENNReal.mul_iInf_of_ne hu₂ ENNReal.ofReal_ne_top]
    refine iInf_mono fun μ ↦ ?_
    rw [ENNReal.mul_iInf_of_ne hu₂ ENNReal.ofReal_ne_top]
    refine iInf_mono fun hμ ↦ ?_
    have : IsProbabilityMeasure μ := hμ.1
    have hμ_ball : μ (Metric.closedBall 0 ρ')ᶜ = 0 :=
      measure_mono_null (Set.compl_subset_compl.mpr hE_sub) hμ.2
    obtain ⟨hlo, hhi⟩ := hmain μ hμ_ball hR_inv_pos hR_inv_le
    exact (ofReal_ballCorrelation_fourier_sandwich μ hb₁ hb₂ hR_pos hlo hhi).2

/-- Fourier characterization of lower box-counting dimension: for every bounded set
$E \subseteq \mathbb{R}^d$,
$$\underline{\dim}_{\mathrm{B}} E = \liminf_{R \to \infty}
  \frac{\log\big(R^{-d} \inf_{\mu \in \mathcal{P}(E)} \int_{|z| \le R} |\widehat{\mu}(z)|^2\,
  \mathrm{d}z\big)}{-\log R}.$$ -/
theorem lowerBoxDim_eq_liminf_iInf_fourier {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : IsBounded E) :
    lowerBoxDim E = Filter.liminf (fun R : ℝ ↦
      scaleLogRatio
        (ENNReal.ofReal (R ^ (-(d : ℝ))) *
          ⨅ μ ∈ probMeasuresOn E,
            ENNReal.ofReal (∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
              ‖charFun μ z‖ ^ 2))
        R⁻¹) atTop :=
  (boxDim_eq_liminf_limsup_iInf_fourier hE).1

/-- Fourier characterization of upper box-counting dimension: for every bounded set
$E \subseteq \mathbb{R}^d$,
$$\overline{\dim}_{\mathrm{B}} E = \limsup_{R \to \infty}
  \frac{\log\big(R^{-d} \inf_{\mu \in \mathcal{P}(E)} \int_{|z| \le R} |\widehat{\mu}(z)|^2\,
  \mathrm{d}z\big)}{-\log R}.$$ -/
theorem upperBoxDim_eq_limsup_iInf_fourier {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : IsBounded E) :
    upperBoxDim E = Filter.limsup (fun R : ℝ ↦
      scaleLogRatio
        (ENNReal.ofReal (R ^ (-(d : ℝ))) *
          ⨅ μ ∈ probMeasuresOn E,
            ENNReal.ofReal (∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
              ‖charFun μ z‖ ^ 2))
        R⁻¹) atTop :=
  (boxDim_eq_liminf_limsup_iInf_fourier hE).2

end BoxDimFourier

/-! ### 3. Corollary 4.3: Fourier Expressions for Modified Lower Box-Counting Dimension -/

section ModifiedLowerBoxFourier

private lemma limsup_ballCorrelation_eq_fourier_seq {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    {R : ℕ → ℝ} (hR_pos : ∀ k, 0 < R k) (hR_top : Tendsto R atTop atTop) :
    Filter.limsup (fun k : ℕ ↦ scaleLogRatio (ballCorrelation μ (R k)⁻¹) (R k)⁻¹) atTop =
      Filter.limsup (fun k : ℕ ↦
        scaleLogRatio (ENNReal.ofReal ((R k) ^ (-(d : ℝ)) *
          ∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R k),
            ‖charFun μ z‖ ^ 2)) (R k)⁻¹) atTop := by
  have hr_tend : Tendsto (fun k ↦ (R k)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.comp hR_top
  refine (scaleLogRatio_liminf_limsup_eq_of_rpow_sandwich (d := d) hr_tend
    fun ε hε0 hε1 ↦ ?_).2
  obtain ⟨b₁, b₂, r₀, hb₁, hb₂, hr₀, _, hmain⟩ :=
    exists_measure_closedBall_fourier_bounds_of_isProbabilityMeasure μ hε0 hε1
  refine ⟨b₁, b₂, hb₁, hb₂, ?_⟩
  filter_upwards [hR_top.eventually (eventually_ge_atTop r₀⁻¹)] with k hk
  have hRk_pos : 0 < R k := hR_pos k
  have hRk_inv_le : (R k)⁻¹ ≤ r₀ := (inv_le_comm₀ hRk_pos hr₀).mpr hk
  obtain ⟨hlo, hhi⟩ := hmain (inv_pos.mpr hRk_pos) hRk_inv_le
  have hs := ofReal_ballCorrelation_fourier_sandwich μ hb₁ hb₂ hRk_pos hlo hhi
  rwa [← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hRk_pos _).le] at hs

private lemma setIntegral_norm_charFun_sq_smul {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (a : ℝ≥0∞) (R : ℝ) :
    (∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, ‖charFun (a • μ) z‖ ^ 2) =
      a.toReal ^ 2 *
        ∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, ‖charFun μ z‖ ^ 2 := by
  have hcf : ∀ z : EuclideanSpace ℝ (Fin d),
      ‖charFun (a • μ) z‖ ^ 2 = a.toReal ^ 2 * ‖charFun μ z‖ ^ 2 := fun z ↦ by
    rw [charFun_apply, charFun_apply, integral_smul_measure,
      norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg, mul_pow]
  simp_rw [hcf, integral_const_mul]

private lemma limsup_scaleLogRatio_mul_pos_const {α : Type*} {l : Filter α} {r : α → ℝ}
    {F : α → ℝ≥0∞} (hr : Tendsto r l (𝓝[>] 0)) {c : ℝ} (hc : 0 < c) :
    Filter.limsup (fun x ↦ scaleLogRatio (ENNReal.ofReal c * F x) (r x)) l =
      Filter.limsup (fun x ↦ scaleLogRatio (F x) (r x)) l := by
  have h := scaleLogRatio_liminf_limsup_eq_of_rpow_sandwich (d := 0) (r := r)
    (A := fun x ↦ ENNReal.ofReal c * F x) (F := F) hr fun ε _ _ ↦
      ⟨c, c, hc, hc, Eventually.of_forall fun x ↦ by simp⟩
  exact h.2

/-- Fourier characterization of modified lower box-counting dimension (probability-measure form):
for every compact set
$E \subseteq \mathbb{R}^d$,
$$\underline{\dim}_{\mathrm{MB}} E = \sup_{\emptyset \ne F \subseteq E}
  \inf_{R_k \nearrow \infty} \sup_{\mu \in \mathcal{P}(E),\, \mathrm{spt}\,\mu = F}
  \limsup_{k \to \infty} \frac{\log\big(R_k^{-d} \int_{|z| \le R_k}
  |\widehat{\mu}(z)|^2\,\mathrm{d}z\big)}{-\log R_k}.$$ -/
theorem modifiedLowerBoxDim_eq_iSup_iInf_iSup_limsup_fourier_prob {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : IsCompact E) :
    modifiedLowerBoxDim E =
      ⨆ (F : Set (EuclideanSpace ℝ (Fin d))) (_ : F ⊆ E) (_ : F.Nonempty),
        ⨅ (R : ℕ → ℝ) (_ : StrictMono R ∧ (∀ k, 0 < R k) ∧ Tendsto R atTop atTop),
          ⨆ (μ : Measure (EuclideanSpace ℝ (Fin d))) (_ : μ ∈ probMeasuresOn E ∧ μ.support = F),
            Filter.limsup (fun k : ℕ ↦
              scaleLogRatio (ENNReal.ofReal ((R k) ^ (-(d : ℝ)) *
                ∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R k),
                  ‖charFun μ z‖ ^ 2)) (R k)⁻¹) atTop := by
  rw [modifiedLowerBoxDim_eq_iSup_iInf_iSup_limsup_ballCorrelation_prob hE]
  refine iSup_congr fun F ↦ iSup_congr fun _ ↦ iSup_congr fun _ ↦ le_antisymm ?_ ?_
  · refine le_iInf fun R ↦ le_iInf fun ⟨hR_mono, hR_pos, hR_top⟩ ↦ ?_
    let r : ℕ → ℝ := fun k ↦ (R k)⁻¹
    have hr_anti : StrictAnti r := fun m n hmn ↦
      (inv_lt_inv₀ (hR_pos n) (hR_pos m)).mpr (hR_mono hmn)
    have hr_pos : ∀ k, 0 < r k := fun k ↦ inv_pos.mpr (hR_pos k)
    have hr_tend : Tendsto r atTop (𝓝 0) :=
      (tendsto_inv_atTop_nhdsGT_zero.comp hR_top).mono_right nhdsWithin_le_nhds
    refine iInf_le_of_le r <| iInf_le_of_le ⟨hr_anti, hr_pos, hr_tend⟩ ?_
    refine iSup_mono fun μ ↦ iSup_mono fun ⟨hμ_prob, _⟩ ↦ ?_
    have : IsProbabilityMeasure μ := hμ_prob.1
    exact (limsup_ballCorrelation_eq_fourier_seq μ hR_pos hR_top).le
  · refine le_iInf fun r ↦ le_iInf fun ⟨hr_anti, hr_pos, hr_tend⟩ ↦ ?_
    let R : ℕ → ℝ := fun k ↦ (r k)⁻¹
    have hR_mono : StrictMono R := fun m n hmn ↦
      (inv_lt_inv₀ (hr_pos m) (hr_pos n)).mpr (hr_anti hmn)
    have hR_pos : ∀ k, 0 < R k := fun k ↦ inv_pos.mpr (hr_pos k)
    have hr_nhds : Tendsto r atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hr_tend
        (Eventually.of_forall hr_pos)
    have hR_top : Tendsto R atTop atTop := tendsto_inv_nhdsGT_zero.comp hr_nhds
    refine iInf_le_of_le R <| iInf_le_of_le ⟨hR_mono, hR_pos, hR_top⟩ ?_
    refine iSup_mono fun μ ↦ iSup_mono fun ⟨hμ_prob, _⟩ ↦ ?_
    have : IsProbabilityMeasure μ := hμ_prob.1
    have heq := limsup_ballCorrelation_eq_fourier_seq μ hR_pos hR_top
    simpa [R, inv_inv] using heq.ge

/-- Fourier characterization of modified lower box-counting dimension (finite-measure form): for
every compact set $E \subseteq \mathbb{R}^d$,
$$\underline{\dim}_{\mathrm{MB}} E = \sup_{\emptyset \ne F \subseteq E}
  \inf_{R_k \nearrow \infty} \sup_{\mu \text{ finite},\, \mathrm{spt}\,\mu = F}
  \limsup_{k \to \infty} \frac{\log\big(R_k^{-d} \int_{|z| \le R_k}
  |\widehat{\mu}(z)|^2\,\mathrm{d}z\big)}{-\log R_k}.$$ -/
theorem modifiedLowerBoxDim_eq_iSup_iInf_iSup_limsup_fourier {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : IsCompact E) :
    modifiedLowerBoxDim E =
      ⨆ (F : Set (EuclideanSpace ℝ (Fin d))) (_ : F ⊆ E) (_ : F.Nonempty),
        ⨅ (R : ℕ → ℝ) (_ : StrictMono R ∧ (∀ k, 0 < R k) ∧ Tendsto R atTop atTop),
          ⨆ (μ : Measure (EuclideanSpace ℝ (Fin d))) (_ : IsFiniteMeasure μ ∧ μ.support = F),
            Filter.limsup (fun k : ℕ ↦
              scaleLogRatio (ENNReal.ofReal ((R k) ^ (-(d : ℝ)) *
                ∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R k),
                  ‖charFun μ z‖ ^ 2)) (R k)⁻¹) atTop := by
  rw [modifiedLowerBoxDim_eq_iSup_iInf_iSup_limsup_fourier_prob hE]
  refine iSup_congr fun F ↦ iSup_congr fun hFE ↦ iSup_congr fun hF_ne ↦
    iInf_congr fun R ↦ iInf_congr fun ⟨_, hR_pos, hR_top⟩ ↦ le_antisymm ?_ ?_
  · refine iSup_mono fun μ ↦ iSup_le fun ⟨hμ_prob, hμ_supp⟩ ↦ ?_
    have : IsProbabilityMeasure μ := hμ_prob.1
    exact le_iSup_of_le ⟨inferInstance, hμ_supp⟩ le_rfl
  · refine iSup_le fun μ ↦ iSup_le fun ⟨hμ_fin, hμ_supp⟩ ↦ ?_
    have hμ_pos : 0 < μ Set.univ := by
      rcases hF_ne with ⟨x, hx⟩
      rw [← hμ_supp] at hx
      by_contra h0
      have hμ0 : μ = 0 := Measure.measure_univ_eq_zero.mp (le_antisymm (not_lt.mp h0) zero_le)
      rw [hμ0, Measure.support_zero] at hx
      exact hx
    have hμ_ne_top : μ Set.univ ≠ ⊤ := measure_ne_top μ Set.univ
    let a : ℝ≥0∞ := (μ Set.univ)⁻¹
    have ha0 : a ≠ 0 := ENNReal.inv_ne_zero.mpr hμ_ne_top
    have ha_top : a ≠ ⊤ := ENNReal.inv_ne_top.mpr hμ_pos.ne'
    let ν : Measure (EuclideanSpace ℝ (Fin d)) := a • μ
    have hν_prob : IsProbabilityMeasure ν := ⟨by
      simp [ν, a, ENNReal.inv_mul_cancel hμ_pos.ne' hμ_ne_top]⟩
    have hν_supp : ν.support = F := by
      rw [← hμ_supp]; ext x
      simp only [Measure.mem_support_iff_forall, ν, smul_apply, smul_eq_mul, pos_iff_ne_zero,
        ne_eq, mul_eq_zero, ha0, false_or]
    have hν_mem : ν ∈ probMeasuresOn E :=
      ⟨hν_prob, measure_mono_null (Set.compl_subset_compl.mpr (hν_supp ▸ hFE))
        Measure.measure_compl_support⟩
    refine le_iSup_of_le ν <| le_iSup_of_le ⟨hν_mem, hν_supp⟩ ?_
    have ha_real_pos : 0 < a.toReal ^ 2 := sq_pos_of_pos (ENNReal.toReal_pos ha0 ha_top)
    have hr_tend : Tendsto (fun k ↦ (R k)⁻¹) atTop (𝓝[>] 0) :=
      tendsto_inv_atTop_nhdsGT_zero.comp hR_top
    have hscale : ∀ k, ENNReal.ofReal ((R k) ^ (-(d : ℝ)) *
          ∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R k), ‖charFun ν z‖ ^ 2) =
        ENNReal.ofReal (a.toReal ^ 2) *
          ENNReal.ofReal ((R k) ^ (-(d : ℝ)) *
            ∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R k),
              ‖charFun μ z‖ ^ 2) := fun k ↦ by
      rw [setIntegral_norm_charFun_sq_smul μ a (R k),
        ← ENNReal.ofReal_mul ha_real_pos.le]
      congr 1; ring
    simp_rw [hscale]
    exact (limsup_scaleLogRatio_mul_pos_const hr_tend ha_real_pos).ge

end ModifiedLowerBoxFourier

/-! ### 4. Corollary 4.4: Fourier Expressions for Correlation Dimensions of Measures -/

section MeasureCorrelationDimFourier

private lemma correlationDim_eq_liminf_limsup_fourier {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] :
    lowerCorrelationDim μ = Filter.liminf (fun R : ℝ ↦
      scaleLogRatio (ENNReal.ofReal (R ^ (-(d : ℝ)) *
        ∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
          ‖charFun μ z‖ ^ 2)) R⁻¹) atTop ∧
    upperCorrelationDim μ = Filter.limsup (fun R : ℝ ↦
      scaleLogRatio (ENNReal.ofReal (R ^ (-(d : ℝ)) *
        ∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
          ‖charFun μ z‖ ^ 2)) R⁻¹) atTop := by
  rw [lowerCorrelationDim_def, upperCorrelationDim_def, ← liminf_inv_atTop, ← limsup_inv_atTop]
  refine scaleLogRatio_liminf_limsup_eq_of_rpow_sandwich (d := d)
    tendsto_inv_atTop_nhdsGT_zero fun ε hε0 hε1 ↦ ?_
  obtain ⟨b₁, b₂, r₀, hb₁, hb₂, hr₀, _, hmain⟩ :=
    exists_measure_closedBall_fourier_bounds_of_isProbabilityMeasure μ hε0 hε1
  refine ⟨b₁, b₂, hb₁, hb₂, ?_⟩
  filter_upwards [eventually_ge_atTop r₀⁻¹] with R hR
  have hR_pos : 0 < R := (inv_pos.mpr hr₀).trans_le hR
  have hR_inv_le : R⁻¹ ≤ r₀ := (inv_le_comm₀ hR_pos hr₀).mpr hR
  obtain ⟨hlo, hhi⟩ := hmain (inv_pos.mpr hR_pos) hR_inv_le
  have hs := ofReal_ballCorrelation_fourier_sandwich μ hb₁ hb₂ hR_pos hlo hhi
  rwa [← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hR_pos _).le] at hs

/-- Fourier characterization of lower correlation dimension: for every Borel probability measure
$\mu$ on $\mathbb{R}^d$,
$$\underline{\dim}_{\mathrm{C}} \mu = \liminf_{R \to \infty}
  \frac{\log\big(R^{-d} \int_{|z| \le R} |\widehat{\mu}(z)|^2\,\mathrm{d}z\big)}{-\log R}.$$ -/
theorem lowerCorrelationDim_eq_liminf_fourier {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] :
    lowerCorrelationDim μ = Filter.liminf (fun R : ℝ ↦
      scaleLogRatio (ENNReal.ofReal (R ^ (-(d : ℝ)) *
        ∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
          ‖charFun μ z‖ ^ 2)) R⁻¹) atTop :=
  (correlationDim_eq_liminf_limsup_fourier μ).1

/-- Fourier characterization of upper correlation dimension: for every Borel probability measure
$\mu$ on $\mathbb{R}^d$,
$$\overline{\dim}_{\mathrm{C}} \mu = \limsup_{R \to \infty}
  \frac{\log\big(R^{-d} \int_{|z| \le R} |\widehat{\mu}(z)|^2\,\mathrm{d}z\big)}{-\log R}.$$ -/
theorem upperCorrelationDim_eq_limsup_fourier {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] :
    upperCorrelationDim μ = Filter.limsup (fun R : ℝ ↦
      scaleLogRatio (ENNReal.ofReal (R ^ (-(d : ℝ)) *
        ∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
          ‖charFun μ z‖ ^ 2)) R⁻¹) atTop :=
  (correlationDim_eq_liminf_limsup_fourier μ).2

private lemma upperCorrelationDim_le_dim {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] :
    upperCorrelationDim μ ≤ ENNReal.ofReal (d : ℝ) := by
  rw [upperCorrelationDim_eq_limsup_fourier μ]
  obtain ⟨R₀, c₀, hR₀, hc₀, hlo⟩ := exists_pos_forall_le_setIntegral_norm_charFun_sq μ
  refine ENNReal.le_of_forall_pos_le_add fun η hη _ ↦ ?_
  have hη_pos : (0 : ℝ) < (η : ℝ) := NNReal.coe_pos.mpr hη
  have hlog_ev : ∀ᶠ R : ℝ in atTop, Real.log c₀ / Real.log R⁻¹ < (η : ℝ) :=
    (tendsto_log_div_log_zero tendsto_inv_atTop_nhdsGT_zero c₀).eventually (gt_mem_nhds hη_pos)
  refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [eventually_ge_atTop (max R₀ 2), hlog_ev] with R hR hlog
  have hR1 : 1 < R := by linarith [le_max_right R₀ 2]
  have hR0 : 0 < R := zero_lt_one.trans hR1
  have hr0 : 0 < R⁻¹ := inv_pos.mpr hR0
  have hr1 : R⁻¹ < 1 := inv_lt_one_of_one_lt₀ hR1
  have hbound : ENNReal.ofReal (c₀ * (R⁻¹) ^ (d : ℝ)) * 1 ≤
      ENNReal.ofReal (R ^ (-(d : ℝ)) *
        ∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, ‖charFun μ z‖ ^ 2) := by
    rw [mul_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.inv_rpow hR0.le, ← Real.rpow_neg hR0.le, mul_comm]
    exact mul_le_mul_of_nonneg_left (hlo R ((le_max_left R₀ 2).trans hR))
      (Real.rpow_pos_of_pos hR0 _).le
  calc scaleLogRatio (ENNReal.ofReal (R ^ (-(d : ℝ)) *
          ∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, ‖charFun μ z‖ ^ 2)) R⁻¹
      ≤ scaleLogRatio (ENNReal.ofReal (c₀ * (R⁻¹) ^ (d : ℝ)) * 1) R⁻¹ :=
        scaleLogRatio_anti_left hbound hr0 hr1
    _ ≤ scaleLogRatio 1 R⁻¹ + ENNReal.ofReal ((d : ℝ) + Real.log c₀ / Real.log R⁻¹) :=
        scaleLogRatio_mul_ofReal_rpow_le hc₀ hr0 hr1
    _ ≤ ENNReal.ofReal ((d : ℝ) + (η : ℝ)) := by
        rw [scaleLogRatio_one, zero_add]; exact ENNReal.ofReal_le_ofReal (by linarith)
    _ = ENNReal.ofReal (d : ℝ) + (η : ℝ≥0∞) := by
        rw [ENNReal.ofReal_add (Nat.cast_nonneg d) hη_pos.le, ENNReal.ofReal_coe_nnreal]

private lemma lowerCorrelationDim_le_dim {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] :
    lowerCorrelationDim μ ≤ ENNReal.ofReal (d : ℝ) :=
  (lowerCorrelationDim_le_upperCorrelationDim μ).trans (upperCorrelationDim_le_dim μ)

end MeasureCorrelationDimFourier

/-! ### 5. Corollary 4.5: Fourier Expression for Upper Correlation Dimension of Sets -/

section UpperCorrelationDimSetFourier

/-- Fourier infimum characterization of upper correlation dimension: for every set
$E \subseteq \mathbb{R}^d$,
$$\overline{\dim}_{\mathrm{C}} E = \inf\Big\{s \ge 0 : \forall \mu \in \mathcal{P}(E),\,
  \text{for sufficiently large } R,\,
  \int_{|z| \le R} |\widehat{\mu}(z)|^2\,\mathrm{d}z \ge R^{d - s}\Big\}.$$ -/
theorem upperCorrelationDimSet_eq_iInf_fourier {d : ℕ}
    (E : Set (EuclideanSpace ℝ (Fin d))) :
    upperCorrelationDimSet E =
      ⨅ (s : ℝ) (_ : 0 ≤ s) (_ : ∀ μ ∈ probMeasuresOn E,
          ∀ᶠ R : ℝ in atTop,
            R ^ ((d : ℝ) - s) ≤
              ∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, ‖charFun μ z‖ ^ 2),
        ENNReal.ofReal s := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun s ↦ le_iInf fun _ ↦ le_iInf fun hs ↦ ?_
    rw [upperCorrelationDimSet_def]
    refine iSup₂_le fun μ hμ ↦ ?_
    have : IsProbabilityMeasure μ := hμ.1
    rw [upperCorrelationDim_eq_limsup_fourier μ]
    refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ), hs μ hμ] with R hR1 hI
    have hR0 : 0 < R := zero_lt_one.trans hR1
    refine scaleLogRatio_le_ofReal_of_rpow_le (inv_pos.mpr hR0) (inv_lt_one_of_one_lt₀ hR1) ?_
    refine ENNReal.ofReal_le_ofReal ?_
    calc (R⁻¹) ^ s = R ^ (-(d : ℝ)) * R ^ ((d : ℝ) - s) := by
          rw [Real.inv_rpow hR0.le, ← Real.rpow_neg hR0.le, ← Real.rpow_add hR0]; ring_nf
      _ ≤ R ^ (-(d : ℝ)) *
            ∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, ‖charFun μ z‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hI (Real.rpow_pos_of_pos hR0 _).le
  · have htop : upperCorrelationDimSet E ≠ ⊤ := by
      refine ne_top_of_le_ne_top (b := ENNReal.ofReal (d : ℝ)) ENNReal.ofReal_ne_top ?_
      rw [upperCorrelationDimSet_def]
      exact iSup₂_le fun μ hμ ↦ @upperCorrelationDim_le_dim d μ hμ.1
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    let s : ℝ := (upperCorrelationDimSet E).toReal + (ε : ℝ)
    have hs0 : 0 ≤ s := by positivity
    have hs_eq : ENNReal.ofReal s = upperCorrelationDimSet E + (ε : ℝ≥0∞) := by
      dsimp [s]
      rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (NNReal.coe_nonneg ε),
        ENNReal.ofReal_toReal htop, ENNReal.ofReal_coe_nnreal]
    have hlt : upperCorrelationDimSet E < ENNReal.ofReal s := by
      rw [hs_eq]
      exact ENNReal.lt_add_right htop (ENNReal.coe_pos.mpr hε).ne'
    rw [← hs_eq]
    refine iInf_le_of_le s <| iInf_le_of_le hs0 <| iInf_le_of_le (fun μ hμ ↦ ?_) le_rfl
    have : IsProbabilityMeasure μ := hμ.1
    have hμ_lt : upperCorrelationDim μ < ENNReal.ofReal s :=
      (le_iSup₂_of_le μ hμ le_rfl : upperCorrelationDim μ ≤ upperCorrelationDimSet E).trans_lt hlt
    rw [upperCorrelationDim_eq_limsup_fourier μ] at hμ_lt
    filter_upwards [eventually_gt_atTop (1 : ℝ),
      Filter.eventually_lt_of_limsup_lt hμ_lt (by isBoundedDefault)] with R hR1 hRlt
    have hR0 : 0 < R := zero_lt_one.trans hR1
    have hpow := rpow_lt_of_scaleLogRatio_lt_ofReal
      (inv_pos.mpr hR0) (inv_lt_one_of_one_lt₀ hR1) hRlt
    have hI_nn : 0 ≤ R ^ (-(d : ℝ)) *
        ∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, ‖charFun μ z‖ ^ 2 :=
      mul_nonneg (Real.rpow_pos_of_pos hR0 _).le
        (setIntegral_nonneg Metric.isClosed_closedBall.measurableSet fun _ _ ↦ sq_nonneg _)
    have hlt_real : (R⁻¹) ^ s < R ^ (-(d : ℝ)) *
        ∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, ‖charFun μ z‖ ^ 2 :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Real.rpow_pos_of_pos (inv_pos.mpr hR0) s).le).mp hpow
    have hmul := mul_lt_mul_of_pos_left hlt_real (Real.rpow_pos_of_pos hR0 (d : ℝ))
    have hlhs : R ^ (d : ℝ) * (R⁻¹) ^ s = R ^ ((d : ℝ) - s) := by
      rw [Real.inv_rpow hR0.le, ← Real.rpow_neg hR0.le, ← Real.rpow_add hR0, sub_eq_add_neg]
    have hrhs : R ^ (d : ℝ) * (R ^ (-(d : ℝ)) *
        ∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, ‖charFun μ z‖ ^ 2) =
        ∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, ‖charFun μ z‖ ^ 2 := by
      rw [← mul_assoc, ← Real.rpow_add hR0, add_neg_cancel, Real.rpow_zero, one_mul]
    rw [hlhs, hrhs] at hmul
    exact hmul.le

end UpperCorrelationDimSetFourier

/-! ### 6. Corollary 4.6: Fourier Characterizations of Lower Correlation and Hausdorff Dimension -/

section HausdorffDimFourier

private lemma le_of_forall_pos_ofReal_lt_self {a b : ℝ≥0∞}
    (h : ∀ s : ℝ, 0 < s → ENNReal.ofReal s < a → ENNReal.ofReal s ≤ b) : a ≤ b := by
  by_cases ha0 : a = 0
  · rw [ha0]; exact zero_le
  by_cases hatop : a = ⊤
  · rw [hatop, top_le_iff]
    by_contra hb
    have h1 := h (b.toReal + 1) (by positivity) (by rw [hatop]; exact ENNReal.ofReal_lt_top)
    have h2 : b.toReal + 1 ≤ b.toReal := by
      simpa [ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ b.toReal + 1)] using
        ENNReal.toReal_mono hb h1
    linarith
  have ha_pos : 0 < a.toReal := ENNReal.toReal_pos ha0 hatop
  refine le_of_forall_lt fun c hc ↦ ?_
  by_cases hc0 : c = 0
  · rw [hc0]; exact zero_le.trans_lt (by
      have := h (a.toReal / 2) (half_pos ha_pos) (by
        conv_rhs => rw [← ENNReal.ofReal_toReal hatop]
        exact (ENNReal.ofReal_lt_ofReal_iff ha_pos).mpr (half_lt_self ha_pos))
      exact (ENNReal.ofReal_pos.mpr (half_pos ha_pos)).trans_le this)
  have hctop : c ≠ ⊤ := ne_top_of_lt hc
  have hca : c.toReal < a.toReal := (ENNReal.toReal_lt_toReal hctop hatop).mpr hc
  let s : ℝ := (c.toReal + a.toReal) / 2
  have hs_pos : 0 < s := by
    have : 0 < c.toReal := ENNReal.toReal_pos hc0 hctop
    dsimp [s]; linarith
  have hcs : c < ENNReal.ofReal s := by
    rw [← ENNReal.ofReal_toReal hctop]
    exact (ENNReal.ofReal_lt_ofReal_iff hs_pos).mpr (by dsimp [s]; linarith)
  have hsa : ENNReal.ofReal s < a := by
    rw [← ENNReal.ofReal_toReal hatop]
    exact (ENNReal.ofReal_lt_ofReal_iff ha_pos).mpr (by dsimp [s]; linarith)
  exact hcs.trans_le (h s hs_pos hsa)

/-- Fourier ball-growth characterization of lower correlation dimension: for every
set $E \subseteq \mathbb{R}^d$,
$$\underline{\dim}_{\mathrm{C}} E = \sup\Big\{0 \le s \le d : \exists \mu \in \mathcal{P}(E),\,
  \text{for sufficiently large } R,\,
  \int_{|z| \le R} |\widehat{\mu}(z)|^2\,\mathrm{d}z \le R^{d - s}\Big\}.$$ -/
theorem lowerCorrelationDimSet_eq_iSup_fourier_ball {d : ℕ}
    (E : Set (EuclideanSpace ℝ (Fin d))) :
    lowerCorrelationDimSet E =
      ⨆ (s : ℝ) (_ : 0 ≤ s) (_ : s ≤ (d : ℝ))
        (_ : ∃ μ ∈ probMeasuresOn E, ∀ᶠ R : ℝ in atTop,
          (∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, ‖charFun μ z‖ ^ 2) ≤
            R ^ ((d : ℝ) - s)),
        ENNReal.ofReal s := by
  refine le_antisymm ?_ ?_
  · rw [lowerCorrelationDimSet_def]
    refine iSup₂_le fun μ hμ ↦ ?_
    have : IsProbabilityMeasure μ := hμ.1
    refine le_of_forall_pos_ofReal_lt_self fun s hs0 hs_lt ↦ ?_
    have hsd : s ≤ (d : ℝ) := by
      have hlt_d : ENNReal.ofReal s < ENNReal.ofReal (d : ℝ) :=
        hs_lt.trans_le (lowerCorrelationDim_le_dim μ)
      exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs0.le).mp hlt_d).le
    rw [lowerCorrelationDim_eq_liminf_fourier μ] at hs_lt
    refine le_iSup_of_le s <| le_iSup_of_le hs0.le <| le_iSup_of_le hsd <|
      le_iSup_of_le ⟨μ, hμ, ?_⟩ le_rfl
    filter_upwards [eventually_gt_atTop (1 : ℝ),
      Filter.eventually_lt_of_lt_liminf hs_lt (by isBoundedDefault)] with R hR1 hRlt
    have hR0 : 0 < R := zero_lt_one.trans hR1
    have hpow := lt_rpow_of_ofReal_lt_scaleLogRatio
      (inv_pos.mpr hR0) (inv_lt_one_of_one_lt₀ hR1) hRlt
    have hlt_real : R ^ (-(d : ℝ)) *
        (∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, ‖charFun μ z‖ ^ 2) <
        (R⁻¹) ^ s :=
      (ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos (inv_pos.mpr hR0) s)).mp hpow
    have hmul := mul_lt_mul_of_pos_left hlt_real (Real.rpow_pos_of_pos hR0 (d : ℝ))
    have hlhs : R ^ (d : ℝ) * (R ^ (-(d : ℝ)) *
        ∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, ‖charFun μ z‖ ^ 2) =
        ∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, ‖charFun μ z‖ ^ 2 := by
      rw [← mul_assoc, ← Real.rpow_add hR0, add_neg_cancel, Real.rpow_zero, one_mul]
    have hrhs : R ^ (d : ℝ) * (R⁻¹) ^ s = R ^ ((d : ℝ) - s) := by
      rw [Real.inv_rpow hR0.le, ← Real.rpow_neg hR0.le, ← Real.rpow_add hR0, sub_eq_add_neg]
    rw [hlhs, hrhs] at hmul
    exact hmul.le
  · refine iSup_le fun s ↦ iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun ⟨μ, hμ, hI⟩ ↦ ?_
    have : IsProbabilityMeasure μ := hμ.1
    rw [lowerCorrelationDimSet_def]
    refine le_iSup₂_of_le μ hμ ?_
    rw [lowerCorrelationDim_eq_liminf_fourier μ]
    refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ), hI] with R hR1 hIR
    have hR0 : 0 < R := zero_lt_one.trans hR1
    refine ofReal_le_scaleLogRatio_of_le_rpow (inv_pos.mpr hR0) (inv_lt_one_of_one_lt₀ hR1) ?_
    refine ENNReal.ofReal_le_ofReal ?_
    calc R ^ (-(d : ℝ)) *
          ∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, ‖charFun μ z‖ ^ 2
        ≤ R ^ (-(d : ℝ)) * R ^ ((d : ℝ) - s) :=
          mul_le_mul_of_nonneg_left hIR (Real.rpow_pos_of_pos hR0 _).le
      _ = (R⁻¹) ^ s := by
          rw [← Real.rpow_add hR0, Real.inv_rpow hR0.le, ← Real.rpow_neg hR0.le]; ring_nf

/-- Fourier ball-growth characterization of Hausdorff dimension: for every analytic set
$E \subseteq \mathbb{R}^d$,
$$\dim_{\mathrm{H}} E = \sup\Big\{0 \le s \le d : \exists \mu \in \mathcal{P}(E),\,
  \text{for sufficiently large } R,\,
  \int_{|z| \le R} |\widehat{\mu}(z)|^2\,\mathrm{d}z \le R^{d - s}\Big\}.$$ -/
theorem dimH_eq_iSup_fourier_ball_of_analyticSet {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : AnalyticSet E) :
    dimH E =
      ⨆ (s : ℝ) (_ : 0 ≤ s) (_ : s ≤ (d : ℝ))
        (_ : ∃ μ ∈ probMeasuresOn E, ∀ᶠ R : ℝ in atTop,
          (∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, ‖charFun μ z‖ ^ 2) ≤
            R ^ ((d : ℝ) - s)),
        ENNReal.ofReal s := by
  rw [dimH_eq_lowerCorrelationDimSet_of_analyticSet hE, lowerCorrelationDimSet_eq_iSup_fourier_ball]

/-- Fourier ball-growth characterization of Hausdorff dimension: for every Borel set
$E \subseteq \mathbb{R}^d$,
$$\dim_{\mathrm{H}} E = \sup\Big\{0 \le s \le d : \exists \mu \in \mathcal{P}(E),\,
  \text{for sufficiently large } R,\,
  \int_{|z| \le R} |\widehat{\mu}(z)|^2\,\mathrm{d}z \le R^{d - s}\Big\}.$$ -/
theorem dimH_eq_iSup_fourier_ball {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : MeasurableSet E) :
    dimH E =
      ⨆ (s : ℝ) (_ : 0 ≤ s) (_ : s ≤ (d : ℝ))
        (_ : ∃ μ ∈ probMeasuresOn E, ∀ᶠ R : ℝ in atTop,
          (∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, ‖charFun μ z‖ ^ 2) ≤
            R ^ ((d : ℝ) - s)),
        ENNReal.ofReal s :=
  dimH_eq_iSup_fourier_ball_of_analyticSet hE.analyticSet

private lemma tsum_ofReal_two_inv_rpow_lt_top {α : ℝ} (hα : 0 < α) :
    (∑' k : ℕ, ENNReal.ofReal (((2 : ℝ)⁻¹ ^ k) ^ α)) < ⊤ := by
  have hq_lt : (2 : ℝ)⁻¹ ^ α < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hα
  have hterm : ∀ k : ℕ, ENNReal.ofReal (((2 : ℝ)⁻¹ ^ k) ^ α) =
      (ENNReal.ofReal ((2 : ℝ)⁻¹ ^ α)) ^ k := fun k ↦ by
    rw [← ENNReal.ofReal_pow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
  simp_rw [hterm]
  rw [ENNReal.tsum_geometric]
  exact ENNReal.inv_lt_top.mpr (tsub_pos_iff_lt.mpr <| by
    simpa [ENNReal.ofReal_one] using ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr hq_lt)

private lemma rieszEnergy_lt_top_of_lt_lowerCorrelationDim {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] {s : ℝ}
    (hs0 : 0 < s) (hs_lt : ENNReal.ofReal s < lowerCorrelationDim μ) :
    rieszEnergy μ s < ⊤ := by
  have hle_d : lowerCorrelationDim μ ≤ ENNReal.ofReal (d : ℝ) := lowerCorrelationDim_le_dim μ
  have htop : lowerCorrelationDim μ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle_d
  have hlt_real : s < (lowerCorrelationDim μ).toReal := by
    have := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top htop).mpr hs_lt
    rwa [ENNReal.toReal_ofReal hs0.le] at this
  let t : ℝ := (s + (lowerCorrelationDim μ).toReal) / 2
  have hst : s < t := by dsimp [t]; linarith
  have ht0 : 0 < t := hs0.trans hst
  have ht_lt : ENNReal.ofReal t < lowerCorrelationDim μ := by
    rw [← ENNReal.ofReal_toReal htop]
    exact (ENNReal.ofReal_lt_ofReal_iff (hs0.trans hlt_real)).mpr (by dsimp [t]; linarith)
  rw [lowerCorrelationDim_def] at ht_lt
  obtain ⟨r₀, hr₀, hball_ev⟩ := Metric.mem_nhdsWithin_iff.mp <|
    (Filter.eventually_lt_of_lt_liminf ht_lt (by isBoundedDefault)).and
      (Ioo_mem_nhdsGT zero_lt_one)
  let ρ : ℝ := min (r₀ / 2) (1 / 2)
  have hρ0 : 0 < ρ := lt_min (half_pos hr₀) (by norm_num)
  have hball : ∀ r : ℝ, 0 < r → r ≤ ρ → ballCorrelation μ r ≤ ENNReal.ofReal (r ^ t) := by
    intro r hr0_r hr_le
    have hdist : r ∈ Metric.ball (0 : ℝ) r₀ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr0_r]
      exact hr_le.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr₀))
    have ⟨hscale, hr0', hr1'⟩ := hball_ev ⟨hdist, hr0_r⟩
    exact (lt_rpow_of_ofReal_lt_scaleLogRatio hr0' hr1' hscale).le
  have hdiag : (μ.prod μ) {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
      dist p.1 p.2 = 0} = 0 := by
    have htend0 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((ρ * (2 : ℝ)⁻¹ ^ n) ^ t)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ ↦ (ρ * (2 : ℝ)⁻¹ ^ n) ^ t) atTop (𝓝 0) := by
        simpa [mul_zero, Real.zero_rpow ht0.ne'] using
          ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹)
            (by norm_num) (by norm_num)).const_mul ρ).rpow_const (Or.inr ht0.le)
      simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp h0
    refine nonpos_iff_eq_zero.mp <| ge_of_tendsto htend0 (Eventually.of_forall fun n ↦ ?_)
    have hrn_pos : 0 < ρ * (2 : ℝ)⁻¹ ^ n := by positivity
    have hrn_le : ρ * (2 : ℝ)⁻¹ ^ n ≤ ρ :=
      mul_le_of_le_one_right hρ0.le (pow_le_one₀ (by norm_num) (by norm_num))
    calc (μ.prod μ) {p | dist p.1 p.2 = 0}
        ≤ (μ.prod μ) {p | dist p.1 p.2 ≤ ρ * (2 : ℝ)⁻¹ ^ n} :=
          measure_mono fun p (hp : dist p.1 p.2 = 0) ↦ by
            change dist p.1 p.2 ≤ _; rw [hp]; exact hrn_pos.le
      _ = ballCorrelation μ (ρ * (2 : ℝ)⁻¹ ^ n) := (ballCorrelation_eq_prod μ _).symm
      _ ≤ ENNReal.ofReal ((ρ * (2 : ℝ)⁻¹ ^ n) ^ t) := hball _ hrn_pos hrn_le
  let A : ℕ → Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) := fun k ↦
    {p | ρ * (2 : ℝ)⁻¹ ^ (k + 1) < dist p.1 p.2 ∧ dist p.1 p.2 ≤ ρ * (2 : ℝ)⁻¹ ^ k}
  let B : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) := {p | ρ < dist p.1 p.2}
  have hA_m : ∀ k, MeasurableSet (A k) := fun k ↦
    (isOpen_lt continuous_const continuous_dist).measurableSet.inter
      (isClosed_le continuous_dist continuous_const).measurableSet
  have hB_m : MeasurableSet B := (isOpen_lt continuous_const continuous_dist).measurableSet
  have hae : ∀ᵐ p ∂(μ.prod μ), edist p.1 p.2 ^ (-s) ≤
      B.indicator (fun _ ↦ ENNReal.ofReal (ρ ^ (-s))) p +
        ∑' k : ℕ, (A k).indicator
          (fun _ ↦ ENNReal.ofReal ((ρ * (2 : ℝ)⁻¹ ^ (k + 1)) ^ (-s))) p := by
    refine (by simp only [ae_iff, not_not]; exact hdiag :
      ∀ᵐ p ∂(μ.prod μ), dist p.1 p.2 ≠ 0).mono fun p hp0 ↦ ?_
    have hd_pos : 0 < dist p.1 p.2 := lt_of_le_of_ne dist_nonneg (Ne.symm hp0)
    by_cases h1 : ρ < dist p.1 p.2
    · refine le_trans ?_ le_self_add
      rw [indicator_of_mem h1, edist_dist, ← ENNReal.ofReal_rpow_of_pos hρ0,
        ENNReal.rpow_neg, ENNReal.rpow_neg]
      exact ENNReal.inv_le_inv.mpr
        (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal h1.le) hs0.le)
    · push Not at h1
      have hex : ∃ m : ℕ, ρ * (2 : ℝ)⁻¹ ^ m < dist p.1 p.2 := by
        have htend : Tendsto (fun m : ℕ ↦ ρ * (2 : ℝ)⁻¹ ^ m) atTop (𝓝 0) := by
          simpa [mul_zero] using
            (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹)
              (by norm_num) (by norm_num)).const_mul ρ
        exact (htend.eventually (gt_mem_nhds hd_pos)).exists
      classical
      let m : ℕ := Nat.find hex
      have hm_lt : ρ * (2 : ℝ)⁻¹ ^ m < dist p.1 p.2 := Nat.find_spec hex
      have hm_pos : 0 < m := by
        by_contra hm0
        have := Nat.eq_zero_of_not_pos hm0
        rw [this, pow_zero, mul_one] at hm_lt
        linarith
      have hpA : p ∈ A (m - 1) := ⟨by rwa [Nat.sub_add_cancel hm_pos], by
        have hmin := Nat.find_min hex (Nat.sub_lt hm_pos zero_lt_one)
        push Not at hmin
        exact hmin⟩
      refine le_trans ?_ (le_add_self.trans' (le_tsum (fun j : ℕ ↦
        (A j).indicator (fun _ ↦ ENNReal.ofReal ((ρ * (2 : ℝ)⁻¹ ^ (j + 1)) ^ (-s))) p) (m - 1)))
      rw [indicator_of_mem hpA, edist_dist, ← ENNReal.ofReal_rpow_of_pos (by positivity),
        ENNReal.rpow_neg, ENNReal.rpow_neg]
      exact ENNReal.inv_le_inv.mpr
        (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hpA.1.le) hs0.le)
  rw [rieszEnergy_def]
  calc ∫⁻ p, edist p.1 p.2 ^ (-s) ∂(μ.prod μ)
      ≤ ∫⁻ p, (B.indicator (fun _ ↦ ENNReal.ofReal (ρ ^ (-s))) p +
          ∑' k : ℕ, (A k).indicator
            (fun _ ↦ ENNReal.ofReal ((ρ * (2 : ℝ)⁻¹ ^ (k + 1)) ^ (-s))) p) ∂(μ.prod μ) :=
        lintegral_mono_ae hae
    _ = ENNReal.ofReal (ρ ^ (-s)) * (μ.prod μ) B +
          ∑' k : ℕ, ENNReal.ofReal ((ρ * (2 : ℝ)⁻¹ ^ (k + 1)) ^ (-s)) * (μ.prod μ) (A k) := by
        rw [lintegral_add_left (measurable_const.indicator hB_m), lintegral_indicator hB_m,
          setLIntegral_const,
          lintegral_tsum fun k ↦ (measurable_const.indicator (hA_m k)).aemeasurable]
        simp_rw [lintegral_indicator (hA_m _), setLIntegral_const]
    _ < ⊤ := ENNReal.add_lt_top.mpr
        ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ B), by
          have hterm : ∀ k : ℕ,
              ENNReal.ofReal ((ρ * (2 : ℝ)⁻¹ ^ (k + 1)) ^ (-s)) * (μ.prod μ) (A k) ≤
                ENNReal.ofReal (ρ ^ (t - s) * (2 : ℝ) ^ s) *
                  ENNReal.ofReal (((2 : ℝ)⁻¹ ^ k) ^ (t - s)) := fun k ↦ by
            have hrk_pos : 0 < ρ * (2 : ℝ)⁻¹ ^ k := by positivity
            have hrk_le : ρ * (2 : ℝ)⁻¹ ^ k ≤ ρ :=
              mul_le_of_le_one_right hρ0.le (pow_le_one₀ (by norm_num) (by norm_num))
            have hA_le : (μ.prod μ) (A k) ≤ ENNReal.ofReal ((ρ * (2 : ℝ)⁻¹ ^ k) ^ t) :=
              (measure_mono (show A k ⊆ {p | dist p.1 p.2 ≤ ρ * (2 : ℝ)⁻¹ ^ k} from
                fun _ hp ↦ hp.2)).trans <|
                (ballCorrelation_eq_prod μ (ρ * (2 : ℝ)⁻¹ ^ k)).symm.trans_le
                  (hball _ hrk_pos hrk_le)
            refine (mul_le_mul_right hA_le _).trans_eq ?_
            rw [← ENNReal.ofReal_mul (Real.rpow_pos_of_pos (by positivity) _).le,
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            have h2k : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k := by positivity
            rw [pow_succ, show ρ * ((2 : ℝ)⁻¹ ^ k * (2 : ℝ)⁻¹) = (ρ * (2 : ℝ)⁻¹ ^ k) * (2 : ℝ)⁻¹
                by ring,
              Real.mul_rpow hrk_pos.le (by norm_num),
              Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
              ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
              neg_neg, Real.mul_rpow hρ0.le h2k.le, Real.mul_rpow hρ0.le h2k.le,
              sub_eq_add_neg, Real.rpow_add hρ0, Real.rpow_add h2k]
            ring
          exact (tsum_le_tsum hterm).trans_lt <| by
            rw [ENNReal.tsum_mul_left]
            exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
              (tsum_ofReal_two_inv_rpow_lt_top (sub_pos.mpr hst))⟩

private lemma lintegral_norm_rpow_closedBall_lt_top {d : ℕ} {t : ℝ}
    (ht0 : 0 < t) (htd : t < (d : ℝ)) :
    (∫⁻ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
      ENNReal.ofReal (‖z‖ ^ (t - (d : ℝ)))) < ⊤ := by
  have hd_pos : 0 < d := by
    by_contra hd0
    have : d = 0 := Nat.eq_zero_of_not_pos hd0
    subst this; simp at htd; linarith
  have : Nonempty (Fin d) := ⟨⟨0, hd_pos⟩⟩
  have hzero : volume ({(0 : EuclideanSpace ℝ (Fin d))} : Set (EuclideanSpace ℝ (Fin d))) = 0 :=
    measure_singleton 0
  let A : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun k ↦
    {z | (2 : ℝ)⁻¹ ^ (k + 1) < ‖z‖ ∧ ‖z‖ ≤ (2 : ℝ)⁻¹ ^ k}
  have hA_m : ∀ k, MeasurableSet (A k) := fun k ↦
    (isOpen_lt continuous_const continuous_norm).measurableSet.inter
      (isClosed_le continuous_norm continuous_const).measurableSet
  have hae : ∀ᵐ z ∂volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1),
      ENNReal.ofReal (‖z‖ ^ (t - (d : ℝ))) ≤
        ∑' k : ℕ, (A k).indicator
          (fun _ ↦ ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (k + 1)) ^ (t - (d : ℝ)))) z := by
    have hmem : ∀ᵐ z ∂volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1),
        z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 :=
      ae_restrict_mem Metric.isClosed_closedBall.measurableSet
    have hne0_vol : ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), z ≠ 0 := by
      rw [ae_iff]; simp
    have hne0 : ∀ᵐ z ∂volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1),
        z ≠ 0 := by
      rw [ae_restrict_iff' Metric.isClosed_closedBall.measurableSet]
      filter_upwards [hne0_vol] with z hz _
      exact hz
    filter_upwards [hmem, hne0] with z hz hz0
    have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hnorm_le : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hex : ∃ m : ℕ, (2 : ℝ)⁻¹ ^ m < ‖z‖ :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).eventually
        (gt_mem_nhds hnorm_pos)).exists
    classical
    let m : ℕ := Nat.find hex
    have hm_lt : (2 : ℝ)⁻¹ ^ m < ‖z‖ := Nat.find_spec hex
    have hm_pos : 0 < m := by
      by_contra hm0
      have := Nat.eq_zero_of_not_pos hm0
      rw [this, pow_zero] at hm_lt
      linarith
    have hzA : z ∈ A (m - 1) := ⟨by rwa [Nat.sub_add_cancel hm_pos], by
      have hmin := Nat.find_min hex (Nat.sub_lt hm_pos zero_lt_one)
      push Not at hmin
      exact hmin⟩
    refine le_trans ?_ (le_tsum (fun j : ℕ ↦
      (A j).indicator (fun _ ↦ ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (j + 1)) ^ (t - (d : ℝ)))) z) (m - 1))
    rw [indicator_of_mem hzA]
    exact ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_nonpos (by positivity) hzA.1.le (sub_nonpos.mpr htd.le))
  calc ∫⁻ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
        ENNReal.ofReal (‖z‖ ^ (t - (d : ℝ)))
      ≤ ∫⁻ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
          ∑' k : ℕ, (A k).indicator
            (fun _ ↦ ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (k + 1)) ^ (t - (d : ℝ)))) z :=
        lintegral_mono_ae hae
    _ ≤ ∫⁻ z : EuclideanSpace ℝ (Fin d),
          ∑' k : ℕ, (A k).indicator
            (fun _ ↦ ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (k + 1)) ^ (t - (d : ℝ)))) z :=
        setLIntegral_le_lintegral _ _
    _ = ∑' k : ℕ, ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (k + 1)) ^ (t - (d : ℝ))) * volume (A k) := by
        rw [lintegral_tsum fun k ↦ (measurable_const.indicator (hA_m k)).aemeasurable]
        simp_rw [lintegral_indicator (hA_m _), setLIntegral_const]
    _ < ⊤ := by
        have hterm : ∀ k : ℕ,
            ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (k + 1)) ^ (t - (d : ℝ))) * volume (A k) ≤
              (ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) - t)) *
                volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) *
                ENNReal.ofReal (((2 : ℝ)⁻¹ ^ k) ^ t) := fun k ↦ by
          have hvol : volume (A k) ≤
              ENNReal.ofReal (((2 : ℝ)⁻¹ ^ k) ^ (d : ℝ)) *
                volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
            refine (measure_mono (show A k ⊆ Metric.closedBall 0 ((2 : ℝ)⁻¹ ^ k) from
              fun z hz ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hz.2)).trans_eq ?_
            rw [Measure.addHaar_closedBall volume (0 : EuclideanSpace ℝ (Fin d)) (by positivity),
              finrank_euclideanSpace_fin, Real.rpow_natCast]
          refine (mul_le_mul_right hvol _).trans_eq ?_
          rw [mul_comm (ENNReal.ofReal (((2 : ℝ)⁻¹ ^ k) ^ (d : ℝ))) _,
            ← mul_assoc, mul_comm (ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (k + 1)) ^ (t - (d : ℝ)))) _,
            mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos (by positivity) _).le,
            mul_comm (ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) - t))) _,
            mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos (by positivity) _).le]
          congr 2
          have h2k : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k := by positivity
          rw [pow_succ, Real.mul_rpow h2k.le (by norm_num),
            Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
            ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
            neg_sub, mul_right_comm, ← Real.rpow_add h2k, sub_add_cancel, mul_comm]
        exact (tsum_le_tsum hterm).trans_lt <| by
          rw [ENNReal.tsum_mul_left]
          exact ENNReal.mul_lt_top
            (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top)
            (tsum_ofReal_two_inv_rpow_lt_top ht0)

private lemma lintegral_rpow_norm_charFun_sq_lt_top_of_l2_lt_top {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] {t : ℝ}
    (ht0 : 0 < t) (htd : t < (d : ℝ))
    (hl2 : (∫⁻ z : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (‖charFun μ z‖ ^ 2)) < ⊤) :
    (∫⁻ z : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (‖z‖ ^ (t - (d : ℝ)) * ‖charFun μ z‖ ^ 2)) < ⊤ := by
  let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 1
  have hB : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hle : ∀ z : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (‖z‖ ^ (t - (d : ℝ)) * ‖charFun μ z‖ ^ 2) ≤
        B.indicator (fun z ↦ ENNReal.ofReal (‖z‖ ^ (t - (d : ℝ)))) z +
          ENNReal.ofReal (‖charFun μ z‖ ^ 2) := fun z ↦ by
    by_cases hz : z ∈ B
    · refine le_trans ?_ le_self_add
      rw [indicator_of_mem hz]
      refine ENNReal.ofReal_le_ofReal ?_
      have hcf1 : ‖charFun μ z‖ ^ 2 ≤ 1 := by
        have h1 : ‖charFun μ z‖ ≤ 1 := norm_charFun_le_one z
        nlinarith [norm_nonneg (charFun μ z)]
      exact mul_le_of_le_one_right (Real.rpow_nonneg (norm_nonneg z) _) hcf1
    · refine le_trans ?_ le_add_self
      have hgt1 : 1 < ‖z‖ := by
        simpa [B, Metric.mem_closedBall, dist_zero_right, not_le] using hz
      refine ENNReal.ofReal_le_ofReal ?_
      have hrp1 : ‖z‖ ^ (t - (d : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hgt1.le (sub_nonpos.mpr htd.le)
      exact mul_le_of_le_one_left (sq_nonneg _) hrp1
  calc ∫⁻ z, ENNReal.ofReal (‖z‖ ^ (t - (d : ℝ)) * ‖charFun μ z‖ ^ 2)
      ≤ ∫⁻ z, (B.indicator (fun z ↦ ENNReal.ofReal (‖z‖ ^ (t - (d : ℝ)))) z +
          ENNReal.ofReal (‖charFun μ z‖ ^ 2)) := lintegral_mono hle
    _ = (∫⁻ z in B, ENNReal.ofReal (‖z‖ ^ (t - (d : ℝ)))) +
          ∫⁻ z, ENNReal.ofReal (‖charFun μ z‖ ^ 2) := by
        rw [lintegral_add_right _ (by
            have hc : Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖charFun μ z‖ ^ 2) :=
              (continuous_charFun (μ := μ)).norm.pow 2
            exact ENNReal.continuous_ofReal.comp hc |>.measurable),
          lintegral_indicator hB]
    _ < ⊤ := ENNReal.add_lt_top.mpr ⟨lintegral_norm_rpow_closedBall_lt_top ht0 htd, hl2⟩

/-- Weighted Fourier energy characterization of lower correlation dimension: for every
set $E \subseteq \mathbb{R}^d$,
$$\underline{\dim}_{\mathrm{C}} E = \sup\Big\{0 \le s \le d : \exists \mu \in \mathcal{P}(E),\,
  \int_{\mathbb{R}^d} |z|^{s - d} |\widehat{\mu}(z)|^2\,\mathrm{d}z < \infty\Big\}.$$ -/
theorem lowerCorrelationDimSet_eq_iSup_fourier_energy {d : ℕ}
    (E : Set (EuclideanSpace ℝ (Fin d))) :
    lowerCorrelationDimSet E =
      ⨆ (s : ℝ) (_ : 0 ≤ s) (_ : s ≤ (d : ℝ))
        (_ : ∃ μ ∈ probMeasuresOn E,
          (∫⁻ z : EuclideanSpace ℝ (Fin d),
            ENNReal.ofReal (‖z‖ ^ (s - (d : ℝ)) * ‖charFun μ z‖ ^ 2)) < ⊤),
        ENNReal.ofReal s := by
  refine le_antisymm ?_ ?_
  · rw [lowerCorrelationDimSet_def]
    refine iSup₂_le fun μ hμ ↦ ?_
    have : IsProbabilityMeasure μ := hμ.1
    refine le_of_forall_pos_ofReal_lt_self fun s hs0 hs_lt ↦ ?_
    have hsd : s < (d : ℝ) :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs0.le).mp
        (hs_lt.trans_le (lowerCorrelationDim_le_dim μ))
    have hriesz : rieszEnergy μ s < ⊤ := rieszEnergy_lt_top_of_lt_lowerCorrelationDim hs0 hs_lt
    have hfour : (∫⁻ z : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (‖z‖ ^ (s - (d : ℝ)) * ‖charFun μ z‖ ^ 2)) < ⊤ :=
      (lintegral_rpow_norm_charFun_sq_lt_top_iff hs0 hsd μ).mpr (by rwa [← rieszEnergy_def])
    exact le_iSup_of_le s <| le_iSup_of_le hs0.le <| le_iSup_of_le hsd.le <|
      le_iSup_of_le ⟨μ, hμ, hfour⟩ le_rfl
  · refine iSup_le fun s ↦ iSup_le fun hs0 ↦ iSup_le fun hsd ↦ iSup_le fun ⟨μ, hμ, hfour⟩ ↦ ?_
    have : IsProbabilityMeasure μ := hμ.1
    rw [lowerCorrelationDimSet_def]
    refine le_iSup₂_of_le μ hμ ?_
    rcases eq_or_lt_of_le hs0 with rfl | hs_pos
    · simp
    rcases eq_or_lt_of_le hsd with rfl | hs_lt_d
    · have hl2 : (∫⁻ z : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (‖charFun μ z‖ ^ 2)) < ⊤ := by
        simpa [sub_self, Real.rpow_zero, one_mul] using hfour
      refine le_of_forall_pos_ofReal_lt_self fun t ht0 htd ↦ ?_
      have htd' : t < (d : ℝ) := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht0.le).mp htd
      have ht_four := lintegral_rpow_norm_charFun_sq_lt_top_of_l2_lt_top ht0 htd' hl2
      have ht_riesz : rieszEnergy μ t < ⊤ := by
        rw [rieszEnergy_def]
        exact (lintegral_rpow_norm_charFun_sq_lt_top_iff ht0 htd' μ).mp ht_four
      exact ofReal_le_lowerCorrelationDim_of_rieszEnergy_lt_top ht0.le ht_riesz
    · have hriesz : rieszEnergy μ s < ⊤ := by
        rw [rieszEnergy_def]
        exact (lintegral_rpow_norm_charFun_sq_lt_top_iff hs_pos hs_lt_d μ).mp hfour
      exact ofReal_le_lowerCorrelationDim_of_rieszEnergy_lt_top hs_pos.le hriesz

/-- Weighted Fourier energy characterization of Hausdorff dimension: for every analytic set
$E \subseteq \mathbb{R}^d$,
$$\dim_{\mathrm{H}} E = \sup\Big\{0 \le s \le d : \exists \mu \in \mathcal{P}(E),\,
  \int_{\mathbb{R}^d} |z|^{s - d} |\widehat{\mu}(z)|^2\,\mathrm{d}z < \infty\Big\}.$$ -/
theorem dimH_eq_iSup_fourier_energy_of_analyticSet {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : AnalyticSet E) :
    dimH E =
      ⨆ (s : ℝ) (_ : 0 ≤ s) (_ : s ≤ (d : ℝ))
        (_ : ∃ μ ∈ probMeasuresOn E,
          (∫⁻ z : EuclideanSpace ℝ (Fin d),
            ENNReal.ofReal (‖z‖ ^ (s - (d : ℝ)) * ‖charFun μ z‖ ^ 2)) < ⊤),
        ENNReal.ofReal s := by
  rw [dimH_eq_lowerCorrelationDimSet_of_analyticSet hE,
    lowerCorrelationDimSet_eq_iSup_fourier_energy]

/-- Weighted Fourier energy characterization of Hausdorff dimension: for every Borel set
$E \subseteq \mathbb{R}^d$,
$$\dim_{\mathrm{H}} E = \sup\Big\{0 \le s \le d : \exists \mu \in \mathcal{P}(E),\,
  \int_{\mathbb{R}^d} |z|^{s - d} |\widehat{\mu}(z)|^2\,\mathrm{d}z < \infty\Big\}.$$ -/
theorem dimH_eq_iSup_fourier_energy {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : MeasurableSet E) :
    dimH E =
      ⨆ (s : ℝ) (_ : 0 ≤ s) (_ : s ≤ (d : ℝ))
        (_ : ∃ μ ∈ probMeasuresOn E,
          (∫⁻ z : EuclideanSpace ℝ (Fin d),
            ENNReal.ofReal (‖z‖ ^ (s - (d : ℝ)) * ‖charFun μ z‖ ^ 2)) < ⊤),
        ENNReal.ofReal s :=
  dimH_eq_iSup_fourier_energy_of_analyticSet hE.analyticSet

end HausdorffDimFourier

/-! ### 7. Fourier Disproof of Fraser's Conjecture -/

section FraserDisproof

/-- Disproof of Fraser's conjecture: for every ambient dimension $d \ge 1$ and
reals $0 < t < s < 1$, there exists a compact set $E \subseteq \mathbb{R}^d$ for which the Fourier
upper correlation dimension expression $\sup_{\mu \in \mathcal{P}(E)} \limsup_{R \to \infty}
\log(R^{-d} \int_{|z| \le R} |\widehat{\mu}(z)|^2\,\mathrm{d}z) / (-\log R)$ equals $t$ while
$\dim_{\mathrm{P}} E = s$, hence is strictly smaller than $\dim_{\mathrm{P}} E$. -/
theorem exists_compact_fourier_upperCorrelation_lt_packingDim
    {d : ℕ} (hd : 1 ≤ d) {t s : ℝ} (ht : 0 < t) (hts : t < s) (hs : s < 1) :
    ∃ E : Set (EuclideanSpace ℝ (Fin d)), IsCompact E ∧
      (⨆ μ ∈ probMeasuresOn E,
        Filter.limsup (fun R : ℝ ↦
          scaleLogRatio (ENNReal.ofReal (R ^ (-(d : ℝ)) *
            ∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
              ‖charFun μ z‖ ^ 2)) R⁻¹) atTop) = ENNReal.ofReal t ∧
      Metric.packingDim E = ENNReal.ofReal s ∧
      (⨆ μ ∈ probMeasuresOn E,
        Filter.limsup (fun R : ℝ ↦
          scaleLogRatio (ENNReal.ofReal (R ^ (-(d : ℝ)) *
            ∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
              ‖charFun μ z‖ ^ 2)) R⁻¹) atTop) < Metric.packingDim E := by
  obtain ⟨E, hE_comp, hE_ucd, hE_pk⟩ :=
    exists_compact_upperCorrelationDimSet_eq_and_packingDim_eq hd ht hts hs
  have hfour : (⨆ μ ∈ probMeasuresOn E,
      Filter.limsup (fun R : ℝ ↦
        scaleLogRatio (ENNReal.ofReal (R ^ (-(d : ℝ)) *
          ∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
            ‖charFun μ z‖ ^ 2)) R⁻¹) atTop) = upperCorrelationDimSet E := by
    rw [upperCorrelationDimSet_def]
    refine iSup_congr fun μ ↦ iSup_congr fun hμ ↦ ?_
    have : IsProbabilityMeasure μ := hμ.1
    exact (upperCorrelationDim_eq_limsup_fourier μ).symm
  refine ⟨E, hE_comp, hfour.trans hE_ucd, hE_pk, ?_⟩
  rw [hfour, hE_ucd, hE_pk]
  exact (ENNReal.ofReal_lt_ofReal_iff (ht.trans hts)).mpr hts

end FraserDisproof

end Papers.arxiv_2505_21217
