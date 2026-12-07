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

public import PaperLib.Analysis.MetricMeasure.DoublingMeasure
public import Papers.arxiv_2510_00426.Defs

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.WeightedMaximal
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Muckenhoupt and Muckenhoupt--Wheeden Weight Estimates

Ball-scaling and doubling properties for Muckenhoupt $A_p$ weights ($1 \le p < \infty$),
characteristic identities and equivalences between Muckenhoupt--Wheeden classes $A(p, q)$ and
Muckenhoupt classes $A_\tau$, reusable local $L^{s'}$ and $L^1$ weighted ball estimates under
$A(p/s', \infty)$ and $A(p/s', q/s')$ conditions, and Euclidean power-weight membership criteria on
$\mathbb{R}^n$.

## Main declarations

* `Papers.arxiv_2510_00426.weightMeasure_ball_mul_le`,
  `Papers.arxiv_2510_00426.exists_weightMeasure_ball_two_mul_le`,
  `Papers.arxiv_2510_00426.isDoublingMeasure_weightMeasure_of_isApWeight`: quantitative
  ball-scaling bound $\omega(\lambda B) \le \lambda^{np} [\omega]_{A_p} \omega(B)$ and doubling
  property for $A_p$ weights ($1 \le p < \infty$).
* `Papers.arxiv_2510_00426.muckenhouptApConst_rpow_eq_of_one_lt`,
  `Papers.arxiv_2510_00426.muckenhouptApConst_one_rpow_eq`,
  `Papers.arxiv_2510_00426.isMuckenhouptWheeden_iff_rpow_isApWeight_of_one_lt`,
  `Papers.arxiv_2510_00426.isMuckenhouptWheeden_one_iff_rpow_isApWeight_one`,
  `Papers.arxiv_2510_00426.isApWeight_rpow_of_sobolev_rpow`: characteristic identities and
  equivalences $\omega \in A(p, q) \iff \omega^q \in A_\tau$ for $p > 1$ and $p = 1$, plus the
  unified Sobolev-scaled reduction $\omega^{s'} \in A(p/s', q/s') \implies \omega^q \in A_\tau$.
* `Papers.arxiv_2510_00426.essSup_ball_pos_of_isWeight`,
  `Papers.arxiv_2510_00426.essSup_ball_lt_top_of_isMuckenhouptWheedenInfty`,
  `Papers.arxiv_2510_00426.eLpNorm_ball_le_of_isMuckenhouptWheedenInfty`,
  `Papers.arxiv_2510_00426.setLIntegral_enorm_ball_le_of_isMuckenhouptWheedenInfty`,
  `Papers.arxiv_2510_00426.integrableOn_ball_of_isMuckenhouptWheedenInfty`,
  `Papers.arxiv_2510_00426.locallyIntegrable_of_isMuckenhouptWheedenInfty`: local $L^{s'}$,
  $L^1$, and local integrability estimates on balls for $L^p(\omega^p)$ functions under
  $\omega^{s'} \in A(p/s', \infty)$.
* `Papers.arxiv_2510_00426.eLpNorm_ball_le_of_isMuckenhouptWheeden`,
  `Papers.arxiv_2510_00426.setLIntegral_enorm_ball_le_of_isMuckenhouptWheeden`: unified
  ($s' < p$ and $s' = p$) local $L^{s'}$ and $L^1$ estimates on balls for two-weight Morrey
  functions in $\mathcal{M}^{p,\kappa}(\omega^p, \omega^q)$ under
  $\omega^{s'} \in A(p/s', q/s')$.
* `Papers.arxiv_2510_00426.isWeight_norm_rpow`,
  `Papers.arxiv_2510_00426.isMuckenhouptWheedenInfty_norm_rpow`,
  `Papers.arxiv_2510_00426.isApWeight_norm_rpow`,
  `Papers.arxiv_2510_00426.isApWeight_one_norm_rpow`,
  `Papers.arxiv_2510_00426.isMuckenhouptWheeden_norm_rpow`: Euclidean power-weight membership
  criteria for $|x|^\theta$ in $A_p$, $A_1$, $A(p, q)$, and $A(p, \infty)$.

## Source correspondence

Corresponds to `Yang2.tex`:

* Section 3, Lemma 3.4 (`Yang2.tex:396--409`): `weightMeasure_ball_mul_le`,
  `exists_weightMeasure_ball_two_mul_le`, and `isDoublingMeasure_weightMeasure_of_isApWeight`.
* Section 3, Lemma 3.5 (`Yang2.tex:411--424`) and Section 5, Eq. (5.6) (`Yang2.tex:685`):
  `muckenhouptApConst_rpow_eq_of_one_lt`, `muckenhouptApConst_one_rpow_eq`,
  `isMuckenhouptWheeden_iff_rpow_isApWeight_of_one_lt`,
  `isMuckenhouptWheeden_one_iff_rpow_isApWeight_one`, and `isApWeight_rpow_of_sobolev_rpow`.
* Section 4, Eq. (4.4) (`Yang2.tex:488`), Eq. (4.8) (`Yang2.tex:507`), and the local $L^{s'}$
  estimate under $A(p/s', \infty)$: `eLpNorm_ball_le_of_isMuckenhouptWheedenInfty`,
  `setLIntegral_enorm_ball_le_of_isMuckenhouptWheedenInfty`,
  `integrableOn_ball_of_isMuckenhouptWheedenInfty`, and
  `locallyIntegrable_of_isMuckenhouptWheedenInfty`.
* Section 5, Eq. (5.2) (`Yang2.tex:659`), Eq. (5.4) (`Yang2.tex:671`), and Eq. (5.7)
  (`Yang2.tex:750`): `eLpNorm_ball_le_of_isMuckenhouptWheeden` and
  `setLIntegral_enorm_ball_le_of_isMuckenhouptWheeden`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_2510_00426

/-! ### 1. $A_p$ Ball Scaling and Doubling -/

private lemma nontrivial_euclideanSpace {n : ℕ} (hn : 1 ≤ n) :
    Nontrivial (EuclideanSpace ℝ (Fin n)) :=
  Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)

private lemma volume_ball_mul {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) {lam r : ℝ} (hlam : 0 < lam) :
    volume (Metric.ball x₀ (lam * r)) = ENNReal.ofReal (lam ^ n) * volume (Metric.ball x₀ r) := by
  rw [Measure.addHaar_ball_mul_of_pos volume x₀ hlam r, finrank_euclideanSpace_fin,
    Measure.addHaar_ball_center volume x₀ r]

/-- Quantitative ball-scaling bound for a Muckenhoupt $A_p$ weight ($1 \le p < \infty$) on
$\mathbb{R}^n$ ($n \ge 1$): for every $\lambda > 1$ and ball $B(x_0, r)$ with $r > 0$,
$\omega(B(x_0, \lambda r)) \le \lambda^{np} [\omega]_{A_p} \omega(B(x_0, r))$. -/
theorem weightMeasure_ball_mul_le {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 1 ≤ p)
    {ω : EuclideanSpace ℝ (Fin n) → ℝ} (hω : IsApWeight p ω) {lam : ℝ} (hlam : 1 < lam)
    (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    weightMeasure ω (Metric.ball x₀ (lam * r)) ≤
      ENNReal.ofReal (lam ^ ((n : ℝ) * p)) * muckenhouptApConst p ω *
        weightMeasure ω (Metric.ball x₀ r) := by
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace hn
  have hlam0 : 0 < lam := zero_lt_one.trans hlam
  have hlr : 0 < lam * r := mul_pos hlam0 hr
  have hvol : volume (Metric.ball x₀ (lam * r)) =
      ENNReal.ofReal (lam ^ n) * volume (Metric.ball x₀ r) := volume_ball_mul x₀ hlam0
  have hB0 : 0 < volume (Metric.ball x₀ r) := measure_ball_pos volume x₀ hr
  have hBlam0 : 0 < volume (Metric.ball x₀ (lam * r)) := measure_ball_pos volume x₀ hlr
  have hsub : Metric.ball x₀ r ⊆ Metric.ball x₀ (lam * r) := Metric.ball_subset_ball (by nlinarith)
  rcases hp.eq_or_lt with rfl | hp1
  · have hA1 := setLAverage_le_muckenhouptApConst_one_mul_essInf hn hω x₀ hlr
    have hess_anti :
        essInf (fun x ↦ ENNReal.ofReal (ω x)) (volume.restrict (Metric.ball x₀ (lam * r))) ≤
          essInf (fun x ↦ ENNReal.ofReal (ω x)) (volume.restrict (Metric.ball x₀ r)) :=
      essInf_antitone_measure
        (Measure.absolutelyContinuous_of_le (Measure.restrict_mono hsub le_rfl))
    have hess_le_avg :
        essInf (fun x ↦ ENNReal.ofReal (ω x)) (volume.restrict (Metric.ball x₀ r)) ≤
          ⨍⁻ x in Metric.ball x₀ r, ENNReal.ofReal (ω x) ∂volume := by
      have hconst := setLAverage_const
        (μ := volume) (s := Metric.ball x₀ r) hB0.ne' measure_ball_lt_top.ne
        (essInf (fun x ↦ ENNReal.ofReal (ω x)) (volume.restrict (Metric.ball x₀ r)))
      exact hconst.symm.trans_le (laverage_mono_ae (ae_essInf_le
        (μ := volume.restrict (Metric.ball x₀ r)) (f := fun x ↦ ENNReal.ofReal (ω x))))
    have havg :
        (⨍⁻ x in Metric.ball x₀ (lam * r), ENNReal.ofReal (ω x) ∂volume) ≤
          muckenhouptApConst 1 ω * ⨍⁻ x in Metric.ball x₀ r, ENNReal.ofReal (ω x) ∂volume :=
      hA1.trans (mul_le_mul_right (hess_anti.trans hess_le_avg) _)
    rw [weightMeasure_apply ω measurableSet_ball, weightMeasure_apply ω measurableSet_ball,
      ← measure_mul_setLAverage _ measure_ball_lt_top.ne,
      ← measure_mul_setLAverage _ measure_ball_lt_top.ne, mul_one, Real.rpow_natCast]
    calc volume (Metric.ball x₀ (lam * r)) *
          ⨍⁻ x in Metric.ball x₀ (lam * r), ENNReal.ofReal (ω x) ∂volume
        ≤ (ENNReal.ofReal (lam ^ n) * volume (Metric.ball x₀ r)) *
            (muckenhouptApConst 1 ω * ⨍⁻ x in Metric.ball x₀ r, ENNReal.ofReal (ω x) ∂volume) :=
          hvol ▸ mul_le_mul_right havg _
      _ = ENNReal.ofReal (lam ^ n) * muckenhouptApConst 1 ω *
            (volume (Metric.ball x₀ r) * ⨍⁻ x in Metric.ball x₀ r, ENNReal.ofReal (ω x) ∂volume) :=
          by ring
  · have hconc := (hω.isMuckenhouptWeight hp1).rpow_div_measure_mul_withDensity_ball_le hp1 hlr
      hBlam0 measure_ball_lt_top.ne measurableSet_ball hsub
    rw [← weightMeasure_def, ← muckenhouptApConst_of_ne_one hp1.ne'] at hconc
    have hpow_ne0 : ENNReal.ofReal (lam ^ n) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (pow_pos hlam0 n)).ne'
    have hratio : volume (Metric.ball x₀ r) / volume (Metric.ball x₀ (lam * r)) =
        (ENNReal.ofReal (lam ^ n))⁻¹ := by
      rw [hvol, ENNReal.div_eq_inv_mul,
        ENNReal.mul_inv (.inl hpow_ne0) (.inl ENNReal.ofReal_ne_top), mul_assoc,
        ENNReal.inv_mul_cancel hB0.ne' measure_ball_lt_top.ne, mul_one]
    have hpow_eq : (volume (Metric.ball x₀ r) / volume (Metric.ball x₀ (lam * r))) ^ p =
        (ENNReal.ofReal (lam ^ ((n : ℝ) * p)))⁻¹ := by
      rw [hratio, ENNReal.inv_rpow, ENNReal.ofReal_rpow_of_pos (pow_pos hlam0 n),
        ← Real.rpow_natCast, ← Real.rpow_mul hlam0.le]
    rw [hpow_eq] at hconc
    have hlam_np_pos : 0 < lam ^ ((n : ℝ) * p) := Real.rpow_pos_of_pos hlam0 _
    calc weightMeasure ω (Metric.ball x₀ (lam * r))
        = ENNReal.ofReal (lam ^ ((n : ℝ) * p)) *
            ((ENNReal.ofReal (lam ^ ((n : ℝ) * p)))⁻¹ *
              weightMeasure ω (Metric.ball x₀ (lam * r))) := by
          rw [← mul_assoc,
            ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hlam_np_pos).ne' ENNReal.ofReal_ne_top,
            one_mul]
      _ ≤ ENNReal.ofReal (lam ^ ((n : ℝ) * p)) *
            (muckenhouptApConst p ω * weightMeasure ω (Metric.ball x₀ r)) :=
          mul_le_mul_right hconc _
      _ = ENNReal.ofReal (lam ^ ((n : ℝ) * p)) * muckenhouptApConst p ω *
            weightMeasure ω (Metric.ball x₀ r) := by ring

/-- Open-ball doubling for a Muckenhoupt $A_p$ weight ($1 \le p < \infty$) on $\mathbb{R}^n$
($n \ge 1$): there exists $C > 0$, independent of $(x_0, r)$, such that
$\omega(B(x_0, 2r)) \le C \cdot \omega(B(x_0, r))$ for all balls. -/
theorem exists_weightMeasure_ball_two_mul_le {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 1 ≤ p)
    {ω : EuclideanSpace ℝ (Fin n) → ℝ} (hω : IsApWeight p ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ}, 0 < r →
      weightMeasure ω (Metric.ball x₀ (2 * r)) ≤
        ENNReal.ofReal C * weightMeasure ω (Metric.ball x₀ r) := by
  let C : ℝ := max 1 (2 ^ ((n : ℝ) * p) * (muckenhouptApConst p ω).toReal)
  refine ⟨C, zero_lt_one.trans_le (le_max_left _ _), fun x₀ {r} hr ↦ ?_⟩
  refine (weightMeasure_ball_mul_le hn hp hω one_lt_two x₀ hr).trans ?_
  refine mul_le_mul_left ?_ _
  have h2_nonneg : 0 ≤ (2 : ℝ) ^ ((n : ℝ) * p) := Real.rpow_nonneg zero_le_two _
  rw [← ENNReal.ofReal_toReal hω.2.ne, ← ENNReal.ofReal_mul h2_nonneg]
  exact ENNReal.ofReal_le_ofReal (le_max_right _ _)

/-- Every Muckenhoupt $A_p$ weight ($1 \le p < \infty$) on $\mathbb{R}^n$ ($n \ge 1$) defines a
globally doubling measure `weightMeasure ω`. -/
theorem isDoublingMeasure_weightMeasure_of_isApWeight {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 1 ≤ p)
    {ω : EuclideanSpace ℝ (Fin n) → ℝ} (hω : IsApWeight p ω) :
    IsDoublingMeasure (weightMeasure ω) := by
  let C : ℝ≥0 := (ENNReal.ofReal (3 ^ ((n : ℝ) * p))).toNNReal * (muckenhouptApConst p ω).toNNReal
  have hD : IsDoublingMeasureWith C (weightMeasure ω) := by
    intro x₀ r hr
    have hC_eq : (C : ℝ≥0∞) = ENNReal.ofReal (3 ^ ((n : ℝ) * p)) * muckenhouptApConst p ω := by
      simp only [C, ENNReal.coe_mul, ENNReal.coe_toNNReal ENNReal.ofReal_ne_top,
        ENNReal.coe_toNNReal hω.2.ne]
    calc weightMeasure ω (Metric.closedBall x₀ (2 * r))
        ≤ weightMeasure ω (Metric.ball x₀ (3 * r)) :=
          measure_mono (Metric.closedBall_subset_ball (by linarith))
      _ ≤ ENNReal.ofReal (3 ^ ((n : ℝ) * p)) * muckenhouptApConst p ω *
            weightMeasure ω (Metric.ball x₀ r) :=
          weightMeasure_ball_mul_le hn hp hω (by norm_num) x₀ hr
      _ ≤ (C : ℝ≥0∞) * weightMeasure ω (Metric.closedBall x₀ r) := by
          rw [hC_eq]; exact mul_le_mul_right (measure_mono Metric.ball_subset_closedBall) _
  exact hD.isDoublingMeasure

/-! ### 2. Equivalence Between $A(p, q)$ and $A_\tau$ -/

private lemma essSup_inv_eq_inv_essInf {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : α → ℝ≥0∞) :
    essSup (fun x ↦ (f x)⁻¹) μ = (essInf f μ)⁻¹ := by
  refine le_antisymm ?_ ?_
  · exact essSup_le_of_ae_le _ ((ae_essInf_le (μ := μ) (f := f)).mono fun x hx ↦
      ENNReal.inv_le_inv.mpr hx)
  · rw [← inv_inv (essSup (fun x ↦ (f x)⁻¹) μ), ENNReal.inv_le_inv]
    exact le_essInf_of_ae_le _ ((ENNReal.ae_le_essSup (μ := μ) (fun x ↦ (f x)⁻¹)).mono
      fun x hx ↦ by simpa only [inv_inv] using ENNReal.inv_le_inv.mpr hx)

private lemma essInf_rpow_eq {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : α → ℝ≥0∞) {q : ℝ} (hq : 0 < q) :
    essInf (fun x ↦ f x ^ q) μ = (essInf f μ) ^ q := by
  refine le_antisymm ?_ ?_
  · have hle : (essInf (fun x ↦ f x ^ q) μ) ^ (1 / q) ≤ essInf f μ := by
      refine le_essInf_of_ae_le _ ((ae_essInf_le (μ := μ) (f := fun x ↦ f x ^ q)).mono
        fun x hx ↦ ?_)
      have hpow := ENNReal.rpow_le_rpow hx (one_div_pos.mpr hq).le
      rwa [← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one] at hpow
    have hpow := ENNReal.rpow_le_rpow hle hq.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one] at hpow
  · exact le_essInf_of_ae_le _ ((ae_essInf_le (μ := μ) (f := f)).mono fun x hx ↦
      ENNReal.rpow_le_rpow hx hq.le)

private lemma essSup_rpow_eq {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : α → ℝ≥0∞) {q : ℝ} (hq : 0 < q) :
    essSup (fun x ↦ f x ^ q) μ = (essSup f μ) ^ q := by
  refine le_antisymm ?_ ?_
  · exact essSup_le_of_ae_le _ ((ENNReal.ae_le_essSup (μ := μ) f).mono fun x hx ↦
      ENNReal.rpow_le_rpow hx hq.le)
  · have hle : essSup f μ ≤ (essSup (fun x ↦ f x ^ q) μ) ^ (1 / q) := by
      refine essSup_le_of_ae_le _ ((ENNReal.ae_le_essSup (μ := μ) (fun x ↦ f x ^ q)).mono
        fun x hx ↦ ?_)
      have hpow := ENNReal.rpow_le_rpow hx (one_div_pos.mpr hq).le
      rwa [← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one] at hpow
    have hpow := ENNReal.rpow_le_rpow hle hq.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one] at hpow

private lemma isWeight_of_rpow_isWeight {n : ℕ} {q : ℝ} (hq : 1 < q)
    {ω : EuclideanSpace ℝ (Fin n) → ℝ} (hω : ∀ x, 0 ≤ ω x)
    (hωq : IsWeight (fun x ↦ ω x ^ q)) :
    IsWeight ω := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hω_eq : ω = fun x ↦ (ω x ^ q) ^ (1 / q) := by
    ext x; rw [one_div]; exact (Real.rpow_rpow_inv (hω x) hq0.ne').symm
  have hω_meas : AEMeasurable ω volume := hω_eq ▸ hωq.aemeasurable.pow_const (1 / q)
  have hω_pos : ∀ᵐ x ∂volume, 0 < ω x := by
    filter_upwards [hωq.ae_pos] with x hx
    by_contra hle; push Not at hle
    have hx0 : ω x = 0 := le_antisymm hle (hω x)
    rw [hx0, Real.zero_rpow hq0.ne'] at hx
    exact lt_irrefl 0 hx
  have hloc : LocallyIntegrable ω volume := by
    rw [locallyIntegrable_iff]; intro K hK
    have hdom : IntegrableOn (fun x ↦ (1 : ℝ) + ω x ^ q) K volume :=
      (integrableOn_const hK.measure_lt_top.ne).add
        (hωq.locallyIntegrable.integrableOn_isCompact hK)
    refine hdom.mono' hω_meas.aestronglyMeasurable.restrict (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (hω x)]
    rcases le_or_gt (ω x) 1 with hx | hx
    · linarith [hωq.nonneg x]
    · have hpow : ω x ≤ ω x ^ q := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx.le hq.le
      linarith
  exact ⟨hω, hloc, hω_pos⟩

/-- Characteristic identity $[\omega^q]_{A_\tau} = [\omega]_{A(p, q)}^q$ for $p > 1$, $q > 0$,
and $\tau = 1 + q / p'$. -/
theorem muckenhouptApConst_rpow_eq_of_one_lt {n : ℕ} {p q : ℝ} (hp : 1 < p) (hq : 0 < q)
    {ω : EuclideanSpace ℝ (Fin n) → ℝ} (hω : ∀ x, 0 ≤ ω x) :
    muckenhouptApConst (1 + q / p.conjExponent) (fun x ↦ ω x ^ q) =
      muckenhouptWheedenConst p q ω ^ q := by
  have hp' : 0 < p.conjExponent :=
    (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl |>.symm.pos
  have hτ_ne1 : 1 + q / p.conjExponent ≠ 1 := by
    have : 0 < q / p.conjExponent := div_pos hq hp'
    linarith
  rw [muckenhouptApConst_of_ne_one hτ_ne1, MeasureTheory.muckenhouptConst_def,
    muckenhouptWheedenConst_of_ne_one hp.ne', ENNReal.iSup_rpow_of_pos hq]
  refine iSup_congr fun x₀ ↦ ?_
  rw [ENNReal.iSup_rpow_of_pos hq]
  refine iSup_congr fun r ↦ ?_
  rw [ENNReal.iSup_rpow_of_pos hq]
  refine iSup_congr fun _ ↦ ?_
  have hof : ∀ x, ENNReal.ofReal (ω x ^ q) = ENNReal.ofReal (ω x) ^ q := fun x ↦
    (ENNReal.ofReal_rpow_of_nonneg (hω x) hq.le).symm
  have hdual : ∀ x, ENNReal.ofReal (ω x ^ q) ^ (-(1 / (1 + q / p.conjExponent - 1))) =
      ENNReal.ofReal (ω x) ^ (-p.conjExponent) := fun x ↦ by
    rw [hof x, ← ENNReal.rpow_mul]
    congr 1; field_simp [hq.ne', hp'.ne']; ring
  simp_rw [hdual, hof]
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    one_div_mul_cancel hq.ne', ENNReal.rpow_one, one_div_mul_eq_div, add_sub_cancel_left]

/-- Characteristic identity $[\omega^q]_{A_1} = [\omega]_{A(1, q)}^q$ for $n \ge 1$, $q > 0$,
and nonnegative $\omega$. -/
theorem muckenhouptApConst_one_rpow_eq {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq : 0 < q)
    {ω : EuclideanSpace ℝ (Fin n) → ℝ} (hω : ∀ x, 0 ≤ ω x) :
    muckenhouptApConst 1 (fun x ↦ ω x ^ q) = muckenhouptWheedenConst 1 q ω ^ q := by
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace hn
  have hof : ∀ x, ENNReal.ofReal (ω x ^ q) = ENNReal.ofReal (ω x) ^ q := fun x ↦
    (ENNReal.ofReal_rpow_of_nonneg (hω x) hq.le).symm
  let A : EuclideanSpace ℝ (Fin n) → ℝ → ℝ≥0∞ := fun x₀ r ↦
    ⨍⁻ x in Metric.ball x₀ r, ENNReal.ofReal (ω x) ^ q ∂volume
  let M : EuclideanSpace ℝ (Fin n) → ℝ → ℝ≥0∞ := fun x₀ r ↦
    essInf (fun x ↦ ENNReal.ofReal (ω x)) (volume.restrict (Metric.ball x₀ r)) ^ q
  have hM_ne_top : ∀ x₀ {r : ℝ}, 0 < r → M x₀ r ≠ ∞ := fun x₀ {r} hr ↦ by
    have hne : volume.restrict (Metric.ball x₀ r) ≠ 0 :=
      Measure.restrict_eq_zero.not.mpr (measure_ball_pos volume x₀ hr).ne'
    have : NeBot (ae (volume.restrict (Metric.ball x₀ r))) := ae_neBot.mpr hne
    obtain ⟨x, hx⟩ := (ae_essInf_le (μ := volume.restrict (Metric.ball x₀ r))
      (f := fun y ↦ ENNReal.ofReal (ω y))).exists
    exact ENNReal.rpow_ne_top_of_nonneg hq.le (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hx)
  have hLHS : muckenhouptApConst 1 (fun x ↦ ω x ^ q) =
      sInf { C : ℝ≥0∞ | ∀ (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ}, 0 < r →
        A x₀ r ≤ C * M x₀ r } := by
    rw [muckenhouptApConst_one]
    congr 1; ext C; simp only [mem_ofPred_eq]
    refine forall_congr' fun x₀ ↦ forall_congr' fun r ↦ imp_congr_right fun _ ↦ ?_
    simp_rw [hof, essInf_rpow_eq _ _ hq]; rfl
  have hRHS : muckenhouptWheedenConst 1 q ω ^ q =
      ⨆ (x₀ : EuclideanSpace ℝ (Fin n)) (r : ℝ) (_ : 0 < r), A x₀ r * (M x₀ r)⁻¹ := by
    rw [muckenhouptWheedenConst_one, ENNReal.iSup_rpow_of_pos hq]
    refine iSup_congr fun x₀ ↦ ?_
    rw [ENNReal.iSup_rpow_of_pos hq]
    refine iSup_congr fun r ↦ ?_
    rw [ENNReal.iSup_rpow_of_pos hq]
    refine iSup_congr fun _ ↦ ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ← ENNReal.rpow_mul, one_div_mul_cancel hq.ne',
      ENNReal.rpow_one, essSup_inv_eq_inv_essInf, ENNReal.inv_rpow]
  rw [hLHS, hRHS]
  refine le_antisymm ?_ ?_
  · set R := ⨆ (x₀ : EuclideanSpace ℝ (Fin n)) (r : ℝ) (_ : 0 < r), A x₀ r * (M x₀ r)⁻¹
    rcases eq_or_ne R ∞ with hR | hR
    · rw [hR]; exact le_top
    · refine sInf_le fun x₀ {r} hr ↦ ?_
      have hle : A x₀ r * (M x₀ r)⁻¹ ≤ R := le_iSup₂_of_le x₀ r (le_iSup_of_le hr le_rfl)
      rcases eq_or_ne (M x₀ r) 0 with hM0 | hM0
      · rw [hM0, ENNReal.inv_zero] at hle
        have hA0 : A x₀ r = 0 := by
          by_contra hAne
          rw [ENNReal.mul_top hAne] at hle
          exact hR (top_le_iff.mp hle)
        simp [hA0, hM0]
      · rw [mul_comm, ← ENNReal.div_eq_inv_mul] at hle
        exact (ENNReal.div_le_iff hM0 (hM_ne_top x₀ hr)).mp hle
  · refine le_sInf fun C hC ↦ iSup₂_le fun x₀ r ↦ iSup_le fun hr ↦ ?_
    have hle := hC x₀ hr
    rcases eq_or_ne (M x₀ r) 0 with hM0 | hM0
    · rw [hM0, mul_zero, nonpos_iff_eq_zero] at hle
      simp [hle]
    · rw [mul_comm, ← ENNReal.div_eq_inv_mul]
      exact (ENNReal.div_le_iff hM0 (hM_ne_top x₀ hr)).mpr hle

/-- Equivalence $\omega \in A(p, q) \iff \omega^q \in A_\tau$ with $\tau = 1 + q / p'$ for
$0 < \alpha < n$, $1 < p < n / \alpha$, and $1 / q = 1 / p - \alpha / n$. -/
theorem isMuckenhouptWheeden_iff_rpow_isApWeight_of_one_lt {n : ℕ} {α p q : ℝ}
    {ω : EuclideanSpace ℝ (Fin n) → ℝ} (hα0 : 0 < α) (hαn : α < n) (hp1 : 1 < p)
    (hpn : p < (n : ℝ) / α) (hq : 1 / q = 1 / p - α / (n : ℝ)) (hω : ∀ x, 0 ≤ ω x) :
    IsMuckenhouptWheeden p q ω ↔
      IsApWeight (1 + q / p.conjExponent) (fun x ↦ ω x ^ q) := by
  have hn : 1 ≤ n := by
    have : (0 : ℝ) < (n : ℝ) := hα0.trans hαn
    exact_mod_cast (Nat.cast_pos.mp this)
  obtain ⟨hq0, _, hq1⟩ := one_le_div_and_one_lt_div_of_sobolev hα0 hαn le_rfl hp1.le hpn hq
  rw [div_one] at hq1
  rw [isMuckenhouptWheeden_iff, isApWeight_iff, muckenhouptApConst_rpow_eq_of_one_lt hp1 hq0 hω]
  refine ⟨fun ⟨hω_wt, hlt⟩ ↦ ?_, fun ⟨hωq_wt, hlt⟩ ↦ ?_⟩
  · refine ⟨(isWeight_and_rpow_of_muckenhouptWheedenConst_lt_top hn hp1.le hq1 hω
        hω_wt.aemeasurable hω_wt.ae_pos hlt).2,
      ENNReal.rpow_lt_top_of_nonneg hq0.le hlt.ne⟩
  · refine ⟨isWeight_of_rpow_isWeight hq1 hω hωq_wt, ?_⟩
    by_contra hge; rw [not_lt, top_le_iff] at hge
    rw [hge, ENNReal.top_rpow_of_pos hq0] at hlt
    exact lt_irrefl ∞ hlt

/-- Equivalence $\omega \in A(1, q) \iff \omega^q \in A_1$ for $0 < \alpha < n$, $1 < n / \alpha$,
and $1 / q = 1 - \alpha / n$. -/
theorem isMuckenhouptWheeden_one_iff_rpow_isApWeight_one {n : ℕ} {α q : ℝ}
    {ω : EuclideanSpace ℝ (Fin n) → ℝ} (hα0 : 0 < α) (hαn : α < n) (hnα : 1 < (n : ℝ) / α)
    (hq : 1 / q = 1 - α / (n : ℝ)) (hω : ∀ x, 0 ≤ ω x) :
    IsMuckenhouptWheeden 1 q ω ↔ IsApWeight 1 (fun x ↦ ω x ^ q) := by
  have hn : 1 ≤ n := by
    have : (0 : ℝ) < (n : ℝ) := hα0.trans hαn
    exact_mod_cast (Nat.cast_pos.mp this)
  obtain ⟨hq0, _, hq1⟩ := one_le_div_and_one_lt_div_of_sobolev hα0 hαn le_rfl le_rfl hnα
    (by simpa only [div_one] using hq)
  rw [div_one] at hq1
  rw [isMuckenhouptWheeden_iff, isApWeight_iff, muckenhouptApConst_one_rpow_eq hn hq0 hω]
  refine ⟨fun ⟨hω_wt, hlt⟩ ↦ ?_, fun ⟨hωq_wt, hlt⟩ ↦ ?_⟩
  · refine ⟨(isWeight_and_rpow_of_muckenhouptWheedenConst_lt_top hn le_rfl hq1 hω
        hω_wt.aemeasurable hω_wt.ae_pos hlt).2,
      ENNReal.rpow_lt_top_of_nonneg hq0.le hlt.ne⟩
  · refine ⟨isWeight_of_rpow_isWeight hq1 hω hωq_wt, ?_⟩
    by_contra hge; rw [not_lt, top_le_iff] at hge
    rw [hge, ENNReal.top_rpow_of_pos hq0] at hlt
    exact lt_irrefl ∞ hlt

/-- Unified Sobolev-scaled reduction: if $0 < \alpha < n$, $1 \le s' \le p < n / \alpha$,
$1 / q = 1 / p - \alpha / n$, and $\omega^{s'} \in A(p / s', q / s')$, then $\omega^q \in A_\tau$
with $\tau = 1 + (q / s') / (p / s')'$ for $s' < p$ and $\tau = 1$ for $s' = p$ (and $\tau \ge 1$).
-/
theorem isApWeight_rpow_of_sobolev_rpow {n : ℕ} {α p q s' : ℝ}
    {ω : EuclideanSpace ℝ (Fin n) → ℝ} (hα0 : 0 < α) (hαn : α < n)
    (hs'1 : 1 ≤ s') (hs'p : s' ≤ p) (hpnα : p < (n : ℝ) / α)
    (hq : 1 / q = 1 / p - α / (n : ℝ)) (hω : ∀ x, 0 ≤ ω x)
    (hA : IsMuckenhouptWheeden (p / s') (q / s') (fun x ↦ ω x ^ s')) :
    1 ≤ (if s' < p then 1 + (q / s') / (p / s').conjExponent else 1) ∧
      IsApWeight (if s' < p then 1 + (q / s') / (p / s').conjExponent else 1)
        (fun x ↦ ω x ^ q) := by
  have hs'0 : 0 < s' := zero_lt_one.trans_le hs'1
  have hn_pos : (0 : ℝ) < n := hα0.trans hαn
  have hα'0 : 0 < s' * α := mul_pos hs'0 hα0
  have hα'n : s' * α < n :=
    (mul_le_mul_of_nonneg_right hs'p hα0.le).trans_lt ((lt_div_iff₀ hα0).mp hpnα)
  have hp'n : p / s' < (n : ℝ) / (s' * α) := by
    rw [div_lt_div_iff₀ hs'0 hα'0]
    have hpα : p * α < n := (lt_div_iff₀ hα0).mp hpnα
    nlinarith
  have hq' : 1 / (q / s') = 1 / (p / s') - (s' * α) / (n : ℝ) := by
    have hmul := congrArg (fun t ↦ s' * t) hq
    simp only [mul_sub] at hmul
    field_simp [hs'0.ne', hn_pos.ne'] at hmul ⊢
    linarith
  have hrpow_eq : (fun x ↦ (ω x ^ s') ^ (q / s')) = fun x ↦ ω x ^ q := by
    ext x; rw [← Real.rpow_mul (hω x), mul_div_cancel₀ _ hs'0.ne']
  have hωs'_nonneg : ∀ x, 0 ≤ ω x ^ s' := fun x ↦ Real.rpow_nonneg (hω x) s'
  obtain ⟨hq0, _, _⟩ := one_le_div_and_one_lt_div_of_sobolev hα0 hαn hs'1 hs'p hpnα hq
  split_ifs with hlt
  · have hr1 : 1 < p / s' := (one_lt_div hs'0).mpr hlt
    have hr'0 : 0 < (p / s').conjExponent :=
      (Real.holderConjugate_iff_eq_conjExponent hr1).mpr rfl |>.symm.pos
    have hτ1 : 1 ≤ 1 + (q / s') / (p / s').conjExponent := by
      have : 0 < (q / s') / (p / s').conjExponent := div_pos (div_pos hq0 hs'0) hr'0
      linarith
    exact ⟨hτ1, hrpow_eq ▸
      (isMuckenhouptWheeden_iff_rpow_isApWeight_of_one_lt hα'0 hα'n hr1 hp'n hq' hωs'_nonneg).mp hA⟩
  · have hps' : p / s' = 1 := by rw [le_antisymm (not_lt.mp hlt) hs'p, div_self hs'0.ne']
    rw [hps'] at hA hp'n hq'
    exact ⟨le_rfl, hrpow_eq ▸
      (isMuckenhouptWheeden_one_iff_rpow_isApWeight_one hα'0 hα'n hp'n
        (by simpa only [div_one] using hq') hωs'_nonneg).mp hA⟩

/-! ### 3. Weighted Ball $L^{s'}$ and $L^1$ Estimates -/

private lemma volume_ac_weightMeasure_rpow {n : ℕ} {p : ℝ} {ω : EuclideanSpace ℝ (Fin n) → ℝ}
    (hω : IsWeight ω) :
    volume ≪ weightMeasure (fun x ↦ ω x ^ p) := by
  rw [weightMeasure_def]
  refine withDensity_absolutelyContinuous' (hω.aemeasurable.pow_const p).ennreal_ofReal ?_
  filter_upwards [hω.ae_pos] with x hx
  exact (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hx p)).ne'

private lemma eLpNorm_restrict_weightMeasure_eq {n : ℕ} {p : ℝ} (hp : 0 < p)
    {g f : EuclideanSpace ℝ (Fin n) → ℝ} (hg : AEMeasurable g volume)
    (hf : AEStronglyMeasurable f (weightMeasure g))
    (x₀ : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    eLpNorm f (ENNReal.ofReal p) ((weightMeasure g).restrict (Metric.ball x₀ R)) =
      (∫⁻ z in Metric.ball x₀ R, ‖f z‖ₑ ^ p * ENNReal.ofReal (g z) ∂volume) ^ (1 / p) := by
  have hf' : AEStronglyMeasurable f ((volume.restrict (Metric.ball x₀ R)).withDensity
      (fun x ↦ ENNReal.ofReal (g x))) := by
    rw [← restrict_withDensity measurableSet_ball, ← weightMeasure_def]
    exact hf.restrict
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
      hf.restrict,
    ENNReal.toReal_ofReal hp.le, weightMeasure_def, restrict_withDensity measurableSet_ball,
    lintegral_withDensity_eq_lintegral_mul₀' hg.ennreal_ofReal.restrict (hf'.eNorm.pow_const p)]
  congr 1; exact lintegral_congr fun z ↦ by simp [Pi.mul_apply, mul_comm]

private lemma eLpNorm_ball_le_holder_rpow {n : ℕ} {p s' : ℝ} (hs'0 : 0 < s') (hs'p : s' < p)
    {ω f : EuclideanSpace ℝ (Fin n) → ℝ} (hω : IsWeight ω)
    (hf_vol : AEStronglyMeasurable f volume)
    (hf_wt : AEStronglyMeasurable f (weightMeasure (fun x ↦ ω x ^ p)))
    (x₀ : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    eLpNorm f (ENNReal.ofReal s') (volume.restrict (Metric.ball x₀ R)) ≤
      eLpNorm f (ENNReal.ofReal p) ((weightMeasure (fun x ↦ ω x ^ p)).restrict (Metric.ball x₀ R)) *
        (volume (Metric.ball x₀ R)) ^ (1 / s' - 1 / p) *
        ((⨍⁻ z in Metric.ball x₀ R,
          ENNReal.ofReal (ω z ^ s') ^ (-(p / s').conjExponent) ∂volume) ^
            (1 / (p / s').conjExponent)) ^ (1 / s') := by
  have hp0 : 0 < p := hs'0.trans hs'p
  have hr1 : 1 < p / s' := (one_lt_div hs'0).mpr hs'p
  have hrr' : (p / s').HolderConjugate (p / s').conjExponent :=
    (Real.holderConjugate_iff_eq_conjExponent hr1).mpr rfl
  have hr'0 : 0 < (p / s').conjExponent := hrr'.symm.pos
  have hexp : 1 / (s' * (p / s').conjExponent) = 1 / s' - 1 / p := by
    have hsum : (p / s')⁻¹ + (p / s').conjExponent⁻¹ = 1 := hrr'.inv_add_inv_eq_one
    have h1 : 1 / (p / s').conjExponent = 1 - s' / p := by
      rw [one_div]; rw [inv_div] at hsum; linarith
    calc 1 / (s' * (p / s').conjExponent) = (1 / s') * (1 / (p / s').conjExponent) := by
          rw [one_div_mul_one_div]
      _ = (1 / s') * (1 - s' / p) := by rw [h1]
      _ = 1 / s' - 1 / p := by field_simp [hs'0.ne', hp0.ne']
  let B := Metric.ball x₀ R
  let g₁ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun z ↦ ‖f z‖ₑ ^ s' * ENNReal.ofReal (ω z) ^ s'
  let g₂ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (ω z) ^ (-s')
  have hsplit : (fun z ↦ ‖f z‖ₑ ^ s') =ᵐ[volume.restrict B] fun z ↦ g₁ z * g₂ z := by
    filter_upwards [ae_restrict_of_ae hω.ae_pos] with z hz
    dsimp [g₁, g₂]
    rw [mul_assoc, ← ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.mpr hz).ne' ENNReal.ofReal_ne_top,
      add_neg_cancel, ENNReal.rpow_zero, mul_one]
  have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict B) hrr'
    (f := g₁) (g := g₂)
    ((hf_vol.restrict.eNorm.pow_const s').mul
      (hω.aemeasurable.restrict.ennreal_ofReal.pow_const s'))
    (hω.aemeasurable.restrict.ennreal_ofReal.pow_const (-s'))
  have hg₁_eq : ∀ z, g₁ z ^ (p / s') = ‖f z‖ₑ ^ p * ENNReal.ofReal (ω z ^ p) := fun z ↦ by
    dsimp [g₁]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (div_pos hp0 hs'0).le, ← ENNReal.rpow_mul,
      ← ENNReal.rpow_mul, mul_div_cancel₀ _ hs'0.ne',
      ENNReal.ofReal_rpow_of_nonneg (hω.nonneg z) hp0.le]
  have hg₂_eq : ∀ z, g₂ z ^ (p / s').conjExponent =
      ENNReal.ofReal (ω z ^ s') ^ (-(p / s').conjExponent) := fun z ↦ by
    dsimp [g₂]
    rw [← ENNReal.rpow_mul, ← ENNReal.ofReal_rpow_of_nonneg (hω.nonneg z) hs'0.le,
      ← ENNReal.rpow_mul]
    congr 1; ring
  have hA : ∫⁻ z in B, ‖f z‖ₑ ^ s' ∂volume ≤
      (∫⁻ z in B, ‖f z‖ₑ ^ p * ENNReal.ofReal (ω z ^ p) ∂volume) ^ (1 / (p / s')) *
        (∫⁻ z in B, ENNReal.ofReal (ω z ^ s') ^ (-(p / s').conjExponent) ∂volume) ^
          (1 / (p / s').conjExponent) := by
    rw [lintegral_congr_ae hsplit]
    simpa only [Pi.mul_apply, hg₁_eq, hg₂_eq] using hhold
  have hA_pow := ENNReal.rpow_le_rpow hA (one_div_pos.mpr hs'0).le
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hs'0).le, ← ENNReal.rpow_mul,
    show 1 / (p / s') * (1 / s') = 1 / p by field_simp [hp0.ne', hs'0.ne']] at hA_pow
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hs'0).ne' ENNReal.ofReal_ne_top
      hf_vol.restrict,
    ENNReal.toReal_ofReal hs'0.le,
    eLpNorm_restrict_weightMeasure_eq hp0 (hω.aemeasurable.pow_const p) hf_wt x₀ R]
  refine hA_pow.trans_eq ?_
  rw [← measure_mul_setLAverage
      (fun z ↦ ENNReal.ofReal (ω z ^ s') ^ (-(p / s').conjExponent))
      (measure_ball_lt_top (x := x₀) (r := R)).ne,
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hr'0).le,
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hs'0).le, ← ENNReal.rpow_mul,
    show 1 / (p / s').conjExponent * (1 / s') = 1 / (s' * (p / s').conjExponent) by
      field_simp [hs'0.ne', hr'0.ne'],
    hexp, mul_assoc]

/-- On $\mathbb{R}^n$ ($n \ge 1$), every weight has strictly positive essential supremum on every
positive-radius open ball. -/
theorem essSup_ball_pos_of_isWeight {n : ℕ} (hn : 1 ≤ n)
    {ω : EuclideanSpace ℝ (Fin n) → ℝ} (hω : IsWeight ω)
    (x₀ : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R) :
    0 < essSup (fun z ↦ ENNReal.ofReal (ω z)) (volume.restrict (Metric.ball x₀ R)) := by
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace hn
  rw [pos_iff_ne_zero, Ne, ENNReal.essSup_eq_zero_iff]; intro hzero
  have hne : volume.restrict (Metric.ball x₀ R) ≠ 0 :=
    Measure.restrict_eq_zero.not.mpr (measure_ball_pos volume x₀ hR).ne'
  have : NeBot (ae (volume.restrict (Metric.ball x₀ R))) := ae_neBot.mpr hne
  obtain ⟨z, hz0, hzpos⟩ := (hzero.and (ae_restrict_of_ae hω.ae_pos)).exists
  exact (ENNReal.ofReal_pos.mpr hzpos).ne' hz0

/-- If $\omega$ is a weight and $\omega^{s'} \in A(p / s', \infty)$ ($0 < s' < p$, $n \ge 1$), then
$\omega$ has finite essential supremum on every positive-radius open ball. -/
theorem essSup_ball_lt_top_of_isMuckenhouptWheedenInfty {n : ℕ} (hn : 1 ≤ n)
    {p s' : ℝ} (hs'0 : 0 < s') (hs'p : s' < p)
    {ω : EuclideanSpace ℝ (Fin n) → ℝ} (hω : IsWeight ω)
    (hA : IsMuckenhouptWheedenInfty (p / s') (fun x ↦ ω x ^ s'))
    (x₀ : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R) :
    essSup (fun z ↦ ENNReal.ofReal (ω z)) (volume.restrict (Metric.ball x₀ R)) < ∞ := by
  have hr1 : 1 < p / s' := (one_lt_div hs'0).mpr hs'p
  have hess_s' := essSup_ball_lt_top_of_muckenhouptWheedenInftyConst_lt_top hn hr1
    hA.1.aemeasurable hA.1.ae_pos hA.2 x₀ hR
  have hof : (fun z ↦ ENNReal.ofReal (ω z ^ s')) = fun z ↦ ENNReal.ofReal (ω z) ^ s' := by
    ext z; exact (ENNReal.ofReal_rpow_of_nonneg (hω.nonneg z) hs'0.le).symm
  rw [hof, essSup_rpow_eq _ _ hs'0] at hess_s'
  by_contra hge; rw [not_lt, top_le_iff] at hge
  rw [hge, ENNReal.top_rpow_of_pos hs'0] at hess_s'
  exact lt_irrefl ∞ hess_s'

/-- Local $L^{s'}$ ball estimate under $\omega^{s'} \in A(p / s', \infty)$ ($1 \le s' < p$,
$n \ge 1$): for $f \in L^p(\omega^p)$ and any ball $B(x_0, R)$ ($R > 0$),
$\|f\|_{L^{s'}(B)} \le [\omega^{s'}]_{A(p/s', \infty)}^{1/s'} \|f\|_{L^p(\omega^p)}
m(B)^{1/s' - 1/p} / \mathrm{ess\,sup}_B \omega$. -/
theorem eLpNorm_ball_le_of_isMuckenhouptWheedenInfty {n : ℕ} (hn : 1 ≤ n)
    {p s' : ℝ} (hs'1 : 1 ≤ s') (hs'p : s' < p)
    {ω f : EuclideanSpace ℝ (Fin n) → ℝ} (hω : IsWeight ω)
    (hA : IsMuckenhouptWheedenInfty (p / s') (fun x ↦ ω x ^ s'))
    (hf : MemWeightedLp p (fun x ↦ ω x ^ p) f)
    (x₀ : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R) :
    eLpNorm f (ENNReal.ofReal s') (volume.restrict (Metric.ball x₀ R)) ≤
      muckenhouptWheedenInftyConst (p / s') (fun x ↦ ω x ^ s') ^ (1 / s') *
        weightedLpSeminorm p (fun x ↦ ω x ^ p) f *
        (volume (Metric.ball x₀ R)) ^ (1 / s' - 1 / p) /
        essSup (fun z ↦ ENNReal.ofReal (ω z)) (volume.restrict (Metric.ball x₀ R)) := by
  have hs'0 : 0 < s' := zero_lt_one.trans_le hs'1
  have hf_vol : AEStronglyMeasurable f volume :=
    hf.aestronglyMeasurable.mono_ac (volume_ac_weightMeasure_rpow hω)
  have hbase := eLpNorm_ball_le_holder_rpow hs'0 hs'p hω hf_vol hf.aestronglyMeasurable x₀ R
  have hLp_le :
      eLpNorm f (ENNReal.ofReal p) ((weightMeasure (fun x ↦ ω x ^ p)).restrict (Metric.ball x₀ R)) ≤
        weightedLpSeminorm p (fun x ↦ ω x ^ p) f :=
    eLpNorm_restrict_le f (ENNReal.ofReal p) (weightMeasure (fun x ↦ ω x ^ p)) (Metric.ball x₀ R)
  have hess_pos := essSup_ball_pos_of_isWeight hn hω x₀ hR
  have hess_lt := essSup_ball_lt_top_of_isMuckenhouptWheedenInfty hn hs'0 hs'p hω hA x₀ hR
  have hA_ball := mul_rpow_setLAverage_le_muckenhouptWheedenInftyConst (p / s')
    (fun x ↦ ω x ^ s') x₀ hR
  have hof : (fun z ↦ ENNReal.ofReal (ω z ^ s')) = fun z ↦ ENNReal.ofReal (ω z) ^ s' := by
    ext z; exact (ENNReal.ofReal_rpow_of_nonneg (hω.nonneg z) hs'0.le).symm
  rw [hof, essSup_rpow_eq _ _ hs'0] at hA_ball
  have hA_pow := ENNReal.rpow_le_rpow hA_ball (one_div_pos.mpr hs'0).le
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hs'0).le, ← ENNReal.rpow_mul,
    mul_one_div_cancel hs'0.ne', ENNReal.rpow_one] at hA_pow
  have hdual_le :
      ((⨍⁻ z in Metric.ball x₀ R,
          ENNReal.ofReal (ω z ^ s') ^ (-(p / s').conjExponent) ∂volume) ^
            (1 / (p / s').conjExponent)) ^ (1 / s') ≤
        muckenhouptWheedenInftyConst (p / s') (fun x ↦ ω x ^ s') ^ (1 / s') /
          essSup (fun z ↦ ENNReal.ofReal (ω z)) (volume.restrict (Metric.ball x₀ R)) := by
    refine (ENNReal.le_div_iff_mul_le (.inl hess_pos.ne') (.inl hess_lt.ne)).mpr ?_
    rwa [mul_comm]
  calc eLpNorm f (ENNReal.ofReal s') (volume.restrict (Metric.ball x₀ R))
      ≤ weightedLpSeminorm p (fun x ↦ ω x ^ p) f *
          (volume (Metric.ball x₀ R)) ^ (1 / s' - 1 / p) *
          (muckenhouptWheedenInftyConst (p / s') (fun x ↦ ω x ^ s') ^ (1 / s') /
            essSup (fun z ↦ ENNReal.ofReal (ω z)) (volume.restrict (Metric.ball x₀ R))) :=
        hbase.trans (mul_le_mul (mul_le_mul_left hLp_le _) hdual_le zero_le zero_le)
    _ = muckenhouptWheedenInftyConst (p / s') (fun x ↦ ω x ^ s') ^ (1 / s') *
          weightedLpSeminorm p (fun x ↦ ω x ^ p) f *
          (volume (Metric.ball x₀ R)) ^ (1 / s' - 1 / p) /
          essSup (fun z ↦ ENNReal.ofReal (ω z)) (volume.restrict (Metric.ball x₀ R)) := by
        rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]; ring

/-- Local $L^1$ ball estimate under $\omega^{s'} \in A(p / s', \infty)$ ($1 \le s' < p$, $n \ge 1$):
for $f \in L^p(\omega^p)$ and any ball $B(x_0, R)$ ($R > 0$),
$\int_B |f| \, dx \le [\omega^{s'}]_{A(p/s', \infty)}^{1/s'} \|f\|_{L^p(\omega^p)}
m(B)^{1 - 1/p} / \mathrm{ess\,sup}_B \omega$. -/
theorem setLIntegral_enorm_ball_le_of_isMuckenhouptWheedenInfty {n : ℕ} (hn : 1 ≤ n)
    {p s' : ℝ} (hs'1 : 1 ≤ s') (hs'p : s' < p)
    {ω f : EuclideanSpace ℝ (Fin n) → ℝ} (hω : IsWeight ω)
    (hA : IsMuckenhouptWheedenInfty (p / s') (fun x ↦ ω x ^ s'))
    (hf : MemWeightedLp p (fun x ↦ ω x ^ p) f)
    (x₀ : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R) :
    ∫⁻ z in Metric.ball x₀ R, ‖f z‖ₑ ∂volume ≤
      muckenhouptWheedenInftyConst (p / s') (fun x ↦ ω x ^ s') ^ (1 / s') *
        weightedLpSeminorm p (fun x ↦ ω x ^ p) f *
        (volume (Metric.ball x₀ R)) ^ (1 - 1 / p) /
        essSup (fun z ↦ ENNReal.ofReal (ω z)) (volume.restrict (Metric.ball x₀ R)) := by
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace hn
  have hs'0 : 0 < s' := zero_lt_one.trans_le hs'1
  have hf_vol : AEStronglyMeasurable f volume :=
    hf.aestronglyMeasurable.mono_ac (volume_ac_weightMeasure_rpow hω)
  have h1_le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal s' := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hs'1
  have hcmp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (μ := volume.restrict (Metric.ball x₀ R)) h1_le hf_vol.restrict
  rw [eLpNorm_one_eq_lintegral_eNorm hf_vol.restrict, Measure.restrict_apply_univ,
    ENNReal.toReal_one, div_one, ENNReal.toReal_ofReal hs'0.le] at hcmp
  have hLs' := eLpNorm_ball_le_of_isMuckenhouptWheedenInfty hn hs'1 hs'p hω hA hf x₀ hR
  have hB0 : volume (Metric.ball x₀ R) ≠ 0 := (measure_ball_pos volume x₀ hR).ne'
  have hBtop : volume (Metric.ball x₀ R) ≠ ∞ := measure_ball_lt_top.ne
  calc ∫⁻ z in Metric.ball x₀ R, ‖f z‖ₑ ∂volume
      ≤ (muckenhouptWheedenInftyConst (p / s') (fun x ↦ ω x ^ s') ^ (1 / s') *
          weightedLpSeminorm p (fun x ↦ ω x ^ p) f *
          (volume (Metric.ball x₀ R)) ^ (1 / s' - 1 / p) /
          essSup (fun z ↦ ENNReal.ofReal (ω z)) (volume.restrict (Metric.ball x₀ R))) *
          (volume (Metric.ball x₀ R)) ^ (1 - 1 / s') :=
        hcmp.trans (mul_le_mul_left hLs' _)
    _ = muckenhouptWheedenInftyConst (p / s') (fun x ↦ ω x ^ s') ^ (1 / s') *
          weightedLpSeminorm p (fun x ↦ ω x ^ p) f *
          ((volume (Metric.ball x₀ R)) ^ (1 / s' - 1 / p) *
            (volume (Metric.ball x₀ R)) ^ (1 - 1 / s')) /
          essSup (fun z ↦ ENNReal.ofReal (ω z)) (volume.restrict (Metric.ball x₀ R)) := by
        rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]; ring
    _ = muckenhouptWheedenInftyConst (p / s') (fun x ↦ ω x ^ s') ^ (1 / s') *
          weightedLpSeminorm p (fun x ↦ ω x ^ p) f *
          (volume (Metric.ball x₀ R)) ^ (1 - 1 / p) /
          essSup (fun z ↦ ENNReal.ofReal (ω z)) (volume.restrict (Metric.ball x₀ R)) := by
        rw [← ENNReal.rpow_add _ _ hB0 hBtop,
          show (1 / s' - 1 / p) + (1 - 1 / s') = 1 - 1 / p by ring]

/-- Every $f \in L^p(\omega^p)$ with $\omega^{s'} \in A(p / s', \infty)$ ($1 \le s' < p$,
$n \ge 1$) is integrable with respect to Lebesgue measure on every positive-radius open ball. -/
theorem integrableOn_ball_of_isMuckenhouptWheedenInfty {n : ℕ} (hn : 1 ≤ n)
    {p s' : ℝ} (hs'1 : 1 ≤ s') (hs'p : s' < p)
    {ω f : EuclideanSpace ℝ (Fin n) → ℝ} (hω : IsWeight ω)
    (hA : IsMuckenhouptWheedenInfty (p / s') (fun x ↦ ω x ^ s'))
    (hf : MemWeightedLp p (fun x ↦ ω x ^ p) f)
    (x₀ : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R) :
    IntegrableOn f (Metric.ball x₀ R) volume := by
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace hn
  have hs'0 : 0 < s' := zero_lt_one.trans_le hs'1
  refine ⟨(hf.aestronglyMeasurable.mono_ac (volume_ac_weightMeasure_rpow hω)).restrict, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  refine (setLIntegral_enorm_ball_le_of_isMuckenhouptWheedenInfty hn hs'1 hs'p hω hA hf x₀
    hR).trans_lt ?_
  have h1 : muckenhouptWheedenInftyConst (p / s') (fun x ↦ ω x ^ s') ^ (1 / s') < ∞ :=
    ENNReal.rpow_lt_top_of_nonneg (one_div_pos.mpr hs'0).le hA.2.ne
  have h3 : (volume (Metric.ball x₀ R)) ^ (1 - 1 / p) < ∞ :=
    (ENNReal.rpow_ne_top_of_ne_zero (measure_ball_pos volume x₀ hR).ne'
      measure_ball_lt_top.ne).lt_top
  have hnum : muckenhouptWheedenInftyConst (p / s') (fun x ↦ ω x ^ s') ^ (1 / s') *
      weightedLpSeminorm p (fun x ↦ ω x ^ p) f * (volume (Metric.ball x₀ R)) ^ (1 - 1 / p) < ∞ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top h1 hf.eLpNorm_lt_top) h3
  exact ENNReal.div_lt_top hnum.ne (essSup_ball_pos_of_isWeight hn hω x₀ hR).ne'

/-- Every $f \in L^p(\omega^p)$ with $\omega^{s'} \in A(p / s', \infty)$ ($1 \le s' < p$,
$n \ge 1$) is locally integrable with respect to Lebesgue measure on $\mathbb{R}^n$. -/
theorem locallyIntegrable_of_isMuckenhouptWheedenInfty {n : ℕ} (hn : 1 ≤ n)
    {p s' : ℝ} (hs'1 : 1 ≤ s') (hs'p : s' < p)
    {ω f : EuclideanSpace ℝ (Fin n) → ℝ} (hω : IsWeight ω)
    (hA : IsMuckenhouptWheedenInfty (p / s') (fun x ↦ ω x ^ s'))
    (hf : MemWeightedLp p (fun x ↦ ω x ^ p) f) :
    LocallyIntegrable f volume := by
  rw [locallyIntegrable_iff]; intro K hK
  obtain ⟨R, hRsub⟩ := hK.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin n))
  exact (integrableOn_ball_of_isMuckenhouptWheedenInfty hn hs'1 hs'p hω hA hf 0
    (lt_max_of_lt_right zero_lt_one)).mono_set
    (hRsub.trans (Metric.ball_subset_ball (le_max_left R 1)))

private lemma mul_cancel_rpow_le {a b c d : ℝ≥0∞} {q : ℝ} (ha0 : a ≠ 0) (hatop : a ≠ ∞)
    (hb0 : b ≠ 0) (hbtop : b ≠ ∞) (h : (a ^ (1 / q) * b ^ (-(1 / q))) * c ≤ d) :
    c ≤ d * a ^ (-(1 / q)) * b ^ (1 / q) := by
  have ha_c : a ^ (-(1 / q)) * a ^ (1 / q) = 1 := by
    rw [← ENNReal.rpow_add _ _ ha0 hatop, neg_add_cancel, ENNReal.rpow_zero]
  have hb_c : b ^ (1 / q) * b ^ (-(1 / q)) = 1 := by
    rw [← ENNReal.rpow_add _ _ hb0 hbtop, add_neg_cancel, ENNReal.rpow_zero]
  calc c = (a ^ (-(1 / q)) * b ^ (1 / q)) * ((a ^ (1 / q) * b ^ (-(1 / q))) * c) := by
        rw [show (a ^ (-(1 / q)) * b ^ (1 / q)) * ((a ^ (1 / q) * b ^ (-(1 / q))) * c) =
            (a ^ (-(1 / q)) * a ^ (1 / q)) * (b ^ (1 / q) * b ^ (-(1 / q))) * c by ring,
          ha_c, hb_c, one_mul, one_mul]
    _ ≤ (a ^ (-(1 / q)) * b ^ (1 / q)) * d := mul_le_mul_right h _
    _ = d * a ^ (-(1 / q)) * b ^ (1 / q) := by ring

/-- Unified local $L^{s'}$ ball estimate under $\omega^{s'} \in A(p / s', q / s')$ ($s' \le p$,
covering both $s' < p$ and $s' = p$): for $f \in \mathcal{M}^{p,\kappa}(\omega^p, \omega^q)$ and
any ball $B(x_0, R)$ ($R > 0$),
$\|f\|_{L^{s'}(B)} \le [\omega^{s'}]_{A(p/s', q/s')}^{1/s'}
\|f\|_{\mathcal{M}^{p,\kappa}(\omega^p, \omega^q)}
\omega^q(B)^{\kappa / p - 1 / q} m(B)^{1 / s' - \alpha / n}$. -/
theorem eLpNorm_ball_le_of_isMuckenhouptWheeden {n : ℕ} {α p q s' κ : ℝ}
    (hα0 : 0 < α) (hαn : α < n) (hs'1 : 1 ≤ s') (hs'p : s' ≤ p) (hpnα : p < (n : ℝ) / α)
    (hq : 1 / q = 1 / p - α / (n : ℝ)) {ω f : EuclideanSpace ℝ (Fin n) → ℝ} (hω : IsWeight ω)
    (hA : IsMuckenhouptWheeden (p / s') (q / s') (fun x ↦ ω x ^ s'))
    (hf : MemWeightedMorrey p κ (fun x ↦ ω x ^ p) (fun x ↦ ω x ^ q) f)
    (x₀ : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R) :
    eLpNorm f (ENNReal.ofReal s') (volume.restrict (Metric.ball x₀ R)) ≤
      muckenhouptWheedenConst (p / s') (q / s') (fun x ↦ ω x ^ s') ^ (1 / s') *
        weightedMorreySeminorm p κ (fun x ↦ ω x ^ p) (fun x ↦ ω x ^ q) f *
        (weightMeasure (fun x ↦ ω x ^ q) (Metric.ball x₀ R)) ^ (κ / p - 1 / q) *
        (volume (Metric.ball x₀ R)) ^ (1 / s' - α / (n : ℝ)) := by
  have hn : 1 ≤ n := by
    have : (0 : ℝ) < (n : ℝ) := hα0.trans hαn
    exact_mod_cast (Nat.cast_pos.mp this)
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace hn
  have hs'0 : 0 < s' := zero_lt_one.trans_le hs'1
  obtain ⟨hq0, _, _⟩ := one_le_div_and_one_lt_div_of_sobolev hα0 hαn hs'1 hs'p hpnα hq
  have hωq : IsWeight (fun x ↦ ω x ^ q) :=
    (isApWeight_rpow_of_sobolev_rpow hα0 hαn hs'1 hs'p hpnα hq hω.nonneg hA).2.1
  let B := Metric.ball x₀ R
  have hB0 : volume B ≠ 0 := (measure_ball_pos volume x₀ hR).ne'
  have hBtop : volume B ≠ ∞ := measure_ball_lt_top.ne
  have hν_pos : 0 < weightMeasure (fun x ↦ ω x ^ q) B := weightMeasure_ball_pos hn hωq x₀ hR
  have hν_top : weightMeasure (fun x ↦ ω x ^ q) B < ∞ := weightMeasure_ball_lt_top hωq x₀ R
  have hf_vol : AEStronglyMeasurable f volume := hf.1.aestronglyMeasurable
  have hf_wt : AEStronglyMeasurable f (weightMeasure (fun x ↦ ω x ^ p)) :=
    hf_vol.mono_ac (withDensity_absolutelyContinuous _ _)
  have hMorrey := eLpNorm_restrict_ball_le_weightedMorreySeminorm_mul p κ (fun x ↦ ω x ^ p)
    (fun x ↦ ω x ^ q) f x₀ hR hν_pos hν_top
  have havg_q :
      ((⨍⁻ z in B, ENNReal.ofReal (ω z ^ s') ^ (q / s') ∂volume) ^ (1 / (q / s'))) ^ (1 / s') =
        (weightMeasure (fun x ↦ ω x ^ q) B) ^ (1 / q) * (volume B) ^ (-(1 / q)) := by
    have hcongr : (fun z ↦ ENNReal.ofReal (ω z ^ s') ^ (q / s')) =
        fun z ↦ ENNReal.ofReal (ω z ^ q) := by
      ext z
      rw [← ENNReal.ofReal_rpow_of_nonneg (hω.nonneg z) hs'0.le, ← ENNReal.rpow_mul,
        mul_div_cancel₀ _ hs'0.ne', ENNReal.ofReal_rpow_of_nonneg (hω.nonneg z) hq0.le]
    rw [hcongr, ← ENNReal.rpow_mul,
      show 1 / (q / s') * (1 / s') = 1 / q by field_simp [hq0.ne', hs'0.ne'],
      setLAverage_eq, ← weightMeasure_apply (fun x ↦ ω x ^ q) measurableSet_ball,
      ENNReal.div_rpow_of_nonneg _ _ (one_div_pos.mpr hq0).le, ENNReal.div_eq_inv_mul,
      mul_comm, ENNReal.rpow_neg]
  have hbase_step :
      eLpNorm f (ENNReal.ofReal s') (volume.restrict B) ≤
        muckenhouptWheedenConst (p / s') (q / s') (fun x ↦ ω x ^ s') ^ (1 / s') *
          eLpNorm f (ENNReal.ofReal p) ((weightMeasure (fun x ↦ ω x ^ p)).restrict B) *
          (weightMeasure (fun x ↦ ω x ^ q) B) ^ (-(1 / q)) *
          (volume B) ^ (1 / s' - α / (n : ℝ)) := by
    rcases hs'p.eq_or_lt with rfl | hs'p_lt
    · have hps' : s' / s' = 1 := div_self hs'0.ne'
      have hA_ball := mul_essSup_inv_le_muckenhouptWheedenConst_one (q / s')
        (fun x ↦ ω x ^ s') x₀ hR
      have hA_pow := ENNReal.rpow_le_rpow hA_ball (one_div_pos.mpr hs'0).le
      rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hs'0).le, havg_q] at hA_pow
      have hess_le :
          (essSup (fun z ↦ (ENNReal.ofReal (ω z ^ s'))⁻¹) (volume.restrict B)) ^ (1 / s') ≤
            muckenhouptWheedenConst 1 (q / s') (fun x ↦ ω x ^ s') ^ (1 / s') *
              (weightMeasure (fun x ↦ ω x ^ q) B) ^ (-(1 / q)) * (volume B) ^ (1 / q) :=
        mul_cancel_rpow_le hν_pos.ne' hν_top.ne hB0 hBtop hA_pow
      have hess_ne_top :
          essSup (fun z ↦ (ENNReal.ofReal (ω z ^ s'))⁻¹) (volume.restrict B) ≠ ∞ := by
        intro htop
        have hA_lt : muckenhouptWheedenConst 1 (q / s') (fun x ↦ ω x ^ s') < ∞ := hps' ▸ hA.2
        have hrhs_lt :
            muckenhouptWheedenConst 1 (q / s') (fun x ↦ ω x ^ s') ^ (1 / s') *
              (weightMeasure (fun x ↦ ω x ^ q) B) ^ (-(1 / q)) * (volume B) ^ (1 / q) < ∞ :=
          ENNReal.mul_lt_top
            (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (one_div_pos.mpr hs'0).le hA_lt.ne)
              (ENNReal.rpow_ne_top_of_ne_zero hν_pos.ne' hν_top.ne).lt_top)
            (ENNReal.rpow_ne_top_of_ne_zero hB0 hBtop).lt_top
        rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hs'0)] at hess_le
        exact lt_irrefl ∞ (hess_le.trans_lt hrhs_lt)
      have hint_le :
          ∫⁻ z in B, ‖f z‖ₑ ^ s' ∂volume ≤
            essSup (fun z ↦ (ENNReal.ofReal (ω z ^ s'))⁻¹) (volume.restrict B) *
              ∫⁻ z in B, ‖f z‖ₑ ^ s' * ENNReal.ofReal (ω z ^ s') ∂volume := by
        rw [← lintegral_const_mul' _ _ hess_ne_top]
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_of_ae hω.ae_pos,
          ENNReal.ae_le_essSup (μ := volume.restrict B) (fun z ↦ (ENNReal.ofReal (ω z ^ s'))⁻¹)]
          with z hz hle
        have hpos : ENNReal.ofReal (ω z ^ s') ≠ 0 :=
          (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hz s')).ne'
        calc ‖f z‖ₑ ^ s' = (ENNReal.ofReal (ω z ^ s'))⁻¹ *
              (‖f z‖ₑ ^ s' * ENNReal.ofReal (ω z ^ s')) := by
              rw [mul_left_comm, ENNReal.inv_mul_cancel hpos ENNReal.ofReal_ne_top, mul_one]
          _ ≤ essSup (fun y ↦ (ENNReal.ofReal (ω y ^ s'))⁻¹) (volume.restrict B) *
              (‖f z‖ₑ ^ s' * ENNReal.ofReal (ω z ^ s')) := mul_le_mul_left hle _
      rw [hps', eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hs'0).ne'
          ENNReal.ofReal_ne_top hf_vol.restrict,
        ENNReal.toReal_ofReal hs'0.le,
        eLpNorm_restrict_weightMeasure_eq hs'0 (hω.aemeasurable.pow_const s') hf_wt x₀ R, ← hq]
      calc (∫⁻ z in B, ‖f z‖ₑ ^ s' ∂volume) ^ (1 / s')
          ≤ (essSup (fun z ↦ (ENNReal.ofReal (ω z ^ s'))⁻¹) (volume.restrict B)) ^ (1 / s') *
              (∫⁻ z in B, ‖f z‖ₑ ^ s' * ENNReal.ofReal (ω z ^ s') ∂volume) ^ (1 / s') := by
            simpa only [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hs'0).le] using
              ENNReal.rpow_le_rpow hint_le (one_div_pos.mpr hs'0).le
        _ ≤ (muckenhouptWheedenConst 1 (q / s') (fun x ↦ ω x ^ s') ^ (1 / s') *
              (weightMeasure (fun x ↦ ω x ^ q) B) ^ (-(1 / q)) * (volume B) ^ (1 / q)) *
              (∫⁻ z in B, ‖f z‖ₑ ^ s' * ENNReal.ofReal (ω z ^ s') ∂volume) ^ (1 / s') :=
            mul_le_mul_left hess_le _
        _ = muckenhouptWheedenConst 1 (q / s') (fun x ↦ ω x ^ s') ^ (1 / s') *
              (∫⁻ z in B, ‖f z‖ₑ ^ s' * ENNReal.ofReal (ω z ^ s') ∂volume) ^ (1 / s') *
              (weightMeasure (fun x ↦ ω x ^ q) B) ^ (-(1 / q)) * (volume B) ^ (1 / q) := by ring
    · have hr1 : 1 < p / s' := (one_lt_div hs'0).mpr hs'p_lt
      have hhold := eLpNorm_ball_le_holder_rpow hs'0 hs'p_lt hω hf_vol hf_wt x₀ R
      have hA_ball := mul_rpow_setLAverage_le_muckenhouptWheedenConst_of_ne_one hr1.ne' (q / s')
        (fun x ↦ ω x ^ s') x₀ hR
      have hA_pow := ENNReal.rpow_le_rpow hA_ball (one_div_pos.mpr hs'0).le
      rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hs'0).le, havg_q] at hA_pow
      have hdual_le :
          ((⨍⁻ z in B, ENNReal.ofReal (ω z ^ s') ^ (-(p / s').conjExponent) ∂volume) ^
              (1 / (p / s').conjExponent)) ^ (1 / s') ≤
            muckenhouptWheedenConst (p / s') (q / s') (fun x ↦ ω x ^ s') ^ (1 / s') *
              (weightMeasure (fun x ↦ ω x ^ q) B) ^ (-(1 / q)) * (volume B) ^ (1 / q) :=
        mul_cancel_rpow_le hν_pos.ne' hν_top.ne hB0 hBtop hA_pow
      calc eLpNorm f (ENNReal.ofReal s') (volume.restrict B)
          ≤ eLpNorm f (ENNReal.ofReal p) ((weightMeasure (fun x ↦ ω x ^ p)).restrict B) *
              (volume B) ^ (1 / s' - 1 / p) *
              (muckenhouptWheedenConst (p / s') (q / s') (fun x ↦ ω x ^ s') ^ (1 / s') *
                (weightMeasure (fun x ↦ ω x ^ q) B) ^ (-(1 / q)) * (volume B) ^ (1 / q)) :=
            hhold.trans (mul_le_mul_right hdual_le _)
        _ = muckenhouptWheedenConst (p / s') (q / s') (fun x ↦ ω x ^ s') ^ (1 / s') *
              eLpNorm f (ENNReal.ofReal p) ((weightMeasure (fun x ↦ ω x ^ p)).restrict B) *
              (weightMeasure (fun x ↦ ω x ^ q) B) ^ (-(1 / q)) *
              ((volume B) ^ (1 / s' - 1 / p) * (volume B) ^ (1 / q)) := by ring
        _ = muckenhouptWheedenConst (p / s') (q / s') (fun x ↦ ω x ^ s') ^ (1 / s') *
              eLpNorm f (ENNReal.ofReal p) ((weightMeasure (fun x ↦ ω x ^ p)).restrict B) *
              (weightMeasure (fun x ↦ ω x ^ q) B) ^ (-(1 / q)) *
              (volume B) ^ (1 / s' - α / (n : ℝ)) := by
            rw [← ENNReal.rpow_add _ _ hB0 hBtop, hq,
              show (1 / s' - 1 / p) + (1 / p - α / (n : ℝ)) = 1 / s' - α / (n : ℝ) by ring]
  calc eLpNorm f (ENNReal.ofReal s') (volume.restrict B)
      ≤ muckenhouptWheedenConst (p / s') (q / s') (fun x ↦ ω x ^ s') ^ (1 / s') *
          (weightedMorreySeminorm p κ (fun x ↦ ω x ^ p) (fun x ↦ ω x ^ q) f *
            (weightMeasure (fun x ↦ ω x ^ q) B) ^ (κ / p)) *
          (weightMeasure (fun x ↦ ω x ^ q) B) ^ (-(1 / q)) *
          (volume B) ^ (1 / s' - α / (n : ℝ)) :=
        hbase_step.trans (mul_le_mul_left (mul_le_mul_left (mul_le_mul_right hMorrey _) _) _)
    _ = muckenhouptWheedenConst (p / s') (q / s') (fun x ↦ ω x ^ s') ^ (1 / s') *
          weightedMorreySeminorm p κ (fun x ↦ ω x ^ p) (fun x ↦ ω x ^ q) f *
          ((weightMeasure (fun x ↦ ω x ^ q) B) ^ (κ / p) *
            (weightMeasure (fun x ↦ ω x ^ q) B) ^ (-(1 / q))) *
          (volume B) ^ (1 / s' - α / (n : ℝ)) := by ring
    _ = muckenhouptWheedenConst (p / s') (q / s') (fun x ↦ ω x ^ s') ^ (1 / s') *
          weightedMorreySeminorm p κ (fun x ↦ ω x ^ p) (fun x ↦ ω x ^ q) f *
          (weightMeasure (fun x ↦ ω x ^ q) B) ^ (κ / p - 1 / q) *
          (volume B) ^ (1 / s' - α / (n : ℝ)) := by
        rw [← ENNReal.rpow_add _ _ hν_pos.ne' hν_top.ne, ← sub_eq_add_neg]

/-- Unified local $L^1$ ball estimate under $\omega^{s'} \in A(p / s', q / s')$ ($1 \le s' \le p$):
for $f \in \mathcal{M}^{p,\kappa}(\omega^p, \omega^q)$ and any ball $B(x_0, R)$ ($R > 0$),
$\int_B |f| \, dx \le [\omega^{s'}]_{A(p/s', q/s')}^{1/s'}
\|f\|_{\mathcal{M}^{p,\kappa}(\omega^p, \omega^q)}
\omega^q(B)^{\kappa / p - 1 / q} m(B)^{1 - \alpha / n}$. -/
theorem setLIntegral_enorm_ball_le_of_isMuckenhouptWheeden {n : ℕ} {α p q s' κ : ℝ}
    (hα0 : 0 < α) (hαn : α < n) (hs'1 : 1 ≤ s') (hs'p : s' ≤ p) (hpnα : p < (n : ℝ) / α)
    (hq : 1 / q = 1 / p - α / (n : ℝ)) {ω f : EuclideanSpace ℝ (Fin n) → ℝ} (hω : IsWeight ω)
    (hA : IsMuckenhouptWheeden (p / s') (q / s') (fun x ↦ ω x ^ s'))
    (hf : MemWeightedMorrey p κ (fun x ↦ ω x ^ p) (fun x ↦ ω x ^ q) f)
    (x₀ : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R) :
    ∫⁻ z in Metric.ball x₀ R, ‖f z‖ₑ ∂volume ≤
      muckenhouptWheedenConst (p / s') (q / s') (fun x ↦ ω x ^ s') ^ (1 / s') *
        weightedMorreySeminorm p κ (fun x ↦ ω x ^ p) (fun x ↦ ω x ^ q) f *
        (weightMeasure (fun x ↦ ω x ^ q) (Metric.ball x₀ R)) ^ (κ / p - 1 / q) *
        (volume (Metric.ball x₀ R)) ^ (1 - α / (n : ℝ)) := by
  have hn : 1 ≤ n := by
    have : (0 : ℝ) < (n : ℝ) := hα0.trans hαn
    exact_mod_cast (Nat.cast_pos.mp this)
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace hn
  have hs'0 : 0 < s' := zero_lt_one.trans_le hs'1
  have h1_le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal s' := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hs'1
  have hcmp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (μ := volume.restrict (Metric.ball x₀ R)) h1_le hf.1.aestronglyMeasurable.restrict
  rw [eLpNorm_one_eq_lintegral_eNorm hf.1.aestronglyMeasurable.restrict,
    Measure.restrict_apply_univ, ENNReal.toReal_one, div_one,
    ENNReal.toReal_ofReal hs'0.le] at hcmp
  have hLs' := eLpNorm_ball_le_of_isMuckenhouptWheeden hα0 hαn hs'1 hs'p hpnα hq hω hA hf x₀ hR
  have hB0 : volume (Metric.ball x₀ R) ≠ 0 := (measure_ball_pos volume x₀ hR).ne'
  have hBtop : volume (Metric.ball x₀ R) ≠ ∞ := measure_ball_lt_top.ne
  calc ∫⁻ z in Metric.ball x₀ R, ‖f z‖ₑ ∂volume
      ≤ (muckenhouptWheedenConst (p / s') (q / s') (fun x ↦ ω x ^ s') ^ (1 / s') *
          weightedMorreySeminorm p κ (fun x ↦ ω x ^ p) (fun x ↦ ω x ^ q) f *
          (weightMeasure (fun x ↦ ω x ^ q) (Metric.ball x₀ R)) ^ (κ / p - 1 / q) *
          (volume (Metric.ball x₀ R)) ^ (1 / s' - α / (n : ℝ))) *
          (volume (Metric.ball x₀ R)) ^ (1 - 1 / s') :=
        hcmp.trans (mul_le_mul_left hLs' _)
    _ = muckenhouptWheedenConst (p / s') (q / s') (fun x ↦ ω x ^ s') ^ (1 / s') *
          weightedMorreySeminorm p κ (fun x ↦ ω x ^ p) (fun x ↦ ω x ^ q) f *
          (weightMeasure (fun x ↦ ω x ^ q) (Metric.ball x₀ R)) ^ (κ / p - 1 / q) *
          ((volume (Metric.ball x₀ R)) ^ (1 / s' - α / (n : ℝ)) *
            (volume (Metric.ball x₀ R)) ^ (1 - 1 / s')) := by ring
    _ = muckenhouptWheedenConst (p / s') (q / s') (fun x ↦ ω x ^ s') ^ (1 / s') *
          weightedMorreySeminorm p κ (fun x ↦ ω x ^ p) (fun x ↦ ω x ^ q) f *
          (weightMeasure (fun x ↦ ω x ^ q) (Metric.ball x₀ R)) ^ (κ / p - 1 / q) *
          (volume (Metric.ball x₀ R)) ^ (1 - α / (n : ℝ)) := by
        rw [← ENNReal.rpow_add _ _ hB0 hBtop,
          show (1 / s' - α / (n : ℝ)) + (1 - 1 / s') = 1 - α / (n : ℝ) by ring]

/-! ### 4. Euclidean Power-Weight Criteria on $\mathbb{R}^n$ -/

/-- Every power function $x \mapsto |x|^\eta$ on $\mathbb{R}^n$ ($n \ge 1$) with $\eta > -n$ is a
weight (`IsWeight`). -/
theorem isWeight_norm_rpow {n : ℕ} (hn : 1 ≤ n) {η : ℝ} (hη : -(n : ℝ) < η) :
    IsWeight (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ η) := by
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace hn
  have hloc : LocallyIntegrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ η) volume := by
    have h := TauCeti.locallyIntegrable_norm_sub_rpow (E := EuclideanSpace ℝ (Fin n))
      (mu := volume) (s := η) (by rw [finrank_euclideanSpace_fin]; exact hη) 0
    simpa only [zero_sub, norm_neg] using h
  refine ⟨fun x ↦ Real.rpow_nonneg (norm_nonneg x) η, hloc, ?_⟩
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : EuclideanSpace ℝ (Fin n)))] with x hx
  exact Real.rpow_pos_of_pos (norm_pos_iff.mpr hx) η

private lemma setLAverage_norm_rpow_near_le {n : ℕ} (hn : 1 ≤ n) {η : ℝ} (hη : -(n : ℝ) < η)
    {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hR : 0 < R) (hnear : ‖x₀‖ < 2 * R) :
    (⨍⁻ x in Metric.ball x₀ R, ENNReal.ofReal (‖x‖ ^ η) ∂volume) ≤
      ENNReal.ofReal ((n : ℝ) * 3 ^ ((n : ℝ) + η) / ((n : ℝ) + η) * R ^ η) := by
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace hn
  have hsub : Metric.ball x₀ R ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (3 * R) := fun x hx ↦ by
    rw [mem_ball, dist_zero_right]
    have hx' : ‖x - x₀‖ < R := by simpa only [mem_ball, dist_eq_norm] using hx
    calc ‖x‖ = ‖(x - x₀) + x₀‖ := by abel_nf
      _ ≤ ‖x - x₀‖ + ‖x₀‖ := norm_add_le _ _
      _ < R + 2 * R := add_lt_add hx' hnear
      _ = 3 * R := by ring
  have hfin : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) < η := by
    rw [finrank_euclideanSpace_fin]; exact hη
  have hint := TauCeti.integrableOn_norm_rpow_ball (E := EuclideanSpace ℝ (Fin n)) (mu := volume)
    hfin (R := 3 * R)
  have heq := TauCeti.integral_norm_rpow_ball (E := EuclideanSpace ℝ (Fin n)) (mu := volume)
    hfin (by positivity : (0 : ℝ) ≤ 3 * R)
  rw [finrank_euclideanSpace_fin] at heq
  have hlint : ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (3 * R),
      ENNReal.ofReal (‖x‖ ^ η) ∂volume =
      ENNReal.ofReal ((n : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
        ((3 * R) ^ ((n : ℝ) + η) / ((n : ℝ) + η))) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint
        (.of_forall fun x ↦ Real.rpow_nonneg (norm_nonneg x) η), heq]
  have hvol_pos : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin n)) one_pos).ne'
      measure_ball_lt_top.ne
  have hvol_eq : volume (Metric.ball x₀ R) =
      ENNReal.ofReal (R ^ n * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) := by
    rw [Measure.addHaar_ball_of_pos volume x₀ hR, finrank_euclideanSpace_fin,
      ENNReal.ofReal_mul (pow_nonneg hR.le n), measureReal_def,
      ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  have hden_pos : 0 < R ^ n * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    mul_pos (pow_pos hR n) hvol_pos
  have hnη : 0 < (n : ℝ) + η := by linarith
  rw [setLAverage_eq]
  refine (ENNReal.div_le_div_right (lintegral_mono_set hsub) _).trans_eq ?_
  rw [hlint, hvol_eq, ← ENNReal.ofReal_div_of_pos hden_pos]
  congr 1
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hR.le, Real.rpow_add hR, Real.rpow_natCast]
  field_simp [hvol_pos.ne', (pow_pos hR n).ne', hnη.ne']

private lemma norm_rpow_le_on_far_ball {n : ℕ} {x₀ x : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    (hfar : 2 * R ≤ ‖x₀‖) (hx : x ∈ Metric.ball x₀ R) (η : ℝ) :
    ‖x‖ ^ η ≤ 2 ^ |η| * ‖x₀‖ ^ η := by
  have hx' : ‖x - x₀‖ < R := by simpa only [mem_ball, dist_eq_norm] using hx
  have hR_pos : 0 < R := (norm_nonneg _).trans_lt hx'
  have hx₀_pos : 0 < ‖x₀‖ := (by positivity : (0 : ℝ) < 2 * R).trans_le hfar
  have hup : ‖x‖ ≤ 2 * ‖x₀‖ := by
    calc ‖x‖ = ‖(x - x₀) + x₀‖ := by abel_nf
      _ ≤ ‖x - x₀‖ + ‖x₀‖ := norm_add_le _ _
      _ ≤ 2 * ‖x₀‖ := by linarith
  have hlo : (1 / 2 : ℝ) * ‖x₀‖ ≤ ‖x‖ := by
    have htri : ‖x₀‖ ≤ ‖x - x₀‖ + ‖x‖ := by
      calc ‖x₀‖ = ‖(x₀ - x) + x‖ := by abel_nf
        _ ≤ ‖x₀ - x‖ + ‖x‖ := norm_add_le _ _
        _ = ‖x - x₀‖ + ‖x‖ := by rw [norm_sub_rev]
    linarith
  have hx_pos : 0 < ‖x‖ := (mul_pos (by norm_num) hx₀_pos).trans_le hlo
  rcases le_or_gt 0 η with hη | hη
  · rw [abs_of_nonneg hη]
    exact (Real.rpow_le_rpow hx_pos.le hup hη).trans_eq (Real.mul_rpow zero_le_two hx₀_pos.le)
  · rw [abs_of_neg hη]
    calc ‖x‖ ^ η ≤ ((1 / 2 : ℝ) * ‖x₀‖) ^ η :=
          Real.rpow_le_rpow_of_nonpos (mul_pos (by norm_num) hx₀_pos) hlo hη.le
      _ = (1 / 2 : ℝ) ^ η * ‖x₀‖ ^ η := Real.mul_rpow (by norm_num) hx₀_pos.le
      _ = 2 ^ (-η) * ‖x₀‖ ^ η := by
          rw [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two]

private lemma setLAverage_norm_rpow_far_le {n : ℕ} (hn : 1 ≤ n) {x₀ : EuclideanSpace ℝ (Fin n)}
    {R : ℝ} (hR : 0 < R) (hfar : 2 * R ≤ ‖x₀‖) (η : ℝ) :
    (⨍⁻ x in Metric.ball x₀ R, ENNReal.ofReal (‖x‖ ^ η) ∂volume) ≤
      ENNReal.ofReal (2 ^ |η| * ‖x₀‖ ^ η) := by
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace hn
  have hle : (fun x ↦ ENNReal.ofReal (‖x‖ ^ η)) ≤ᵐ[volume.restrict (Metric.ball x₀ R)]
      fun _ ↦ ENNReal.ofReal (2 ^ |η| * ‖x₀‖ ^ η) := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact ENNReal.ofReal_le_ofReal (norm_rpow_le_on_far_ball hfar hx η)
  exact (laverage_mono_ae hle).trans_eq
    (setLAverage_const (measure_ball_pos volume x₀ hR).ne' measure_ball_lt_top.ne _)

private lemma ofReal_norm_rpow_ae_eq {n : ℕ} (hn : 1 ≤ n) (θ s : ℝ) :
    (fun x : EuclideanSpace ℝ (Fin n) ↦ ENNReal.ofReal (‖x‖ ^ θ) ^ s) =ᵐ[volume]
      fun x ↦ ENNReal.ofReal (‖x‖ ^ (θ * s)) := by
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace hn
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : EuclideanSpace ℝ (Fin n)))] with x hx
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hx_pos θ), ← Real.rpow_mul hx_pos.le]

private lemma ofReal_mul_rpow_cancel {a b t θ : ℝ} (ha : 0 ≤ a) (ht : 0 < t) :
    ENNReal.ofReal (a * t ^ θ) * ENNReal.ofReal (b * t ^ (-θ)) = ENNReal.ofReal (a * b) := by
  rw [← ENNReal.ofReal_mul (mul_nonneg ha (Real.rpow_nonneg ht.le θ))]
  congr 1
  rw [show a * t ^ θ * (b * t ^ (-θ)) = (a * b) * (t ^ θ * t ^ (-θ)) by ring,
    ← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero, mul_one]

/-- Power-weight criterion for $A(r, \infty)$ on $\mathbb{R}^n$ ($n \ge 1$): if $1 < r$ and
$0 \le \theta < n / r'$, then $|x|^\theta \in A(r, \infty)$. -/
theorem isMuckenhouptWheedenInfty_norm_rpow {n : ℕ} (hn : 1 ≤ n) {r θ : ℝ}
    (hr : 1 < r) (hθ0 : 0 ≤ θ) (hθ : θ < (n : ℝ) / r.conjExponent) :
    IsMuckenhouptWheedenInfty r (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ θ) := by
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hr' : 0 < r.conjExponent :=
    (Real.holderConjugate_iff_eq_conjExponent hr).mpr rfl |>.symm.pos
  have hη : -(n : ℝ) < -(θ * r.conjExponent) := by
    have := (lt_div_iff₀ hr').mp hθ; linarith
  have hwt : IsWeight (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ θ) :=
    isWeight_norm_rpow hn (by linarith : -(n : ℝ) < θ)
  let B₀ : ℝ := (n : ℝ) * 3 ^ ((n : ℝ) + -(θ * r.conjExponent)) /
    ((n : ℝ) + -(θ * r.conjExponent))
  have hB₀_pos : 0 < B₀ := by
    have hden : 0 < (n : ℝ) + -(θ * r.conjExponent) := by linarith
    dsimp [B₀]; positivity
  let C₁ : ℝ := 3 ^ θ * B₀ ^ (1 / r.conjExponent)
  let C₂ : ℝ := 2 ^ θ * 2 ^ θ
  refine ⟨hwt, (?_ : muckenhouptWheedenInftyConst r _ ≤ ENNReal.ofReal (max C₁ C₂)).trans_lt
    ENNReal.ofReal_lt_top⟩
  rw [muckenhouptWheedenInftyConst_def]
  refine iSup₂_le fun x₀ R ↦ iSup_le fun hR ↦ ?_
  rw [laverage_congr (ae_restrict_of_ae (s := Metric.ball x₀ R)
    (ofReal_norm_rpow_ae_eq hn θ (-r.conjExponent)))]
  have hexp_eq : θ * -r.conjExponent = -(θ * r.conjExponent) := by ring
  simp_rw [hexp_eq]
  rcases lt_or_ge ‖x₀‖ (2 * R) with hnear | hfar
  · have hess : essSup (fun x ↦ ENNReal.ofReal (‖x‖ ^ θ)) (volume.restrict (Metric.ball x₀ R)) ≤
        ENNReal.ofReal (3 ^ θ * R ^ θ) := by
      refine essSup_le_of_ae_le _ ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      have hx' : ‖x - x₀‖ < R := by simpa only [mem_ball, dist_eq_norm] using hx
      have hle : ‖x‖ ≤ 3 * R := by
        calc ‖x‖ = ‖(x - x₀) + x₀‖ := by abel_nf
          _ ≤ ‖x - x₀‖ + ‖x₀‖ := norm_add_le _ _
          _ ≤ 3 * R := by linarith
      exact ENNReal.ofReal_le_ofReal
        ((Real.rpow_le_rpow (norm_nonneg x) hle hθ0).trans_eq
          (Real.mul_rpow (by norm_num) hR.le))
    have havg_pow := ENNReal.rpow_le_rpow (setLAverage_norm_rpow_near_le hn hη hR hnear)
      (one_div_pos.mpr hr').le
    rw [ENNReal.ofReal_rpow_of_pos (mul_pos hB₀_pos (Real.rpow_pos_of_pos hR _)),
      Real.mul_rpow hB₀_pos.le (Real.rpow_nonneg hR.le _), ← Real.rpow_mul hR.le,
      show -(θ * r.conjExponent) * (1 / r.conjExponent) = -θ by field_simp [hr'.ne']] at havg_pow
    exact (mul_le_mul hess havg_pow zero_le zero_le).trans <| by
      rw [ofReal_mul_rpow_cancel (Real.rpow_nonneg (by norm_num) θ) hR]
      exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
  · have hx₀_pos : 0 < ‖x₀‖ := (by positivity : (0 : ℝ) < 2 * R).trans_le hfar
    have hess : essSup (fun x ↦ ENNReal.ofReal (‖x‖ ^ θ)) (volume.restrict (Metric.ball x₀ R)) ≤
        ENNReal.ofReal (2 ^ θ * ‖x₀‖ ^ θ) := by
      refine essSup_le_of_ae_le _ ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      simpa only [abs_of_nonneg hθ0] using
        ENNReal.ofReal_le_ofReal (norm_rpow_le_on_far_ball hfar hx θ)
    have havg_pow := ENNReal.rpow_le_rpow
      (setLAverage_norm_rpow_far_le hn hR hfar (-(θ * r.conjExponent)))
      (one_div_pos.mpr hr').le
    have habs : |-(θ * r.conjExponent)| = θ * r.conjExponent := by
      rw [abs_neg, abs_of_nonneg (mul_nonneg hθ0 hr'.le)]
    rw [habs, ENNReal.ofReal_rpow_of_pos
        (mul_pos (Real.rpow_pos_of_pos zero_lt_two _) (Real.rpow_pos_of_pos hx₀_pos _)),
      Real.mul_rpow (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg hx₀_pos.le _),
      ← Real.rpow_mul zero_le_two, ← Real.rpow_mul hx₀_pos.le,
      show θ * r.conjExponent * (1 / r.conjExponent) = θ by field_simp [hr'.ne'],
      show -(θ * r.conjExponent) * (1 / r.conjExponent) = -θ by field_simp [hr'.ne']] at havg_pow
    exact (mul_le_mul hess havg_pow zero_le zero_le).trans <| by
      rw [ofReal_mul_rpow_cancel (Real.rpow_nonneg zero_le_two θ) hx₀_pos]
      exact ENNReal.ofReal_le_ofReal (le_max_right _ _)

/-- Power-weight criterion for Muckenhoupt $A_p$ ($1 < p$) on $\mathbb{R}^n$ ($n \ge 1$): if
$-n < \theta < n(p - 1)$, then $|x|^\theta \in A_p$. -/
theorem isApWeight_norm_rpow {n : ℕ} (hn : 1 ≤ n) {p θ : ℝ} (hp : 1 < p)
    (hθ_lo : -(n : ℝ) < θ) (hθ_hi : θ < (n : ℝ) * (p - 1)) :
    IsApWeight p (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ θ) := by
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hη : -(n : ℝ) < -(θ / (p - 1)) := by
    have : θ / (p - 1) < (n : ℝ) := (div_lt_iff₀ hp1).mpr hθ_hi
    linarith
  let B₁ : ℝ := (n : ℝ) * 3 ^ ((n : ℝ) + θ) / ((n : ℝ) + θ)
  let B₂ : ℝ := (n : ℝ) * 3 ^ ((n : ℝ) + -(θ / (p - 1))) / ((n : ℝ) + -(θ / (p - 1)))
  have hB₁_pos : 0 < B₁ := by
    have : 0 < (n : ℝ) + θ := by linarith
    dsimp [B₁]; positivity
  have hB₂_pos : 0 < B₂ := by
    have : 0 < (n : ℝ) + -(θ / (p - 1)) := by linarith
    dsimp [B₂]; positivity
  let C₁ : ℝ := B₁ * B₂ ^ (p - 1)
  let C₂ : ℝ := 2 ^ |θ| * 2 ^ |θ|
  refine ⟨isWeight_norm_rpow hn hθ_lo,
    (?_ : muckenhouptApConst p _ ≤ ENNReal.ofReal (max C₁ C₂)).trans_lt ENNReal.ofReal_lt_top⟩
  rw [muckenhouptApConst_of_ne_one hp.ne', MeasureTheory.muckenhouptConst_def]
  refine iSup₂_le fun x₀ R ↦ iSup_le fun hR ↦ ?_
  rw [laverage_congr (ae_restrict_of_ae (s := Metric.ball x₀ R)
    (ofReal_norm_rpow_ae_eq hn θ (-(1 / (p - 1)))))]
  have hexp_eq : θ * -(1 / (p - 1)) = -(θ / (p - 1)) := by ring
  simp_rw [hexp_eq]
  rcases lt_or_ge ‖x₀‖ (2 * R) with hnear | hfar
  · have havg1 := setLAverage_norm_rpow_near_le hn hθ_lo hR hnear
    have havg2_pow := ENNReal.rpow_le_rpow (setLAverage_norm_rpow_near_le hn hη hR hnear) hp1.le
    rw [ENNReal.ofReal_rpow_of_pos (mul_pos hB₂_pos (Real.rpow_pos_of_pos hR _)),
      Real.mul_rpow hB₂_pos.le (Real.rpow_nonneg hR.le _), ← Real.rpow_mul hR.le,
      show -(θ / (p - 1)) * (p - 1) = -θ by field_simp [hp1.ne']] at havg2_pow
    exact (mul_le_mul havg1 havg2_pow zero_le zero_le).trans <| by
      rw [ofReal_mul_rpow_cancel hB₁_pos.le hR]
      exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
  · have hx₀_pos : 0 < ‖x₀‖ := (by positivity : (0 : ℝ) < 2 * R).trans_le hfar
    have havg1 := setLAverage_norm_rpow_far_le hn hR hfar θ
    have havg2_pow := ENNReal.rpow_le_rpow
      (setLAverage_norm_rpow_far_le hn hR hfar (-(θ / (p - 1)))) hp1.le
    have habs : |-(θ / (p - 1))| = |θ| / (p - 1) := by
      rw [abs_neg, abs_div, abs_of_pos hp1]
    rw [habs, ENNReal.ofReal_rpow_of_pos
        (mul_pos (Real.rpow_pos_of_pos zero_lt_two _) (Real.rpow_pos_of_pos hx₀_pos _)),
      Real.mul_rpow (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg hx₀_pos.le _),
      ← Real.rpow_mul zero_le_two, ← Real.rpow_mul hx₀_pos.le,
      div_mul_cancel₀ _ hp1.ne',
      show -(θ / (p - 1)) * (p - 1) = -θ by field_simp [hp1.ne']] at havg2_pow
    exact (mul_le_mul havg1 havg2_pow zero_le zero_le).trans <| by
      rw [ofReal_mul_rpow_cancel (Real.rpow_nonneg zero_le_two _) hx₀_pos]
      exact ENNReal.ofReal_le_ofReal (le_max_right _ _)

/-- Power-weight criterion for Muckenhoupt $A_1$ on $\mathbb{R}^n$ ($n \ge 1$): if
$-n < \theta \le 0$, then $|x|^\theta \in A_1$. -/
theorem isApWeight_one_norm_rpow {n : ℕ} (hn : 1 ≤ n) {θ : ℝ}
    (hθ_lo : -(n : ℝ) < θ) (hθ_hi : θ ≤ 0) :
    IsApWeight 1 (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ θ) := by
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  let B₀ : ℝ := (n : ℝ) * 3 ^ ((n : ℝ) + θ) / ((n : ℝ) + θ)
  have hB₀_pos : 0 < B₀ := by
    have : 0 < (n : ℝ) + θ := by linarith
    dsimp [B₀]; positivity
  let C₁ : ℝ := B₀ * 3 ^ (-θ)
  let C₂ : ℝ := 2 ^ (-θ) * 2 ^ (-θ)
  have hC_bound : muckenhouptApConst 1 (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ θ) ≤
      ENNReal.ofReal (max C₁ C₂) := by
    rw [muckenhouptApConst_one]
    refine sInf_le fun x₀ {R} hR ↦ ?_
    rcases lt_or_ge ‖x₀‖ (2 * R) with hnear | hfar
    · have havg := setLAverage_norm_rpow_near_le hn hθ_lo hR hnear
      have hess : ENNReal.ofReal (3 ^ θ * R ^ θ) ≤
          essInf (fun x ↦ ENNReal.ofReal (‖x‖ ^ θ)) (volume.restrict (Metric.ball x₀ R)) := by
        refine le_essInf_of_ae_le _ ?_
        filter_upwards [ae_restrict_mem measurableSet_ball,
          ae_restrict_of_ae (compl_mem_ae_iff.mpr
            (measure_singleton (0 : EuclideanSpace ℝ (Fin n))))] with x hx hx0
        have hx' : ‖x - x₀‖ < R := by simpa only [mem_ball, dist_eq_norm] using hx
        have hle : ‖x‖ ≤ 3 * R := by
          calc ‖x‖ = ‖(x - x₀) + x₀‖ := by abel_nf
            _ ≤ ‖x - x₀‖ + ‖x₀‖ := norm_add_le _ _
            _ ≤ 3 * R := by linarith
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hR.le]
        exact Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hx0) hle hθ_hi
      calc (⨍⁻ x in Metric.ball x₀ R, ENNReal.ofReal (‖x‖ ^ θ) ∂volume)
          ≤ ENNReal.ofReal (B₀ * R ^ θ) := havg
        _ = ENNReal.ofReal C₁ * ENNReal.ofReal (3 ^ θ * R ^ θ) := by
            rw [← ENNReal.ofReal_mul (mul_nonneg hB₀_pos.le (Real.rpow_nonneg (by norm_num) _))]
            congr 1
            rw [show B₀ * 3 ^ (-θ) * (3 ^ θ * R ^ θ) = B₀ * (3 ^ (-θ) * 3 ^ θ) * R ^ θ by ring,
              ← Real.rpow_add (by norm_num : (0 : ℝ) < 3), neg_add_cancel, Real.rpow_zero, mul_one]
        _ ≤ ENNReal.ofReal (max C₁ C₂) *
              essInf (fun x ↦ ENNReal.ofReal (‖x‖ ^ θ)) (volume.restrict (Metric.ball x₀ R)) :=
            mul_le_mul (ENNReal.ofReal_le_ofReal (le_max_left _ _)) hess zero_le zero_le
    · have hx₀_pos : 0 < ‖x₀‖ := (by positivity : (0 : ℝ) < 2 * R).trans_le hfar
      have havg := setLAverage_norm_rpow_far_le hn hR hfar θ
      rw [abs_of_nonpos hθ_hi] at havg
      have hess : ENNReal.ofReal (2 ^ θ * ‖x₀‖ ^ θ) ≤
          essInf (fun x ↦ ENNReal.ofReal (‖x‖ ^ θ)) (volume.restrict (Metric.ball x₀ R)) := by
        refine le_essInf_of_ae_le _ ?_
        filter_upwards [ae_restrict_mem measurableSet_ball,
          ae_restrict_of_ae (compl_mem_ae_iff.mpr
            (measure_singleton (0 : EuclideanSpace ℝ (Fin n))))] with x hx hx0
        have hx' : ‖x - x₀‖ < R := by simpa only [mem_ball, dist_eq_norm] using hx
        have hup : ‖x‖ ≤ 2 * ‖x₀‖ := by
          calc ‖x‖ = ‖(x - x₀) + x₀‖ := by abel_nf
            _ ≤ ‖x - x₀‖ + ‖x₀‖ := norm_add_le _ _
            _ ≤ 2 * ‖x₀‖ := by linarith
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← Real.mul_rpow zero_le_two hx₀_pos.le]
        exact Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hx0) hup hθ_hi
      calc (⨍⁻ x in Metric.ball x₀ R, ENNReal.ofReal (‖x‖ ^ θ) ∂volume)
          ≤ ENNReal.ofReal (2 ^ (-θ) * ‖x₀‖ ^ θ) := havg
        _ = ENNReal.ofReal C₂ * ENNReal.ofReal (2 ^ θ * ‖x₀‖ ^ θ) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1
            rw [show 2 ^ (-θ) * 2 ^ (-θ) * (2 ^ θ * ‖x₀‖ ^ θ) =
                2 ^ (-θ) * (2 ^ (-θ) * 2 ^ θ) * ‖x₀‖ ^ θ by ring,
              ← Real.rpow_add zero_lt_two, neg_add_cancel, Real.rpow_zero, mul_one]
        _ ≤ ENNReal.ofReal (max C₁ C₂) *
              essInf (fun x ↦ ENNReal.ofReal (‖x‖ ^ θ)) (volume.restrict (Metric.ball x₀ R)) :=
            mul_le_mul (ENNReal.ofReal_le_ofReal (le_max_right _ _)) hess zero_le zero_le
  exact ⟨isWeight_norm_rpow hn hθ_lo, hC_bound.trans_lt ENNReal.ofReal_lt_top⟩

/-- Power-weight criterion for Muckenhoupt--Wheeden $A(p, q)$ on $\mathbb{R}^n$: if
$0 < \alpha < n$, $1 \le p < n / \alpha$, $1 / q = 1 / p - \alpha / n$, and
$-n / q < \theta$ with $\theta < n / p'$ (for $p > 1$) or $\theta \le 0$ (for $p = 1$), then
$|x|^\theta \in A(p, q)$. -/
theorem isMuckenhouptWheeden_norm_rpow {n : ℕ} {α p q θ : ℝ}
    (hα0 : 0 < α) (hαn : α < n) (hp1 : 1 ≤ p) (hpn : p < (n : ℝ) / α)
    (hq : 1 / q = 1 / p - α / (n : ℝ)) (hθ_lo : -(n : ℝ) / q < θ)
    (hθ_hi : if 1 < p then θ < (n : ℝ) / p.conjExponent else θ ≤ 0) :
    IsMuckenhouptWheeden p q (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ θ) := by
  have hn : 1 ≤ n := by
    have : (0 : ℝ) < (n : ℝ) := hα0.trans hαn
    exact_mod_cast (Nat.cast_pos.mp this)
  obtain ⟨hq0, _, _⟩ := one_le_div_and_one_lt_div_of_sobolev hα0 hαn le_rfl hp1 hpn hq
  have hθq_lo : -(n : ℝ) < θ * q := by
    have := (div_lt_iff₀ hq0).mp hθ_lo; linarith
  have hpow_eq : (fun x : EuclideanSpace ℝ (Fin n) ↦ (‖x‖ ^ θ) ^ q) =
      fun x ↦ ‖x‖ ^ (θ * q) := by
    ext x; exact (Real.rpow_mul (norm_nonneg x) θ q).symm
  rcases hp1.eq_or_lt with rfl | hp_gt1
  · simp only [lt_irrefl, ↓reduceIte] at hθ_hi
    have hθq_hi : θ * q ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hθ_hi hq0.le
    have hAp1 : IsApWeight 1 (fun x : EuclideanSpace ℝ (Fin n) ↦ (‖x‖ ^ θ) ^ q) :=
      hpow_eq ▸ isApWeight_one_norm_rpow hn hθq_lo hθq_hi
    exact (isMuckenhouptWheeden_one_iff_rpow_isApWeight_one hα0 hαn hpn
      (by simpa only [div_one] using hq) (fun x ↦ Real.rpow_nonneg (norm_nonneg x) θ)).mpr hAp1
  · simp only [hp_gt1, ↓reduceIte] at hθ_hi
    have hp' : 0 < p.conjExponent :=
      (Real.holderConjugate_iff_eq_conjExponent hp_gt1).mpr rfl |>.symm.pos
    have hτ1 : 1 < 1 + q / p.conjExponent := by linarith [div_pos hq0 hp']
    have hθq_hi : θ * q < (n : ℝ) * (1 + q / p.conjExponent - 1) := by
      rw [add_sub_cancel_left]
      calc θ * q < ((n : ℝ) / p.conjExponent) * q := mul_lt_mul_of_pos_right hθ_hi hq0
        _ = (n : ℝ) * (q / p.conjExponent) := by ring
    have hAp : IsApWeight (1 + q / p.conjExponent)
        (fun x : EuclideanSpace ℝ (Fin n) ↦ (‖x‖ ^ θ) ^ q) :=
      hpow_eq ▸ isApWeight_norm_rpow hn hτ1 hθq_lo hθq_hi
    exact (isMuckenhouptWheeden_iff_rpow_isApWeight_of_one_lt hα0 hαn hp_gt1 hpn hq
      (fun x ↦ Real.rpow_nonneg (norm_nonneg x) θ)).mpr hAp

end Papers.arxiv_2510_00426

end
