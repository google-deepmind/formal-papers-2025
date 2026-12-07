module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harry Yserentant, "The regularity of
   electronic wave functions in Barron spaces", arXiv:2502.17950,
   https://arxiv.org/abs/2502.17950, DOI: https://doi.org/10.1051/m2an/2026015. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Papers.arxiv_2502_17950.Fourier

import Mathlib.Analysis.Distribution.TemperateGrowth
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic

/-!
# Weighted $L^1$ Spaces $B_s$ and Spectral Barron Spaces $\mathcal{B}^s$

This module formalizes the polynomial frequency weights $(1 + \|\omega\|^2)^{s/2}$ and
$(1 + \|\omega\|^2)^s$, the weighted measures `barronMeasure` and `sobolevMeasure`, the weighted
$L^1$ spaces $B_s(E)$ (eq. `(1.3)`), and the spectral Barron spaces $\mathcal{B}^s(E)$
(eq. `(1.4)`) together with their Banach space structure, Schwartz density, uniform continuity,
vanishing at infinity, and $C^m_0$ regularity properties (Section 1) from Harry Yserentant,
*The regularity of electronic wave functions in Barron spaces* (`arXiv:2502.17950`, ESAIM: M2AN 60,
2026, 689–699).

## Main declarations

* `Papers.arxiv_2502_17950.barronWeight`, `Papers.arxiv_2502_17950.sobolevWeight`:
  the polynomial frequency weights $(1 + \|\omega\|^2)^{s/2}$ and $(1 + \|\omega\|^2)^s$.
* `Papers.arxiv_2502_17950.barronMeasure`, `Papers.arxiv_2502_17950.sobolevMeasure`:
  Lebesgue measure weighted by `barronWeight` and `sobolevWeight`.
* `Papers.arxiv_2502_17950.WeightedL1`: the weighted $L^1$ space $B_s(E)$ (eq. `(1.3)`)
  with isometric identification `weightedL1EquivL1` and dense Schwartz embedding
  `schwartzToWeightedL1`.
* `Papers.arxiv_2502_17950.MemBarronSpace`, `Papers.arxiv_2502_17950.BarronSpace`:
  the spectral Barron space $\mathcal{B}^s(E)$ (eq. `(1.4)`) for $s \ge 0$, its Banach space
  structure (`barronSpaceEquivWeightedL1`), dense Schwartz embedding `schwartzToBarronSpace`,
  uniform continuity, vanishing at infinity, and $C^m_0$ regularity for $m \le s$.

## Source correspondence

* `paper.tex` (Section 1):
  * Eq. `(1.3)`: `WeightedL1`, `weightedL1_norm_eq_integral_raw`,
    `denseRange_schwartzToWeightedL1`.
  * Eq. `(1.4)`: `MemBarronSpace`, `memBarronSpace_unique`, `BarronSpace`,
    `barronSpaceEquivWeightedL1`, `denseRange_schwartzToBarronSpace`, `BarronSpace.continuous`,
    `BarronSpace.tendsto_cocompact`, `BarronSpace.uniformContinuous`,
    `BarronSpace.contDiff_of_le`, `BarronSpace.tendsto_iteratedFDeriv_cocompact`.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_17950

open Filter MeasureTheory Module Real Set Topology
open scoped Convolution ENNReal FourierTransform InnerProductSpace RealInnerProductSpace SchwartzMap

section Weights

variable {E : Type*} [NormedAddCommGroup E]

/-! ### Frequency Weights -/

/-- The Barron frequency weight `(1 + ‖ω‖^2)^(s / 2)` on a normed space. -/
def barronWeight (s : ℝ) (ω : E) : ℝ :=
  (1 + ‖ω‖ ^ 2) ^ (s / 2)

/-- Unfolding lemma for `barronWeight`. -/
theorem barronWeight_def (s : ℝ) (ω : E) :
    barronWeight s ω = (1 + ‖ω‖ ^ 2) ^ (s / 2) := by
  rw [barronWeight]

/-- `barronWeight s ω` is strictly positive. -/
theorem barronWeight_pos (s : ℝ) (ω : E) : 0 < barronWeight s ω := by
  rw [barronWeight_def]; exact rpow_pos_of_pos (by positivity) _

/-- `barronWeight s ω` is nonnegative. -/
theorem barronWeight_nonneg (s : ℝ) (ω : E) : 0 ≤ barronWeight s ω :=
  (barronWeight_pos s ω).le

/-- At `s = 0`, `barronWeight 0 ω = 1`. -/
@[simp]
theorem barronWeight_zero (ω : E) : barronWeight 0 ω = 1 := by
  simp [barronWeight_def]

/-- For `0 ≤ s`, `1 ≤ barronWeight s ω`. -/
theorem one_le_barronWeight_of_nonneg {s : ℝ} (hs : 0 ≤ s) (ω : E) :
    1 ≤ barronWeight s ω := by
  rw [barronWeight_def]; exact one_le_rpow (by linarith [sq_nonneg ‖ω‖]) (by positivity)

/-- Monotonicity of `barronWeight` in the smoothness index `s`. -/
theorem barronWeight_le_barronWeight {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (ω : E) :
    barronWeight s₁ ω ≤ barronWeight s₂ ω := by
  rw [barronWeight_def, barronWeight_def]
  exact rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖ω‖]) (by linarith)

/-- Multiplicative law for `barronWeight` under addition of indices. -/
theorem barronWeight_add (s₁ s₂ : ℝ) (ω : E) :
    barronWeight (s₁ + s₂) ω = barronWeight s₁ ω * barronWeight s₂ ω := by
  simp only [barronWeight_def, add_div]; exact rpow_add (by positivity) _ _

/-- Continuity of `barronWeight s`. -/
theorem continuous_barronWeight (s : ℝ) : Continuous (barronWeight s : E → ℝ) := by
  rw [show (barronWeight s : E → ℝ) = fun ω ↦ (1 + ‖ω‖ ^ 2) ^ (s / 2) from
    funext (barronWeight_def s)]
  exact (continuous_const.add (continuous_norm.pow 2)).rpow_const fun ω ↦
    Or.inl (by dsimp only [Pi.add_apply, Pi.pow_apply]; linarith [sq_nonneg ‖ω‖])

/-- Measurability of `barronWeight s`. -/
theorem measurable_barronWeight [MeasurableSpace E] [BorelSpace E] (s : ℝ) :
    Measurable (barronWeight s : E → ℝ) :=
  (continuous_barronWeight s).measurable

/-- The Sobolev frequency weight `(1 + ‖ω‖^2)^s` on a normed space. -/
def sobolevWeight (s : ℝ) (ω : E) : ℝ :=
  (1 + ‖ω‖ ^ 2) ^ s

/-- Unfolding lemma for `sobolevWeight`. -/
theorem sobolevWeight_def (s : ℝ) (ω : E) :
    sobolevWeight s ω = (1 + ‖ω‖ ^ 2) ^ s := by
  rw [sobolevWeight]

/-- `sobolevWeight s ω` is strictly positive. -/
theorem sobolevWeight_pos (s : ℝ) (ω : E) : 0 < sobolevWeight s ω := by
  rw [sobolevWeight_def]; exact rpow_pos_of_pos (by positivity) _

/-- `sobolevWeight s ω` is nonnegative. -/
theorem sobolevWeight_nonneg (s : ℝ) (ω : E) : 0 ≤ sobolevWeight s ω :=
  (sobolevWeight_pos s ω).le

/-- At `s = 0`, `sobolevWeight 0 ω = 1`. -/
@[simp]
theorem sobolevWeight_zero (ω : E) : sobolevWeight 0 ω = 1 := by
  simp [sobolevWeight_def]

/-- For `0 ≤ s`, `1 ≤ sobolevWeight s ω`. -/
theorem one_le_sobolevWeight_of_nonneg {s : ℝ} (hs : 0 ≤ s) (ω : E) :
    1 ≤ sobolevWeight s ω := by
  rw [sobolevWeight_def]; exact one_le_rpow (by linarith [sq_nonneg ‖ω‖]) hs

/-- Monotonicity of `sobolevWeight` in the smoothness index `s`. -/
theorem sobolevWeight_le_sobolevWeight {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (ω : E) :
    sobolevWeight s₁ ω ≤ sobolevWeight s₂ ω := by
  rw [sobolevWeight_def, sobolevWeight_def]
  exact rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖ω‖]) h

/-- Squaring `barronWeight s ω` yields `sobolevWeight s ω`. -/
theorem barronWeight_sq (s : ℝ) (ω : E) :
    barronWeight s ω ^ 2 = sobolevWeight s ω := by
  rw [barronWeight_def, sobolevWeight_def, ← rpow_natCast _ 2, ← rpow_mul (by positivity)]
  congr 1; push_cast; ring

/-- Continuity of `sobolevWeight s`. -/
theorem continuous_sobolevWeight (s : ℝ) : Continuous (sobolevWeight s : E → ℝ) := by
  rw [show (sobolevWeight s : E → ℝ) = fun ω ↦ (1 + ‖ω‖ ^ 2) ^ s from
    funext (sobolevWeight_def s)]
  exact (continuous_const.add (continuous_norm.pow 2)).rpow_const fun ω ↦
    Or.inl (by dsimp only [Pi.add_apply, Pi.pow_apply]; linarith [sq_nonneg ‖ω‖])

/-- Measurability of `sobolevWeight s`. -/
theorem measurable_sobolevWeight [MeasurableSpace E] [BorelSpace E] (s : ℝ) :
    Measurable (sobolevWeight s : E → ℝ) :=
  (continuous_sobolevWeight s).measurable

private theorem norm_pow_le_barronWeight {s : ℝ} {k : ℕ} (hk : (k : ℝ) ≤ s) (ω : E) :
    ‖ω‖ ^ k ≤ barronWeight s ω := by
  rw [barronWeight_def]
  have h2 : (‖ω‖ ^ 2) ^ ((k : ℝ) / 2) = ‖ω‖ ^ k := by
    rw [← rpow_natCast ‖ω‖ 2, ← rpow_mul (norm_nonneg ω)]
    have hexp : (2 : ℕ) * ((k : ℝ) / 2) = (k : ℝ) := by push_cast; ring
    rw [hexp, rpow_natCast]
  calc ‖ω‖ ^ k = (‖ω‖ ^ 2) ^ ((k : ℝ) / 2) := h2.symm
    _ ≤ (1 + ‖ω‖ ^ 2) ^ ((k : ℝ) / 2) := rpow_le_rpow (sq_nonneg _) (by linarith) (by positivity)
    _ ≤ (1 + ‖ω‖ ^ 2) ^ (s / 2) :=
        rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖ω‖]) (by linarith)

private theorem hasTemperateGrowth_barronWeight_complex [InnerProductSpace ℝ E] (s : ℝ) :
    Function.HasTemperateGrowth (fun ω : E ↦ (barronWeight s ω : ℂ)) := by
  have hr : Function.HasTemperateGrowth (barronWeight s : E → ℝ) := by
    rw [show (barronWeight s : E → ℝ) = fun ω ↦ (1 + ‖ω‖ ^ 2) ^ (s / 2) from
      funext (barronWeight_def s)]
    exact Function.hasTemperateGrowth_one_add_norm_sq_rpow E (s / 2)
  exact Complex.ofRealCLM.hasTemperateGrowth.comp hr

end Weights

/-! ### Weighted Measures -/

/-- Lebesgue measure on `E` weighted by `barronWeight s`. -/
def barronMeasure (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (s : ℝ) : Measure E :=
  volume.withDensity (fun ω ↦ ENNReal.ofReal (barronWeight s ω))

/-- Lebesgue measure on `E` weighted by `sobolevWeight s`. -/
def sobolevMeasure (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (s : ℝ) : Measure E :=
  volume.withDensity (fun ω ↦ ENNReal.ofReal (sobolevWeight s ω))

section WeightedMeasures

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Unfolding lemma for `barronMeasure`. -/
theorem barronMeasure_def (s : ℝ) :
    barronMeasure E s = volume.withDensity (fun ω ↦ ENNReal.ofReal (barronWeight s ω)) := by
  rw [barronMeasure]

/-- At `s = 0`, `barronMeasure E 0` coincides with Lebesgue measure `volume`. -/
@[simp]
theorem barronMeasure_zero : barronMeasure E 0 = volume := by
  simp [barronMeasure_def]

/-- Almost-everywhere equality with respect to `barronMeasure E s` is equivalent to
almost-everywhere equality with respect to `volume`. -/
theorem ae_barronMeasure_iff {p : E → Prop} {s : ℝ} :
    (∀ᵐ ω ∂barronMeasure E s, p ω) ↔ ∀ᵐ ω ∂volume, p ω := by
  rw [barronMeasure_def, ae_withDensity_iff (measurable_barronWeight s).ennreal_ofReal]
  refine ⟨fun h ↦ h.mono fun ω hω ↦ hω ?_, fun h ↦ h.mono fun ω hω _ ↦ hω⟩
  exact ne_of_gt (ENNReal.ofReal_pos.mpr (barronWeight_pos s ω))

/-- `barronMeasure E s` is sigma-finite. -/
theorem sigmaFinite_barronMeasure (s : ℝ) : SigmaFinite (barronMeasure E s) := by
  rw [barronMeasure_def]
  exact SigmaFinite.withDensity_of_ne_top (Eventually.of_forall fun _ ↦ ENNReal.ofReal_ne_top)

/-- Unfolding lemma for `sobolevMeasure`. -/
theorem sobolevMeasure_def (s : ℝ) :
    sobolevMeasure E s = volume.withDensity (fun ω ↦ ENNReal.ofReal (sobolevWeight s ω)) := by
  rw [sobolevMeasure]

/-- At `s = 0`, `sobolevMeasure E 0` coincides with Lebesgue measure `volume`. -/
@[simp]
theorem sobolevMeasure_zero : sobolevMeasure E 0 = volume := by
  simp [sobolevMeasure_def]

/-- Almost-everywhere equality with respect to `sobolevMeasure E s` is equivalent to
almost-everywhere equality with respect to `volume`. -/
theorem ae_sobolevMeasure_iff {p : E → Prop} {s : ℝ} :
    (∀ᵐ ω ∂sobolevMeasure E s, p ω) ↔ ∀ᵐ ω ∂volume, p ω := by
  rw [sobolevMeasure_def, ae_withDensity_iff (measurable_sobolevWeight s).ennreal_ofReal]
  refine ⟨fun h ↦ h.mono fun ω hω ↦ hω ?_, fun h ↦ h.mono fun ω hω _ ↦ hω⟩
  exact ne_of_gt (ENNReal.ofReal_pos.mpr (sobolevWeight_pos s ω))

/-- `sobolevMeasure E s` is sigma-finite. -/
theorem sigmaFinite_sobolevMeasure (s : ℝ) : SigmaFinite (sobolevMeasure E s) := by
  rw [sobolevMeasure_def]
  exact SigmaFinite.withDensity_of_ne_top (Eventually.of_forall fun _ ↦ ENNReal.ofReal_ne_top)

private theorem volume_ac_withDensity_pos {w : E → ℝ} (hwm : Measurable w)
    (hwp : ∀ ω, 0 < w ω) :
    (volume : Measure E).AbsolutelyContinuous
      (volume.withDensity fun ω ↦ ENNReal.ofReal (w ω)) := by
  refine Measure.AbsolutelyContinuous.mk fun t ht h0 ↦ ?_
  rw [withDensity_apply _ ht, lintegral_eq_zero_iff hwm.ennreal_ofReal] at h0
  have hae : ∀ᵐ ω ∂(volume.restrict t), False :=
    h0.mono fun ω hω ↦ (ne_of_gt (ENNReal.ofReal_pos.mpr (hwp ω))) hω
  exact measure_eq_zero_iff_ae_notMem.mpr (by simpa [ae_restrict_iff' ht] using hae)

/-- Strong measurability a.e. for `barronMeasure E s` is equivalent to `volume`. -/
theorem aestronglyMeasurable_barronMeasure_iff {f : E → ℂ} {s : ℝ} :
    AEStronglyMeasurable f (barronMeasure E s) ↔ AEStronglyMeasurable f volume := by
  rw [barronMeasure_def]
  exact ⟨fun h ↦ h.mono_ac (volume_ac_withDensity_pos (measurable_barronWeight s)
      (barronWeight_pos s)), fun h ↦ h.mono_ac (withDensity_absolutelyContinuous _ _)⟩

/-- Strong measurability a.e. for `sobolevMeasure E s` is equivalent to `volume`. -/
theorem aestronglyMeasurable_sobolevMeasure_iff {f : E → ℂ} {s : ℝ} :
    AEStronglyMeasurable f (sobolevMeasure E s) ↔ AEStronglyMeasurable f volume := by
  rw [sobolevMeasure_def]
  exact ⟨fun h ↦ h.mono_ac (volume_ac_withDensity_pos (measurable_sobolevWeight s)
      (sobolevWeight_pos s)), fun h ↦ h.mono_ac (withDensity_absolutelyContinuous _ _)⟩

end WeightedMeasures

/-! ### Weighted $L^1$ Space $B_s(E)$ (Eq. `(1.3)`) -/

/-- The weighted $L^1$ Banach space $B_s(E)$ of complex-valued measurable functions on `E`
with finite norm $\int_E (1 + \|\omega\|^2)^{s/2} |u(\omega)|\,d\omega$. -/
abbrev WeightedL1 (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (s : ℝ) : Type _ :=
  Lp ℂ 1 (barronMeasure E s)

section WeightedL1API

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Integrability with respect to `barronMeasure E s` is equivalent to `volume`-a.e. strong
measurability together with `volume`-integrability of `ω ↦ barronWeight s ω * ‖f ω‖`. -/
theorem integrable_barronMeasure_iff {f : E → ℂ} {s : ℝ} :
    Integrable f (barronMeasure E s) ↔
      AEStronglyMeasurable f volume ∧ Integrable (fun ω ↦ barronWeight s ω * ‖f ω‖) volume := by
  rw [barronMeasure_def, integrable_withDensity_iff_integrable_smul'
    (measurable_barronWeight s).ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  constructor
  · intro h
    have hsm : AEStronglyMeasurable (fun ω ↦ (barronWeight s ω : ℂ) * f ω) volume := by
      refine h.aestronglyMeasurable.congr (Eventually.of_forall fun ω ↦ ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (barronWeight_nonneg s ω), Complex.real_smul]
    have hfm : AEStronglyMeasurable f volume := by
      refine ((Complex.continuous_ofReal.comp
        (continuous_barronWeight (-s))).aestronglyMeasurable.mul hsm).congr
        (Eventually.of_forall fun ω ↦ ?_)
      dsimp only [Pi.mul_apply, Function.comp_apply]
      rw [← mul_assoc, ← Complex.ofReal_mul, ← barronWeight_add, neg_add_cancel,
        barronWeight_zero, Complex.ofReal_one, one_mul]
    refine ⟨hfm, h.norm.congr (Eventually.of_forall fun ω ↦ ?_)⟩
    dsimp only
    rw [ENNReal.toReal_ofReal (barronWeight_nonneg s ω), norm_smul,
      Real.norm_of_nonneg (barronWeight_nonneg s ω)]
  · rintro ⟨hfm, hint⟩
    have hsm : AEStronglyMeasurable
        (fun ω ↦ (ENNReal.ofReal (barronWeight s ω)).toReal • f ω) volume := by
      refine ((continuous_barronWeight s).aestronglyMeasurable.smul hfm).congr
        (Eventually.of_forall fun ω ↦ ?_)
      change barronWeight s ω • f ω = (ENNReal.ofReal (barronWeight s ω)).toReal • f ω
      rw [ENNReal.toReal_ofReal (barronWeight_nonneg s ω)]
    rw [← integrable_norm_iff hsm]
    refine hint.congr (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (barronWeight_nonneg s ω), norm_smul,
      Real.norm_of_nonneg (barronWeight_nonneg s ω)]

/-- Membership in `L¹(barronMeasure E s)` is equivalent to `volume`-a.e. strong measurability
and `volume`-integrability of `ω ↦ barronWeight s ω * ‖f ω‖`. -/
theorem memLp_one_barronMeasure_iff {f : E → ℂ} {s : ℝ} :
    MemLp f 1 (barronMeasure E s) ↔
      AEStronglyMeasurable f volume ∧ Integrable (fun ω ↦ barronWeight s ω * ‖f ω‖) volume := by
  rw [memLp_one_iff_integrable, integrable_barronMeasure_iff]

private theorem lintegral_enorm_barronMeasure {s : ℝ} {f : E → ℂ}
    (hf : AEStronglyMeasurable f volume) :
    ∫⁻ ω : E, ‖f ω‖ₑ ∂barronMeasure E s =
      ∫⁻ ω : E, ENNReal.ofReal (barronWeight s ω * ‖f ω‖) ∂volume := by
  rw [barronMeasure_def, lintegral_withDensity_eq_lintegral_mul₀
    (measurable_barronWeight s).ennreal_ofReal.aemeasurable hf.eNorm]
  refine lintegral_congr fun ω ↦ ?_
  dsimp only [Pi.mul_apply]
  rw [← ofReal_norm, ENNReal.ofReal_mul (barronWeight_nonneg s ω)]

/-- The norm on `WeightedL1 E s` equals `∫ ω, barronWeight s ω * ‖u ω‖`. -/
theorem weightedL1_norm_eq_integral {s : ℝ} (u : WeightedL1 E s) :
    ‖u‖ = ∫ ω : E, barronWeight s ω * ‖(u : E → ℂ) ω‖ := by
  have hu : MemLp (u : E → ℂ) 1 (barronMeasure E s) := Lp.memLp u
  obtain ⟨hm, hint⟩ := memLp_one_barronMeasure_iff.mp hu
  rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm hu.aestronglyMeasurable,
    lintegral_enorm_barronMeasure hm, integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun ω ↦ mul_nonneg (barronWeight_nonneg s ω) (norm_nonneg _))
      hint.aestronglyMeasurable]

/-- The norm on `WeightedL1 E s` equals `∫ ω, (1 + ‖ω‖^2)^(s/2) * ‖u ω‖`. -/
theorem weightedL1_norm_eq_integral_raw {s : ℝ} (u : WeightedL1 E s) :
    ‖u‖ = ∫ ω : E, (1 + ‖ω‖ ^ 2) ^ (s / 2) * ‖(u : E → ℂ) ω‖ := by
  rw [weightedL1_norm_eq_integral]; simp_rw [barronWeight_def]

/-- For `0 ≤ s`, every element of `WeightedL1 E s` is integrable with respect to `volume`. -/
theorem weightedL1_integrable_of_nonneg {s : ℝ} (hs : 0 ≤ s) (u : WeightedL1 E s) :
    Integrable (u : E → ℂ) volume := by
  obtain ⟨hm, hint⟩ := memLp_one_barronMeasure_iff.mp (Lp.memLp u)
  refine hint.mono' hm (Eventually.of_forall fun ω ↦ ?_)
  calc ‖(u : E → ℂ) ω‖ = 1 * ‖(u : E → ℂ) ω‖ := (one_mul _).symm
    _ ≤ barronWeight s ω * ‖(u : E → ℂ) ω‖ :=
        mul_le_mul_of_nonneg_right (one_le_barronWeight_of_nonneg hs ω) (norm_nonneg _)

/-- For `0 ≤ s`, `∫ ω, ‖u ω‖ ≤ ‖u‖` for all `u : WeightedL1 E s`. -/
theorem integral_norm_le_weightedL1_norm {s : ℝ} (hs : 0 ≤ s) (u : WeightedL1 E s) :
    ∫ ω : E, ‖(u : E → ℂ) ω‖ ≤ ‖u‖ := by
  rw [weightedL1_norm_eq_integral]
  refine integral_mono (weightedL1_integrable_of_nonneg hs u).norm
    (memLp_one_barronMeasure_iff.mp (Lp.memLp u)).2 fun ω ↦ ?_
  calc ‖(u : E → ℂ) ω‖ = 1 * ‖(u : E → ℂ) ω‖ := (one_mul _).symm
    _ ≤ barronWeight s ω * ‖(u : E → ℂ) ω‖ :=
        mul_le_mul_of_nonneg_right (one_le_barronWeight_of_nonneg hs ω) (norm_nonneg _)

private theorem memLp_one_mul_barronWeight {s : ℝ} (u : WeightedL1 E s) :
    MemLp (fun ω : E ↦ (barronWeight s ω : ℂ) * (u : E → ℂ) ω) 1 volume := by
  obtain ⟨hm, hint⟩ := memLp_one_barronMeasure_iff.mp (Lp.memLp u)
  rw [memLp_one_iff_integrable]
  have hsm : AEStronglyMeasurable (fun ω : E ↦ (barronWeight s ω : ℂ) * (u : E → ℂ) ω) volume :=
    (Complex.continuous_ofReal.comp (continuous_barronWeight s)).aestronglyMeasurable.mul hm
  rw [← integrable_norm_iff hsm]
  refine hint.congr (Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (barronWeight_nonneg s ω)]

private theorem memLp_one_mul_barronWeight_neg {s : ℝ} (v : Lp ℂ 1 (volume : Measure E)) :
    MemLp (fun ω : E ↦ (barronWeight (-s) ω : ℂ) * (v : E → ℂ) ω) 1 (barronMeasure E s) := by
  rw [memLp_one_barronMeasure_iff]
  refine ⟨(Complex.continuous_ofReal.comp
    (continuous_barronWeight (-s))).aestronglyMeasurable.mul (Lp.memLp v).aestronglyMeasurable, ?_⟩
  refine (memLp_one_iff_integrable.mp (Lp.memLp v)).norm.congr (Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (barronWeight_nonneg (-s) ω),
    ← mul_assoc, ← barronWeight_add, add_neg_cancel, barronWeight_zero, one_mul]

end WeightedL1API

/-- Linear isometry equivalence `WeightedL1 E s ≃ₗᵢ[ℂ] Lp ℂ 1 volume` given by multiplication by
the weight `barronWeight s`. -/
def weightedL1EquivL1 (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (s : ℝ) :
    WeightedL1 E s ≃ₗᵢ[ℂ] Lp ℂ 1 (volume : Measure E) where
  toFun u := (memLp_one_mul_barronWeight u).toLp _
  invFun v := (memLp_one_mul_barronWeight_neg (s := s) v).toLp _
  map_add' u₁ u₂ := by
    refine Lp.ext_iff.mpr ?_
    filter_upwards [(memLp_one_mul_barronWeight (u₁ + u₂)).coeFn_toLp,
      Lp.coeFn_add ((memLp_one_mul_barronWeight u₁).toLp _)
        ((memLp_one_mul_barronWeight u₂).toLp _),
      (memLp_one_mul_barronWeight u₁).coeFn_toLp,
      (memLp_one_mul_barronWeight u₂).coeFn_toLp,
      ae_barronMeasure_iff.mp (Lp.coeFn_add u₁ u₂)] with ω h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, mul_add]
  map_smul' c u := by
    refine Lp.ext_iff.mpr ?_
    filter_upwards [(memLp_one_mul_barronWeight (c • u)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_one_mul_barronWeight u).toLp _),
      (memLp_one_mul_barronWeight u).coeFn_toLp,
      ae_barronMeasure_iff.mp (Lp.coeFn_smul c u)] with ω h1 h2 h3 h4
    rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  left_inv u := by
    refine Lp.ext_iff.mpr (ae_barronMeasure_iff.mpr ?_)
    filter_upwards [ae_barronMeasure_iff.mp
        (memLp_one_mul_barronWeight_neg (s := s)
          ((memLp_one_mul_barronWeight u).toLp _)).coeFn_toLp,
      (memLp_one_mul_barronWeight u).coeFn_toLp] with ω h1 h2
    rw [h1, h2, ← mul_assoc, ← Complex.ofReal_mul, ← barronWeight_add, neg_add_cancel,
      barronWeight_zero, Complex.ofReal_one, one_mul]
  right_inv v := by
    refine Lp.ext_iff.mpr ?_
    filter_upwards [(memLp_one_mul_barronWeight
        ((memLp_one_mul_barronWeight_neg (s := s) v).toLp _)).coeFn_toLp,
      ae_barronMeasure_iff.mp (memLp_one_mul_barronWeight_neg (s := s) v).coeFn_toLp] with ω h1 h2
    rw [h1, h2, ← mul_assoc, ← Complex.ofReal_mul, ← barronWeight_add, add_neg_cancel,
      barronWeight_zero, Complex.ofReal_one, one_mul]
  norm_map' u := by
    change ‖(memLp_one_mul_barronWeight u).toLp _‖ = ‖u‖
    rw [Lp.norm_toLp, weightedL1_norm_eq_integral,
      eLpNorm_one_eq_lintegral_eNorm (memLp_one_mul_barronWeight u).aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall fun ω ↦ mul_nonneg (barronWeight_nonneg s ω) (norm_nonneg _))
        (memLp_one_barronMeasure_iff.mp (Lp.memLp u)).2.aestronglyMeasurable]
    congr 1
    refine lintegral_congr fun ω ↦ ?_
    rw [← ofReal_norm, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (barronWeight_nonneg s ω)]

/-- Canonical linear isometry equivalence `WeightedL1 E 0 ≃ₗᵢ[ℂ] Lp ℂ 1 volume`. -/
def weightedL1ZeroEquiv (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    WeightedL1 E 0 ≃ₗᵢ[ℂ] Lp ℂ 1 (volume : Measure E) :=
  weightedL1EquivL1 E 0

/-- Continuous linear embedding of Schwartz space `𝓢(E, ℂ)` into `WeightedL1 E s`. -/
def schwartzToWeightedL1 (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (s : ℝ) :
    𝓢(E, ℂ) →L[ℂ] WeightedL1 E s :=
  (weightedL1EquivL1 E s).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((SchwartzMap.toLpCLM ℂ (E := E) ℂ 1 (volume : Measure E)).comp
      (SchwartzMap.smulLeftCLM ℂ (fun ω : E ↦ (barronWeight s ω : ℂ))))

section WeightedL1API

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Pointwise a.e. characterization of `weightedL1EquivL1 E s u`. -/
theorem weightedL1EquivL1_coeFn_ae {s : ℝ} (u : WeightedL1 E s) :
    (weightedL1EquivL1 E s u : E → ℂ) =ᵐ[volume]
      fun ω ↦ (barronWeight s ω : ℂ) * (u : E → ℂ) ω :=
  (memLp_one_mul_barronWeight u).coeFn_toLp

/-- Pointwise a.e. characterization of `(weightedL1EquivL1 E s).symm v`. -/
theorem weightedL1EquivL1_symm_coeFn_ae {s : ℝ} (v : Lp ℂ 1 (volume : Measure E)) :
    ((weightedL1EquivL1 E s).symm v : E → ℂ) =ᵐ[volume]
      fun ω ↦ (barronWeight (-s) ω : ℂ) * (v : E → ℂ) ω :=
  ae_barronMeasure_iff.mp (memLp_one_mul_barronWeight_neg (s := s) v).coeFn_toLp

/-- Pointwise a.e. equality `(weightedL1ZeroEquiv E u : E → ℂ) =ᵐ[volume] u`. -/
theorem weightedL1ZeroEquiv_coeFn_ae (u : WeightedL1 E 0) :
    (weightedL1ZeroEquiv E u : E → ℂ) =ᵐ[volume] (u : E → ℂ) := by
  rw [weightedL1ZeroEquiv]
  filter_upwards [weightedL1EquivL1_coeFn_ae u] with ω hω
  simpa using hω

/-- Pointwise a.e. equality `((weightedL1ZeroEquiv E).symm v : E → ℂ) =ᵐ[volume] v`. -/
theorem weightedL1ZeroEquiv_symm_coeFn_ae (v : Lp ℂ 1 (volume : Measure E)) :
    ((weightedL1ZeroEquiv E).symm v : E → ℂ) =ᵐ[volume] (v : E → ℂ) := by
  rw [weightedL1ZeroEquiv]
  filter_upwards [weightedL1EquivL1_symm_coeFn_ae (s := 0) v] with ω hω
  simpa using hω

private theorem barronMeasure_mono {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) :
    barronMeasure E s₁ ≤ barronMeasure E s₂ := by
  rw [barronMeasure_def, barronMeasure_def]
  exact withDensity_mono (Eventually.of_forall fun ω ↦
    ENNReal.ofReal_le_ofReal (barronWeight_le_barronWeight h ω))

/-- Continuous contractive inclusion `WeightedL1 E s₂ →L[ℂ] WeightedL1 E s₁` for `s₁ ≤ s₂`. -/
def weightedL1Mono {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) :
    WeightedL1 E s₂ →L[ℂ] WeightedL1 E s₁ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ((Lp.memLp u).mono_measure (barronMeasure_mono h)).toLp (u : E → ℂ)
      map_add' := fun u₁ u₂ ↦ by
        refine Lp.ext_iff.mpr (ae_barronMeasure_iff.mpr ?_)
        filter_upwards
          [ae_barronMeasure_iff.mp
              ((Lp.memLp (u₁ + u₂)).mono_measure (barronMeasure_mono h)).coeFn_toLp,
           ae_barronMeasure_iff.mp (Lp.coeFn_add
             (((Lp.memLp u₁).mono_measure (barronMeasure_mono h)).toLp (u₁ : E → ℂ))
             (((Lp.memLp u₂).mono_measure (barronMeasure_mono h)).toLp (u₂ : E → ℂ))),
           ae_barronMeasure_iff.mp ((Lp.memLp u₁).mono_measure (barronMeasure_mono h)).coeFn_toLp,
           ae_barronMeasure_iff.mp ((Lp.memLp u₂).mono_measure (barronMeasure_mono h)).coeFn_toLp,
           ae_barronMeasure_iff.mp (Lp.coeFn_add u₁ u₂)] with ω h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply]
      map_smul' := fun c u ↦ by
        refine Lp.ext_iff.mpr (ae_barronMeasure_iff.mpr ?_)
        filter_upwards
          [ae_barronMeasure_iff.mp
              ((Lp.memLp (c • u)).mono_measure (barronMeasure_mono h)).coeFn_toLp,
           ae_barronMeasure_iff.mp (Lp.coeFn_smul c
             (((Lp.memLp u).mono_measure (barronMeasure_mono h)).toLp (u : E → ℂ))),
           ae_barronMeasure_iff.mp ((Lp.memLp u).mono_measure (barronMeasure_mono h)).coeFn_toLp,
           ae_barronMeasure_iff.mp (Lp.coeFn_smul c u)] with ω h1 h2 h3 h4
        rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply] }
    1 (fun u ↦ by
      change ‖((Lp.memLp u).mono_measure (barronMeasure_mono h)).toLp (u : E → ℂ)‖ ≤ 1 * ‖u‖
      rw [one_mul, Lp.norm_toLp, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.memLp u).eLpNorm_lt_top.ne
        (eLpNorm_mono_measure _ (barronMeasure_mono h)))

/-- `weightedL1Mono` acts as the identity almost everywhere. -/
theorem weightedL1Mono_coeFn_ae {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (u : WeightedL1 E s₂) :
    (weightedL1Mono h u : E → ℂ) =ᵐ[volume] (u : E → ℂ) :=
  ae_barronMeasure_iff.mp ((Lp.memLp u).mono_measure (barronMeasure_mono h)).coeFn_toLp

/-- `weightedL1Mono` is contractive: `‖weightedL1Mono h u‖ ≤ ‖u‖`. -/
theorem norm_weightedL1Mono_apply_le {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (u : WeightedL1 E s₂) :
    ‖weightedL1Mono h u‖ ≤ ‖u‖ := by
  rw [weightedL1_norm_eq_integral, weightedL1_norm_eq_integral]
  have hrew : ∫ ω : E, barronWeight s₁ ω * ‖(weightedL1Mono h u : E → ℂ) ω‖ =
      ∫ ω : E, barronWeight s₁ ω * ‖(u : E → ℂ) ω‖ := by
    refine integral_congr_ae ?_
    filter_upwards [weightedL1Mono_coeFn_ae h u] with ω hω
    rw [hω]
  rw [hrew]
  refine integral_mono
    ((memLp_one_barronMeasure_iff.mp (Lp.memLp (weightedL1Mono h u))).2.congr
      ((weightedL1Mono_coeFn_ae h u).mono fun ω hω ↦ by dsimp only; rw [hω]))
    (memLp_one_barronMeasure_iff.mp (Lp.memLp u)).2 fun ω ↦
      mul_le_mul_of_nonneg_right (barronWeight_le_barronWeight h ω) (norm_nonneg _)

/-- Pointwise a.e. equality `(schwartzToWeightedL1 E s f : E → ℂ) =ᵐ[volume] f`. -/
theorem schwartzToWeightedL1_coeFn_ae {s : ℝ} (f : 𝓢(E, ℂ)) :
    (schwartzToWeightedL1 E s f : E → ℂ) =ᵐ[volume] f := by
  let g : 𝓢(E, ℂ) := SchwartzMap.smulLeftCLM ℂ (fun ω : E ↦ (barronWeight s ω : ℂ)) f
  have hg : ∀ ω : E, g ω = (barronWeight s ω : ℂ) * f ω := fun ω ↦ by
    simpa [g, smul_eq_mul] using
      SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_barronWeight_complex (E := E) s) f ω
  filter_upwards [weightedL1EquivL1_symm_coeFn_ae (s := s) (g.toLp 1 volume),
    g.coeFn_toLp 1 volume] with ω h1 h2
  change ((weightedL1EquivL1 E s).symm (g.toLp 1 volume) : E → ℂ) ω = f ω
  rw [h1, h2, hg, ← mul_assoc, ← Complex.ofReal_mul, ← barronWeight_add, neg_add_cancel,
    barronWeight_zero, Complex.ofReal_one, one_mul]

/-- The `WeightedL1 E s` norm of a Schwartz function `f` equals
`∫ ω, (1 + ‖ω‖^2)^(s/2) * ‖f ω‖`. -/
theorem norm_schwartzToWeightedL1 {s : ℝ} (f : 𝓢(E, ℂ)) :
    ‖schwartzToWeightedL1 E s f‖ = ∫ ω : E, (1 + ‖ω‖ ^ 2) ^ (s / 2) * ‖f ω‖ := by
  rw [weightedL1_norm_eq_integral_raw]
  refine integral_congr_ae ?_
  filter_upwards [schwartzToWeightedL1_coeFn_ae f] with ω hω
  rw [hω]

/-- Schwartz functions are dense in `WeightedL1 E s` for every `s : ℝ`. -/
theorem denseRange_schwartzToWeightedL1 (s : ℝ) :
    DenseRange (schwartzToWeightedL1 E s) := by
  let e : 𝓢(E, ℂ) → 𝓢(E, ℂ) :=
    SchwartzMap.smulLeftCLM ℂ (fun ω : E ↦ (barronWeight (-s) ω : ℂ))
  have hcomp : (schwartzToWeightedL1 E s) ∘ e =
      (weightedL1EquivL1 E s).symm ∘
        (SchwartzMap.toLpCLM ℂ (E := E) ℂ 1 (volume : Measure E)) := by
    funext f
    refine Lp.ext_iff.mpr (ae_barronMeasure_iff.mpr ?_)
    filter_upwards [schwartzToWeightedL1_coeFn_ae (E := E) (e f),
      weightedL1EquivL1_symm_coeFn_ae (E := E) (s := s) (f.toLp 1 volume),
      f.coeFn_toLp 1 volume] with ω h1 h2 h3
    dsimp only [Function.comp_apply, SchwartzMap.toLpCLM_apply] at h1 ⊢
    rw [h1, h2, h3]
    simpa [e, smul_eq_mul] using
      SchwartzMap.smulLeftCLM_apply_apply
        (hasTemperateGrowth_barronWeight_complex (E := E) (-s)) f ω
  have hd1 : DenseRange (SchwartzMap.toLpCLM ℂ (E := E) ℂ (1 : ℝ≥0∞) (volume : Measure E)) :=
    SchwartzMap.denseRange_toLpCLM (E := E) (F := ℂ) (p := 1) ENNReal.one_ne_top
  have hd2 : DenseRange ((weightedL1EquivL1 E s).symm ∘
      (SchwartzMap.toLpCLM ℂ (E := E) ℂ 1 (volume : Measure E))) :=
    (weightedL1EquivL1 E s).symm.surjective.denseRange.comp hd1
      (weightedL1EquivL1 E s).symm.continuous
  rw [← hcomp] at hd2
  exact hd2.mono (range_comp_subset_range e (schwartzToWeightedL1 E s))

end WeightedL1API

/-! ### Spectral Barron Space $\mathcal{B}^s(E)$ (Eq. `(1.4)`) -/

section MemBarronSpaceSection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Predicate characterizing functions `u : E → ℂ` belonging to the spectral Barron space
$\mathcal{B}^s(E)$: `u` is the unitary inverse Fourier transform of an integrable function
`f ∈ WeightedL1 E s`. -/
def MemBarronSpace (s : ℝ) (u : E → ℂ) : Prop :=
  ∃ f : WeightedL1 E s, Integrable (f : E → ℂ) volume ∧
    ∀ x : E, u x = unitaryFourierInv (f : E → ℂ) x

/-- Unfolding lemma for `MemBarronSpace`. -/
theorem memBarronSpace_def (s : ℝ) (u : E → ℂ) :
    MemBarronSpace s u ↔
      ∃ f : WeightedL1 E s, Integrable (f : E → ℂ) volume ∧
        ∀ x : E, u x = unitaryFourierInv (f : E → ℂ) x := by
  rw [MemBarronSpace]

private theorem integrable_cexp_inner_mul {f : E → ℂ} (hf : Integrable f volume) (x : E) :
    Integrable (fun ω : E ↦ Complex.exp (Complex.I * (⟪ω, x⟫ : ℂ)) * f ω) volume := by
  refine hf.norm.mono' ?_ (Eventually.of_forall fun ω ↦ ?_)
  · exact (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_id.inner continuous_const)))).aestronglyMeasurable.mul hf.aestronglyMeasurable
  · rw [norm_mul, show Complex.I * (⟪ω, x⟫ : ℂ) = ((⟪ω, x⟫ : ℝ) : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Uniqueness of the Fourier representation in `MemBarronSpace`. -/
theorem memBarronSpace_unique {s : ℝ} {u : E → ℂ} {f₁ f₂ : WeightedL1 E s}
    (h₁ : Integrable (f₁ : E → ℂ) volume) (h₂ : Integrable (f₂ : E → ℂ) volume)
    (hu₁ : ∀ x : E, u x = unitaryFourierInv (f₁ : E → ℂ) x)
    (hu₂ : ∀ x : E, u x = unitaryFourierInv (f₂ : E → ℂ) x) :
    f₁ = f₂ := by
  have hsub_zero : ∀ x : E, unitaryFourierInv ((f₁ : E → ℂ) - (f₂ : E → ℂ)) x = 0 := by
    intro x
    rw [unitaryFourierInv_eq_integral]
    have hsplit : ∫ ω : E, Complex.exp (Complex.I * (⟪ω, x⟫ : ℂ)) *
          ((f₁ : E → ℂ) ω - (f₂ : E → ℂ) ω) =
        (∫ ω : E, Complex.exp (Complex.I * (⟪ω, x⟫ : ℂ)) * (f₁ : E → ℂ) ω) -
          (∫ ω : E, Complex.exp (Complex.I * (⟪ω, x⟫ : ℂ)) * (f₂ : E → ℂ) ω) := by
      rw [← integral_sub (integrable_cexp_inner_mul h₁ x) (integrable_cexp_inner_mul h₂ x)]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_); ring
    change (((2 * π) ^ (-((Module.finrank ℝ E : ℝ) / 2)) : ℝ) : ℂ) *
      (∫ ω : E, Complex.exp (Complex.I * (⟪ω, x⟫ : ℂ)) * ((f₁ : E → ℂ) ω - (f₂ : E → ℂ) ω)) = 0
    rw [hsplit, mul_sub, ← unitaryFourierInv_eq_integral, ← unitaryFourierInv_eq_integral,
      ← hu₁ x, ← hu₂ x, sub_self]
  have hae : ((f₁ : E → ℂ) - (f₂ : E → ℂ)) =ᵐ[volume] 0 :=
    ae_eq_zero_of_unitaryFourierInv_eq_zero (h₁.sub h₂) hsub_zero
  refine Lp.ext_iff.mpr (ae_barronMeasure_iff.mpr ?_)
  filter_upwards [hae] with ω hω
  exact sub_eq_zero.mp hω

end MemBarronSpaceSection

/-- The spectral Barron space $\mathcal{B}^s(E)$ for `s ≥ 0`: functions `u : E → ℂ`
represented as the unitary inverse Fourier transform of a unique `hat ∈ WeightedL1 E s`, equipped
with the norm `‖u‖ = ‖u.hat‖`. -/
structure BarronSpace (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (s : ℝ) (hs : 0 ≤ s) where
  /-- The underlying complex-valued function on `E`. -/
  toFun : E → ℂ
  /-- The Fourier transform $\widehat{u} \in B_s(E)$. -/
  hat : WeightedL1 E s
  /-- Pointwise Fourier representation `u x = unitaryFourierInv hat x`. -/
  eq_unitaryFourierInv : ∀ x : E, toFun x = unitaryFourierInv (hat : E → ℂ) x

section BarronSpaceAPI

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- `FunLike` instance viewing elements of `BarronSpace E s hs` as functions `E → ℂ`. -/
instance instFunLikeBarronSpace {s : ℝ} {hs : 0 ≤ s} :
    FunLike (BarronSpace E s hs) E ℂ where
  coe u := u.toFun
  coe_injective u v h := by
    cases u with | mk f₁ h₁ e₁ =>
    cases v with | mk f₂ h₂ e₂ =>
    dsimp only at h
    subst h
    have hhat : h₁ = h₂ := memBarronSpace_unique
      (weightedL1_integrable_of_nonneg hs h₁)
      (weightedL1_integrable_of_nonneg hs h₂) e₁ e₂
    subst hhat
    rfl

/-- Extensionality for `BarronSpace E s hs`: two elements agree iff they agree pointwise. -/
@[ext]
theorem BarronSpace.ext {s : ℝ} {hs : 0 ≤ s} {u v : BarronSpace E s hs}
    (h : ∀ x : E, u x = v x) : u = v :=
  DFunLike.ext u v h

/-- Equality of elements of `BarronSpace E s hs` is equivalent to equality of their Fourier
transforms in `WeightedL1 E s`. -/
theorem BarronSpace.ext_hat {s : ℝ} {hs : 0 ≤ s} {u v : BarronSpace E s hs}
    (h : u.hat = v.hat) : u = v := by
  ext x
  exact (u.eq_unitaryFourierInv x).trans ((congrArg (fun g : WeightedL1 E s ↦
    unitaryFourierInv (g : E → ℂ) x) h).trans (v.eq_unitaryFourierInv x).symm)

private theorem unitaryFourierInv_add_weightedL1 {s : ℝ} (hs : 0 ≤ s) (f g : WeightedL1 E s)
    (x : E) :
    unitaryFourierInv ((f + g : WeightedL1 E s) : E → ℂ) x =
      unitaryFourierInv (f : E → ℂ) x + unitaryFourierInv (g : E → ℂ) x := by
  have hae : ((f + g : WeightedL1 E s) : E → ℂ) =ᵐ[volume] (f : E → ℂ) + (g : E → ℂ) :=
    ae_barronMeasure_iff.mp (Lp.coeFn_add f g)
  rw [unitaryFourierInv_congr_ae hae, unitaryFourierInv_eq_integral,
    unitaryFourierInv_eq_integral, unitaryFourierInv_eq_integral, ← mul_add]
  congr 1
  rw [← integral_add (integrable_cexp_inner_mul (weightedL1_integrable_of_nonneg hs f) x)
    (integrable_cexp_inner_mul (weightedL1_integrable_of_nonneg hs g) x)]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  dsimp only [Pi.add_apply]; ring

private theorem unitaryFourierInv_smul_weightedL1 {s : ℝ} (c : ℂ) (f : WeightedL1 E s) (x : E) :
    unitaryFourierInv ((c • f : WeightedL1 E s) : E → ℂ) x =
      c * unitaryFourierInv (f : E → ℂ) x := by
  have hae : ((c • f : WeightedL1 E s) : E → ℂ) =ᵐ[volume] c • (f : E → ℂ) :=
    ae_barronMeasure_iff.mp (Lp.coeFn_smul c f)
  rw [unitaryFourierInv_congr_ae hae, unitaryFourierInv_eq_integral,
    unitaryFourierInv_eq_integral, ← mul_assoc, mul_comm c, mul_assoc]
  congr 1
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  dsimp only [Pi.smul_apply]; rw [smul_eq_mul]; ring

private theorem unitaryFourierInv_neg_weightedL1 {s : ℝ} (f : WeightedL1 E s) (x : E) :
    unitaryFourierInv ((-f : WeightedL1 E s) : E → ℂ) x =
      -unitaryFourierInv (f : E → ℂ) x := by
  have h1 : (-f : WeightedL1 E s) = (-1 : ℂ) • f := (neg_one_smul ℂ f).symm
  rw [h1, unitaryFourierInv_smul_weightedL1, neg_one_mul]

private theorem unitaryFourierInv_zero_weightedL1 {s : ℝ} (x : E) :
    unitaryFourierInv ((0 : WeightedL1 E s) : E → ℂ) x = 0 := by
  have hae : ((0 : WeightedL1 E s) : E → ℂ) =ᵐ[volume] 0 :=
    ae_barronMeasure_iff.mp (Lp.coeFn_zero ℂ 1 (barronMeasure E s))
  rw [unitaryFourierInv_congr_ae hae, unitaryFourierInv_eq_integral]
  simp

/-- Additive commutative group structure on `BarronSpace E s hs`. -/
instance instAddCommGroupBarronSpace {s : ℝ} {hs : 0 ≤ s} :
    AddCommGroup (BarronSpace E s hs) where
  zero := ⟨0, 0, fun x ↦ by exact (unitaryFourierInv_zero_weightedL1 (s := s) x).symm⟩
  add u v := ⟨u.toFun + v.toFun, u.hat + v.hat, fun x ↦ by
    rw [Pi.add_apply, u.eq_unitaryFourierInv, v.eq_unitaryFourierInv,
      unitaryFourierInv_add_weightedL1 hs]⟩
  neg u := ⟨-u.toFun, -u.hat, fun x ↦ by
    rw [Pi.neg_apply, u.eq_unitaryFourierInv, unitaryFourierInv_neg_weightedL1]⟩
  sub u v := ⟨u.toFun - v.toFun, u.hat - v.hat, fun x ↦ by
    rw [Pi.sub_apply, sub_eq_add_neg, sub_eq_add_neg, u.eq_unitaryFourierInv,
      v.eq_unitaryFourierInv, unitaryFourierInv_add_weightedL1 hs,
      unitaryFourierInv_neg_weightedL1]⟩
  nsmul n u := ⟨(n : ℂ) • u.toFun, n • u.hat, fun x ↦ by
    rw [Pi.smul_apply, smul_eq_mul, u.eq_unitaryFourierInv,
      ← Nat.cast_smul_eq_nsmul ℂ n u.hat, unitaryFourierInv_smul_weightedL1]⟩
  zsmul n u := ⟨(n : ℂ) • u.toFun, n • u.hat, fun x ↦ by
    rw [Pi.smul_apply, smul_eq_mul, u.eq_unitaryFourierInv,
      ← Int.cast_smul_eq_zsmul ℂ n u.hat, unitaryFourierInv_smul_weightedL1]⟩
  nsmul_zero u := BarronSpace.ext_hat (zero_nsmul u.hat)
  nsmul_succ n u := BarronSpace.ext_hat (succ_nsmul u.hat n)
  zsmul_zero' u := BarronSpace.ext_hat (zero_zsmul u.hat)
  zsmul_succ' n u := BarronSpace.ext_hat (by
    change ((n.succ : ℤ) • u.hat : WeightedL1 E s) = (n : ℤ) • u.hat + u.hat
    rw [Nat.cast_succ, add_zsmul, one_zsmul])
  zsmul_neg' n u := BarronSpace.ext_hat (by
    change (Int.negSucc n • u.hat : WeightedL1 E s) = -(((n.succ : ℤ) • u.hat : WeightedL1 E s))
    rw [negSucc_zsmul, Nat.cast_succ, ← natCast_zsmul, Nat.cast_succ])
  add_assoc u v w := BarronSpace.ext_hat (add_assoc u.hat v.hat w.hat)
  zero_add u := BarronSpace.ext_hat (zero_add u.hat)
  add_zero u := BarronSpace.ext_hat (add_zero u.hat)
  add_comm u v := BarronSpace.ext_hat (add_comm u.hat v.hat)
  neg_add_cancel u := BarronSpace.ext_hat (neg_add_cancel u.hat)
  sub_eq_add_neg u v := BarronSpace.ext_hat (sub_eq_add_neg u.hat v.hat)

/-- `hat` of `0` in `BarronSpace E s hs`. -/
@[simp]
theorem BarronSpace.hat_zero {s : ℝ} {hs : 0 ≤ s} : (0 : BarronSpace E s hs).hat = 0 := rfl

/-- `hat` of `u + v` in `BarronSpace E s hs`. -/
@[simp]
theorem BarronSpace.hat_add {s : ℝ} {hs : 0 ≤ s} (u v : BarronSpace E s hs) :
    (u + v).hat = u.hat + v.hat := rfl

/-- `hat` of `-u` in `BarronSpace E s hs`. -/
@[simp]
theorem BarronSpace.hat_neg {s : ℝ} {hs : 0 ≤ s} (u : BarronSpace E s hs) :
    (-u).hat = -u.hat := rfl

/-- `hat` of `u - v` in `BarronSpace E s hs`. -/
@[simp]
theorem BarronSpace.hat_sub {s : ℝ} {hs : 0 ≤ s} (u v : BarronSpace E s hs) :
    (u - v).hat = u.hat - v.hat := rfl

/-- Complex vector space structure on `BarronSpace E s hs`. -/
instance instModuleBarronSpace {s : ℝ} {hs : 0 ≤ s} :
    Module ℂ (BarronSpace E s hs) where
  smul c u := ⟨c • u.toFun, c • u.hat, fun x ↦ by
    rw [Pi.smul_apply, smul_eq_mul, u.eq_unitaryFourierInv, unitaryFourierInv_smul_weightedL1]⟩
  one_smul u := BarronSpace.ext_hat (one_smul ℂ u.hat)
  mul_smul c₁ c₂ u := BarronSpace.ext_hat (mul_smul c₁ c₂ u.hat)
  smul_zero c := BarronSpace.ext_hat (smul_zero c)
  smul_add c u v := BarronSpace.ext_hat (smul_add c u.hat v.hat)
  add_smul c₁ c₂ u := BarronSpace.ext_hat (add_smul c₁ c₂ u.hat)
  zero_smul u := BarronSpace.ext_hat (zero_smul ℂ u.hat)

/-- `hat` of `c • u` in `BarronSpace E s hs`. -/
@[simp]
theorem BarronSpace.hat_smul {s : ℝ} {hs : 0 ≤ s} (c : ℂ) (u : BarronSpace E s hs) :
    (c • u).hat = c • u.hat := rfl

/-- Pointwise evaluation of addition in `BarronSpace E s hs`. -/
@[simp]
theorem BarronSpace.add_apply {s : ℝ} {hs : 0 ≤ s} (u v : BarronSpace E s hs) (x : E) :
    (u + v) x = u x + v x := rfl

/-- Pointwise evaluation of scalar multiplication in `BarronSpace E s hs`. -/
@[simp]
theorem BarronSpace.smul_apply {s : ℝ} {hs : 0 ≤ s} (c : ℂ) (u : BarronSpace E s hs) (x : E) :
    (c • u) x = c * u x := rfl

/-- Pointwise evaluation of `0` in `BarronSpace E s hs`. -/
@[simp]
theorem BarronSpace.zero_apply {s : ℝ} {hs : 0 ≤ s} (x : E) :
    (0 : BarronSpace E s hs) x = 0 := rfl

/-- Normed additive group structure on `BarronSpace E s hs` induced by `‖u‖ = ‖u.hat‖`. -/
instance instNormedAddCommGroupBarronSpace {s : ℝ} {hs : 0 ≤ s} :
    NormedAddCommGroup (BarronSpace E s hs) :=
  let f : BarronSpace E s hs →+ WeightedL1 E s :=
    { toFun := fun u ↦ u.hat
      map_zero' := BarronSpace.hat_zero
      map_add' := BarronSpace.hat_add }
  NormedAddCommGroup.induced (BarronSpace E s hs) (WeightedL1 E s) f
    (fun _ _ h ↦ BarronSpace.ext_hat h)

/-- Normed complex vector space structure on `BarronSpace E s hs`. -/
instance instNormedSpaceBarronSpace {s : ℝ} {hs : 0 ≤ s} :
    NormedSpace ℂ (BarronSpace E s hs) where
  norm_smul_le c u := by
    change ‖(c • u).hat‖ ≤ ‖c‖ * ‖u.hat‖
    rw [BarronSpace.hat_smul, norm_smul]

/-- The norm of `u : BarronSpace E s hs` equals `‖u.hat‖`. -/
@[simp]
theorem BarronSpace.norm_eq_hat {s : ℝ} {hs : 0 ≤ s} (u : BarronSpace E s hs) :
    ‖u‖ = ‖u.hat‖ := by
  change ‖u.hat‖ = ‖u.hat‖; rfl

end BarronSpaceAPI

/-- Linear isometry equivalence `BarronSpace E s hs ≃ₗᵢ[ℂ] WeightedL1 E s` sending `u` to its
Fourier transform `u.hat`. -/
def barronSpaceEquivWeightedL1 (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {s : ℝ} (hs : 0 ≤ s) :
    BarronSpace E s hs ≃ₗᵢ[ℂ] WeightedL1 E s where
  toFun u := u.hat
  invFun f := ⟨unitaryFourierInv (f : E → ℂ), f, fun _ ↦ rfl⟩
  map_add' := BarronSpace.hat_add
  map_smul' := BarronSpace.hat_smul
  left_inv _ := BarronSpace.ext_hat rfl
  right_inv _ := rfl
  norm_map' u := (BarronSpace.norm_eq_hat u).symm

/-- Continuous linear embedding of Schwartz space `𝓢(E, ℂ)` into `BarronSpace E s hs`. -/
def schwartzToBarronSpace (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {s : ℝ} (hs : 0 ≤ s) :
    𝓢(E, ℂ) →L[ℂ] BarronSpace E s hs :=
  (barronSpaceEquivWeightedL1 E hs).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((schwartzToWeightedL1 E s).comp (unitaryFourierSchwartzCLM E))

section BarronSpaceAPI

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Pointwise evaluation of `barronSpaceEquivWeightedL1`. -/
@[simp]
theorem barronSpaceEquivWeightedL1_apply {s : ℝ} (hs : 0 ≤ s) (u : BarronSpace E s hs) :
    barronSpaceEquivWeightedL1 E hs u = u.hat := by
  rw [barronSpaceEquivWeightedL1]
  exact (rfl : u.hat = u.hat)

/-- Pointwise evaluation of `(barronSpaceEquivWeightedL1 E hs).symm`. -/
@[simp]
theorem barronSpaceEquivWeightedL1_symm_apply {s : ℝ} (hs : 0 ≤ s) (f : WeightedL1 E s) (x : E) :
    (barronSpaceEquivWeightedL1 E hs).symm f x = unitaryFourierInv (f : E → ℂ) x := by
  rw [barronSpaceEquivWeightedL1]; rfl

/-- `BarronSpace E s hs` is a complete normed space (Banach space). -/
instance instCompleteSpaceBarronSpace {s : ℝ} {hs : 0 ≤ s} :
    CompleteSpace (BarronSpace E s hs) :=
  ((barronSpaceEquivWeightedL1 E hs).toIsometryEquiv.completeSpace_iff).mpr inferInstance

/-- For `0 ≤ s`, `MemBarronSpace s u` holds iff `u` is the coercion of some
`v : BarronSpace E s hs`. -/
theorem memBarronSpace_iff_exists {s : ℝ} (hs : 0 ≤ s) (u : E → ℂ) :
    MemBarronSpace s u ↔ ∃ v : BarronSpace E s hs, (v : E → ℂ) = u := by
  rw [memBarronSpace_def]
  constructor
  · rintro ⟨f, _, hu⟩; exact ⟨⟨u, f, hu⟩, rfl⟩
  · rintro ⟨v, rfl⟩; exact ⟨v.hat, weightedL1_integrable_of_nonneg hs v.hat, v.eq_unitaryFourierInv⟩

/-- Pointwise evaluation of `schwartzToBarronSpace E hs f` agrees with `f`. -/
@[simp]
theorem schwartzToBarronSpace_apply {s : ℝ} (hs : 0 ≤ s) (f : 𝓢(E, ℂ)) (x : E) :
    schwartzToBarronSpace E hs f x = f x := by
  change ((barronSpaceEquivWeightedL1 E hs).symm
    (schwartzToWeightedL1 E s (unitaryFourierSchwartzCLM E f))) x = f x
  rw [barronSpaceEquivWeightedL1_symm_apply]
  rw [unitaryFourierInv_congr_ae (schwartzToWeightedL1_coeFn_ae (unitaryFourierSchwartzCLM E f))]
  have h1 : (unitaryFourierSchwartzCLM E f : E → ℂ) = unitaryFourier f :=
    funext (unitaryFourierSchwartzCLM_apply f)
  rw [h1]
  exact congrFun (unitaryFourierInv_unitaryFourier f.continuous f.integrable
    (h1 ▸ (unitaryFourierSchwartzCLM E f).integrable)) x

/-- Schwartz functions are dense in `BarronSpace E s hs`. -/
theorem denseRange_schwartzToBarronSpace {s : ℝ} (hs : 0 ≤ s) :
    DenseRange (schwartzToBarronSpace E hs) := by
  have h1 : DenseRange (unitaryFourierSchwartzCLM E : 𝓢(E, ℂ) → 𝓢(E, ℂ)) := by
    refine Function.Surjective.denseRange fun g ↦
      ⟨unitaryFourierInvSchwartzCLM E g, unitaryFourierSchwartzCLM_unitaryFourierInvSchwartzCLM g⟩
  have h2 : DenseRange ((schwartzToWeightedL1 E s) ∘ (unitaryFourierSchwartzCLM E)) :=
    (denseRange_schwartzToWeightedL1 (E := E) s).comp h1 (schwartzToWeightedL1 E s).continuous
  exact (barronSpaceEquivWeightedL1 E hs).symm.surjective.denseRange.comp h2
    (barronSpaceEquivWeightedL1 E hs).symm.continuous

/-- Functions in `BarronSpace E s hs` are continuous. -/
theorem BarronSpace.continuous {s : ℝ} {hs : 0 ≤ s} (u : BarronSpace E s hs) :
    Continuous (u : E → ℂ) := by
  rw [show (u : E → ℂ) = unitaryFourierInv (u.hat : E → ℂ) from funext u.eq_unitaryFourierInv]
  exact continuous_unitaryFourierInv (weightedL1_integrable_of_nonneg hs u.hat)

/-- Functions in `BarronSpace E s hs` vanish at infinity (Riemann–Lebesgue). -/
theorem BarronSpace.tendsto_cocompact {s : ℝ} {hs : 0 ≤ s} (u : BarronSpace E s hs) :
    Tendsto (u : E → ℂ) (cocompact E) (𝓝 0) := by
  rw [show (u : E → ℂ) = unitaryFourierInv (u.hat : E → ℂ) from funext u.eq_unitaryFourierInv]
  exact tendsto_unitaryFourierInv_cocompact (u.hat : E → ℂ)

/-- Functions in `BarronSpace E s hs` are uniformly continuous. -/
theorem BarronSpace.uniformContinuous {s : ℝ} {hs : 0 ≤ s} (u : BarronSpace E s hs) :
    UniformContinuous (u : E → ℂ) := by
  let f₀ : ZeroAtInftyContinuousMap E ℂ := ⟨⟨u, u.continuous⟩, u.tendsto_cocompact⟩
  exact ZeroAtInftyContinuousMap.uniformContinuous f₀

private theorem integrable_pow_mul_norm_hat {s : ℝ} (u : WeightedL1 E s) {m : ℕ}
    (hm : (m : ℝ) ≤ s) :
    ∀ n : ℕ, (n : ℕ∞) ≤ m → Integrable (fun ω : E ↦ ‖ω‖ ^ n * ‖(u : E → ℂ) ω‖) volume := by
  intro n hn
  have hns : (n : ℝ) ≤ s := le_trans (Nat.cast_le.mpr (Nat.cast_le.mp hn)) hm
  obtain ⟨hmeas, hint⟩ := memLp_one_barronMeasure_iff.mp (Lp.memLp u)
  refine hint.mono' ((continuous_norm.pow n).aestronglyMeasurable.mul hmeas.norm)
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_right (norm_pow_le_barronWeight hns ω) (norm_nonneg _)

/-- If `m ≤ s`, every function in `BarronSpace E s hs` is `m`-times continuously
differentiable. -/
theorem BarronSpace.contDiff_of_le {s : ℝ} {hs : 0 ≤ s} (u : BarronSpace E s hs) {m : ℕ}
    (hm : (m : ℝ) ≤ s) :
    ContDiff ℝ m (u : E → ℂ) := by
  have hfourier : ContDiff ℝ (m : ℕ∞) (𝓕 (u.hat : E → ℂ)) :=
    Real.contDiff_fourier (integrable_pow_mul_norm_hat u.hat hm)
  have heq : (u : E → ℂ) =
      fun x : E ↦ (((2 * π) ^ (-((Module.finrank ℝ E : ℝ) / 2)) : ℝ) : ℂ) *
        𝓕 (u.hat : E → ℂ) ((-(2 * π)⁻¹ : ℝ) • x) := by
    funext x
    change u.toFun x = _
    rw [u.eq_unitaryFourierInv, unitaryFourierInv_eq_unitaryFourier_neg, unitaryFourier_def,
      smul_neg, neg_smul]
  rw [heq]
  exact contDiff_const.mul (hfourier.comp
    (((-(2 * π)⁻¹ : ℝ) • ContinuousLinearMap.id ℝ E).contDiff))

/-- If `m ≤ s` and `k ≤ m`, the `k`-th Fréchet derivative of `u : BarronSpace E s hs` vanishes
at infinity. -/
theorem BarronSpace.tendsto_iteratedFDeriv_cocompact {s : ℝ} {hs : 0 ≤ s} (u : BarronSpace E s hs)
    {m k : ℕ} (hm : (m : ℝ) ≤ s) (hk : k ≤ m) :
    Tendsto (iteratedFDeriv ℝ k (u : E → ℂ)) (cocompact E) (𝓝 0) := by
  have hmom := integrable_pow_mul_norm_hat u.hat hm
  have hfourier : ContDiff ℝ (m : ℕ∞) (𝓕 (u.hat : E → ℂ)) := Real.contDiff_fourier hmom
  let c : ℂ := (((2 * π) ^ (-((Module.finrank ℝ E : ℝ) / 2)) : ℝ) : ℂ)
  let L : E →L[ℝ] E := (-(2 * π)⁻¹ : ℝ) • ContinuousLinearMap.id ℝ E
  have heq : (u : E → ℂ) = c • (𝓕 (u.hat : E → ℂ) ∘ L) := by
    funext x
    change u.toFun x = c * 𝓕 (u.hat : E → ℂ) (L x)
    rw [u.eq_unitaryFourierInv, unitaryFourierInv_eq_unitaryFourier_neg, unitaryFourier_def]
    simp [L, c, smul_neg]
  have hderiv : ∀ x : E, iteratedFDeriv ℝ k (u : E → ℂ) x =
      c • ((iteratedFDeriv ℝ k (𝓕 (u.hat : E → ℂ)) (L x)).compContinuousLinearMap fun _ ↦ L) := by
    intro x
    have hk_le : ((k : ℕ) : WithTop ℕ∞) ≤ (m : ℕ∞) := by exact_mod_cast hk
    rw [heq, iteratedFDeriv_const_smul_apply ((hfourier.comp L.contDiff).contDiffAt.of_le hk_le),
      ContinuousLinearMap.iteratedFDeriv_comp_right L hfourier x hk_le]
  have hrl : Tendsto (iteratedFDeriv ℝ k (𝓕 (u.hat : E → ℂ))) (cocompact E) (𝓝 0) := by
    rw [Real.iteratedFDeriv_fourier hmom
      (aestronglyMeasurable_barronMeasure_iff.mp (Lp.memLp u.hat).aestronglyMeasurable)
      (Nat.cast_le.mpr hk)]
    exact tendsto_integral_exp_inner_smul_cocompact _
  have hL_ne : (-(2 * π)⁻¹ : ℝ) ≠ 0 := neg_ne_zero.mpr (inv_ne_zero two_pi_pos.ne')
  have hL_tend : Tendsto L (cocompact E) (cocompact E) :=
    (Homeomorph.smulOfNeZero (α := E) (-(2 * π)⁻¹ : ℝ) hL_ne).isClosedEmbedding.tendsto_cocompact
  let postCLM :
      ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E) ℂ →L[ℝ]
        ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E) ℂ :=
    ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin k ↦ L)
  have hpost : Tendsto (fun x : E ↦
      c • (postCLM (iteratedFDeriv ℝ k (𝓕 (u.hat : E → ℂ)) (L x)))) (cocompact E) (𝓝 0) := by
    have h1 := (postCLM.continuous.tendsto 0).comp (hrl.comp hL_tend)
    rw [map_zero] at h1
    have h2 := (continuous_const_smul c).continuousAt.tendsto.comp h1
    simpa only [Function.comp_def, smul_zero] using h2
  exact hpost.congr fun x ↦ (hderiv x).symm

end BarronSpaceAPI

end Papers.arxiv_2502_17950
