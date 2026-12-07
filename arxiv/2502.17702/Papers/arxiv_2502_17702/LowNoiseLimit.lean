module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavlos Kazakopoulos, Aris L. Moustakas,
   "Spectral Efficiency Expression for the Non-Linear Schrödinger Channel in the Low Noise Limit
   Using Scattering Data", arXiv:2502.17702 (v1), https://arxiv.org/abs/2502.17702, DOI:
   https://doi.org/10.1103/f58x-rkmh. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Differential
public import PaperLib.InformationTheory.Entropy.MultivariateGaussian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Gaussian.Basic

import Papers.arxiv_2502_17702.PermutationChannel
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Instances.Matrix

/-!
# Concrete Low-Noise Ordered-Entropy Convergence (Eq. (43))

Unconditional low-noise squeeze theorems discharging `(hOrdY ε - hU) / M → 0` as `ε → 0⁺`
from concrete additive Gaussian noise channels, complementing `lowNoise_mutualInfo_squeeze` in
`Papers.arxiv_2502_17702.PermutationChannel` (`arXiv:2502.17702v1`, Eq. (43) & Appendix B).

## Main declarations

* `tendsto_diffEntropy_conv_gaussianReal_sq`, `lowNoise_mutualInfo_squeeze_of_hasLocationScore`:
  right-continuity of Gaussian-smoothed differential entropy at `ε → 0⁺` and unconditional
  low-noise squeeze for 1D `HasLocationScore` inputs.
* `tendsto_multivariateGaussian_add_smul_bits`, `lowNoise_mutualInfo_squeeze_multivariateGaussian`:
  continuity of base-2 differential entropy and unconditional low-noise squeeze for
  `M`-complex-DOF multivariate Gaussian channels under vanishing noise covariance `ε² • Σ_N`.
-/

public section

namespace Papers.arxiv_2502_17702

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped Topology

/-- Right-continuity of Gaussian-smoothed base-2 differential entropy at `ε → 0⁺` for any
square-integrable probability measure on `ℝ` with finite Fisher location score. -/
theorem tendsto_diffEntropy_conv_gaussianReal_sq {P : Measure ℝ} {ρ : Lp ℝ 2 P}
    (hρ : HasLocationScore P ρ) (h2 : MemLp id 2 P) :
    Tendsto (fun ε : ℝ ↦
        (diffEntropy (P ∗ gaussianReal 0 (ε ^ 2).toNNReal)).toReal / Real.log 2)
      (𝓝[>] 0) (𝓝 ((diffEntropy P).toReal / Real.log 2)) := by
  have hsq : Tendsto (fun ε : ℝ ↦ ε ^ 2) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2
      ⟨((continuous_pow 2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans_eq (by simp),
        eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ sq_pos_of_pos hε⟩
  exact ((hρ.tendsto_toReal_diffEntropy_conv_gaussianReal h2).comp hsq).div_const (Real.log 2)

/-- Unconditional low-noise squeeze (Eq. (43)) for a 1D `HasLocationScore` input
channel smoothed by `gaussianReal 0 (ε ^ 2).toNNReal`, discharging `hOrdY ε → hU`. -/
theorem lowNoise_mutualInfo_squeeze_of_hasLocationScore {P : Measure ℝ} {ρ : Lp ℝ 2 P}
    (hρ : HasLocationScore P ρ) (h2 : MemLp id 2 P) {M : ℝ} (hM : 0 < M)
    {I hOrdYX : ℝ → ℝ}
    (h_low : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (diffEntropy P).toReal / Real.log 2 - hOrdYX ε ≤ I ε)
    (h_high : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      I ε ≤ (diffEntropy (P ∗ gaussianReal 0 (ε ^ 2).toNNReal)).toReal / Real.log 2 -
        hOrdYX ε) :
    Tendsto (fun ε ↦ (I ε - ((diffEntropy P).toReal / Real.log 2 - hOrdYX ε)) / M)
      (𝓝[>] 0) (𝓝 0) := by
  have hlim := tendsto_diffEntropy_conv_gaussianReal_sq hρ h2
  have hlim' : Tendsto (fun ε : ℝ ↦
      ((diffEntropy (P ∗ gaussianReal 0 (ε ^ 2).toNNReal)).toReal / Real.log 2 -
        (diffEntropy P).toReal / Real.log 2) / M) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hlim.sub_const ((diffEntropy P).toReal / Real.log 2)).div_const M
  exact lowNoise_mutualInfo_squeeze hM h_low h_high hlim'

/-- Continuity at `ε → 0⁺` of the base-2 differential entropy of a multivariate Gaussian under
vanishing additive noise covariance `(ε ^ 2) • SN`. -/
theorem tendsto_multivariateGaussian_add_smul_bits {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ (ι ⊕ ι)) {SX SN : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ}
    (hSX : SX.PosDef) (hSN : SN.PosSemidef) :
    Tendsto (fun ε : ℝ ↦
        (multivariateDiffEntropy
          (multivariateGaussian m (SX + (ε ^ 2) • SN))).toReal / Real.log 2)
      (𝓝[>] 0)
      (𝓝 ((multivariateDiffEntropy (multivariateGaussian m SX)).toReal / Real.log 2)) := by
  have heq : ∀ ε : ℝ,
      (multivariateDiffEntropy (multivariateGaussian m (SX + (ε ^ 2) • SN))).toReal /
          Real.log 2 =
        ((Fintype.card (ι ⊕ ι) : ℝ) / 2 * Real.log (2 * Real.pi * Real.exp 1) +
          2⁻¹ * Real.log (SX + (ε ^ 2) • SN).det) / Real.log 2 := fun ε ↦ by
    rw [multivariateDiffEntropy_multivariateGaussian m
        (hSX.add_posSemidef (hSN.smul (sq_nonneg ε))), EReal.toReal_coe]
  have heq0 :
      (multivariateDiffEntropy (multivariateGaussian m SX)).toReal / Real.log 2 =
        ((Fintype.card (ι ⊕ ι) : ℝ) / 2 * Real.log (2 * Real.pi * Real.exp 1) +
          2⁻¹ * Real.log SX.det) / Real.log 2 := by
    rw [multivariateDiffEntropy_multivariateGaussian m hSX, EReal.toReal_coe]
  simp_rw [heq, heq0]
  have hmat : Continuous (fun ε : ℝ ↦ SX + (ε ^ 2) • SN) :=
    continuous_const.add (((continuous_pow 2).smul continuous_const))
  have hdet :
      Tendsto (fun ε : ℝ ↦ (SX + (ε ^ 2) • SN).det) (𝓝[>] 0) (𝓝 SX.det) := by
    have hc : Continuous (fun ε : ℝ ↦ (SX + (ε ^ 2) • SN).det) :=
      Continuous.matrix_det hmat
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hlog : Tendsto (fun ε : ℝ ↦ Real.log (SX + (ε ^ 2) • SN).det) (𝓝[>] 0)
      (𝓝 (Real.log SX.det)) :=
    (Real.continuousAt_log hSX.det_pos.ne').tendsto.comp hdet
  exact ((tendsto_const_nhds.add (hlog.const_mul (2⁻¹ : ℝ))).div_const (Real.log 2))

/-- Unconditional low-noise squeeze (Eq. (43)) for an `M`-complex-DOF Gaussian
output marginal with covariance `SX + (ε ^ 2) • SN`, discharging `(hOrdY ε - hU) / M → 0`
without assuming `h_lim`. -/
theorem lowNoise_mutualInfo_squeeze_multivariateGaussian {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] (m : EuclideanSpace ℝ (ι ⊕ ι))
    {SX SN : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ}
    (hSX : SX.PosDef) (hSN : SN.PosSemidef) {I hOrdYX : ℝ → ℝ}
    (h_low : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (multivariateDiffEntropy (multivariateGaussian m SX)).toReal / Real.log 2 -
        hOrdYX ε ≤ I ε)
    (h_high : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      I ε ≤ (multivariateDiffEntropy
        (multivariateGaussian m (SX + (ε ^ 2) • SN))).toReal / Real.log 2 - hOrdYX ε) :
    Tendsto (fun ε ↦ (I ε - ((multivariateDiffEntropy
        (multivariateGaussian m SX)).toReal / Real.log 2 - hOrdYX ε)) / (Fintype.card ι : ℝ))
      (𝓝[>] 0) (𝓝 0) := by
  have hM : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hlim := tendsto_multivariateGaussian_add_smul_bits m hSX hSN
  have hlim' : Tendsto (fun ε : ℝ ↦
      ((multivariateDiffEntropy (multivariateGaussian m (SX + (ε ^ 2) • SN))).toReal /
          Real.log 2 -
        (multivariateDiffEntropy (multivariateGaussian m SX)).toReal / Real.log 2) /
        (Fintype.card ι : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hlim.sub_const
      ((multivariateDiffEntropy (multivariateGaussian m SX)).toReal / Real.log 2)).div_const
      (Fintype.card ι : ℝ)
  exact lowNoise_mutualInfo_squeeze hM h_low h_high hlim'

end Papers.arxiv_2502_17702
