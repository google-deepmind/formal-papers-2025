module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifeng Xiong, Junsheng Mu, Shuangyang Li,
   Marco Lops, Jianhua Zhang, "Masked Modulation: High-Throughput Half-Duplex ISAC Transmission
   Waveform Design", arXiv:2502.08996 (v2), https://arxiv.org/abs/2502.08996. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.IsValidConstellation.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

/-!
# Masked Modulation (MASM): Core Definitions and Performance Metrics

This module formalizes the system model, constellation moment assumptions, range glint metrics,
sidelobe metrics, energy accumulation efficiency, communication throughput, and slow-time
piecewise-constant mask definitions of Xiong, Mu, Li, Lops, and Zhang (`arXiv:2502.08996v2`,
Sections II–VI), building on the general constellation and cyclic spectral foundations in
`PaperLib.Analysis.Complex.IsValidConstellation.Basic`.

## Main declarations

- **Transmission & reception masks (`sec:model`)**:
  `IsBinaryMask`, `dutyCycle`, `receptionMask`, `maskCrossCorr` (`a_k`), `maskTripleCorr`
  (`b_{lp}`), `periodicACF`, `sidelobeMatrix` (`R_{k,l}`), `unitaryDFT`, `dftFourthNormPow`.
- **Constellation assumptions & correlator output (`asu:unit_power`, `asu:rotsym`)**:
  `IsUnitPowerConstellation`, `IsRotationallySymmetricConstellation`, `IsValidConstellation`,
  `correlatorOutput` (`r_{k,l}`), `cyclicMainlobe` (`r_{k,k}`).
- **Mainlobe fluctuation & sidelobe metrics (`ssec:metric`)**:
  `rgi`, `argi`, `isl`, `aesl`, `pesl`, `energyAccumulationEfficiency`, `commThroughput`,
  `powerSpectralVariance`, `IsMainlobeFluctuationIdeal`, `IsPESLIdeal`.
- **Slow-time MASM (`sec:slow_time`)**:
  `slowTimeMask`, `slowTimeSidelobe`, `slowTimeBlindZone`.

## Source correspondence

- `main.tex` (`arXiv:2502.08996v2`):
  - Assumption `\label{asu:unit_power}` (`main.tex:122-127`): `IsUnitPowerConstellation`.
  - Assumption `\label{asu:rotsym}` (`main.tex:129-134`): `IsRotationallySymmetricConstellation`.
  - Equations `\eqref{mf_output}` (`main.tex:173`), `\eqref{dc}` (`main.tex:198`),
    `\eqref{mainlobe}` (`main.tex:214`), `\eqref{rgi_def}` (`main.tex:224`),
    `\eqref{argi_definition}` (`main.tex:228`), `\eqref{isl}` (`main.tex:255`),
    AESL (`main.tex:259`), PESL (`main.tex:263`), `\eta_S` (`main.tex:269`),
    throughput (`main.tex:308`), `\eqref{psv}` (`main.tex:362`),
    `\eqref{piecewise_constant}` (`main.tex:615`), `\eqref{blind_zone}` (`main.tex:665`),
    and slow-time sidelobe (`main.tex:680`).
-/

public section

namespace Papers.arxiv_2502_08996

open scoped BigOperators
open MeasureTheory ProbabilityTheory

section MasksAndCorrelation

/-- A periodic length-`N` transmission mask `m : ZMod N → ℝ` is binary if every entry lies in
`{0, 1}`. -/
abbrev IsBinaryMask {N : ℕ} (m : ZMod N → ℝ) : Prop :=
  Complex.IsBinaryUnitSeq m

lemma isBinaryMask_def {N : ℕ} (m : ZMod N → ℝ) :
    IsBinaryMask m = ∀ n : ZMod N, m n = 0 ∨ m n = 1 := by
  exact Complex.isBinaryUnitSeq_def m

lemma isBinaryMask_iff {N : ℕ} {m : ZMod N → ℝ} :
    IsBinaryMask m ↔ ∀ n : ZMod N, m n = 0 ∨ m n = 1 :=
  Complex.isBinaryUnitSeq_iff

/-- Duty cycle `ρ = (1 / N) ∑_{n = 0}^{N - 1} m_t(n)` of a transmission mask (`\eqref{dc}`). -/
noncomputable abbrev dutyCycle {N : ℕ} [NeZero N] (m : ZMod N → ℝ) : ℝ :=
  Complex.cyclicMean m

lemma dutyCycle_def {N : ℕ} [NeZero N] (m : ZMod N → ℝ) :
    dutyCycle m = (∑ n : ZMod N, m n) / (N : ℝ) :=
  Complex.cyclicMean_def m

/-- Half-duplex reception mask `m_r(n) = 1 - m_t(n)` (`main.tex:145`). -/
def receptionMask {N : ℕ} (m : ZMod N → ℝ) (n : ZMod N) : ℝ :=
  1 - m n

lemma receptionMask_def {N : ℕ} (m : ZMod N → ℝ) :
    receptionMask m = fun n ↦ 1 - m n := by rfl

@[simp]
lemma receptionMask_apply {N : ℕ} (m : ZMod N → ℝ) (n : ZMod N) :
    receptionMask m n = 1 - m n := by rfl

/-- Periodic autocorrelation `[r_x]_k = ∑_{n ∈ ZMod N} x(n) x(n - k)` of a real length-`N`
sequence (`main.tex:459`). -/
abbrev periodicACF {N : ℕ} [NeZero N] (x : ZMod N → ℝ) (k : ZMod N) : ℝ :=
  Complex.cyclicAutoCorr x k

lemma periodicACF_def {N : ℕ} [NeZero N] (x : ZMod N → ℝ) :
    periodicACF x = fun k ↦ ∑ n : ZMod N, x n * x (n - k) :=
  Complex.cyclicAutoCorr_def x

lemma periodicACF_apply {N : ℕ} [NeZero N] (x : ZMod N → ℝ) (k : ZMod N) :
    periodicACF x k = ∑ n : ZMod N, x n * x (n - k) :=
  Complex.cyclicAutoCorr_apply x k

/-- Mask cross-correlation sequence `a_k = ∑_{n ∈ ZMod N} (1 - m_t(n)) m_t(n - k)` between the
half-duplex reception mask and transmission mask (`\eqref{expected_mainlobe}`, `main.tex:417`). -/
def maskCrossCorr {N : ℕ} [NeZero N] (m : ZMod N → ℝ) (k : ZMod N) : ℝ :=
  ∑ n : ZMod N, (1 - m n) * m (n - k)

lemma maskCrossCorr_def {N : ℕ} [NeZero N] (m : ZMod N → ℝ) :
    maskCrossCorr m = fun k ↦ ∑ n : ZMod N, (1 - m n) * m (n - k) := by rfl

@[simp]
lemma maskCrossCorr_apply {N : ℕ} [NeZero N] (m : ZMod N → ℝ) (k : ZMod N) :
    maskCrossCorr m k = ∑ n : ZMod N, (1 - m n) * m (n - k) := by rfl

/-- Triple mask correlation `b_{l, p} = ∑_{n ∈ ZMod N} (1 - m_t(n)) m_t(n - l) m_t(n - (l - p))`
(`main.tex:632`). -/
def maskTripleCorr {N : ℕ} [NeZero N] (m : ZMod N → ℝ) (l p : ZMod N) : ℝ :=
  ∑ n : ZMod N, (1 - m n) * m (n - l) * m (n - (l - p))

lemma maskTripleCorr_def {N : ℕ} [NeZero N] (m : ZMod N → ℝ) :
    maskTripleCorr m = fun l p ↦ ∑ n : ZMod N, (1 - m n) * m (n - l) * m (n - (l - p)) := by rfl

@[simp]
lemma maskTripleCorr_apply {N : ℕ} [NeZero N] (m : ZMod N → ℝ) (l p : ZMod N) :
    maskTripleCorr m l p = ∑ n : ZMod N, (1 - m n) * m (n - l) * m (n - (l - p)) := by rfl

/-- Range response sidelobe matrix `R_{k, l} = ∑_{n ∈ ZMod N} (1 - m_t(n)) m_t(n - k) m_t(n - l)`
(`main.tex:499, 991`). -/
def sidelobeMatrix {N : ℕ} [NeZero N] (m : ZMod N → ℝ) (k l : ZMod N) : ℝ :=
  ∑ n : ZMod N, (1 - m n) * m (n - k) * m (n - l)

lemma sidelobeMatrix_def {N : ℕ} [NeZero N] (m : ZMod N → ℝ) :
    sidelobeMatrix m = fun k l ↦ ∑ n : ZMod N, (1 - m n) * m (n - k) * m (n - l) := by rfl

@[simp]
lemma sidelobeMatrix_apply {N : ℕ} [NeZero N] (m : ZMod N → ℝ) (k l : ZMod N) :
    sidelobeMatrix m k l = ∑ n : ZMod N, (1 - m n) * m (n - k) * m (n - l) := by rfl

/-- Unitary discrete Fourier transform `(F m)_k = N^{-1/2} (ZMod.dft m)_k` (`main.tex:283`). -/
noncomputable abbrev unitaryDFT {N : ℕ} [NeZero N] (m : ZMod N → ℝ) (k : ZMod N) : ℂ :=
  Complex.unitaryDFT m k

lemma unitaryDFT_def {N : ℕ} [NeZero N] (m : ZMod N → ℝ) :
    unitaryDFT m = fun k ↦
      ((Real.sqrt (N : ℝ) : ℂ)⁻¹) * ZMod.dft (fun j : ZMod N ↦ (m j : ℂ)) k :=
  Complex.unitaryDFT_def m

lemma unitaryDFT_apply {N : ℕ} [NeZero N] (m : ZMod N → ℝ) (k : ZMod N) :
    unitaryDFT m k =
      ((Real.sqrt (N : ℝ) : ℂ)⁻¹) * ZMod.dft (fun j : ZMod N ↦ (m j : ℂ)) k :=
  Complex.unitaryDFT_apply m k

/-- Fourth-power `ℓ_4`-norm `‖F m‖_4^4 = ∑_{k ∈ ZMod N} ‖(F m)_k‖ ^ 4` (`\eqref{opt_generic}`). -/
noncomputable abbrev dftFourthNormPow {N : ℕ} [NeZero N] (m : ZMod N → ℝ) : ℝ :=
  Complex.dftFourthNormPow m

lemma dftFourthNormPow_def {N : ℕ} [NeZero N] (m : ZMod N → ℝ) :
    dftFourthNormPow m = ∑ k : ZMod N, ‖unitaryDFT m k‖ ^ 4 :=
  Complex.dftFourthNormPow_def m

end MasksAndCorrelation

section ConstellationAndCorrelator

/-- **Assumption 1 (Unit Power, `asu:unit_power`)**: every constellation symbol `x_i` has unit
second moment `𝔼[‖x_i‖^2] = 1` (`\eqref{unit_power}`, `main.tex:122-127`). -/
abbrev IsUnitPowerConstellation {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (x : ι → Ω → ℂ) : Prop :=
  Complex.IsUnitPowerConstellation P x

lemma isUnitPowerConstellation_def {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (x : ι → Ω → ℂ) :
    IsUnitPowerConstellation P x = ∀ i : ι, ∫ ω, ‖x i ω‖ ^ 2 ∂P = 1 :=
  Complex.isUnitPowerConstellation_def P x

lemma isUnitPowerConstellation_iff {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {x : ι → Ω → ℂ} :
    IsUnitPowerConstellation P x ↔ ∀ i : ι, ∫ ω, ‖x i ω‖ ^ 2 ∂P = 1 :=
  Complex.isUnitPowerConstellation_iff

/-- **Assumption 2 (Rotational Symmetry, `asu:rotsym`)**: every constellation symbol `x_i` has
zero mean `𝔼[x_i] = 0` and zero pseudo-variance `𝔼[x_i^2] = 0` (`main.tex:129-134`). -/
abbrev IsRotationallySymmetricConstellation {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (x : ι → Ω → ℂ) : Prop :=
  Complex.IsRotationallySymmetricConstellation P x

lemma isRotationallySymmetricConstellation_def {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (x : ι → Ω → ℂ) :
    IsRotationallySymmetricConstellation P x =
      ((∀ i : ι, ∫ ω, x i ω ∂P = 0) ∧ (∀ i : ι, ∫ ω, (x i ω) ^ 2 ∂P = 0)) :=
  Complex.isRotationallySymmetricConstellation_def P x

lemma isRotationallySymmetricConstellation_iff {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {x : ι → Ω → ℂ} :
    IsRotationallySymmetricConstellation P x ↔
      (∀ i : ι, ∫ ω, x i ω ∂P = 0) ∧ (∀ i : ι, ∫ ω, (x i ω) ^ 2 ∂P = 0) :=
  Complex.isRotationallySymmetricConstellation_iff

/-- Combined i.i.d. constellation hypotheses with fourth moment `μ₄ = 𝔼[‖x_i‖^4]`. -/
abbrev IsValidConstellation {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (x : ι → Ω → ℂ) (μ₄ : ℝ) : Prop :=
  Complex.IsRotSymUnitConstellation P x μ₄

/-- Half-duplex matched-filter correlator output
`r_{k, l} = ∑_{n = 0}^{N - 1} (1 - m_t(n)) m_t(n - k) m_t(n - l) x_{n - k} x_{n - l}^*`
(`main.tex:173`, `\eqref{mf_output}`). -/
def correlatorOutput {N : ℕ} (m : ZMod N → ℝ) (x : ℤ → ℂ) (k l : ℕ) : ℂ :=
  ∑ n ∈ Finset.range N,
    (((1 - m (n : ZMod N)) * m ((n : ZMod N) - (k : ZMod N)) *
      m ((n : ZMod N) - (l : ZMod N)) : ℝ) : ℂ) *
      (x ((n : ℤ) - (k : ℤ)) * star (x ((n : ℤ) - (l : ℤ))))

lemma correlatorOutput_def {N : ℕ} (m : ZMod N → ℝ) (x : ℤ → ℂ) (k l : ℕ) :
    correlatorOutput m x k l =
      ∑ n ∈ Finset.range N,
        (((1 - m (n : ZMod N)) * m ((n : ZMod N) - (k : ZMod N)) *
          m ((n : ZMod N) - (l : ZMod N)) : ℝ) : ℂ) *
          (x ((n : ℤ) - (k : ℤ)) * star (x ((n : ℤ) - (l : ℤ)))) := by rfl

/-- Single-PRI cyclic mainlobe level
`r_{k, k} = ∑_{n ∈ ZMod N} (1 - m_t(n)) m_t(n - k) ‖x_{n - k}‖^2` (`\eqref{mainlobe}`,
`main.tex:828, 924`). -/
noncomputable def cyclicMainlobe {N : ℕ} [NeZero N] (m : ZMod N → ℝ) (x : ZMod N → ℂ)
    (k : ZMod N) : ℝ :=
  ∑ n : ZMod N, (1 - m n) * m (n - k) * ‖x (n - k)‖ ^ 2

lemma cyclicMainlobe_def {N : ℕ} [NeZero N] (m : ZMod N → ℝ) (x : ZMod N → ℂ) :
    cyclicMainlobe m x = fun k ↦ ∑ n : ZMod N, (1 - m n) * m (n - k) * ‖x (n - k)‖ ^ 2 := by rfl

@[simp]
lemma cyclicMainlobe_apply {N : ℕ} [NeZero N] (m : ZMod N → ℝ) (x : ZMod N → ℂ) (k : ZMod N) :
    cyclicMainlobe m x k = ∑ n : ZMod N, (1 - m n) * m (n - k) * ‖x (n - k)‖ ^ 2 := by rfl

end ConstellationAndCorrelator

section Metrics

/-- Range glint intensity (RGI) `g_k(r_m) = (r_k - (1 / (N - 1)) ∑_{l = 1}^{N - 1} r_l)^2`
at delay bin `k` (`\eqref{rgi_def}`, `main.tex:224`). -/
noncomputable def rgi (N : ℕ) (r : ℕ → ℝ) (k : ℕ) : ℝ :=
  (r k - (∑ l ∈ Finset.Ico 1 N, r l) / ((N : ℝ) - 1)) ^ 2

lemma rgi_def (N : ℕ) (r : ℕ → ℝ) (k : ℕ) :
    rgi N r k = (r k - (∑ l ∈ Finset.Ico 1 N, r l) / ((N : ℝ) - 1)) ^ 2 := by rfl

/-- Averaged range glint intensity (ARGI)
`ḡ(r_m) = (1 / (N - 1)) ∑_{k = 1}^{N - 1} r_k^2 - ((1 / (N - 1)) ∑_{l = 1}^{N - 1} r_l)^2`
(`\eqref{argi_definition}`, `main.tex:228`). -/
noncomputable def argi (N : ℕ) (r : ℕ → ℝ) : ℝ :=
  (∑ k ∈ Finset.Ico 1 N, (r k) ^ 2) / ((N : ℝ) - 1) -
    ((∑ l ∈ Finset.Ico 1 N, r l) / ((N : ℝ) - 1)) ^ 2

lemma argi_def (N : ℕ) (r : ℕ → ℝ) :
    argi N r = (∑ k ∈ Finset.Ico 1 N, (r k) ^ 2) / ((N : ℝ) - 1) -
      ((∑ l ∈ Finset.Ico 1 N, r l) / ((N : ℝ) - 1)) ^ 2 := by rfl

/-- Integrated sidelobe level `ISL_k = ∑_{l ≠ k} ‖r_{k, l}‖^2` (`\eqref{isl}`, `main.tex:255`). -/
noncomputable def isl (N : ℕ) (r : ℕ → ℕ → ℂ) (k : ℕ) : ℝ :=
  ∑ l ∈ (Finset.range N).erase k, ‖r k l‖ ^ 2

lemma isl_def (N : ℕ) (r : ℕ → ℕ → ℂ) (k : ℕ) :
    isl N r k = ∑ l ∈ (Finset.range N).erase k, ‖r k l‖ ^ 2 := by rfl

/-- Average expected sidelobe level (AESL) outside the `k = 0` or `l = 0` blind range
(`main.tex:259`). -/
noncomputable def aesl (N : ℕ) (esl : ℕ → ℕ → ℝ) : ℝ :=
  (∑ k ∈ Finset.Ico 1 N, ∑ l ∈ (Finset.Ico 1 N).erase k, esl k l) /
    (((N : ℝ) - 1) * ((N : ℝ) - 2))

lemma aesl_def (N : ℕ) (esl : ℕ → ℕ → ℝ) :
    aesl N esl = (∑ k ∈ Finset.Ico 1 N, ∑ l ∈ (Finset.Ico 1 N).erase k, esl k l) /
      (((N : ℝ) - 1) * ((N : ℝ) - 2)) := by rfl

/-- Peak expected sidelobe level (PESL) over `1 ≤ k, l ≤ N - 1`, `l ≠ k` (`main.tex:263`). -/
noncomputable def pesl (N : ℕ) (esl : ℕ → ℕ → ℝ) : ℝ :=
  sSup (((Finset.Ico 1 N).biUnion fun k ↦
    ((Finset.Ico 1 N).erase k).image fun l ↦ esl k l : Finset ℝ) : Set ℝ)

lemma pesl_def (N : ℕ) (esl : ℕ → ℕ → ℝ) :
    pesl N esl = sSup (((Finset.Ico 1 N).biUnion fun k ↦
      ((Finset.Ico 1 N).erase k).image fun l ↦ esl k l : Finset ℝ) : Set ℝ) := by rfl

/-- Energy accumulation efficiency `\eta_S = (1 / N^2) ∑_{k = 0}^{N - 1} \mathbb{E}\{r_{k, k}\}`
(`main.tex:269`). -/
noncomputable def energyAccumulationEfficiency (N : ℕ) (meanMainlobe : ℕ → ℝ) : ℝ :=
  (∑ k ∈ Finset.range N, meanMainlobe k) / ((N : ℝ) ^ 2)

lemma energyAccumulationEfficiency_def (N : ℕ) (meanMainlobe : ℕ → ℝ) :
    energyAccumulationEfficiency N meanMainlobe =
      (∑ k ∈ Finset.range N, meanMainlobe k) / ((N : ℝ) ^ 2) := by rfl

/-- Communication throughput `T = (1 / N) (∑_{n = 0}^{N - 1} m_t(n)) \log_2(|\mathcal{S}|)`
(`main.tex:308`). -/
noncomputable def commThroughput {N : ℕ} [NeZero N] (m : ZMod N → ℝ) (constellationSize : ℕ) : ℝ :=
  ((∑ n : ZMod N, m n) / (N : ℝ)) * Real.logb 2 (constellationSize : ℝ)

lemma commThroughput_def {N : ℕ} [NeZero N] (m : ZMod N → ℝ) (constellationSize : ℕ) :
    commThroughput m constellationSize =
      ((∑ n : ZMod N, m n) / (N : ℝ)) * Real.logb 2 (constellationSize : ℝ) := by rfl

/-- Power spectral variance `PSV(m_t) = (1 / N) ∑_{k ∈ ZMod N} (‖(F m_t)_k‖^2 - mean)^2`
(`\eqref{psv}`, `main.tex:362`). -/
noncomputable abbrev powerSpectralVariance {N : ℕ} [NeZero N] (m : ZMod N → ℝ) : ℝ :=
  Complex.powerSpectralVariance m

lemma powerSpectralVariance_def {N : ℕ} [NeZero N] (m : ZMod N → ℝ) :
    powerSpectralVariance m =
      (∑ k : ZMod N,
        (‖unitaryDFT m k‖ ^ 2 - (∑ j : ZMod N, ‖unitaryDFT m j‖ ^ 2) / (N : ℝ)) ^ 2) / (N : ℝ) :=
  Complex.powerSpectralVariance_def m

/-- A transmission mask `m : ZMod N → ℝ` is *mainlobe-fluctuation-ideal* if its mask
cross-correlation `a_k` is constant across all non-blind delay bins `1 ≤ k ≤ N - 1`
(`main.tex:411-415, 476`). -/
def IsMainlobeFluctuationIdeal {N : ℕ} [NeZero N] (m : ZMod N → ℝ) : Prop :=
  ∃ c : ℝ, ∀ k ∈ Finset.Ico 1 N, maskCrossCorr m (k : ZMod N) = c

lemma isMainlobeFluctuationIdeal_def {N : ℕ} [NeZero N] (m : ZMod N → ℝ) :
    IsMainlobeFluctuationIdeal m =
      ∃ c : ℝ, ∀ k ∈ Finset.Ico 1 N, maskCrossCorr m (k : ZMod N) = c := by rfl

/-- A binary transmission mask `m : ZMod N → ℝ` with duty cycle `ρ` is *PESL-ideal* if its peak
expected sidelobe level achieves the integer ceiling lower bound
`\lceil \rho(1-\rho)N^2(\rho N - 1) / ((N - 1)(N - 2)) \rceil` (`main.tex:554-567`). -/
def IsPESLIdeal {N : ℕ} [NeZero N] (m : ZMod N → ℝ) : Prop :=
  let ρ := dutyCycle m
  pesl N (fun k l ↦ sidelobeMatrix m (k : ZMod N) (l : ZMod N)) =
    (⌈(ρ * (1 - ρ) * (N : ℝ) ^ 2 * (ρ * (N : ℝ) - 1)) /
      (((N : ℝ) - 1) * ((N : ℝ) - 2))⌉ : ℤ)

lemma isPESLIdeal_def {N : ℕ} [NeZero N] (m : ZMod N → ℝ) :
    IsPESLIdeal m =
      (let ρ := dutyCycle m
      pesl N (fun k l ↦ sidelobeMatrix m (k : ZMod N) (l : ZMod N)) =
        (⌈(ρ * (1 - ρ) * (N : ℝ) ^ 2 * (ρ * (N : ℝ) - 1)) /
          (((N : ℝ) - 1) * ((N : ℝ) - 2))⌉ : ℤ)) := by rfl

end Metrics

section SlowTime

/-- Piecewise-constant slow-time transmission mask `m_t = \tilde{m}_t \otimes 1_T` of length
`N = L * T` (`\eqref{piecewise_constant}`, `main.tex:615`). -/
def slowTimeMask (L T : ℕ) (mTilde : ZMod L → ℝ) (n : ZMod (L * T)) : ℝ :=
  mTilde ((ZMod.val n / T : ℕ) : ZMod L)

lemma slowTimeMask_def (L T : ℕ) (mTilde : ZMod L → ℝ) :
    slowTimeMask L T mTilde = fun n ↦ mTilde ((ZMod.val n / T : ℕ) : ZMod L) := by rfl

@[simp]
lemma slowTimeMask_apply (L T : ℕ) (mTilde : ZMod L → ℝ)
    (n : ZMod (L * T)) :
    slowTimeMask L T mTilde n = mTilde ((ZMod.val n / T : ℕ) : ZMod L) := by rfl

/-- Slow-time sidelobe correlation
`\tilde{a}_{k, l} = ∑_{p ∈ ZMod L} (1 - \tilde{m}_t(p)) \tilde{m}_t(p - k) \tilde{m}_t(p - l)`
(`main.tex:680`). -/
def slowTimeSidelobe {L : ℕ} [NeZero L] (mTilde : ZMod L → ℝ) (k l : ZMod L) : ℝ :=
  ∑ p : ZMod L, (1 - mTilde p) * mTilde (p - k) * mTilde (p - l)

lemma slowTimeSidelobe_def {L : ℕ} [NeZero L] (mTilde : ZMod L → ℝ) :
    slowTimeSidelobe mTilde =
      fun k l ↦ ∑ p : ZMod L, (1 - mTilde p) * mTilde (p - k) * mTilde (p - l) := by rfl

@[simp]
lemma slowTimeSidelobe_apply {L : ℕ} [NeZero L] (mTilde : ZMod L → ℝ) (k l : ZMod L) :
    slowTimeSidelobe mTilde k l =
      ∑ p : ZMod L, (1 - mTilde p) * mTilde (p - k) * mTilde (p - l) := by rfl

/-- Blind range `B = {0, ..., T - 1} ∪ {(L - 1)T + 1, ..., LT - 1}` of slow-time MASM
(`\eqref{blind_zone}`, `main.tex:665`), whose complement in `{0, ..., LT - 1}` is
`Finset.Icc T ((L - 1) * T)`. -/
def slowTimeBlindZone (L T : ℕ) : Finset ℕ :=
  Finset.range T ∪ Finset.Ico ((L - 1) * T + 1) (L * T)

lemma slowTimeBlindZone_def (L T : ℕ) :
    slowTimeBlindZone L T = Finset.range T ∪ Finset.Ico ((L - 1) * T + 1) (L * T) := by rfl

end SlowTime

end Papers.arxiv_2502_08996
