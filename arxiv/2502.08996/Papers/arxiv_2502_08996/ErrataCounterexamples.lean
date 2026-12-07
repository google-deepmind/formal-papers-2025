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

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2502_08996.Defs
public import Papers.arxiv_2502_08996.Expectation
public import Papers.arxiv_2502_08996.RandomMasks
public import Papers.arxiv_2502_08996.RangeGlint
public import Papers.arxiv_2502_08996.SingerIdeal
public import Papers.arxiv_2502_08996.SlowTime

import Mathlib.Probability.Independence.InfinitePi

/-!
# Compiled Errata Counterexamples (`arXiv:2502.08996v2`)

This module provides self-contained Lean 4 counterexamples demonstrating the exact scope of the
three source equation inaccuracies in Xiong, Mu, Li, Lops, and Zhang (`arXiv:2502.08996v2`)
documented in `README.md#formalization-notes`.

## Main declarations

- `erratum_random_masks_odd_counterexample`: counterexample to `\eqref{eirgi_data2}`
  (`main.tex:445-449`) for odd `N = 3`, `ρ = 1/2`, QPSK (`μ₄ = 1`).
- `erratum_random_masks_n_two_counterexample`: counterexample to `\eqref{eirgi_data2}`
  (`main.tex:445-449`) for `N = 2`, `ρ = 1/4`, `μ₄ = 2`.
- `erratum_atmr_counterexample`: counterexample to `\eqref{atmr}` and `\eqref{asymptotic_atmr}`
  (`main.tex:599-605`) on the `PG(2, 2)` Singer difference-set mask (`N = 7`, `ρ = 3/7`) with QPSK.
- `erratum_slowTime_sidelobe_counterexample`: counterexample to `\eqref{st_esl}`
  (`coro:sidelobe2d_st`, `main.tex:680-692`) for `L = 3, T = 2` with `l₁ = l₂ = 1 > 0`.

## Source correspondence

- `main.tex` (`arXiv:2502.08996v2`):
  - Erratum 1 (`\eqref{eirgi_data2}`, `main.tex:445-449`):
    `erratum_random_masks_odd_counterexample`, `erratum_random_masks_n_two_counterexample`.
  - Erratum 2 (`\eqref{atmr}`, `\eqref{asymptotic_atmr}`, `main.tex:599-605`):
    `erratum_atmr_counterexample`.
  - Erratum 3 (`coro:sidelobe2d_st`, `\eqref{st_esl}`, `main.tex:680-692`):
    `erratum_slowTime_sidelobe_counterexample`.
-/

public section

namespace Papers.arxiv_2502_08996

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

section ErrataCounterexamples

private lemma isValidConstellation_qpsk_infinitePi {ι : Type*} :
    let μ₀ : Measure (Fin 4) := ((4 : ℝ≥0∞)⁻¹) • Measure.count
    IsValidConstellation (Measure.infinitePi fun _ : ι ↦ μ₀)
      (fun (i : ι) (ω : ι → Fin 4) ↦ qpskPoint (ω i)) 1 :=
  Complex.isRotSymUnitConstellation_qpsk_infinitePi

/-- **Erratum 1 Counterexample A (`\eqref{eirgi_data2}`, `main.tex:445-449`, odd `N = 3`)**:
For `N = 3`, `ρ = 1/2` i.i.d. Bernoulli masks and QPSK (`μ₄ = 1`), the true expected ARGI is `0`
(since every binary vector of length `3` has cyclic autocorrelation constant on `{1, 2}`),
whereas `\eqref{eirgi_data2}` evaluates to `3 / 32 ≠ 0`. -/
theorem erratum_random_masks_odd_counterexample :
    let μm : Measure ℝ :=
      ENNReal.ofReal (1 - 1 / 2) • Measure.dirac 0 + ENNReal.ofReal (1 / 2) • Measure.dirac 1
    let Pm : Measure (ZMod 3 → ℝ) := Measure.pi fun _ : ZMod 3 ↦ μm
    let μx : Measure (Fin 4) := ((4 : ℝ≥0∞)⁻¹) • Measure.count
    let Px : Measure (ZMod 3 → Fin 4) := Measure.pi fun _ : ZMod 3 ↦ μx
    let ρ : ℝ := 1 / 2
    let μ₄ : ℝ := 1
    (∫ ωm, (∫ ωx, argi 3 (fun k ↦ cyclicMainlobe (fun i ↦ ωm i)
      (fun z ↦ qpskPoint (ωx z)) (k : ZMod 3)) ∂Px) ∂Pm = 0) ∧
    (ρ ^ 2 * (1 - ρ) ^ 2 * 3 * (3 - 2) / (3 - 1) +
      (μ₄ - 1) * (ρ * (1 - ρ) * 3 ^ 2 / (3 - 1) ^ 2 * (ρ * 3 - 1)) = 3 / 32) ∧
    (0 : ℝ) ≠ 3 / 32 := by
  have hm := isBernoulliMaskFamily_pi (N := 3) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hValid :
      IsValidConstellation (Measure.pi fun _ : ZMod 3 ↦ (((4 : ℝ≥0∞)⁻¹) • Measure.count))
        (fun (i : ZMod 3) (ω : ZMod 3 → Fin 4) ↦ qpskPoint (ω i)) 1 :=
    isValidConstellation_qpsk
  have htrue :
      ∫ ωm, (∫ ωx, argi 3 (fun k ↦ cyclicMainlobe (fun i ↦ ωm i)
        (fun z ↦ qpskPoint (ωx z)) (k : ZMod 3))
        ∂(Measure.pi fun _ : ZMod 3 ↦ (((4 : ℝ≥0∞)⁻¹) • Measure.count)))
        ∂(Measure.pi fun _ : ZMod 3 ↦
          (ENNReal.ofReal (1 - 1 / 2) • Measure.dirac 0 +
            ENNReal.ofReal (1 / 2) • Measure.dirac 1)) = 0 := by
    rw [expected_argi_random_bernoulli_mask (by norm_num : 2 ≤ 3) hm hValid]
    have hnot : ¬ Even (3 : ℕ) := by decide
    simp only [hnot, ↓reduceIte]
    norm_num
  refine ⟨htrue, ?_, by norm_num⟩
  norm_num

/-- **Erratum 1 Counterexample B (`\eqref{eirgi_data2}`, `main.tex:445-449`, `N = 2, μ₄ = 2`)**:
For `N = 2`, `ρ = 1/4`, and `μ₄ = 2`, the true expected ARGI is `0` (as `N - 1 = 1` gives a single
non-zero delay bin `k = 1`, hence zero sample variance), whereas `\eqref{eirgi_data2}` produces
`-3 / 8 < 0`. -/
theorem erratum_random_masks_n_two_counterexample
    {Ωm Ωx : Type*} [MeasurableSpace Ωm] [MeasurableSpace Ωx]
    {Pm : Measure Ωm} {Px : Measure Ωx}
    {m : ZMod 2 → Ωm → ℝ} (hm : IsBernoulliMaskFamily Pm m (1 / 4))
    {x : ZMod 2 → Ωx → ℂ} (hValid : IsValidConstellation Px x 2) :
    let ρ : ℝ := 1 / 4
    let μ₄ : ℝ := 2
    (∫ ωm, (∫ ωx, argi 2 (fun k ↦ cyclicMainlobe (fun i ↦ m i ωm) (fun z ↦ x z ωx)
      (k : ZMod 2)) ∂Px) ∂Pm = 0) ∧
    (ρ ^ 2 * (1 - ρ) ^ 2 * 2 * (2 - 2) / (2 - 1) +
      (μ₄ - 1) * (ρ * (1 - ρ) * 2 ^ 2 / (2 - 1) ^ 2 * (ρ * 2 - 1)) = -3 / 8) ∧
    (0 : ℝ) ≠ -3 / 8 := by
  have htrue :
      ∫ ωm, (∫ ωx, argi 2 (fun k ↦ cyclicMainlobe (fun i ↦ m i ωm) (fun z ↦ x z ωx)
        (k : ZMod 2)) ∂Px) ∂Pm = 0 := by
    rw [expected_argi_random_bernoulli_mask (by norm_num : 2 ≤ 2) hm hValid]
    norm_num
  refine ⟨htrue, ?_, by norm_num⟩
  norm_num

/-- **Erratum 2 Counterexample (`\eqref{atmr}`, `\eqref{asymptotic_atmr}`, `main.tex:599-605`)**:
For the `PG(2, 2)` Singer difference-set mask (`N = 7, ρ = 3/7`) with QPSK symbols (`μ₄ = 1`),
the true mainlobe-to-AESL ratio at delay bin `k = 1` is `5`, whereas `\eqref{atmr}` yields
`180 / 49 ≠ 5`. Moreover, for `ρ = 1/2` and `μ₄ = 2`, the true ratio has large-`N` offset `5 / 2`,
whereas `\eqref{asymptotic_atmr}` gives `3`. -/
theorem erratum_atmr_counterexample :
    let m := singerMask ({0, 1, 3} : Finset (ZMod 7))
    let μx : Measure (Fin 4) := ((4 : ℝ≥0∞)⁻¹) • Measure.count
    let Px₁ : Measure (ZMod 7 → Fin 4) := Measure.pi fun _ : ZMod 7 ↦ μx
    let Px₂ : Measure (ℤ → Fin 4) := Measure.infinitePi fun _ : ℤ ↦ μx
    let ρ : ℝ := 3 / 7
    let μ₄ : ℝ := 1
    ((∫ ω, (cyclicMainlobe m (fun z ↦ qpskPoint (ω z)) (1 : ZMod 7)) ^ 2 ∂Px₁) /
      aesl 7 (fun i j ↦
        ∫ ω, ‖correlatorOutput m (fun z ↦ qpskPoint (ω z)) i j‖ ^ 2 ∂Px₂) = 5) ∧
    (ρ * (1 - ρ) * (7 - 1) * (7 - 2) / (ρ * 7 - 1) +
      (μ₄ - 1) * ((7 - 2) / (7 - 1)) = 180 / 49) ∧
    (5 : ℝ) ≠ 180 / 49 ∧
    (((2 : ℝ) + (1 / 2 : ℝ) ^ 2 - 2 * (1 / 2 : ℝ)) / (1 / 2 : ℝ) = 5 / 2) ∧
    ((5 / 2 : ℝ) ≠ 2 + 1) := by
  rcases singer_pg_two_two_ideal with ⟨hρ, _, hml, _⟩
  have hValid₁ :
      IsValidConstellation (Measure.pi fun _ : ZMod 7 ↦ (((4 : ℝ≥0∞)⁻¹) • Measure.count))
        (fun (i : ZMod 7) (ω : ZMod 7 → Fin 4) ↦ qpskPoint (ω i)) 1 :=
    isValidConstellation_qpsk
  have hValid₂ :
      IsValidConstellation (Measure.infinitePi fun _ : ℤ ↦ (((4 : ℝ≥0∞)⁻¹) • Measure.count))
        (fun (i : ℤ) (ω : ℤ → Fin 4) ↦ qpskPoint (ω i)) 1 :=
    isValidConstellation_qpsk_infinitePi
  have htrue :
      (∫ ω, (cyclicMainlobe (singerMask ({0, 1, 3} : Finset (ZMod 7)))
        (fun z ↦ qpskPoint (ω z)) (1 : ZMod 7)) ^ 2
        ∂(Measure.pi fun _ : ZMod 7 ↦ (((4 : ℝ≥0∞)⁻¹) • Measure.count))) /
      aesl 7 (fun i j ↦
        ∫ ω, ‖correlatorOutput (singerMask ({0, 1, 3} : Finset (ZMod 7)))
          (fun z ↦ qpskPoint (ω z)) i j‖ ^ 2
          ∂(Measure.infinitePi fun _ : ℤ ↦ (((4 : ℝ≥0∞)⁻¹) • Measure.count))) = 5 := by
    have h1 : (1 : ℕ) ∈ Finset.Ico 1 7 := by decide
    have hρ0 : 0 < dutyCycle (singerMask ({0, 1, 3} : Finset (ZMod 7))) := by rw [hρ]; norm_num
    have hρ1 : dutyCycle (singerMask ({0, 1, 3} : Finset (ZMod 7))) < 1 := by rw [hρ]; norm_num
    have hρN : dutyCycle (singerMask ({0, 1, 3} : Finset (ZMod 7))) * (7 : ℝ) ≠ 1 := by
      rw [hρ]; norm_num
    have hratio := halfDuplex_mainlobe_div_aesl_eq_of_ideal (by norm_num : 2 < 7)
      (isBinaryMask_singerMask _) hml hρ0 hρ1 hρN hValid₁ hValid₂ h1
    rw [show ((1 : ℕ) : ZMod 7) = 1 from Nat.cast_one] at hratio
    rw [hratio, hρ]
    norm_num
  dsimp only
  exact ⟨htrue, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma sum_zmod_three (f : ZMod 3 → ℝ) :
    (∑ p : ZMod 3, f p) = f 0 + f 1 + f 2 := by
  exact Fin.sum_univ_three fun p : Fin 3 ↦ f (p : ZMod 3)

/-- **Erratum 3 Counterexample (`coro:sidelobe2d_st`, `\eqref{st_esl}`, `main.tex:680-692`)**:
For `L = 3, T = 2`, slow-time mask `mTilde = (1, 0, 0)`, and `(k₁, l₁) = (0, 1)`,
`(k₂, l₂) = (1, 1)` (`l₁ > 0` and `l₂ > 0`), the true slow-time sidelobe is `0`, whereas
the three-term linear formula `\eqref{st_esl}` (which omits the bilinear cross-difference
`min l₁ l₂ * (a_{k₁+1,k₂+1} - a_{k₁+1,k₂} - a_{k₁,k₂+1} + a_{k₁,k₂}) = -1`) yields `1 ≠ 0`. -/
theorem erratum_slowTime_sidelobe_counterexample :
    let mTilde : ZMod 3 → ℝ := fun i ↦ if i = 0 then 1 else 0
    (sidelobeMatrix (slowTimeMask 3 2 mTilde)
      ((0 * 2 + 1 : ℕ) : ZMod (3 * 2)) ((1 * 2 + 1 : ℕ) : ZMod (3 * 2)) = 0) ∧
    ((2 : ℝ) * slowTimeSidelobe mTilde (0 : ZMod 3) (1 : ZMod 3) +
      (1 : ℝ) * (slowTimeSidelobe mTilde ((0 + 1 : ℕ) : ZMod 3) (1 : ZMod 3) -
        slowTimeSidelobe mTilde (0 : ZMod 3) (1 : ZMod 3)) +
      (1 : ℝ) * (slowTimeSidelobe mTilde (0 : ZMod 3) ((1 + 1 : ℕ) : ZMod 3) -
        slowTimeSidelobe mTilde (0 : ZMod 3) (1 : ZMod 3)) = 1) ∧
    (0 : ℝ) ≠ 1 := by
  let mTilde : ZMod 3 → ℝ := fun i ↦ if i = 0 then 1 else 0
  have h10 : (1 : ZMod 3) ≠ 0 := by decide
  have h20 : (2 : ZMod 3) ≠ 0 := by decide
  have htrue :
      sidelobeMatrix (slowTimeMask 3 2 mTilde)
        ((0 * 2 + 1 : ℕ) : ZMod (3 * 2)) ((1 * 2 + 1 : ℕ) : ZMod (3 * 2)) = 0 := by
    rw [slowTime_sidelobeMatrix_eq mTilde (by decide) (by decide) (by decide) (by decide)]
    simp only [slowTimeSidelobe_apply, sum_zmod_three, mTilde]
    norm_num [h10, h20]
  have hpaper :
      (2 : ℝ) * slowTimeSidelobe mTilde (0 : ZMod 3) (1 : ZMod 3) +
        (1 : ℝ) * (slowTimeSidelobe mTilde ((0 + 1 : ℕ) : ZMod 3) (1 : ZMod 3) -
          slowTimeSidelobe mTilde (0 : ZMod 3) (1 : ZMod 3)) +
        (1 : ℝ) * (slowTimeSidelobe mTilde (0 : ZMod 3) ((1 + 1 : ℕ) : ZMod 3) -
          slowTimeSidelobe mTilde (0 : ZMod 3) (1 : ZMod 3)) = 1 := by
    simp only [slowTimeSidelobe_apply, sum_zmod_three, mTilde]
    norm_num [h10, h20]
  exact ⟨htrue, hpaper, by norm_num⟩

end ErrataCounterexamples

end Papers.arxiv_2502_08996
