/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jongwook Kim, "Random Processes with
   Stationary Increments and Intrinsic Random Functions on the Real Line", arXiv:2501.15680,
   https://arxiv.org/abs/2501.15680, DOI: https://doi.org/10.1002/sta4.70128. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_15680.SpectralMeasure

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Orthogonal-Increment Spectral Representations of `I(d)` and `IRF(d)` Processes

This module develops the orthogonal-increment Yaglom spectral representations, companion stationary
processes, principal-value band truncations, Universal Kriging spectral MSE reductions, and
continuous-spectrum Gaussian witnesses on `ℝ` for Jongwook Kim, *Random Processes with Stationary
Increments and Intrinsic Random Functions on the Real Line* (`arXiv:2501.15680v2`,
`arXiv:2501.15680`), under standard Lean axioms:

1. **Orthogonal-increment Yaglom spectral representations (`HasYaglomSpectralRep`)**: real-linear
   isometric spectral representations `X(t) = Z(yaglomKernel d t) + ∑_{k=0}^d t^k X_k` in
   `Lp ℝ 2 P` over an admissible spectral measure `F` (`IsYaglomSpectralMeasure d F`),
   quadratic-mean continuity, spectral representation of `Δ_ι^d X(t)`, and spectral
   structure-function formulas (both general with top degree-`d` polynomial variance and under
   `X_d = 0`).
2. **Companion stationary process `Y*` and Universal Kriging spectral MSE**: for finite spectral
   measures `F`, the weakly stationary quadratic-mean continuous companion process
   `companionStationaryProcess Z` (`Y*(t) = Z(e^{i t ·})`), the stochastic Fubini identity
   `X(μ) = Y*(μ)` for allowable signed measures `μ ∈ Λ_d`, the spectral proof of `IsIRF P X d`, and
   the continuous and discrete Universal Kriging mean-squared prediction error identities.
3. **Principal-value spectral band truncation `S_{ε, T} = [-T, -ε] ∪ [ε, T]`**: finite band measure
   under arbitrary (possibly infinite) admissible Yaglom spectral measures `F`, the weakly
   stationary band-truncated companion process `bandCompanionProcess`, `L²(P)` convergence
   `Y*_{1/(n+1), n+1}(μ) → X(μ)` on `Λ_d`, and `IsIRF P X d` without assuming finiteness of `F`.
4. **Concrete continuous-spectrum Gaussian witness**: an explicit non-atomic continuous-spectrum
   Gaussian random-frequency model (`F = gaussianReal 0 1`) satisfying `HasYaglomSpectralRep`,
   `IsIRF P X d`, `IsRPSI P X d`, and `0 < structureFn P X d 0 1 1` at every order `d : ℕ`.

## Main declarations

* `Papers.arxiv_2501_15680.HasYaglomSpectralRep`: orthogonal-increment Yaglom spectral
  representation of order `d`.
* `Papers.arxiv_2501_15680.inner_spectralIsometry`: real inner-product identity for spectral
  isometries `Lp ℂ 2 F →ₗᵢ[ℝ] Lp ℝ 2 P`.
* `Papers.arxiv_2501_15680.HasYaglomSpectralRep.continuousInQM`,
  `Papers.arxiv_2501_15680.HasYaglomSpectralRep.processToL2_backDiff_eq`,
  `Papers.arxiv_2501_15680.HasYaglomSpectralRep.structureFn_eq`,
  `Papers.arxiv_2501_15680.HasYaglomSpectralRep.structureFn_eq_of_polyCoeff_top_zero`:
  quadratic-mean continuity and spectral formulas for `Δ_ι^d X(t)` and `D(h; ι₁, ι₂)`.
* `Papers.arxiv_2501_15680.companionStationaryProcess`,
  `Papers.arxiv_2501_15680.HasYaglomSpectralRep.processIntegral_eq_companionStationaryProcess`,
  `Papers.arxiv_2501_15680.HasYaglomSpectralRep.isIRF_of_companion`,
  `Papers.arxiv_2501_15680.HasYaglomSpectralRep.mse_processIntegral_eq_companion`,
  `Papers.arxiv_2501_15680.HasYaglomSpectralRep.mse_kriging_eq_companion`: companion stationary
  process `Y*`, `X(μ) = Y*(μ)` on `Λ_d`, spectral `IsIRF` proof, and Universal Kriging MSE.
* `Papers.arxiv_2501_15680.spectralBand`,
  `Papers.arxiv_2501_15680.bandCompanionProcess`,
  `Papers.arxiv_2501_15680.HasYaglomSpectralRep.tendsto_processIntegral_bandCompanionProcess`,
  `Papers.arxiv_2501_15680.HasYaglomSpectralRep.isIRF_of_bandTruncation`: principal-value band
  truncation `[-T, -ε] ∪ [ε, T]`, `L²(P)` band convergence on `Λ_d`, and general spectral `IsIRF`.
* `Papers.arxiv_2501_15680.exists_continuousSpectrum_hasYaglomSpectralRep`: concrete
  continuous-spectrum Gaussian witness of `HasYaglomSpectralRep` for every `d : ℕ`.

## Source correspondence

* `\eqref{eq:spectra_I(d)}`, `\eqref{eq:spectral_differenced}`, `\eqref{eq:spectral_structur_fn}`,
  and principal-value spectral integrals (Section 2.1, lines 146–165):
  `HasYaglomSpectralRep`, `HasYaglomSpectralRep.processToL2_backDiff_eq`,
  `HasYaglomSpectralRep.structureFn_eq`,
  `HasYaglomSpectralRep.structureFn_eq_of_polyCoeff_top_zero`, `spectralBand`,
  `bandCompanionProcess`, `HasYaglomSpectralRep.tendsto_processIntegral_bandCompanionProcess`.
* `\label{thm:irf_rpsi}` spectral reverse proof (`\Leftarrow`, Section 3, lines 434–455):
  `companionStationaryProcess`, `continuousInQM_companionStationaryProcess`,
  `isWeaklyStationary_companionStationaryProcess`,
  `HasYaglomSpectralRep.processIntegral_eq_companionStationaryProcess`,
  `HasYaglomSpectralRep.isIRF_of_companion`,
  `HasYaglomSpectralRep.isIRF_of_bandTruncation`.
* Universal Kriging spectral MSE derivation (Section 4.2, lines 566–574):
  `HasYaglomSpectralRep.mse_processIntegral_eq_companion`,
  `HasYaglomSpectralRep.mse_kriging_eq_companion`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_15680

open Filter MeasureTheory ProbabilityTheory
open scoped ComplexOrder ENNReal NNReal InnerProductSpace ProbabilityTheory Topology

/-! ### 0. Compact local helpers -/

private lemma norm_cexp_I_mul_real (a b : ℝ) :
    ‖Complex.exp (Complex.I * (a : ℂ) * (b : ℂ))‖ = 1 := by
  have heq : Complex.I * (a : ℂ) * (b : ℂ) = ((a * b : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [heq, Complex.norm_exp_ofReal_mul_I]

private lemma even_pow_nonneg (x : ℝ) (k : ℕ) : 0 ≤ x ^ (2 * k) := by
  rw [pow_mul]; positivity

private lemma integral_complex_ofReal {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : α → ℝ) :
    (∫ x, (f x : ℂ) ∂μ) = ((∫ x, f x ∂μ : ℝ) : ℂ) := by
  simpa [RCLike.ofReal_eq_complex_ofReal] using (integral_ofReal (𝕜 := ℂ) (μ := μ) (f := f))

private lemma tendsto_toLp_of_tendsto_eLpNorm {α ι E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {l : Filter ι} {f : ι → α → E} {g : α → E}
    (hf : ∀ i, MemLp (f i) 2 μ) (hg : MemLp g 2 μ)
    (he : Tendsto (fun i ↦ eLpNorm (f i - g) 2 μ) l (𝓝 0)) :
    Tendsto (fun i ↦ (hf i).toLp (f i)) l (𝓝 (hg.toLp g)) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hnorm_eq (i : ι) :
      dist ((hf i).toLp (f i)) (hg.toLp g) = (eLpNorm (f i - g) 2 μ).toReal := by
    rw [dist_eq_norm, Lp.norm_def]
    congr 1
    refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_sub ((hf i).toLp (f i)) (hg.toLp g),
      (hf i).coeFn_toLp, hg.coeFn_toLp] with x hsub hfi hgx
    rw [hsub, Pi.sub_apply, hfi, hgx, Pi.sub_apply]
  have hreal : Tendsto (fun i ↦ (eLpNorm (f i - g) 2 μ).toReal) l (𝓝 0) := by
    have h0 := (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ∞)).comp he
    simpa only [Function.comp_def, ENNReal.toReal_zero] using h0
  filter_upwards [Metric.tendsto_nhds.mp hreal δ hδ] with i hi
  rw [hnorm_eq i]
  simpa [Real.dist_eq, abs_of_nonneg ENNReal.toReal_nonneg] using hi

/-! ### 1. Orthogonal-increment spectral representations, companion processes, and band limits -/

section YaglomSpectralRep

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Orthogonal-increment Yaglom spectral representation of order `d` for `X : ℝ → Ω → ℝ` on
`(Ω, P)` with admissible spectral measure `F` and real-linear isometry
`Z : Lp ℂ 2 F →ₗᵢ[ℝ] Lp ℝ 2 P`: `X(t) = Z(yaglomKernel d t) + ∑_{k=0}^d t ^ k • polyCoeff k` in
`Lp ℝ 2 P`. -/
structure HasYaglomSpectralRep (P : Measure Ω) (X : ℝ → Ω → ℝ) (d : ℕ) (F : Measure ℝ)
    (Z : Lp ℂ 2 F →ₗᵢ[ℝ] Lp ℝ 2 P) (polyCoeff : Fin (d + 1) → Ω → ℝ) : Prop where
  /-- Admissibility of `F` at order `d`. -/
  spectralMeasure : IsYaglomSpectralMeasure d F
  /-- Every marginal `X t` belongs to `L²(P)`. -/
  memLp : ∀ t : ℝ, MemLp (X t) 2 P
  /-- Every polynomial coefficient `polyCoeff k` belongs to `L²(P)`. -/
  polyCoeff_memLp : ∀ k : Fin (d + 1), MemLp (polyCoeff k) 2 P
  /-- The stochastic spectral integral `Z` has mean zero on `Lp ℂ 2 F`. -/
  mean_Z : ∀ f : Lp ℂ 2 F, P[Z f] = 0
  /-- The polynomial coefficients are orthogonal to the range of `Z` in `L²(P)`. -/
  orthogonal_polyCoeff : ∀ (k : Fin (d + 1)) (f : Lp ℂ 2 F),
    ⟪Z f, (polyCoeff_memLp k).toLp (polyCoeff k)⟫_ℝ = 0
  /-- Spectral representation identity expressing `processToL2 P X t` as `Z (yaglomKernel d t)` plus
  a polynomial trend of degree at most `d` in `Lp ℝ 2 P`. -/
  repr : ∀ t : ℝ,
    processToL2 P X t =
      Z ((spectralMeasure.memLp_yaglomKernel t).toLp (yaglomKernel d t)) +
        ∑ k : Fin (d + 1), t ^ (k : ℕ) • (polyCoeff_memLp k).toLp (polyCoeff k)

/-- Real inner product identity for any real-linear isometry `Z : Lp ℂ 2 F →ₗᵢ[ℝ] Lp ℝ 2 P`:
`⟪Z f, Z g⟫_ℝ = (∫ ω, f ω * conj (g ω) ∂F).re`. -/
theorem inner_spectralIsometry {P : Measure Ω} {F : Measure ℝ}
    (Z : Lp ℂ 2 F →ₗᵢ[ℝ] Lp ℝ 2 P) (f g : Lp ℂ 2 F) :
    ⟪Z f, Z g⟫_ℝ = (∫ ω : ℝ, f ω * starRingEnd ℂ (g ω) ∂F).re := by
  have hpol : ⟪Z f, Z g⟫_ℝ = (‖Z (f + g)‖ ^ 2 - ‖Z f‖ ^ 2 - ‖Z g‖ ^ 2) / 2 := by
    rw [Z.map_add, norm_add_sq_real]; ring
  have hpolC : (⟪g, f⟫_ℂ).re = (‖f + g‖ ^ 2 - ‖f‖ ^ 2 - ‖g‖ ^ 2) / 2 := by
    have h := norm_add_sq (𝕜 := ℂ) g f
    rw [add_comm g f, RCLike.re_eq_complex_re] at h
    linarith
  rw [hpol, Z.norm_map, Z.norm_map, Z.norm_map, ← hpolC, L2.inner_def]
  congr 1

/-- Quadratic-mean continuity of any process admitting a Yaglom spectral representation. -/
theorem HasYaglomSpectralRep.continuousInQM {P : Measure Ω} {X : ℝ → Ω → ℝ} {d : ℕ}
    {F : Measure ℝ} {Z : Lp ℂ 2 F →ₗᵢ[ℝ] Lp ℝ 2 P} {polyCoeff : Fin (d + 1) → Ω → ℝ}
    (hrep : HasYaglomSpectralRep P X d F Z polyCoeff) :
    ContinuousInQM P X := by
  refine ⟨hrep.memLp, ?_⟩
  rw [funext hrep.repr]
  exact (Z.continuous.comp hrep.spectralMeasure.continuous_toLp_yaglomKernel).add
    (continuous_finsetSum _ fun k _ ↦ (continuous_pow (k : ℕ)).smul continuous_const)

private lemma coeFn_finsetSum_smul_toLp {ι : Type*} {F : Measure ℝ} (s : Finset ι)
    (a : ι → ℝ) (f : ι → ℝ → ℂ) (hf : ∀ i, MemLp (f i) 2 F) :
    ⇑(∑ i ∈ s, a i • (hf i).toLp (f i)) =ᵐ[F] fun ω : ℝ ↦ ∑ i ∈ s, a i • f i ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero ℂ 2 F] with ω hω
    simpa [Finset.sum_empty] using hω
  | insert i s his ih =>
    rw [Finset.sum_insert his]
    let ui : Lp ℂ 2 F := (hf i).toLp (f i)
    let us : Lp ℂ 2 F := ∑ x ∈ s, a x • (hf x).toLp (f x)
    filter_upwards [Lp.coeFn_add (a i • ui) us, Lp.coeFn_smul (a i) ui, (hf i).coeFn_toLp, ih]
      with ω h1 h2 h3 h4
    change (a i • ui + us) ω = _ at h1
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, Finset.sum_insert his]

/-- Spectral representation of the `d`-th backward difference `Δ_ι^d X(t)` in `Lp ℝ 2 P`. -/
theorem HasYaglomSpectralRep.processToL2_backDiff_eq {P : Measure Ω} {X : ℝ → Ω → ℝ} {d : ℕ}
    {F : Measure ℝ} {Z : Lp ℂ 2 F →ₗᵢ[ℝ] Lp ℝ 2 P} {polyCoeff : Fin (d + 1) → Ω → ℝ}
    (hrep : HasYaglomSpectralRep P X d F Z polyCoeff) (ι t : ℝ) :
    processToL2 P (backDiff d ι X) t =
      Z ((hrep.spectralMeasure.memLp_diffFactor t ι).toLp
          (fun ω : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ)) *
            (1 - Complex.exp (-Complex.I * (ι : ℂ) * (ω : ℂ))) ^ d)) +
        ((d.factorial : ℝ) * ι ^ d) •
          (hrep.polyCoeff_memLp ⟨d, Nat.lt_succ_self d⟩).toLp
            (polyCoeff ⟨d, Nat.lt_succ_self d⟩) := by
  rw [processToL2_backDiff hrep.memLp d ι t, funext hrep.repr, backDiff_add, backDiff_finsetSum]
  have hZ_bd :
      backDiff d ι (fun s ↦ Z ((hrep.spectralMeasure.memLp_yaglomKernel s).toLp
          (yaglomKernel d s))) t =
        Z ((hrep.spectralMeasure.memLp_diffFactor t ι).toLp
          (fun ω : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ)) *
            (1 - Complex.exp (-Complex.I * (ι : ℂ) * (ω : ℂ))) ^ d)) := by
    have hmap := (map_backDiff Z.toLinearMap d ι
      (fun s ↦ (hrep.spectralMeasure.memLp_yaglomKernel s).toLp (yaglomKernel d s)) t).symm
    change backDiff d ι (fun s ↦ Z ((hrep.spectralMeasure.memLp_yaglomKernel s).toLp
      (yaglomKernel d s))) t = Z _ at hmap
    rw [hmap]; congr 1
    rw [Lp.ext_iff, backDiff_apply]
    have hbd_ae :
        (fun ω : ℝ ↦ ∑ k ∈ Finset.range (d + 1),
            ((-1 : ℝ) ^ k * (d.choose k : ℝ)) • yaglomKernel d (t - (k : ℝ) * ι) ω) =ᵐ[F]
          fun ω : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ)) *
            (1 - Complex.exp (-Complex.I * (ι : ℂ) * (ω : ℂ))) ^ d :=
      Filter.Eventually.of_forall fun ω ↦ backDiff_yaglomKernel d ι ω t
    exact (coeFn_finsetSum_smul_toLp (Finset.range (d + 1))
      (fun k ↦ (-1 : ℝ) ^ k * (d.choose k : ℝ))
      (fun k ↦ yaglomKernel d (t - (k : ℝ) * ι))
      (fun k ↦ hrep.spectralMeasure.memLp_yaglomKernel (t - (k : ℝ) * ι))).trans
      (hbd_ae.trans (hrep.spectralMeasure.memLp_diffFactor t ι).coeFn_toLp.symm)
  have hpoly_bd :
      (∑ k : Fin (d + 1),
        backDiff d ι (fun s : ℝ ↦ s ^ (k : ℕ) • (hrep.polyCoeff_memLp k).toLp (polyCoeff k)) t) =
        ((d.factorial : ℝ) * ι ^ d) •
          (hrep.polyCoeff_memLp ⟨d, Nat.lt_succ_self d⟩).toLp
            (polyCoeff ⟨d, Nat.lt_succ_self d⟩) := by
    rw [Finset.sum_eq_single ⟨d, Nat.lt_succ_self d⟩]
    · let L : ℝ →ₗ[ℝ] Lp ℝ 2 P := (LinearMap.id (R := ℝ)).smulRight
        ((hrep.polyCoeff_memLp ⟨d, Nat.lt_succ_self d⟩).toLp (polyCoeff ⟨d, Nat.lt_succ_self d⟩))
      simpa [L, backDiff_pow_self] using (map_backDiff L d ι (fun s : ℝ ↦ s ^ d) t).symm
    · intro k _ hk
      have hk_lt : (k : ℕ) < d := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp k.isLt)
        (fun h ↦ hk (Fin.ext h))
      let L : ℝ →ₗ[ℝ] Lp ℝ 2 P :=
        (LinearMap.id (R := ℝ)).smulRight ((hrep.polyCoeff_memLp k).toLp (polyCoeff k))
      have hzero : backDiff d ι (fun s : ℝ ↦ s ^ (k : ℕ)) t = 0 := by
        have hpol : (fun s : ℝ ↦ s ^ (k : ℕ)) = (Polynomial.X ^ (k : ℕ) : Polynomial ℝ).eval := by
          ext s; simp
        rw [hpol]
        exact backDiff_poly_eq_zero_of_degree_lt
          (by rw [Polynomial.degree_X_pow]; exact WithBot.coe_lt_coe.mpr hk_lt) ι t
      simpa [L, hzero] using (map_backDiff L d ι (fun s : ℝ ↦ s ^ (k : ℕ)) t).symm
    · intro habs; exact absurd (Finset.mem_univ _) habs
  rw [hZ_bd, hpoly_bd]

/-- Spectral representation of the `d`-th order structure function `D(h; ι₁, ι₂)`. -/
theorem HasYaglomSpectralRep.structureFn_eq {P : Measure Ω} {X : ℝ → Ω → ℝ} {d : ℕ}
    {F : Measure ℝ} {Z : Lp ℂ 2 F →ₗᵢ[ℝ] Lp ℝ 2 P} {polyCoeff : Fin (d + 1) → Ω → ℝ}
    (hrep : HasYaglomSpectralRep P X d F Z polyCoeff) (h ι₁ ι₂ : ℝ) :
    structureFn P X d h ι₁ ι₂ =
      (∫ ω : ℝ,
        Complex.exp (Complex.I * (ω : ℂ) * (h : ℂ)) *
          (1 - Complex.exp (-Complex.I * (ω : ℂ) * (ι₁ : ℂ))) ^ d *
          (1 - Complex.exp (Complex.I * (ω : ℂ) * (ι₂ : ℂ))) ^ d ∂F).re +
        (d.factorial : ℝ) ^ 2 * (∫ ω₀, polyCoeff ⟨d, Nat.lt_succ_self d⟩ ω₀ ^ 2 ∂P) *
          ι₁ ^ d * ι₂ ^ d := by
  let k_d : Fin (d + 1) := ⟨d, Nat.lt_succ_self d⟩
  let f₁ : Lp ℂ 2 F := (hrep.spectralMeasure.memLp_diffFactor h ι₁).toLp _
  let f₂ : Lp ℂ 2 F := (hrep.spectralMeasure.memLp_diffFactor 0 ι₂).toLp _
  let Xd : Lp ℝ 2 P := (hrep.polyCoeff_memLp k_d).toLp (polyCoeff k_d)
  have hsf : structureFn P X d h ι₁ ι₂ =
      ⟪processToL2 P (backDiff d ι₁ X) h, processToL2 P (backDiff d ι₂ X) 0⟫_ℝ := by
    rw [structureFn_def, structureFnAt_def, zero_add,
      inner_processToL2_pair (memLp_backDiff hrep.memLp d ι₁ h) (memLp_backDiff hrep.memLp d ι₂ 0)]
  rw [hsf, hrep.processToL2_backDiff_eq ι₁ h, hrep.processToL2_backDiff_eq ι₂ 0]
  change ⟪Z f₁ + ((d.factorial : ℝ) * ι₁ ^ d) • Xd,
      Z f₂ + ((d.factorial : ℝ) * ι₂ ^ d) • Xd⟫_ℝ = _
  have horth₂ : ⟪Xd, Z f₂⟫_ℝ = 0 := by
    rw [real_inner_comm]; exact hrep.orthogonal_polyCoeff k_d f₂
  rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
    hrep.orthogonal_polyCoeff k_d f₁, horth₂]
  simp only [mul_zero, add_zero, zero_add]
  have hZ_inner :
      ⟪Z f₁, Z f₂⟫_ℝ =
        (∫ ω : ℝ,
          Complex.exp (Complex.I * (ω : ℂ) * (h : ℂ)) *
            (1 - Complex.exp (-Complex.I * (ω : ℂ) * (ι₁ : ℂ))) ^ d *
            (1 - Complex.exp (Complex.I * (ω : ℂ) * (ι₂ : ℂ))) ^ d ∂F).re := by
    rw [inner_spectralIsometry]; congr 1
    refine integral_congr_ae ?_
    filter_upwards [(hrep.spectralMeasure.memLp_diffFactor h ι₁).coeFn_toLp,
      (hrep.spectralMeasure.memLp_diffFactor 0 ι₂).coeFn_toLp] with ω h₁ h₂
    rw [h₁, h₂]
    have hconj_exp (a : ℝ) :
        starRingEnd ℂ (Complex.exp (-Complex.I * (a : ℂ) * (ω : ℂ))) =
          Complex.exp (Complex.I * (ω : ℂ) * (a : ℂ)) := by
      rw [← Complex.exp_conj]; congr 1
      simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]; ring
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul, map_pow,
      map_sub, map_one, hconj_exp]
    have hexp1 : Complex.I * (h : ℂ) * (ω : ℂ) = Complex.I * (ω : ℂ) * (h : ℂ) := by ring
    have hexp2 : -Complex.I * (ι₁ : ℂ) * (ω : ℂ) = -Complex.I * (ω : ℂ) * (ι₁ : ℂ) := by ring
    rw [hexp1, hexp2]
  have hXd_inner : ⟪Xd, Xd⟫_ℝ = ∫ ω₀, polyCoeff k_d ω₀ ^ 2 ∂P := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hrep.polyCoeff_memLp k_d).coeFn_toLp] with ω₀ hω₀
    rw [RCLike.inner_apply, conj_trivial, hω₀, sq]
  rw [hZ_inner, hXd_inner]; ring

/-- Pure spectral structure-function identity when the top polynomial coefficient
`polyCoeff ⟨d, _⟩` vanishes identically. -/
theorem HasYaglomSpectralRep.structureFn_eq_of_polyCoeff_top_zero {P : Measure Ω}
    {X : ℝ → Ω → ℝ} {d : ℕ} {F : Measure ℝ} {Z : Lp ℂ 2 F →ₗᵢ[ℝ] Lp ℝ 2 P}
    {polyCoeff : Fin (d + 1) → Ω → ℝ}
    (hrep : HasYaglomSpectralRep P X d F Z polyCoeff)
    (hXd : polyCoeff ⟨d, Nat.lt_succ_self d⟩ = 0) (h ι₁ ι₂ : ℝ) :
    structureFn P X d h ι₁ ι₂ =
      (∫ ω : ℝ,
        Complex.exp (Complex.I * (ω : ℂ) * (h : ℂ)) *
          (1 - Complex.exp (-Complex.I * (ω : ℂ) * (ι₁ : ℂ))) ^ d *
          (1 - Complex.exp (Complex.I * (ω : ℂ) * (ι₂ : ℂ))) ^ d ∂F).re := by
  rw [hrep.structureFn_eq h ι₁ ι₂, hXd]; simp

/-- Unified `L²(F)` membership of `1_S · exp(i t ·)` whenever `F S < ∞`. -/
theorem memLp_indicator_exp_of_lt_top {F : Measure ℝ} {S : Set ℝ}
    (hS : MeasurableSet S) (hFS : F S < ∞) (t : ℝ) :
    MemLp (S.indicator (fun ω : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ)))) 2 F := by
  have hfin : IsFiniteMeasure (F.restrict S) := ⟨by simpa using hFS⟩
  rw [memLp_indicator_iff_restrict hS.nullMeasurableSet]
  exact MemLp.of_bound (by fun_prop : Continuous _).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ω ↦ (norm_cexp_I_mul_real t ω).le)

private lemma memLp_exp_of_isFiniteMeasure {F : Measure ℝ} [IsFiniteMeasure F] (t : ℝ) :
    MemLp (fun ω : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ))) 2 F :=
  MemLp.of_bound (by fun_prop : Continuous _).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ω ↦ (norm_cexp_I_mul_real t ω).le)

private lemma continuous_toLp_indicator_exp_of_lt_top {F : Measure ℝ} {S : Set ℝ}
    (hS : MeasurableSet S) (hFS : F S < ∞) :
    Continuous (fun t : ℝ ↦
      (memLp_indicator_exp_of_lt_top hS hFS t).toLp
        (S.indicator (fun ω : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ))))) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  have hfin : IsFiniteMeasure (F.restrict S) := ⟨by simpa using hFS⟩
  let bound : ℝ → ℝ := S.indicator (fun _ ↦ (1 : ℝ))
  have hbound_L2 : MemLp bound 2 F := by
    rw [memLp_indicator_iff_restrict hS.nullMeasurableSet]; exact memLp_const 1
  have heLp : Tendsto (fun t : ℝ ↦ eLpNorm
      (S.indicator (fun ω : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ))) -
        S.indicator (fun ω : ℝ ↦ Complex.exp (Complex.I * (t₀ : ℂ) * (ω : ℂ)))) 2 F)
      (𝓝 t₀) (𝓝 0) := by
    refine _root_.TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
      (Filter.Eventually.of_forall fun t : ℝ ↦
        (by fun_prop : Continuous _).aestronglyMeasurable.indicator hS)
      hbound_L2 (C := 2)
      (Filter.Eventually.of_forall fun t : ℝ ↦ Filter.Eventually.of_forall fun ω ↦ ?_)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    · rw [eNorm_eq_nnNorm, eNorm_eq_nnNorm, ← ENNReal.coe_mul, ENNReal.coe_le_coe]
      change ‖S.indicator (fun ω : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ))) ω -
        S.indicator (fun ω : ℝ ↦ Complex.exp (Complex.I * (t₀ : ℂ) * (ω : ℂ))) ω‖ ≤ 2 * ‖bound ω‖
      by_cases hω : ω ∈ S
      · simp only [Set.indicator_of_mem hω, bound]
        linarith [norm_sub_le (Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ)))
          (Complex.exp (Complex.I * (t₀ : ℂ) * (ω : ℂ))),
          norm_cexp_I_mul_real t ω, norm_cexp_I_mul_real t₀ ω, norm_one (α := ℝ)]
      · simp [Set.indicator_of_notMem hω, bound]
    · by_cases hω : ω ∈ S
      · simp only [Set.indicator_of_mem hω]
        exact (by fun_prop : Continuous fun t : ℝ ↦
          Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ))).continuousAt.tendsto
      · simp only [Set.indicator_of_notMem hω]; exact tendsto_const_nhds
  exact tendsto_toLp_of_tendsto_eLpNorm (memLp_indicator_exp_of_lt_top hS hFS)
    (memLp_indicator_exp_of_lt_top hS hFS t₀) heLp

private lemma continuousInQM_spectralExp {P : Measure Ω} {F : Measure ℝ} {S : Set ℝ}
    (hS : MeasurableSet S) (hFS : F S < ∞) (Z : Lp ℂ 2 F →ₗᵢ[ℝ] Lp ℝ 2 P)
    {W : ℝ → Ω → ℝ} (hW : ∀ t, MemLp (W t) 2 P)
    (hW_L2 : ∀ t, processToL2 P W t = Z ((memLp_indicator_exp_of_lt_top hS hFS t).toLp
      (S.indicator (fun ω : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ)))))) :
    ContinuousInQM P W :=
  ⟨hW, by
    rw [funext hW_L2]
    exact Z.continuous.comp (continuous_toLp_indicator_exp_of_lt_top hS hFS)⟩

private lemma isWeaklyStationary_spectralExp {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Measure ℝ} {S : Set ℝ} (hS : MeasurableSet S) (hFS : F S < ∞)
    (Z : Lp ℂ 2 F →ₗᵢ[ℝ] Lp ℝ 2 P) (hmean : ∀ f : Lp ℂ 2 F, P[Z f] = 0)
    {W : ℝ → Ω → ℝ} (hW : ∀ t, MemLp (W t) 2 P)
    (hW_L2 : ∀ t, processToL2 P W t = Z ((memLp_indicator_exp_of_lt_top hS hFS t).toLp
      (S.indicator (fun ω : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ)))))) :
    IsWeaklyStationary P W := by
  have hmean_t (t : ℝ) : P[W t] = 0 := by
    rw [← integral_processToL2 (hW t), hW_L2]; exact hmean _
  have hcov (t s : ℝ) :
      cov[W t, W s; P] =
        (∫ ω : ℝ, S.indicator
          (fun ω : ℝ ↦ Complex.exp (Complex.I * ((t - s : ℝ) : ℂ) * (ω : ℂ))) ω ∂F).re := by
    rw [covariance_eq_sub (hW t) (hW s), hmean_t t, hmean_t s, mul_zero, sub_zero]
    change (∫ ω₀, W t ω₀ * W s ω₀ ∂P) = _
    rw [← inner_processToL2 (hW t) (hW s), hW_L2 t, hW_L2 s, inner_spectralIsometry]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [(memLp_indicator_exp_of_lt_top hS hFS t).coeFn_toLp,
      (memLp_indicator_exp_of_lt_top hS hFS s).coeFn_toLp] with ω ht hs
    rw [ht, hs]
    by_cases hω : ω ∈ S
    · simp only [Set.indicator_of_mem hω]
      rw [← Complex.exp_conj, ← Complex.exp_add]
      congr 1; simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]; push_cast; ring
    · simp [Set.indicator_of_notMem hω]
  exact ⟨hW, fun t h ↦ by rw [hmean_t, hmean_t], fun t s h ↦ by
    rw [hcov t s, hcov (t + h) (s + h), add_sub_add_right_eq_sub]⟩

private lemma continuous_toLp_indicator_yaglomKernel {d : ℕ} {F : Measure ℝ}
    (hF : IsYaglomSpectralMeasure d F) {S : Set ℝ} (hS : MeasurableSet S) :
    Continuous (fun t : ℝ ↦
      ((hF.memLp_yaglomKernel t).indicator hS.nullMeasurableSet).toLp
        (S.indicator (yaglomKernel d t))) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  have hsub (t : ℝ) :
      ‖((hF.memLp_yaglomKernel t).indicator hS.nullMeasurableSet).toLp
          (S.indicator (yaglomKernel d t)) -
        ((hF.memLp_yaglomKernel t₀).indicator hS.nullMeasurableSet).toLp
          (S.indicator (yaglomKernel d t₀))‖ ≤
        ‖(hF.memLp_yaglomKernel t).toLp (yaglomKernel d t) -
          (hF.memLp_yaglomKernel t₀).toLp (yaglomKernel d t₀)‖ := by
    let u₁ : Lp ℂ 2 F := ((hF.memLp_yaglomKernel t).indicator hS.nullMeasurableSet).toLp
      (S.indicator (yaglomKernel d t))
    let u₂ : Lp ℂ 2 F := ((hF.memLp_yaglomKernel t₀).indicator hS.nullMeasurableSet).toLp
      (S.indicator (yaglomKernel d t₀))
    let v₁ : Lp ℂ 2 F := (hF.memLp_yaglomKernel t).toLp (yaglomKernel d t)
    let v₂ : Lp ℂ 2 F := (hF.memLp_yaglomKernel t₀).toLp (yaglomKernel d t₀)
    change ‖u₁ - u₂‖ ≤ ‖v₁ - v₂‖
    rw [Lp.norm_def, Lp.norm_def]
    refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
      (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_)
    filter_upwards [Lp.coeFn_sub u₁ u₂, Lp.coeFn_sub v₁ v₂,
      ((hF.memLp_yaglomKernel t).indicator hS.nullMeasurableSet).coeFn_toLp,
      ((hF.memLp_yaglomKernel t₀).indicator hS.nullMeasurableSet).coeFn_toLp,
      (hF.memLp_yaglomKernel t).coeFn_toLp, (hF.memLp_yaglomKernel t₀).coeFn_toLp]
      with ω hs1 hs2 h1 h2 h3 h4
    rw [hs1, hs2, Pi.sub_apply, Pi.sub_apply, h1, h2, h3, h4]
    by_cases hmem : ω ∈ S
    · simp [Set.indicator_of_mem hmem]
    · simp [Set.indicator_of_notMem hmem]
  rw [Metric.continuousAt_iff]
  intro δ hδ
  obtain ⟨r, hr, hcont⟩ :=
    Metric.continuousAt_iff.mp hF.continuous_toLp_yaglomKernel.continuousAt δ hδ
  exact ⟨r, hr, fun {t} ht ↦ lt_of_le_of_lt (by simpa [dist_eq_norm] using hsub t) (hcont ht)⟩

private lemma hasYaglom_curve_of_polyCoeff_zero {P : Measure Ω} {X : ℝ → Ω → ℝ} {d : ℕ}
    {F : Measure ℝ} {Z : Lp ℂ 2 F →ₗᵢ[ℝ] Lp ℝ 2 P} {polyCoeff : Fin (d + 1) → Ω → ℝ}
    (hrep : HasYaglomSpectralRep P X d F Z polyCoeff)
    (hpoly : ∀ k : Fin (d + 1), polyCoeff k = 0) :
    processToL2 P X =
      fun t : ℝ ↦ Z ((hrep.spectralMeasure.memLp_yaglomKernel t).toLp (yaglomKernel d t)) := by
  ext1 t; rw [hrep.repr t]
  have hsum0 :
      (∑ k : Fin (d + 1), t ^ (k : ℕ) • (hrep.polyCoeff_memLp k).toLp (polyCoeff k)) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hk0 : (hrep.polyCoeff_memLp k).toLp (polyCoeff k) = 0 := by
      rw [Lp.ext_iff]
      refine (hrep.polyCoeff_memLp k).coeFn_toLp.trans ?_
      filter_upwards [Lp.coeFn_zero ℝ 2 P] with ω₀ hω₀
      rw [hpoly k, hω₀]
    rw [hk0, smul_zero]
  rw [hsum0, add_zero]

private lemma signedIntegral_indicator_yaglom_eq_exp {d : ℕ} {F : Measure ℝ}
    (hF : IsYaglomSpectralMeasure d F) {S : Set ℝ} (hS : MeasurableSet S) (hFS : F S < ∞)
    (hmon : ∀ m : Fin d, MemLp (S.indicator
      (fun ω : ℝ ↦ (Complex.I * (ω : ℂ)) ^ (m : ℕ) / ((m : ℕ).factorial : ℂ))) 2 F)
    {μ : SignedMeasure ℝ} (hμ : IsAllowableMeasure d μ) :
    signedIntegral μ (fun t : ℝ ↦
        ((hF.memLp_yaglomKernel t).indicator hS.nullMeasurableSet).toLp
          (S.indicator (yaglomKernel d t))) =
      signedIntegral μ (fun t : ℝ ↦
        (memLp_indicator_exp_of_lt_top hS hFS t).toLp
          (S.indicator (fun ω : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ))))) := by
  have hK_int := hμ.1.integrable_of_continuous (continuous_toLp_indicator_yaglomKernel hF hS)
  have hE_int := hμ.1.integrable_of_continuous (continuous_toLp_indicator_exp_of_lt_top hS hFS)
  let v : Fin d → Lp ℂ 2 F := fun m ↦ (hmon m).toLp
    (S.indicator (fun ω : ℝ ↦ (Complex.I * (ω : ℂ)) ^ (m : ℕ) / ((m : ℕ).factorial : ℂ)))
  have hdiff_eq :
      (fun t : ℝ ↦
        ((hF.memLp_yaglomKernel t).indicator hS.nullMeasurableSet).toLp
            (S.indicator (yaglomKernel d t)) -
          (memLp_indicator_exp_of_lt_top hS hFS t).toLp
            (S.indicator (fun ω : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ))))) =
        fun t : ℝ ↦ -∑ m : Fin d, t ^ (m : ℕ) • v m := by
    ext1 t
    let uK : Lp ℂ 2 F := ((hF.memLp_yaglomKernel t).indicator hS.nullMeasurableSet).toLp
      (S.indicator (yaglomKernel d t))
    let uE : Lp ℂ 2 F := (memLp_indicator_exp_of_lt_top hS hFS t).toLp
      (S.indicator (fun ω : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ))))
    change uK - uE = -∑ m : Fin d, t ^ (m : ℕ) • v m
    rw [Lp.ext_iff]
    filter_upwards [Lp.coeFn_sub uK uE,
      ((hF.memLp_yaglomKernel t).indicator hS.nullMeasurableSet).coeFn_toLp,
      (memLp_indicator_exp_of_lt_top hS hFS t).coeFn_toLp,
      Lp.coeFn_neg (∑ m : Fin d, t ^ (m : ℕ) • v m),
      coeFn_finsetSum_smul_toLp Finset.univ (fun m : Fin d ↦ t ^ (m : ℕ)) _ hmon]
      with ω hsub hK hE hneg hSum
    rw [hsub, Pi.sub_apply, hK, hE, hneg, Pi.neg_apply, hSum]
    by_cases hmem : ω ∈ S
    · simp only [Set.indicator_of_mem hmem, yaglomKernel_apply]
      rw [Fin.sum_univ_eq_sum_range
        (fun m ↦ t ^ m • ((Complex.I * (ω : ℂ)) ^ m / (m.factorial : ℂ)))]
      have hterm :
          (∑ m ∈ Finset.range d, t ^ m • ((Complex.I * (ω : ℂ)) ^ m / (m.factorial : ℂ))) =
            ∑ m ∈ Finset.range d, (Complex.I * (t : ℂ) * (ω : ℂ)) ^ m / (m.factorial : ℂ) :=
        Finset.sum_congr rfl fun m _ ↦ by rw [Complex.real_smul]; push_cast; ring
      rw [hterm]; ring
    · simp [Set.indicator_of_notMem hmem]
  have hpoly_zero : signedIntegral μ (fun t : ℝ ↦ -∑ m : Fin d, t ^ (m : ℕ) • v m) = 0 := by
    rw [signedIntegral_neg,
      signedIntegral_finsetSum μ Finset.univ
        (f := fun (m : Fin d) (t : ℝ) ↦ t ^ (m : ℕ) • v m)
        (fun m _ ↦ hμ.1.integrable_of_continuous ((continuous_pow (m : ℕ)).smul continuous_const)),
      neg_eq_zero]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    let L : ℝ →L[ℝ] Lp ℂ 2 F := (ContinuousLinearMap.id ℝ ℝ).smulRight (v m)
    have hL := (clm_apply_signedIntegral L
      (hμ.1.integrable_of_continuous (continuous_pow (m : ℕ)))).symm
    have hzero := ((isAllowableMeasure_iff_monomial d μ).mp hμ).2 m m.isLt
    simpa [L, hzero] using hL
  rw [← hdiff_eq, signedIntegral_sub hK_int hE_int] at hpoly_zero
  exact sub_eq_zero.mp hpoly_zero

/-- Companion stationary process `Y*(t) = Z(ω ↦ exp(i t ω))` associated to a finite spectral
measure `F` and isometric spectral map `Z`. -/
def companionStationaryProcess {P : Measure Ω} {F : Measure ℝ} [IsFiniteMeasure F]
    (Z : Lp ℂ 2 F →ₗᵢ[ℝ] Lp ℝ 2 P) (t : ℝ) : Ω → ℝ :=
  ⇑(Z ((memLp_exp_of_isFiniteMeasure (F := F) t).toLp
    (fun ω : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ)))))

/-- Canonical `Lp ℝ 2 P` representation of `companionStationaryProcess Z t` for any `L²(F)` proof
of `ω ↦ exp(i t ω)`. -/
theorem processToL2_companionStationaryProcess {P : Measure Ω} {F : Measure ℝ} [IsFiniteMeasure F]
    (Z : Lp ℂ 2 F →ₗᵢ[ℝ] Lp ℝ 2 P) (t : ℝ)
    (hmem : MemLp (fun ω : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ))) 2 F) :
    processToL2 P (companionStationaryProcess Z) t =
      Z (hmem.toLp (fun ω : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ)))) := by
  have hm : MemLp (companionStationaryProcess Z t) 2 P := by
    unfold companionStationaryProcess; exact Lp.memLp _
  have htoLp :
      (memLp_exp_of_isFiniteMeasure (F := F) t).toLp
          (fun ω : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ))) =
        hmem.toLp (fun ω : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ))) := rfl
  rw [← htoLp]
  exact Lp.ext_iff.mpr (coeFn_processToL2 hm)

private lemma processToL2_companionStationaryProcess_univ {P : Measure Ω} {F : Measure ℝ}
    [IsFiniteMeasure F] (Z : Lp ℂ 2 F →ₗᵢ[ℝ] Lp ℝ 2 P) (t : ℝ) :
    processToL2 P (companionStationaryProcess Z) t =
      Z ((memLp_indicator_exp_of_lt_top (F := F) MeasurableSet.univ (measure_lt_top F _) t).toLp
        (Set.univ.indicator (fun ω : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ))))) := by
  rw [processToL2_companionStationaryProcess Z t (memLp_exp_of_isFiniteMeasure (F := F) t)]
  congr 1; rw [Lp.ext_iff]
  have huniv :
      (fun ω : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ))) =ᵐ[F]
        Set.univ.indicator (fun ω : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ))) :=
    Filter.Eventually.of_forall fun ω ↦
      (Set.indicator_of_mem (Set.mem_univ ω)
        (fun ω : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ)))).symm
  exact (memLp_exp_of_isFiniteMeasure (F := F) t).coeFn_toLp.trans
    (huniv.trans
      (memLp_indicator_exp_of_lt_top (F := F)
        MeasurableSet.univ (measure_lt_top F _) t).coeFn_toLp.symm)

/-- The companion process `Y*` is continuous in quadratic mean. -/
theorem continuousInQM_companionStationaryProcess {P : Measure Ω} {F : Measure ℝ}
    [IsFiniteMeasure F] (Z : Lp ℂ 2 F →ₗᵢ[ℝ] Lp ℝ 2 P) :
    ContinuousInQM P (companionStationaryProcess Z) :=
  continuousInQM_spectralExp MeasurableSet.univ (measure_lt_top F _) Z
    (fun t ↦ by unfold companionStationaryProcess; exact Lp.memLp _)
    (processToL2_companionStationaryProcess_univ Z)

/-- Whenever `Z` has mean zero, `Y*` is weakly stationary. -/
theorem isWeaklyStationary_companionStationaryProcess {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Measure ℝ} [IsFiniteMeasure F] (Z : Lp ℂ 2 F →ₗᵢ[ℝ] Lp ℝ 2 P)
    (hmean : ∀ f : Lp ℂ 2 F, P[Z f] = 0) :
    IsWeaklyStationary P (companionStationaryProcess Z) :=
  isWeaklyStationary_spectralExp MeasurableSet.univ (measure_lt_top F _) Z hmean
    (continuousInQM_companionStationaryProcess Z).memLp
    (processToL2_companionStationaryProcess_univ Z)

/-- Spectral stochastic Fubini identity `X(μ) = Y*(μ)` on `Λ_d` for finite spectral measure `F`
and zero polynomial trend. -/
theorem HasYaglomSpectralRep.processIntegral_eq_companionStationaryProcess {P : Measure Ω}
    {X : ℝ → Ω → ℝ} {d : ℕ} {F : Measure ℝ} [IsFiniteMeasure F]
    {Z : Lp ℂ 2 F →ₗᵢ[ℝ] Lp ℝ 2 P} {polyCoeff : Fin (d + 1) → Ω → ℝ}
    (hrep : HasYaglomSpectralRep P X d F Z polyCoeff)
    (hpoly : ∀ k : Fin (d + 1), polyCoeff k = 0)
    {μ : SignedMeasure ℝ} (hμ : IsAllowableMeasure d μ) :
    processIntegral P X μ = processIntegral P (companionStationaryProcess Z) μ := by
  have hK_eq (t : ℝ) :
      (hrep.spectralMeasure.memLp_yaglomKernel t).toLp (yaglomKernel d t) =
        ((hrep.spectralMeasure.memLp_yaglomKernel t).indicator
          MeasurableSet.univ.nullMeasurableSet).toLp (Set.univ.indicator (yaglomKernel d t)) := by
    rw [Lp.ext_iff]
    have huniv : yaglomKernel d t =ᵐ[F] Set.univ.indicator (yaglomKernel d t) :=
      Filter.Eventually.of_forall fun ω ↦ (congrFun (Set.indicator_univ _) ω).symm
    exact (hrep.spectralMeasure.memLp_yaglomKernel t).coeFn_toLp.trans
      (huniv.trans ((hrep.spectralMeasure.memLp_yaglomKernel t).indicator
        MeasurableSet.univ.nullMeasurableSet).coeFn_toLp.symm)
  have hX_int : μ.Integrable (fun t : ℝ ↦
      ((hrep.spectralMeasure.memLp_yaglomKernel t).indicator
        MeasurableSet.univ.nullMeasurableSet).toLp (Set.univ.indicator (yaglomKernel d t))) :=
    hμ.1.integrable_of_continuous
      (continuous_toLp_indicator_yaglomKernel hrep.spectralMeasure MeasurableSet.univ)
  have hY_int : μ.Integrable (fun t : ℝ ↦
      (memLp_indicator_exp_of_lt_top (F := F) MeasurableSet.univ (measure_lt_top F _) t).toLp
        (Set.univ.indicator (fun ω : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ))))) :=
    hμ.1.integrable_of_continuous
      (continuous_toLp_indicator_exp_of_lt_top MeasurableSet.univ (measure_lt_top F _))
  rw [processIntegral_def, processIntegral_def, hasYaglom_curve_of_polyCoeff_zero hrep hpoly,
    funext (processToL2_companionStationaryProcess_univ Z)]
  simp_rw [hK_eq]
  have hLX := clm_apply_signedIntegral Z.toContinuousLinearMap hX_int
  have hLY := clm_apply_signedIntegral Z.toContinuousLinearMap hY_int
  change Z _ = signedIntegral μ (fun t ↦ Z _) at hLX hLY
  rw [← hLX, ← hLY]; congr 1
  refine signedIntegral_indicator_yaglom_eq_exp hrep.spectralMeasure MeasurableSet.univ
    (measure_lt_top F _) (fun m ↦ ?_) hμ
  rw [Set.indicator_univ,
    memLp_two_iff_integrable_sq_norm (by fun_prop : Continuous _).aestronglyMeasurable]
  refine (((integrable_const (1 : ℝ)).add hrep.spectralMeasure.integrable_yaglomWeight).const_mul
    (1 / ((m : ℕ).factorial : ℝ) ^ 2)).mono' (by fun_prop : Continuous _).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), norm_div, norm_pow, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast, div_pow, div_eq_mul_inv,
    one_div, mul_comm _ ((((m : ℕ).factorial : ℝ) ^ 2)⁻¹), Pi.add_apply]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [yaglomWeight_apply]
  split_ifs with hle
  · have h1 : |ω| ^ (m : ℕ) ≤ 1 := pow_le_one₀ (abs_nonneg ω) hle
    have h2 : (|ω| ^ (m : ℕ)) ^ 2 ≤ 1 := by nlinarith [pow_nonneg (abs_nonneg ω) (m : ℕ)]
    linarith [even_pow_nonneg ω d]
  · push Not at hle
    have h1 : (|ω| ^ (m : ℕ)) ^ 2 ≤ ω ^ (2 * (d - 1)) := by
      have hm_le : (m : ℕ) ≤ d - 1 := Nat.le_sub_one_of_lt m.isLt
      calc
        (|ω| ^ (m : ℕ)) ^ 2 = |ω| ^ (2 * (m : ℕ)) := by rw [← pow_mul, mul_comm]
        _ ≤ |ω| ^ (2 * (d - 1)) := pow_le_pow_right₀ hle.le (by omega)
        _ = ω ^ (2 * (d - 1)) := by rw [pow_mul, sq_abs, ← pow_mul]
    linarith

/-- Spectral proof of `IsIRF P X d` via the companion stationary process `Y*` for finite
spectral measure `F` and vanishing polynomial trend. -/
theorem HasYaglomSpectralRep.isIRF_of_companion {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ → Ω → ℝ} {d : ℕ} {F : Measure ℝ} [IsFiniteMeasure F]
    {Z : Lp ℂ 2 F →ₗᵢ[ℝ] Lp ℝ 2 P} {polyCoeff : Fin (d + 1) → Ω → ℝ}
    (hrep : HasYaglomSpectralRep P X d F Z polyCoeff)
    (hpoly : ∀ k : Fin (d + 1), polyCoeff k = 0) :
    IsIRF P X d := by
  have hY_irf : IsIRF P (companionStationaryProcess Z) d :=
    (isWeaklyStationary_companionStationaryProcess Z hrep.mean_Z).isIRF
      (continuousInQM_companionStationaryProcess Z) d
  refine ⟨hrep.memLp, fun μ hμ ↦ hrep.continuousInQM.integrable_of_hasCompactSupport hμ.1,
    fun μ hμ h ↦ ?_, fun μ₁ μ₂ hμ₁ hμ₂ h ↦ ?_⟩
  · rw [hrep.processIntegral_eq_companionStationaryProcess hpoly hμ,
      hrep.processIntegral_eq_companionStationaryProcess hpoly (hμ.shift h)]
    exact hY_irf.mean_shift hμ h
  · rw [hrep.processIntegral_eq_companionStationaryProcess hpoly hμ₁,
      hrep.processIntegral_eq_companionStationaryProcess hpoly hμ₂,
      hrep.processIntegral_eq_companionStationaryProcess hpoly (hμ₁.shift h),
      hrep.processIntegral_eq_companionStationaryProcess hpoly (hμ₂.shift h)]
    exact hY_irf.cov_shift hμ₁ hμ₂ h

/-- Spectral mean-squared error identity `E[X(μ)^2] = E[Y*(μ)^2]` on allowable signed measures
`μ ∈ Λ_d` for finite spectral measure `F`. -/
theorem HasYaglomSpectralRep.mse_processIntegral_eq_companion {P : Measure Ω}
    {X : ℝ → Ω → ℝ} {d : ℕ} {F : Measure ℝ} [IsFiniteMeasure F]
    {Z : Lp ℂ 2 F →ₗᵢ[ℝ] Lp ℝ 2 P} {polyCoeff : Fin (d + 1) → Ω → ℝ}
    (hrep : HasYaglomSpectralRep P X d F Z polyCoeff)
    (hpoly : ∀ k : Fin (d + 1), polyCoeff k = 0)
    {μ : SignedMeasure ℝ} (hμ : IsAllowableMeasure d μ) :
    (∫ ω₀, (processIntegral P X μ ω₀) ^ 2 ∂P) =
      ∫ ω₀, (processIntegral P (companionStationaryProcess Z) μ ω₀) ^ 2 ∂P := by
  rw [hrep.processIntegral_eq_companionStationaryProcess hpoly hμ]

/-- Pointwise discrete prediction MSE identity equating `E[(∑ η_i X(t_i) - X(t₀))^2]` with
`E[(∑ η_i Y*(t_i) - Y*(t₀))^2]` whenever the kriging measure belongs to `Λ_d`. -/
theorem HasYaglomSpectralRep.mse_kriging_eq_companion {P : Measure Ω}
    {X : ℝ → Ω → ℝ} {d n : ℕ} {F : Measure ℝ} [IsFiniteMeasure F]
    {Z : Lp ℂ 2 F →ₗᵢ[ℝ] Lp ℝ 2 P} {polyCoeff : Fin (d + 1) → Ω → ℝ}
    (hrep : HasYaglomSpectralRep P X d F Z polyCoeff)
    (hpoly : ∀ k : Fin (d + 1), polyCoeff k = 0)
    (η t_obs : Fin n → ℝ) (t₀ : ℝ)
    (hallow : IsAllowableMeasure d
      (discreteSignedMeasure Finset.univ η t_obs - VectorMeasure.dirac t₀ 1)) :
    (∫ ω₀, (∑ i : Fin n, η i * X (t_obs i) ω₀ - X t₀ ω₀) ^ 2 ∂P) =
      ∫ ω₀, (∑ i : Fin n, η i * companionStationaryProcess Z (t_obs i) ω₀ -
        companionStationaryProcess Z t₀ ω₀) ^ 2 ∂P := by
  let μ : SignedMeasure ℝ := discreteSignedMeasure Finset.univ η t_obs - VectorMeasure.dirac t₀ 1
  have hpi_ae (W : ℝ → Ω → ℝ) (hW : ∀ t : ℝ, MemLp (W t) 2 P) :
      ⇑(processIntegral P W μ) =ᵐ[P] fun ω₀ ↦ ∑ i : Fin n, η i * W (t_obs i) ω₀ - W t₀ ω₀ := by
    rw [processIntegral_sub_measure (integrable_discreteSignedMeasure _ _ _ _)
      (integrable_dirac _ _ _), processIntegral_dirac, one_smul]
    let u₁ : Lp ℝ 2 P := processIntegral P W (discreteSignedMeasure Finset.univ η t_obs)
    let u₂ : Lp ℝ 2 P := processToL2 P W t₀
    filter_upwards [Lp.coeFn_sub u₁ u₂,
      coeFn_processIntegral_discreteSignedMeasure hW Finset.univ η t_obs,
      coeFn_processToL2 (hW t₀)] with ω₀ h1 h2 h3
    change (u₁ - u₂) ω₀ = _
    rw [h1, Pi.sub_apply, h2, h3]
  have hL : (∫ ω₀, (∑ i : Fin n, η i * X (t_obs i) ω₀ - X t₀ ω₀) ^ 2 ∂P) =
      ∫ ω₀, (processIntegral P X μ ω₀) ^ 2 ∂P :=
    integral_congr_ae ((hpi_ae X hrep.memLp).symm.mono fun ω₀ hω₀ ↦ by
      dsimp only at hω₀ ⊢; rw [hω₀])
  have hR :
      (∫ ω₀, (∑ i : Fin n, η i * companionStationaryProcess Z (t_obs i) ω₀ -
          companionStationaryProcess Z t₀ ω₀) ^ 2 ∂P) =
        ∫ ω₀, (processIntegral P (companionStationaryProcess Z) μ ω₀) ^ 2 ∂P :=
    integral_congr_ae ((hpi_ae _ (continuousInQM_companionStationaryProcess Z).memLp).symm.mono
      fun ω₀ hω₀ ↦ by dsimp only at hω₀ ⊢; rw [hω₀])
  rw [hL, hR]
  exact hrep.mse_processIntegral_eq_companion hpoly hallow

/-- Symmetric principal-value frequency band `S_{ε, T} = [-T, -ε] ∪ [ε, T]`. -/
def spectralBand (ε T : ℝ) : Set ℝ :=
  Set.Icc (-T) (-ε) ∪ Set.Icc ε T

theorem spectralBand_def (ε T : ℝ) :
    spectralBand ε T = Set.Icc (-T) (-ε) ∪ Set.Icc ε T := by rfl

@[simp, grind =] theorem mem_spectralBand_iff {ε T ω : ℝ} :
    ω ∈ spectralBand ε T ↔ (-T ≤ ω ∧ ω ≤ -ε) ∨ (ε ≤ ω ∧ ω ≤ T) := Iff.rfl

/-- Borel measurability of `spectralBand ε T`. -/
theorem measurableSet_spectralBand (ε T : ℝ) : MeasurableSet (spectralBand ε T) :=
  measurableSet_Icc.union measurableSet_Icc

/-- Every band `0 < ε` has finite measure under any admissible Yaglom spectral measure `F`. -/
theorem IsYaglomSpectralMeasure.measure_spectralBand_lt_top {d : ℕ} {F : Measure ℝ}
    (hF : IsYaglomSpectralMeasure d F) {ε T : ℝ} (hε : 0 < ε) :
    F (spectralBand ε T) < ∞ := by
  let c : ℝ := min 1 (ε ^ (2 * d))
  have hc_pos : 0 < c := lt_min zero_lt_one (pow_pos hε (2 * d))
  have hle : ∀ ω ∈ spectralBand ε T, c ≤ min 1 (ω ^ (2 * d)) := fun ω hω ↦
    min_le_min_left 1 (by
      have hε_le : ε ≤ |ω| := by
        rcases hω with ⟨_, h2⟩ | ⟨h1, _⟩
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith)]; exact h1
      simpa [pow_mul, sq_abs] using pow_le_pow_left₀ hε.le hε_le (2 * d))
  have hfin_int : (∫⁻ ω, ENNReal.ofReal (min 1 (ω ^ (2 * d))) ∂F) < ∞ :=
    (hasFiniteIntegral_iff_ofReal
      (Filter.Eventually.of_forall fun ω ↦ le_min zero_le_one (even_pow_nonneg ω d))).mp
      hF.integrable_min_pow.2
  have hprod_lt : ENNReal.ofReal c * F (spectralBand ε T) < ∞ :=
    lt_of_le_of_lt (calc
      ENNReal.ofReal c * F (spectralBand ε T)
        = ∫⁻ _ in spectralBand ε T, ENNReal.ofReal c ∂F := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ ω in spectralBand ε T, ENNReal.ofReal (min 1 (ω ^ (2 * d))) ∂F :=
          setLIntegral_mono' (measurableSet_spectralBand ε T)
            (fun ω hω ↦ ENNReal.ofReal_le_ofReal (hle ω hω))
      _ ≤ ∫⁻ ω, ENNReal.ofReal (min 1 (ω ^ (2 * d))) ∂F := setLIntegral_le_lintegral _ _) hfin_int
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc_pos).ne'] at hprod_lt
  exact lt_irrefl ∞ hprod_lt

/-- On any spectral band `0 < ε`, `1_{S_{ε, T}} e^{i t ·}` belongs to `L²(F)`. -/
theorem IsYaglomSpectralMeasure.memLp_indicator_exp {d : ℕ} {F : Measure ℝ}
    (hF : IsYaglomSpectralMeasure d F) {ε T : ℝ} (hε : 0 < ε) (t : ℝ) :
    MemLp ((spectralBand ε T).indicator
      (fun ω : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ)))) 2 F :=
  memLp_indicator_exp_of_lt_top (measurableSet_spectralBand ε T)
    (hF.measure_spectralBand_lt_top (T := T) hε) t

/-- Band-truncated companion stationary process `Y*_{ε, T}(t) = Z(1_{S_{ε, T}} e^{i t ·})`. -/
def bandCompanionProcess {P : Measure Ω} {d : ℕ} {F : Measure ℝ}
    (hF : IsYaglomSpectralMeasure d F) (Z : Lp ℂ 2 F →ₗᵢ[ℝ] Lp ℝ 2 P)
    (ε T : ℝ) (hε : 0 < ε) (t : ℝ) : Ω → ℝ :=
  ⇑(Z ((hF.memLp_indicator_exp (T := T) hε t).toLp
    ((spectralBand ε T).indicator
      (fun ω : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ))))))

theorem bandCompanionProcess_def {P : Measure Ω} {d : ℕ} {F : Measure ℝ}
    (hF : IsYaglomSpectralMeasure d F) (Z : Lp ℂ 2 F →ₗᵢ[ℝ] Lp ℝ 2 P)
    (ε T : ℝ) (hε : 0 < ε) (t : ℝ) :
    bandCompanionProcess hF Z ε T hε t =
      ⇑(Z ((hF.memLp_indicator_exp (T := T) hε t).toLp
        ((spectralBand ε T).indicator
          (fun ω : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ)))))) := by rfl

private lemma processToL2_bandCompanionProcess {P : Measure Ω} {d : ℕ} {F : Measure ℝ}
    (hF : IsYaglomSpectralMeasure d F) (Z : Lp ℂ 2 F →ₗᵢ[ℝ] Lp ℝ 2 P)
    (ε T : ℝ) (hε : 0 < ε) (t : ℝ) :
    processToL2 P (bandCompanionProcess hF Z ε T hε) t =
      Z ((memLp_indicator_exp_of_lt_top (measurableSet_spectralBand ε T)
          (hF.measure_spectralBand_lt_top (T := T) hε) t).toLp
        ((spectralBand ε T).indicator
          (fun ω : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ))))) := by
  have hmem : MemLp (bandCompanionProcess hF Z ε T hε t) 2 P := by
    rw [bandCompanionProcess_def]; exact Lp.memLp _
  exact Lp.ext_iff.mpr (coeFn_processToL2 hmem)

/-- The band-truncated companion process `Y*_{ε, T}` is continuous in quadratic mean. -/
theorem continuousInQM_bandCompanionProcess {P : Measure Ω} {d : ℕ} {F : Measure ℝ}
    (hF : IsYaglomSpectralMeasure d F) (Z : Lp ℂ 2 F →ₗᵢ[ℝ] Lp ℝ 2 P)
    (ε T : ℝ) (hε : 0 < ε) :
    ContinuousInQM P (bandCompanionProcess hF Z ε T hε) :=
  continuousInQM_spectralExp (measurableSet_spectralBand ε T)
    (hF.measure_spectralBand_lt_top (T := T) hε) Z
    (fun t ↦ by rw [bandCompanionProcess_def]; exact Lp.memLp _)
    (processToL2_bandCompanionProcess hF Z ε T hε)

/-- For every `0 < ε` and `T`, `Y*_{ε, T}` is weakly stationary whenever `Z` has mean zero. -/
theorem isWeaklyStationary_bandCompanionProcess {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} {F : Measure ℝ} (hF : IsYaglomSpectralMeasure d F)
    (Z : Lp ℂ 2 F →ₗᵢ[ℝ] Lp ℝ 2 P) (hmean : ∀ f : Lp ℂ 2 F, P[Z f] = 0)
    (ε T : ℝ) (hε : 0 < ε) :
    IsWeaklyStationary P (bandCompanionProcess hF Z ε T hε) :=
  isWeaklyStationary_spectralExp (measurableSet_spectralBand ε T)
    (hF.measure_spectralBand_lt_top (T := T) hε) Z hmean
    (continuousInQM_bandCompanionProcess hF Z ε T hε).memLp
    (processToL2_bandCompanionProcess hF Z ε T hε)

/-- Principal-value band convergence theorem for arbitrary (possibly infinite) admissible Yaglom
spectral measures `F`: `Y*_{1/(n+1), n+1}(μ) → X(μ)` in `Lp ℝ 2 P` for every `μ ∈ Λ_d`. -/
theorem HasYaglomSpectralRep.tendsto_processIntegral_bandCompanionProcess {P : Measure Ω}
    {X : ℝ → Ω → ℝ} {d : ℕ} {F : Measure ℝ}
    {Z : Lp ℂ 2 F →ₗᵢ[ℝ] Lp ℝ 2 P} {polyCoeff : Fin (d + 1) → Ω → ℝ}
    (hrep : HasYaglomSpectralRep P X d F Z polyCoeff)
    (hpoly : ∀ k : Fin (d + 1), polyCoeff k = 0)
    {μ : SignedMeasure ℝ} (hμ : IsAllowableMeasure d μ) :
    Tendsto
      (fun n : ℕ ↦
        processIntegral P
          (bandCompanionProcess hrep.spectralMeasure Z
            ((1 : ℝ) / ((n : ℝ) + 1)) ((n : ℝ) + 1) (by positivity)) μ)
      atTop (𝓝 (processIntegral P X μ)) := by
  let S : ℕ → Set ℝ := fun n ↦ spectralBand ((1 : ℝ) / ((n : ℝ) + 1)) ((n : ℝ) + 1)
  have hS_meas (n : ℕ) : MeasurableSet (S n) := measurableSet_spectralBand _ _
  have hX_int : μ.Integrable (fun t : ℝ ↦
      (hrep.spectralMeasure.memLp_yaglomKernel t).toLp (yaglomKernel d t)) :=
    hμ.1.integrable_of_continuous hrep.spectralMeasure.continuous_toLp_yaglomKernel
  have hband_eq (n : ℕ) :
      processIntegral P
        (bandCompanionProcess hrep.spectralMeasure Z
          ((1 : ℝ) / ((n : ℝ) + 1)) ((n : ℝ) + 1) (by positivity)) μ =
        Z (signedIntegral μ (fun t : ℝ ↦
          ((hrep.spectralMeasure.memLp_yaglomKernel t).indicator
            (hS_meas n).nullMeasurableSet).toLp ((S n).indicator (yaglomKernel d t)))) := by
    have hε : (0 : ℝ) < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
    have hFS := hrep.spectralMeasure.measure_spectralBand_lt_top (T := (n : ℝ) + 1) hε
    have hY_int : μ.Integrable (fun t : ℝ ↦
        (memLp_indicator_exp_of_lt_top (hS_meas n) hFS t).toLp
          ((S n).indicator (fun ω : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ))))) :=
      hμ.1.integrable_of_continuous (continuous_toLp_indicator_exp_of_lt_top (hS_meas n) hFS)
    rw [processIntegral_def,
      funext (processToL2_bandCompanionProcess hrep.spectralMeasure Z _ _ hε)]
    have hLY := clm_apply_signedIntegral Z.toContinuousLinearMap hY_int
    change Z _ = signedIntegral μ (fun t ↦ Z _) at hLY
    rw [← hLY]; congr 1
    refine (signedIntegral_indicator_yaglom_eq_exp hrep.spectralMeasure (hS_meas n) hFS
      (fun m ↦ ?_) hμ).symm
    have hfin : IsFiniteMeasure (F.restrict (S n)) := ⟨by simpa [S] using hFS⟩
    rw [memLp_indicator_iff_restrict (hS_meas n).nullMeasurableSet]
    refine MemLp.of_bound (by fun_prop : Continuous _).aestronglyMeasurable
      (((n : ℝ) + 1) ^ (m : ℕ) / ((m : ℕ).factorial : ℝ)) ?_
    filter_upwards [ae_restrict_mem (hS_meas n)] with ω hω
    rw [norm_div, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, Complex.norm_natCast]
    have habs : |ω| ≤ (n : ℝ) + 1 := by
      rcases hω with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith)]; exact h2
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg ω) habs (m : ℕ)) (by positivity)
  simp_rw [hband_eq]
  rw [processIntegral_def, hasYaglom_curve_of_polyCoeff_zero hrep hpoly]
  have hLX := clm_apply_signedIntegral Z.toContinuousLinearMap hX_int
  change Z _ = signedIntegral μ (fun t ↦ Z _) at hLX
  rw [← hLX]
  refine Z.continuous.continuousAt.tendsto.comp ?_
  rcases (hasCompactSupportSignedMeasure_def μ).mp hμ.1 with ⟨K, hK, hv⟩
  have hfin : IsFiniteMeasure μ.variation :=
    SignedMeasure.totalVariation_eq_variation μ ▸ inferInstance
  have haeK : ∀ᵐ t ∂μ.variation, t ∈ K := mem_ae_iff.mpr hv
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    hrep.spectralMeasure.continuous_toLp_yaglomKernel.continuousOn
  simp_rw [signedIntegral_def]
  refine VectorMeasure.tendsto_integral_filter_of_norm_le_const
    (Filter.Eventually.of_forall fun n ↦
      (continuous_toLp_indicator_yaglomKernel
        hrep.spectralMeasure (hS_meas n)).aestronglyMeasurable)
    ⟨max M 0, Filter.Eventually.of_forall fun n ↦ haeK.mono fun t ht ↦ ?_⟩
    (Filter.Eventually.of_forall fun t ↦ ?_)
  · have hnorm_le :
        ‖((hrep.spectralMeasure.memLp_yaglomKernel t).indicator
            (hS_meas n).nullMeasurableSet).toLp ((S n).indicator (yaglomKernel d t))‖ ≤
          ‖(hrep.spectralMeasure.memLp_yaglomKernel t).toLp (yaglomKernel d t)‖ := by
      rw [Lp.norm_def, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
        (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_)
      filter_upwards [((hrep.spectralMeasure.memLp_yaglomKernel t).indicator
          (hS_meas n).nullMeasurableSet).coeFn_toLp,
        (hrep.spectralMeasure.memLp_yaglomKernel t).coeFn_toLp] with ω h1 h2
      rw [h1, h2]
      by_cases hmem : ω ∈ S n
      · simp [Set.indicator_of_mem hmem]
      · simp [Set.indicator_of_notMem hmem]
    exact (hnorm_le.trans (hM t ht)).trans (le_max_left M 0)
  · have hne0 : ∀ᵐ ω ∂F, ω ≠ 0 := by
      rw [ae_iff, show {ω : ℝ | ¬ω ≠ 0} = {0} by ext ω; simp]
      exact hrep.spectralMeasure.atom_zero
    have heLp : Tendsto (fun n : ℕ ↦
        eLpNorm ((S n).indicator (yaglomKernel d t) - yaglomKernel d t) 2 F) atTop (𝓝 0) := by
      refine _root_.TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
        (Filter.Eventually.of_forall fun n ↦
          (continuous_yaglomKernel_right d t).aestronglyMeasurable.indicator (hS_meas n))
        (hrep.spectralMeasure.memLp_yaglomKernel t) (C := 1)
        (Filter.Eventually.of_forall fun n ↦ Filter.Eventually.of_forall fun ω ↦ ?_) ?_
      · rw [eNorm_eq_nnNorm, eNorm_eq_nnNorm, ← ENNReal.coe_mul, ENNReal.coe_le_coe]
        change ‖(S n).indicator (yaglomKernel d t) ω - yaglomKernel d t ω‖ ≤
          1 * ‖yaglomKernel d t ω‖
        by_cases hmem : ω ∈ S n
        · rw [Set.indicator_of_mem hmem, sub_self, norm_zero, one_mul]; exact norm_nonneg _
        · rw [Set.indicator_of_notMem hmem, zero_sub, norm_neg, one_mul]
      · refine hne0.mono fun ω hω ↦ ?_
        have hpos : 0 < |ω| := abs_pos.mpr hω
        obtain ⟨N₁, hN₁⟩ := exists_nat_gt (|ω|⁻¹)
        obtain ⟨N₂, hN₂⟩ := exists_nat_gt |ω|
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop (max N₁ N₂)] with n hn
        have hn1 : (|ω|⁻¹ : ℝ) < (n : ℝ) + 1 := by
          have : (N₁ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_trans (le_max_left _ _) hn)
          linarith
        have hn2 : |ω| ≤ (n : ℝ) + 1 := by
          have : (N₂ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_trans (le_max_right _ _) hn)
          linarith
        have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ |ω| := by
          rw [div_le_iff₀ (by positivity)]
          have hmul := mul_lt_mul_of_pos_left hn1 hpos
          rw [mul_inv_cancel₀ hpos.ne'] at hmul; linarith
        have hmem : ω ∈ S n := by
          simp only [S, mem_spectralBand_iff]
          rcases lt_or_gt_of_ne hω with hlt | hgt
          · left; rw [abs_of_neg hlt] at h1 hn2; exact ⟨by linarith, by linarith⟩
          · right; rw [abs_of_pos hgt] at h1 hn2; exact ⟨h1, hn2⟩
        simp [Set.indicator_of_mem hmem]
    exact tendsto_toLp_of_tendsto_eLpNorm
      (fun n ↦ (hrep.spectralMeasure.memLp_yaglomKernel t).indicator (hS_meas n).nullMeasurableSet)
      (hrep.spectralMeasure.memLp_yaglomKernel t) heLp

/-- General spectral proof of `IsIRF P X d` via principal-value band truncation `S_{ε, T}` for
arbitrary (possibly infinite) admissible Yaglom spectral measures `F`. -/
theorem HasYaglomSpectralRep.isIRF_of_bandTruncation {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ → Ω → ℝ} {d : ℕ} {F : Measure ℝ}
    {Z : Lp ℂ 2 F →ₗᵢ[ℝ] Lp ℝ 2 P} {polyCoeff : Fin (d + 1) → Ω → ℝ}
    (hrep : HasYaglomSpectralRep P X d F Z polyCoeff)
    (hpoly : ∀ k : Fin (d + 1), polyCoeff k = 0) :
    IsIRF P X d := by
  let Yn (n : ℕ) : ℝ → Ω → ℝ :=
    bandCompanionProcess hrep.spectralMeasure Z
      ((1 : ℝ) / ((n : ℝ) + 1)) ((n : ℝ) + 1) (by positivity)
  have hYn_irf (n : ℕ) : IsIRF P (Yn n) d :=
    (isWeaklyStationary_bandCompanionProcess hrep.spectralMeasure Z hrep.mean_Z _ _
      (by positivity)).isIRF
      (continuousInQM_bandCompanionProcess hrep.spectralMeasure Z _ _ (by positivity)) d
  have hmean_lim (μ : SignedMeasure ℝ) (hμ : IsAllowableMeasure d μ) :
      Tendsto (fun n ↦ P[processIntegral P (Yn n) μ]) atTop (𝓝 P[processIntegral P X μ]) := by
    have hL : Continuous (fun f : Lp ℝ 2 P ↦ P[f]) := by
      have heq : (fun f : Lp ℝ 2 P ↦ P[f]) = fun f : Lp ℝ 2 P ↦
          ⟪indicatorConstLp 2 MeasurableSet.univ (measure_ne_top P Set.univ) (1 : ℝ), f⟫_ℝ :=
        funext fun f ↦ (by rw [L2.inner_indicatorConstLp_one, Measure.restrict_univ])
      rw [heq]; exact continuous_const.inner continuous_id
    exact hL.continuousAt.tendsto.comp (hrep.tendsto_processIntegral_bandCompanionProcess hpoly hμ)
  have hcov_lim (μ₁ μ₂ : SignedMeasure ℝ) (hμ₁ : IsAllowableMeasure d μ₁)
      (hμ₂ : IsAllowableMeasure d μ₂) :
      Tendsto (fun n ↦ cov[processIntegral P (Yn n) μ₁, processIntegral P (Yn n) μ₂; P])
        atTop (𝓝 cov[processIntegral P X μ₁, processIntegral P X μ₂; P]) := by
    have hcov_eq (f g : Lp ℝ 2 P) : cov[f, g; P] = ⟪f, g⟫_ℝ - P[f] * P[g] := by
      rw [covariance_eq_sub (Lp.memLp f) (Lp.memLp g), L2.inner_def]
      congr 1; exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
        simp [RCLike.inner_apply, mul_comm])
    simp_rw [hcov_eq]
    exact ((hrep.tendsto_processIntegral_bandCompanionProcess hpoly hμ₁).inner
      (hrep.tendsto_processIntegral_bandCompanionProcess hpoly hμ₂)).sub
      ((hmean_lim μ₁ hμ₁).mul (hmean_lim μ₂ hμ₂))
  refine ⟨hrep.memLp, fun μ hμ ↦ hrep.continuousInQM.integrable_of_hasCompactSupport hμ.1,
    fun μ hμ h ↦ ?_, fun μ₁ μ₂ hμ₁ hμ₂ h ↦ ?_⟩
  · refine tendsto_nhds_unique (hmean_lim μ hμ) ?_
    have heq : (fun n ↦ P[processIntegral P (Yn n) μ]) =
        fun n ↦ P[processIntegral P (Yn n) (shiftSignedMeasure h μ)] :=
      funext fun n ↦ (hYn_irf n).mean_shift hμ h
    rw [heq]; exact hmean_lim (shiftSignedMeasure h μ) (hμ.shift h)
  · refine tendsto_nhds_unique (hcov_lim μ₁ μ₂ hμ₁ hμ₂) ?_
    have heq : (fun n ↦ cov[processIntegral P (Yn n) μ₁, processIntegral P (Yn n) μ₂; P]) =
        fun n ↦ cov[processIntegral P (Yn n) (shiftSignedMeasure h μ₁),
          processIntegral P (Yn n) (shiftSignedMeasure h μ₂); P] :=
      funext fun n ↦ (hYn_irf n).cov_shift hμ₁ hμ₂ h
    rw [heq]
    exact hcov_lim (shiftSignedMeasure h μ₁) (shiftSignedMeasure h μ₂) (hμ₁.shift h) (hμ₂.shift h)

end YaglomSpectralRep

/-! ### 2. Concrete continuous-spectrum Gaussian witness of `HasYaglomSpectralRep` -/

section ConcreteSpectralWitness

private def spectralWitnessLaw : Measure (ℝ × (ℝ × ℝ)) :=
  (gaussianReal 0 1).prod ((gaussianReal 0 1).prod (gaussianReal 0 1))

private instance instIsProbabilityMeasureSpectralWitnessLaw :
    IsProbabilityMeasure spectralWitnessLaw := by
  unfold spectralWitnessLaw; infer_instance

private lemma memLp_spectralWitness_eval (f : Lp ℂ 2 (gaussianReal 0 1)) :
    MemLp (fun z : ℝ × (ℝ × ℝ) ↦ (f z.1).re * z.2.1 + (f z.1).im * z.2.2) 2
      spectralWitnessLaw := by
  let F₀ : Measure ℝ := gaussianReal 0 1
  let G₂ : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
  have hf_re : MemLp (fun ω : ℝ ↦ (f ω).re) 2 F₀ := Complex.reCLM.comp_memLp f
  have hf_im : MemLp (fun ω : ℝ ↦ (f ω).im) 2 F₀ := Complex.imCLM.comp_memLp f
  have hprod_mem (u : ℝ → ℝ) (v : ℝ × ℝ → ℝ) (hu : MemLp u 2 F₀) (hv : MemLp v 2 G₂) :
      MemLp (fun z : ℝ × (ℝ × ℝ) ↦ u z.1 * v z.2) 2 (F₀.prod G₂) := by
    have hmeas : AEStronglyMeasurable (fun z : ℝ × (ℝ × ℝ) ↦ u z.1 * v z.2) (F₀.prod G₂) :=
      (hu.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
        (hv.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
    rw [memLp_two_iff_integrable_sq hmeas]
    have hsq : (fun z : ℝ × (ℝ × ℝ) ↦ (u z.1 * v z.2) ^ 2) =
        fun z : ℝ × (ℝ × ℝ) ↦ (u z.1 ^ 2) * (v z.2 ^ 2) := by ext z; ring
    rw [hsq]
    exact ((memLp_two_iff_integrable_sq hu.aestronglyMeasurable).mp hu).mul_prod
      ((memLp_two_iff_integrable_sq hv.aestronglyMeasurable).mp hv)
  exact (hprod_mem _ _ hf_re ((memLp_id_gaussianReal 2).comp_fst (gaussianReal 0 1))).add
    (hprod_mem _ _ hf_im ((memLp_id_gaussianReal 2).comp_snd (gaussianReal 0 1)))

private lemma norm_sq_spectralWitness_eval (f : Lp ℂ 2 (gaussianReal 0 1)) :
    ‖(memLp_spectralWitness_eval f).toLp
      (fun z : ℝ × (ℝ × ℝ) ↦ (f z.1).re * z.2.1 + (f z.1).im * z.2.2)‖ ^ 2 = ‖f‖ ^ 2 := by
  let F₀ : Measure ℝ := gaussianReal 0 1
  let G₂ : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
  have hg_sq : (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1) = 1 := by
    have hvar := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_sub (memLp_id_gaussianReal 2)] at hvar
    have hm : (∫ x : ℝ, id x ∂gaussianReal 0 1) = 0 := integral_id_gaussianReal
    rw [hm] at hvar
    simpa [Pi.pow_apply] using hvar
  have hg1_sq : (∫ g : ℝ × ℝ, g.1 ^ 2 ∂G₂) = 1 := by
    have hfn : (fun g : ℝ × ℝ ↦ g.1 ^ 2) = fun g ↦ (g.1 ^ 2) * (1 : ℝ) := by ext g; ring
    dsimp only [G₂]
    rw [hfn, MeasureTheory.integral_prod_mul (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
      (fun x : ℝ ↦ x ^ 2) (fun _ : ℝ ↦ (1 : ℝ)), hg_sq]
    simp
  have hg2_sq : (∫ g : ℝ × ℝ, g.2 ^ 2 ∂G₂) = 1 := by
    have hfn : (fun g : ℝ × ℝ ↦ g.2 ^ 2) = fun g ↦ (1 : ℝ) * (g.2 ^ 2) := by ext g; ring
    dsimp only [G₂]
    rw [hfn, MeasureTheory.integral_prod_mul (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
      (fun _ : ℝ ↦ (1 : ℝ)) (fun y : ℝ ↦ y ^ 2), hg_sq]
    simp
  have hg12 : (∫ g : ℝ × ℝ, g.1 * g.2 ∂G₂) = 0 := by
    dsimp only [G₂]
    rw [MeasureTheory.integral_prod_mul (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
      (fun x : ℝ ↦ x) (fun y : ℝ ↦ y), integral_id_gaussianReal, mul_zero]
  have hL :
      ‖(memLp_spectralWitness_eval f).toLp
        (fun z : ℝ × (ℝ × ℝ) ↦ (f z.1).re * z.2.1 + (f z.1).im * z.2.2)‖ ^ 2 =
        ∫ z : ℝ × (ℝ × ℝ), ((f z.1).re * z.2.1 + (f z.1).im * z.2.2) ^ 2 ∂F₀.prod G₂ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_spectralWitness_eval f).coeFn_toLp] with z hz
    rw [RCLike.inner_apply, conj_trivial, hz, sq]
  have hR : ‖f‖ ^ 2 = ∫ ω : ℝ, ((f ω).re ^ 2 + (f ω).im ^ 2) ∂F₀ := by
    rw [← Complex.ofReal_inj]
    have hinner := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) f
    rw [L2.inner_def] at hinner
    have hpt (ω : ℝ) : ⟪f ω, f ω⟫_ℂ = (((f ω).re ^ 2 + (f ω).im ^ 2 : ℝ) : ℂ) := by
      rw [RCLike.inner_apply, Complex.mul_conj, Complex.normSq_apply]; push_cast; ring
    simp_rw [hpt] at hinner
    rw [integral_complex_ofReal] at hinner
    simpa using hinner.symm
  rw [hL, hR]
  have hf_re : MemLp (fun ω : ℝ ↦ (f ω).re) 2 F₀ := Complex.reCLM.comp_memLp f
  have hf_im : MemLp (fun ω : ℝ ↦ (f ω).im) 2 F₀ := Complex.imCLM.comp_memLp f
  have hg1 : MemLp (fun g : ℝ × ℝ ↦ g.1) 2 G₂ :=
    (memLp_id_gaussianReal 2).comp_fst (gaussianReal 0 1)
  have hg2 : MemLp (fun g : ℝ × ℝ ↦ g.2) 2 G₂ :=
    (memLp_id_gaussianReal 2).comp_snd (gaussianReal 0 1)
  have h1 : Integrable (fun z : ℝ × (ℝ × ℝ) ↦ (f z.1).re ^ 2 * z.2.1 ^ 2) (F₀.prod G₂) :=
    ((memLp_two_iff_integrable_sq hf_re.aestronglyMeasurable).mp hf_re).mul_prod
      ((memLp_two_iff_integrable_sq hg1.aestronglyMeasurable).mp hg1)
  have h2 : Integrable (fun z : ℝ × (ℝ × ℝ) ↦ (f z.1).im ^ 2 * z.2.2 ^ 2) (F₀.prod G₂) :=
    ((memLp_two_iff_integrable_sq hf_im.aestronglyMeasurable).mp hf_im).mul_prod
      ((memLp_two_iff_integrable_sq hg2.aestronglyMeasurable).mp hg2)
  have h12 : Integrable (fun z : ℝ × (ℝ × ℝ) ↦
      (f z.1).re ^ 2 * z.2.1 ^ 2 + (f z.1).im ^ 2 * z.2.2 ^ 2) (F₀.prod G₂) := h1.add h2
  have h3 : Integrable (fun z : ℝ × (ℝ × ℝ) ↦
      (2 * ((f z.1).re * (f z.1).im)) * (z.2.1 * z.2.2)) (F₀.prod G₂) :=
    ((hf_re.integrable_mul hf_im).const_mul 2).mul_prod (hg1.integrable_mul hg2)
  have hexp :
      (fun z : ℝ × (ℝ × ℝ) ↦ ((f z.1).re * z.2.1 + (f z.1).im * z.2.2) ^ 2) =
        fun z : ℝ × (ℝ × ℝ) ↦
          ((f z.1).re ^ 2 * z.2.1 ^ 2 + (f z.1).im ^ 2 * z.2.2 ^ 2) +
            (2 * ((f z.1).re * (f z.1).im)) * (z.2.1 * z.2.2) := by ext z; ring
  rw [hexp, integral_add h12 h3, integral_add h1 h2,
    MeasureTheory.integral_prod_mul (μ := F₀) (ν := G₂)
      (fun ω : ℝ ↦ (f ω).re ^ 2) (fun g : ℝ × ℝ ↦ g.1 ^ 2),
    MeasureTheory.integral_prod_mul (μ := F₀) (ν := G₂)
      (fun ω : ℝ ↦ (f ω).im ^ 2) (fun g : ℝ × ℝ ↦ g.2 ^ 2),
    MeasureTheory.integral_prod_mul (μ := F₀) (ν := G₂)
      (fun ω : ℝ ↦ 2 * ((f ω).re * (f ω).im)) (fun g : ℝ × ℝ ↦ g.1 * g.2),
    hg1_sq, hg2_sq, hg12, mul_one, mul_one, mul_zero, add_zero,
    ← integral_add ((memLp_two_iff_integrable_sq hf_re.aestronglyMeasurable).mp hf_re)
      ((memLp_two_iff_integrable_sq hf_im.aestronglyMeasurable).mp hf_im)]

/-- Concrete non-degenerate continuous-spectrum Gaussian witness of `HasYaglomSpectralRep` for
every order `d : ℕ`: on `(ℝ × (ℝ × ℝ), gaussianReal 0 1 ⊗ N(0, 1) ⊗ N(0, 1))`, the random-frequency
Gaussian process has continuous non-atomic spectral measure `F = gaussianReal 0 1`,
`HasYaglomSpectralRep`, `IsIRF P X d`, `IsRPSI P X d`, and strictly positive `d`-th increment
variance `0 < structureFn P X d 0 1 1`. -/
theorem exists_continuousSpectrum_hasYaglomSpectralRep (d : ℕ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℝ → Ω → ℝ) (F : Measure ℝ) (_ : IsFiniteMeasure F)
      (Z : Lp ℂ 2 F →ₗᵢ[ℝ] Lp ℝ 2 P) (polyCoeff : Fin (d + 1) → Ω → ℝ),
      F {0} = 0 ∧
      HasYaglomSpectralRep P X d F Z polyCoeff ∧
      (∀ k, polyCoeff k = 0) ∧
      IsIRF P X d ∧
      IsRPSI P X d ∧
      0 < structureFn P X d 0 1 1 := by
  let F₀ : Measure ℝ := gaussianReal 0 1
  have hF₀_0 : F₀ {0} = 0 := by
    have : NullSingletonClass F₀ := ProbabilityTheory.nullSingletonClass_gaussianReal one_ne_zero
    exact measure_singleton 0
  have hF₀_mom : Integrable (fun ω : ℝ ↦ ω ^ (2 * (d - 1))) F₀ := by
    by_cases h0 : 2 * (d - 1) = 0
    · simp [h0]
    · have hmem : MemLp id ((2 * (d - 1) : ℕ) : ℝ≥0∞) F₀ :=
        memLp_id_gaussianReal' (μ := 0) (v := 1) _ (ENNReal.natCast_ne_top _)
      exact (hmem.integrable_norm_pow h0).congr (Filter.Eventually.of_forall fun ω ↦ by
        simp [Real.norm_eq_abs, pow_mul, sq_abs])
  have hF₀_yag : IsYaglomSpectralMeasure d F₀ :=
    isYaglomSpectralMeasure_of_isFiniteMeasure hF₀_0 hF₀_mom
  let Z : Lp ℂ 2 F₀ →ₗᵢ[ℝ] Lp ℝ 2 spectralWitnessLaw :=
    { toFun := fun f ↦
        (memLp_spectralWitness_eval f).toLp
          (fun z : ℝ × (ℝ × ℝ) ↦ (f z.1).re * z.2.1 + (f z.1).im * z.2.2)
      map_add' := fun f g ↦ by
        rw [Lp.ext_iff]
        have hae := Measure.quasiMeasurePreserving_fst (μ := F₀)
          (ν := (gaussianReal 0 1).prod (gaussianReal 0 1))
        filter_upwards [(memLp_spectralWitness_eval (f + g)).coeFn_toLp,
          Lp.coeFn_add ((memLp_spectralWitness_eval f).toLp _)
            ((memLp_spectralWitness_eval g).toLp _),
          (memLp_spectralWitness_eval f).coeFn_toLp,
          (memLp_spectralWitness_eval g).coeFn_toLp, hae.ae (Lp.coeFn_add f g)]
          with z h1 h2 h3 h4 hfg
        rw [h1, h2, Pi.add_apply, h3, h4, hfg, Pi.add_apply, Complex.add_re, Complex.add_im]; ring
      map_smul' := fun c f ↦ by
        rw [Lp.ext_iff]
        have hae := Measure.quasiMeasurePreserving_fst (μ := F₀)
          (ν := (gaussianReal 0 1).prod (gaussianReal 0 1))
        filter_upwards [(memLp_spectralWitness_eval (c • f)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_spectralWitness_eval f).toLp _),
          (memLp_spectralWitness_eval f).coeFn_toLp,
          hae.ae (Lp.coeFn_smul c f)] with z h1 h2 h3 hcf
        simp only [RingHom.id_apply]
        rw [h1, h2, Pi.smul_apply, h3, hcf, Pi.smul_apply, Complex.real_smul, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, smul_eq_mul]; ring
      norm_map' := fun f ↦ by
        change ‖(memLp_spectralWitness_eval f).toLp _‖ = ‖f‖
        have hsq := norm_sq_spectralWitness_eval f
        nlinarith [norm_nonneg ((memLp_spectralWitness_eval f).toLp
          (fun z : ℝ × (ℝ × ℝ) ↦ (f z.1).re * z.2.1 + (f z.1).im * z.2.2)), norm_nonneg f] }
  have hmean_Z (f : Lp ℂ 2 F₀) : spectralWitnessLaw[Z f] = 0 := by
    change (∫ z, (memLp_spectralWitness_eval f).toLp _ z ∂spectralWitnessLaw) = 0
    rw [integral_congr_ae (memLp_spectralWitness_eval f).coeFn_toLp]
    let G₂ : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
    have hf_re : Integrable (fun ω : ℝ ↦ (f ω).re) F₀ :=
      (Complex.reCLM.comp_memLp f).integrable one_le_two
    have hf_im : Integrable (fun ω : ℝ ↦ (f ω).im) F₀ :=
      (Complex.imCLM.comp_memLp f).integrable one_le_two
    have hg1 : Integrable (fun g : ℝ × ℝ ↦ g.1) G₂ :=
      ((memLp_id_gaussianReal 2).comp_fst (gaussianReal 0 1)).integrable one_le_two
    have hg2 : Integrable (fun g : ℝ × ℝ ↦ g.2) G₂ :=
      ((memLp_id_gaussianReal 2).comp_snd (gaussianReal 0 1)).integrable one_le_two
    have h1 : (∫ g : ℝ × ℝ, g.1 ∂G₂) = 0 := by
      have hfn : (fun g : ℝ × ℝ ↦ g.1) = fun g ↦ g.1 * (1 : ℝ) := by ext g; ring
      dsimp only [G₂]
      rw [hfn, MeasureTheory.integral_prod_mul (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
        (fun x : ℝ ↦ x) (fun _ : ℝ ↦ (1 : ℝ)), integral_id_gaussianReal, zero_mul]
    have h2 : (∫ g : ℝ × ℝ, g.2 ∂G₂) = 0 := by
      have hfn : (fun g : ℝ × ℝ ↦ g.2) = fun g ↦ (1 : ℝ) * g.2 := by ext g; ring
      dsimp only [G₂]
      rw [hfn, MeasureTheory.integral_prod_mul (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
        (fun _ : ℝ ↦ (1 : ℝ)) (fun y : ℝ ↦ y), integral_id_gaussianReal, mul_zero]
    change (∫ z : ℝ × (ℝ × ℝ), (f z.1).re * z.2.1 + (f z.1).im * z.2.2 ∂F₀.prod G₂) = 0
    rw [integral_add (hf_re.mul_prod hg1) (hf_im.mul_prod hg2),
      MeasureTheory.integral_prod_mul (μ := F₀) (ν := G₂)
        (fun ω : ℝ ↦ (f ω).re) (fun g : ℝ × ℝ ↦ g.1),
      MeasureTheory.integral_prod_mul (μ := F₀) (ν := G₂)
        (fun ω : ℝ ↦ (f ω).im) (fun g : ℝ × ℝ ↦ g.2),
      h1, h2, mul_zero, mul_zero, add_zero]
  let X : ℝ → (ℝ × (ℝ × ℝ)) → ℝ :=
    fun t ↦ ⇑(Z ((hF₀_yag.memLp_yaglomKernel t).toLp (yaglomKernel d t)))
  let polyCoeff : Fin (d + 1) → (ℝ × (ℝ × ℝ)) → ℝ := fun _ _ ↦ 0
  have hpoly0 (k : Fin (d + 1)) : (memLp_const (0 : ℝ)).toLp (polyCoeff k) =
      (0 : Lp ℝ 2 spectralWitnessLaw) := by
    rw [Lp.ext_iff]
    exact ((memLp_const (0 : ℝ)).coeFn_toLp).trans (Lp.coeFn_zero ℝ 2 spectralWitnessLaw).symm
  have hrep : HasYaglomSpectralRep spectralWitnessLaw X d F₀ Z polyCoeff :=
    { spectralMeasure := hF₀_yag
      memLp := fun t ↦ Lp.memLp _
      polyCoeff_memLp := fun _ ↦ memLp_const 0
      mean_Z := hmean_Z
      orthogonal_polyCoeff := fun k f ↦ by rw [hpoly0 k, inner_zero_right]
      repr := fun t ↦ by
        simp_rw [hpoly0, smul_zero, Finset.sum_const_zero, add_zero]
        exact Lp.ext_iff.mpr (coeFn_processToL2 (Lp.memLp _)) }
  have hirf : IsIRF spectralWitnessLaw X d := hrep.isIRF_of_companion (fun _ ↦ rfl)
  have hsf_pos : 0 < structureFn spectralWitnessLaw X d 0 1 1 := by
    rw [hrep.structureFn_eq_of_polyCoeff_top_zero rfl 0 1 1]
    have hintegrand (ω : ℝ) :
        Complex.exp (Complex.I * (ω : ℂ) * ((0 : ℝ) : ℂ)) *
            (1 - Complex.exp (-Complex.I * (ω : ℂ) * ((1 : ℝ) : ℂ))) ^ d *
            (1 - Complex.exp (Complex.I * (ω : ℂ) * ((1 : ℝ) : ℂ))) ^ d =
          ((‖1 - Complex.exp (-Complex.I * (ω : ℂ))‖ ^ (2 * d) : ℝ) : ℂ) := by
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, Complex.ofReal_one,
        mul_one]
      rw [← mul_pow]
      have hconj : 1 - Complex.exp (Complex.I * (ω : ℂ)) =
          starRingEnd ℂ (1 - Complex.exp (-Complex.I * (ω : ℂ))) := by
        rw [map_sub, map_one, ← Complex.exp_conj]; congr 2; simp [Complex.conj_I]
      rw [hconj, Complex.mul_conj', pow_mul]
      push_cast; rfl
    simp_rw [hintegrand]
    rw [integral_complex_ofReal, Complex.ofReal_re]
    have hnn (ω : ℝ) : 0 ≤ ‖1 - Complex.exp (-Complex.I * (ω : ℂ))‖ ^ (2 * d) := by positivity
    have hint : Integrable (fun ω : ℝ ↦ ‖1 - Complex.exp (-Complex.I * (ω : ℂ))‖ ^ (2 * d)) F₀ :=
      Integrable.of_bound (by fun_prop : Continuous _).aestronglyMeasurable (2 ^ (2 * d))
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (hnn ω)]
          have hle2 : ‖1 - Complex.exp (-Complex.I * (ω : ℂ))‖ ≤ 2 := by
            have heq : -Complex.I * (ω : ℂ) = ((-ω : ℝ) : ℂ) * Complex.I := by push_cast; ring
            linarith [norm_sub_le (1 : ℂ) (Complex.exp (-Complex.I * (ω : ℂ))),
              show ‖Complex.exp (-Complex.I * (ω : ℂ))‖ = 1 by
                rw [heq, Complex.norm_exp_ofReal_mul_I], norm_one (α := ℂ)]
          exact pow_le_pow_left₀ (norm_nonneg _) hle2 (2 * d))
    let I : Set ℝ := Set.Icc (Real.pi / 2) Real.pi
    have hIcc_pos : 0 < ∫ ω in I, ‖1 - Complex.exp (-Complex.I * (ω : ℂ))‖ ^ (2 * d) ∂F₀ := by
      have hlow (ω : ℝ) (hω : ω ∈ I) :
          (1 : ℝ) ≤ ‖1 - Complex.exp (-Complex.I * (ω : ℂ))‖ ^ (2 * d) := by
        have hre : (1 - Complex.exp (-Complex.I * (ω : ℂ))).re = 1 - Real.cos ω := by
          have heq : -Complex.I * (ω : ℂ) = ((-ω : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [Complex.sub_re, Complex.one_re, heq, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
        have hcos : Real.cos ω ≤ 0 :=
          Real.cos_nonpos_of_pi_div_two_le_of_le hω.1 (by linarith [hω.2, Real.pi_pos])
        have h1_le : (1 : ℝ) ≤ ‖1 - Complex.exp (-Complex.I * (ω : ℂ))‖ :=
          (by linarith : (1 : ℝ) ≤ 1 - Real.cos ω).trans (hre ▸ Complex.re_le_norm _)
        exact one_le_pow₀ h1_le
      have hmeas_pos : 0 < F₀.real I := by
        rw [measureReal_def]
        refine ENNReal.toReal_pos (ne_of_gt ?_) (measure_ne_top F₀ _)
        rw [ProbabilityTheory.gaussianReal_apply 0 one_ne_zero,
          setLIntegral_pos_iff (ProbabilityTheory.measurable_gaussianPDF 0 1)]
        have hsupp : Function.support (gaussianPDF 0 1) ∩ I = I := by
          ext x
          have hpos : 0 < gaussianPDF 0 1 x := by
            rw [ProbabilityTheory.gaussianPDF, ENNReal.ofReal_pos]
            exact ProbabilityTheory.gaussianPDFReal_pos 0 1 x one_ne_zero
          simp only [Set.mem_inter_iff, Function.mem_support, ne_eq, hpos.ne', not_false_eq_true,
            true_and]
        rw [hsupp, Real.volume_Icc, ENNReal.ofReal_pos]
        linarith [Real.pi_pos]
      calc
        0 < (1 : ℝ) * F₀.real I := by linarith
        _ = ∫ _ in I, (1 : ℝ) ∂F₀ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ ω in I, ‖1 - Complex.exp (-Complex.I * (ω : ℂ))‖ ^ (2 * d) ∂F₀ :=
            setIntegral_mono_on (integrableOn_const (by simp)) hint.integrableOn
              measurableSet_Icc hlow
    exact lt_of_lt_of_le hIcc_pos (setIntegral_le_integral hint (Filter.Eventually.of_forall hnn))
  exact ⟨ℝ × (ℝ × ℝ), inferInstance, spectralWitnessLaw, inferInstance, X, F₀, inferInstance,
    Z, polyCoeff, hF₀_0, hrep, fun _ ↦ rfl, hirf, hirf.isRPSI, hsf_pos⟩

end ConcreteSpectralWitness

end Papers.arxiv_2501_15680

end
