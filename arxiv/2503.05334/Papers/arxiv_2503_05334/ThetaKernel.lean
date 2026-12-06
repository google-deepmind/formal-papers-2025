module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyang Ye, Josef Dick, Xiaoqun Wang, "A
   median QMC method for unbounded integrands over $$\mathbb {R}^{s}$$ in weighted unanchored
   Sobolev spaces", arXiv:2503.05334, https://arxiv.org/abs/2503.05334, DOI:
   https://doi.org/10.1007/s00211-026-01548-0. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Embedding
public import Papers.arxiv_2503_05334.LatticeFourier
public import Papers.arxiv_2503_05334.LatticeRule
public import Papers.arxiv_2503_05334.SobolevSpace

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Topology.Order.IntermediateValue

/-!
# Coordinate Kernel, Fourier Expansion, and CBC Algorithm

This module develops the regularized coordinate kernel $\theta_j$, its three-term improper
integral split under tail integrability of $\psi_j^{-2}$, the componentwise worst-case error
formula `Eq. (2.5)`, the Fourier coefficients $\widehat{\theta}_j(h)$ and their strict
positivity, the Nichols--Kuo modular congruence formula (`Lemma 3.1`, `Eq. (3.2)`),
positivity of the shift-averaged squared worst-case error, and the component-by-component (CBC)
generating vector construction (`Algorithm 1`).

## Main declarations

* `thetaKernel`, `integrable_thetaKernel_integrand`, `thetaKernel_eq_three_integrals`,
  `shiftAvgWorstCaseErrorSq_eq_sum_thetaKernel`: regularized coordinate kernel $\theta_j$, its
  three-term split under tail integrability of $\psi_j^{-2}$, and `Eq. (2.5)`.
* `thetaFourierCoeff`, `thetaFourierCoeff_ne_zero`, `thetaFourierCoeff_pos`,
  `hasSum_thetaFourierCoeff`, `summable_thetaFourierCoeff`, `thetaKernel_eq_tsum_fourier`,
  `summable_thetaFourierCoeff_prod_latticeDotZero`, `shiftAvgWorstCaseErrorSq_eq_tsum_fourier`,
  `shiftAvgWorstCaseErrorSq_pos`: Fourier coefficients $\widehat{\theta}_j(h)$, their Parseval
  identity and strict positivity, the Nichols--Kuo lemma `Eq. (3.2)`, and strict positivity of
  `shiftAvgWorstCaseErrorSq`.
* `cbcPrefixPsi`, `cbcPrefixWeights`, `cbcPrefixVector`, `cbcGeneratingVector`,
  `cbcGeneratingVector_mem_coprimeVectors`, `cbcGeneratingVector_zero`,
  `cbcGeneratingVector_minimizer`: formalization of `Algorithm 1` and
  stepwise optimality of the CBC generating vector.

## Source correspondence

Corresponds to Section 2.2 (`Algorithm 1` and `Eqs. (2.5)–(2.6)`) and Section 3 (`Lemma 3.1` /
`Eq. (3.2)`) of `median_main.tex`. Under the standing weight condition `StrongerCondition`, the
combined integrand in `thetaKernel` is unconditionally integrable for every $u \in [0, 1]$, whereas
the three individual improper integrals in the split formula `thetaKernel_eq_three_integrals` need
not converge separately unless $\psi_j^{-2}$ is integrable on $[0, \infty)$.
-/

public section

noncomputable section

open scoped BigOperators ENNReal InnerProductSpace
open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2503_05334

/-! ### Part 1: Coordinate Kernel `thetaKernel` and `Eq. (2.5)` -/

section ThetaKernel

/-- At $u = 1$, `shiftWindow p 1 = p * (1 - p)` for $p \in [0, 1]$. -/
@[simp]
theorem shiftWindow_one {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    shiftWindow p 1 = p * (1 - p) := by
  rw [shiftWindow_def, sub_self, sub_zero, max_eq_right (sub_nonpos.mpr hp.2), max_eq_left hp.1,
    zero_add]; ring

/-- Uniform bound on the shift-overlap kernel over the closed unit square:
for $p, u \in [0, 1]$, `|shiftWindow p u| ≤ p * (1 - p)`. -/
theorem abs_shiftWindow_le_of_mem_Icc {p u : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    (hu : u ∈ Icc (0 : ℝ) 1) : |shiftWindow p u| ≤ p * (1 - p) := by
  rcases eq_or_lt_of_le hu.2 with rfl | hu1
  · rw [shiftWindow_one hp, abs_of_nonneg (mul_nonneg hp.1 (sub_nonneg.mpr hp.2))]
  · simpa only [Int.fract_eq_self.mpr ⟨hu.1, hu1⟩] using abs_shiftWindow_le hp u

/-- Regularized coordinate kernel factor $\theta_j(u)$:
$\theta_j(u) = \int_{\mathbb{R}} \frac{\mathrm{shiftWindow}(\Phi(t), u)}{\psi_j^2(t)}\,dt$. -/
@[nolint defsWithUnderscore]
def thetaKernel (φ ψj : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ t, shiftWindow (cdf (densityMeasure φ) t) u / (ψj t) ^ 2

/-- Definitional equation for `thetaKernel`. -/
lemma thetaKernel_def (φ ψj : ℝ → ℝ) (u : ℝ) :
    thetaKernel φ ψj u = ∫ t, shiftWindow (cdf (densityMeasure φ) t) u / (ψj t) ^ 2 := by rfl

/-- Under `StrongerCondition`, the integrand of `thetaKernel φ (ψ j) u` is unconditionally
integrable on $\mathbb{R}$ for every $u \in [0, 1]$. -/
theorem integrable_thetaKernel_integrand {s : ℕ} {φ : ℝ → ℝ} {ψ : Fin s → ℝ → ℝ}
    [IsProbDensity φ] [IsPositiveWeight ψ] [StrongerCondition φ ψ] (j : Fin s) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) :
    Integrable (fun t ↦ shiftWindow (cdf (densityMeasure φ) t) u / (ψ j t) ^ 2) := by
  have hcdf := (continuous_cdf_densityMeasure φ).measurable
  have hm : AEStronglyMeasurable
      (fun t ↦ shiftWindow (cdf (densityMeasure φ) t) u / (ψ j t) ^ 2) volume := by
    simp only [shiftWindow_def]
    exact (((((hcdf.sub measurable_const).max measurable_const).add
      ((hcdf.sub measurable_const).max measurable_const)).sub (hcdf.pow_const 2)).div
      ((IsPositiveWeight.measurable (ψ := ψ) j).pow_const 2)).aestronglyMeasurable
  refine (integrable_sobolevL2Const (φ := φ) (ψ := ψ) j).mono' hm (ae_of_all _ fun t ↦ ?_)
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg (ψ j t))]
  exact div_le_div_of_nonneg_right
    (abs_shiftWindow_le_of_mem_Icc ⟨cdf_densityMeasure_nonneg φ t, cdf_densityMeasure_le_one φ t⟩
      hu) (sq_nonneg _)

/-- At $u = 0$, `thetaKernel φ (ψ j) 0 = sobolevL2Const φ (ψ j)`. -/
@[simp]
theorem thetaKernel_zero (φ ψj : ℝ → ℝ) : thetaKernel φ ψj 0 = sobolevL2Const φ ψj := by
  rw [thetaKernel_def, sobolevL2Const_def]
  exact integral_congr_ae (ae_of_all _ fun t ↦ by
    dsimp only
    rw [shiftWindow_zero ⟨cdf_densityMeasure_nonneg φ t, cdf_densityMeasure_le_one φ t⟩])

/-- At $u = 1$, `thetaKernel φ (ψ j) 1 = sobolevL2Const φ (ψ j)`. -/
@[simp]
theorem thetaKernel_one (φ ψj : ℝ → ℝ) : thetaKernel φ ψj 1 = sobolevL2Const φ ψj := by
  rw [thetaKernel_def, sobolevL2Const_def]
  exact integral_congr_ae (ae_of_all _ fun t ↦ by
    dsimp only; rw [shiftWindow_one ⟨cdf_densityMeasure_nonneg φ t, cdf_densityMeasure_le_one φ t⟩])

/-- Three-term improper integral representation of $\theta_j(u)$ for $u \in (0, 1)$, valid when
$\psi_j^{-2}$ is integrable on $[0, \infty)$ (in addition to `StrongerCondition`). -/
theorem thetaKernel_eq_three_integrals {s : ℕ} {φ : ℝ → ℝ} {ψ : Fin s → ℝ → ℝ}
    [IsProbDensity φ] [IsPositiveWeight ψ] [StrongerCondition φ ψ] (j : Fin s) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1)
    (hψ_int : IntegrableOn (fun t ↦ (ψ j t) ^ (-2 : ℤ)) (Ici 0) volume) :
    thetaKernel φ (ψ j) u =
      (∫ t in Ici ((densityMeasure φ).quantile u),
        (cdf (densityMeasure φ) t - u) / (ψ j t) ^ 2) +
      (∫ t in Ici ((densityMeasure φ).quantile (1 - u)),
        (cdf (densityMeasure φ) t - 1 + u) / (ψ j t) ^ 2) -
      ∫ t, (cdf (densityMeasure φ) t) ^ 2 / (ψ j t) ^ 2 := by
  have hinv_eq : (fun t ↦ (ψ j t) ^ (-2 : ℤ)) = fun t ↦ 1 / (ψ j t) ^ 2 := by
    ext t; simp [zpow_neg, one_div]
  rw [hinv_eq] at hψ_int
  have hcdf_Ici0 : IntegrableOn (fun t ↦ cdf (densityMeasure φ) t / (ψ j t) ^ 2) (Ici 0) volume :=
    (hψ_int.sub (StrongerCondition.integrableOn_Ici (φ := φ) (ψ := ψ) j 0)).congr_fun
      (fun t _ ↦ by simp only [Pi.sub_apply]; ring) measurableSet_Ici
  have hcdf_univ : Integrable (fun t ↦ cdf (densityMeasure φ) t / (ψ j t) ^ 2) := by
    rw [← integrableOn_univ, ← Iic_union_Ici (a := (0 : ℝ))]
    exact integrableOn_union.mpr
      ⟨StrongerCondition.integrableOn_Iic (φ := φ) (ψ := ψ) j 0, hcdf_Ici0⟩
  have hcdf_sq_univ : Integrable (fun t ↦ (cdf (densityMeasure φ) t) ^ 2 / (ψ j t) ^ 2) := by
    refine hcdf_univ.mono' (((continuous_cdf_densityMeasure φ).measurable.pow_const 2).div
        ((IsPositiveWeight.measurable (ψ := ψ) j).pow_const 2)).aestronglyMeasurable
      (ae_of_all _ fun t ↦ ?_)
    have h0 := cdf_densityMeasure_nonneg φ t; have h1 := cdf_densityMeasure_le_one φ t
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg _)
  have hinv_Ici : ∀ c : ℝ, IntegrableOn (fun t ↦ 1 / (ψ j t) ^ 2) (Ici c) volume := fun c ↦ by
    rcases le_or_gt 0 c with hc | hc
    · exact hψ_int.mono_set (Ici_subset_Ici.mpr hc)
    · have hIcc : IntegrableOn (fun t ↦ 1 / (ψ j t) ^ 2) (Icc c 0) volume := by
        simpa [hinv_eq] using integrableOn_inv_sq_Icc (φ := φ) (ψ := ψ) j c 0
      exact (hIcc.union hψ_int).mono_set fun t ht ↦
        (le_or_gt t 0).elim (fun ht0 ↦ Or.inl ⟨Set.mem_Ici.mp ht, ht0⟩) (fun ht0 ↦ Or.inr ht0.le)
  set q₁ := (densityMeasure φ).quantile u; set q₂ := (densityMeasure φ).quantile (1 - u)
  have hu' : 1 - u ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hu.2, by linarith [hu.1]⟩
  have hint1 : IntegrableOn (fun t ↦ (cdf (densityMeasure φ) t - u) / (ψ j t) ^ 2)
      (Ici q₁) volume := by
    rw [show (fun t ↦ (cdf (densityMeasure φ) t - u) / (ψ j t) ^ 2) =
        fun t ↦ cdf (densityMeasure φ) t / (ψ j t) ^ 2 - u * (1 / (ψ j t) ^ 2) from
      funext fun _ ↦ by ring]
    exact hcdf_univ.integrableOn.sub ((hinv_Ici q₁).const_mul u)
  have hint2 : IntegrableOn (fun t ↦ (cdf (densityMeasure φ) t - 1 + u) / (ψ j t) ^ 2)
      (Ici q₂) volume := by
    rw [show (fun t ↦ (cdf (densityMeasure φ) t - 1 + u) / (ψ j t) ^ 2) =
        fun t ↦ cdf (densityMeasure φ) t / (ψ j t) ^ 2 - (1 - u) * (1 / (ψ j t) ^ 2) from
      funext fun _ ↦ by ring]
    exact hcdf_univ.integrableOn.sub ((hinv_Ici q₂).const_mul (1 - u))
  have hmax1 : ∀ t : ℝ, max (cdf (densityMeasure φ) t - u) 0 / (ψ j t) ^ 2 =
      (Ici q₁).indicator (fun t ↦ (cdf (densityMeasure φ) t - u) / (ψ j t) ^ 2) t := fun t ↦ by
    by_cases ht : q₁ ≤ t
    · rw [indicator_of_mem (Set.mem_Ici.mpr ht), max_eq_left
        (sub_nonneg.mpr ((Measure.quantile_le_iff (densityMeasure φ) hu.1 hu.2).mp ht))]
    · have hlt := (Measure.lt_quantile_iff (densityMeasure φ) hu.1 hu.2).mp (not_le.mp ht)
      rw [indicator_of_notMem (by simpa [Set.mem_Ici] using ht),
        max_eq_right (by linarith), zero_div]
  have hmax2 : ∀ t : ℝ, max (cdf (densityMeasure φ) t - (1 - u)) 0 / (ψ j t) ^ 2 =
      (Ici q₂).indicator (fun t ↦ (cdf (densityMeasure φ) t - 1 + u) / (ψ j t) ^ 2) t := fun t ↦ by
    by_cases ht : q₂ ≤ t
    · rw [indicator_of_mem (Set.mem_Ici.mpr ht), max_eq_left
        (sub_nonneg.mpr ((Measure.quantile_le_iff (densityMeasure φ) hu'.1 hu'.2).mp ht))]
      congr 1; ring
    · have hlt := (Measure.lt_quantile_iff (densityMeasure φ) hu'.1 hu'.2).mp (not_le.mp ht)
      rw [indicator_of_notMem (by simpa [Set.mem_Ici] using ht),
        max_eq_right (by linarith), zero_div]
  have hi1 := hint1.integrable_indicator measurableSet_Ici
  have hi2 := hint2.integrable_indicator measurableSet_Ici
  rw [thetaKernel_def, show (fun t : ℝ ↦ shiftWindow (cdf (densityMeasure φ) t) u / (ψ j t) ^ 2) =
      fun t ↦ (Ici q₁).indicator (fun t ↦ (cdf (densityMeasure φ) t - u) / (ψ j t) ^ 2) t +
        (Ici q₂).indicator (fun t ↦ (cdf (densityMeasure φ) t - 1 + u) / (ψ j t) ^ 2) t -
        (cdf (densityMeasure φ) t) ^ 2 / (ψ j t) ^ 2 from
      funext fun t ↦ by rw [← hmax1 t, ← hmax2 t, shiftWindow_def]; ring,
    integral_sub _ hcdf_sq_univ, integral_add hi1 hi2,
    integral_indicator measurableSet_Ici, integral_indicator measurableSet_Ici]
  exact hi1.add hi2

/-- One-dimensional shift-average identity connecting the quantile-composed kernel factor
`etaFactor` to `thetaKernel`:
`∫ Δ in [0, 1), etaFactor φ (ψ j) (Φ⁻¹(fract(Δ + u))) (Φ⁻¹(Δ)) = thetaKernel φ (ψ j) (fract u)`. -/
theorem integral_etaFactor_quantile_fract_add {s : ℕ} {φ : ℝ → ℝ} {ψ : Fin s → ℝ → ℝ}
    [IsProbDensity φ] [IsPositiveWeight ψ] [StrongerCondition φ ψ] (j : Fin s) (u : ℝ) :
    ∫ Δ in Ico (0 : ℝ) 1,
        etaFactor φ (ψ j) ((densityMeasure φ).quantile (Int.fract (Δ + u)))
          ((densityMeasure φ).quantile Δ) =
      thetaKernel φ (ψ j) (Int.fract u) := by
  let ν := densityMeasure φ
  let G : ℝ × ℝ → ℝ := fun p ↦
    (cdf ν p.2 - if ν.quantile (Int.fract (p.1 + u)) ≤ p.2 then 1 else 0) *
    (cdf ν p.2 - if ν.quantile p.1 ≤ p.2 then 1 else 0) / (ψ j p.2) ^ 2
  have hG_int : Integrable G (((volume : Measure ℝ).restrict (Ico (0 : ℝ) 1)).prod volume) := by
    rw [(Measure.restrict_congr_set Ioo_ae_eq_Ico).symm]
    exact integrable_kernelProd_measurePreserving (φ := φ) (ψ := ψ) j
      (fun Δ ↦ ν.quantile (Int.fract (Δ + u))) ν.quantile
      ((Measure.measurable_quantile ν).comp (measurable_fract.comp (measurable_id.add_const u)))
      (Measure.measurePreserving_quantile ν)
  simp_rw [etaFactor_def]
  change ∫ Δ in Ico (0 : ℝ) 1, (∫ t, G (Δ, t)) = thetaKernel φ (ψ j) (Int.fract u)
  rw [← integral_prod _ hG_int, integral_prod_symm _ hG_int, thetaKernel_def]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  dsimp only; set p := cdf ν t
  have hp : p ∈ Icc (0 : ℝ) 1 := ⟨cdf_densityMeasure_nonneg φ t, cdf_densityMeasure_le_one φ t⟩
  set v := Int.fract u
  have hv0 : 0 ≤ v := Int.fract_nonneg u; have hv1 : v < 1 := Int.fract_lt_one u
  have hfract_shift : ∀ Δ : ℝ, Int.fract (Δ + u) = Int.fract (Δ + v) := fun Δ ↦ by
    rw [show Δ + u = (Δ + v) + (⌊u⌋ : ℤ) by linarith [Int.floor_add_fract u], Int.fract_add_intCast]
  have hbad_null : (volume : Measure ℝ) ({(0 : ℝ), 1 - v} : Set ℝ) = 0 :=
    ((Set.countable_singleton (1 - v)).insert 0).measure_zero volume
  have hnot : ∀ᵐ Δ ∂(volume : Measure ℝ), Δ ∉ ({(0 : ℝ), 1 - v} : Set ℝ) :=
    ae_iff.mpr (measure_mono_null (fun _ hx ↦ not_not.mp hx) hbad_null)
  have hae_Ico : ∀ᵐ Δ ∂((volume : Measure ℝ).restrict (Ico (0 : ℝ) 1)),
      G (Δ, t) = (p - if Δ ≤ p then (1 : ℝ) else 0) *
        (p - if Int.fract (Δ + u) ≤ p then (1 : ℝ) else 0) / (ψ j t) ^ 2 := by
    rw [ae_restrict_iff' measurableSet_Ico]
    filter_upwards [hnot] with Δ hΔbad hΔIco
    have hΔ0 : 0 < Δ := lt_of_le_of_ne hΔIco.1 (fun h ↦ hΔbad (by simp [h.symm]))
    have hΔ1 : Δ < 1 := hΔIco.2
    have hne_1v : Δ ≠ 1 - v := fun h ↦ hΔbad (by simp [h])
    have hfr0 : 0 < Int.fract (Δ + u) := by
      refine lt_of_le_of_ne (Int.fract_nonneg _) (fun h ↦ ?_)
      rw [hfract_shift] at h
      rcases lt_or_ge (Δ + v) 1 with hlt | hge
      · rw [Int.fract_eq_self.mpr ⟨by linarith, hlt⟩] at h; linarith
      · have hfr : Int.fract (Δ + v) = Δ + v - 1 := by
          rw [Int.fract_eq_iff]; exact ⟨by linarith, by linarith, 1, by ring⟩
        rw [hfr] at h; exact hne_1v (by linarith)
    have hiff₁ : ν.quantile (Int.fract (Δ + u)) ≤ t ↔ Int.fract (Δ + u) ≤ p :=
      Measure.quantile_le_iff ν hfr0 (Int.fract_lt_one _)
    have hiff₂ : ν.quantile Δ ≤ t ↔ Δ ≤ p := Measure.quantile_le_iff ν hΔ0 hΔ1
    dsimp [G]; simp only [hiff₁, hiff₂]; ring
  rw [integral_congr_ae hae_Ico, integral_div, integral_shiftIndicator_mul hp u]

private lemma sum_range_fract_sub_eq {s : ℕ} (N : ℕ) [NeZero N] (φ : ℝ → ℝ)
    (ψ : Fin s → ℝ → ℝ) (z : Fin s → ℕ) (u : Finset (Fin s)) (n : ℕ) (hn : n < N) :
    (∑ m ∈ Finset.range N, ∏ j ∈ u, thetaKernel φ (ψ j)
        (Int.fract (((m : ℝ) - (n : ℝ)) * (z j : ℝ) / (N : ℝ)))) =
      ∑ k ∈ Finset.range N, ∏ j ∈ u,
        thetaKernel φ (ψ j) (Int.fract ((k : ℝ) * (z j : ℝ) / (N : ℝ))) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  refine Finset.sum_bij (fun m _ ↦ (m + N - n) % N)
    (fun m _ ↦ Finset.mem_range.mpr (Nat.mod_lt _ (NeZero.pos N)))
    (fun m₁ hm₁ m₂ hm₂ hmod ↦ ?_) (fun k hk ↦ ?_) (fun m _ ↦ ?_)
  · have hm₁_lt := Finset.mem_range.mp hm₁; have hm₂_lt := Finset.mem_range.mp hm₂
    have hmod_eq : ∀ m, m < N → (m + N - n) % N = if m < n then m + N - n else m - n :=
      fun m hm ↦ by
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt (by omega)
        · rw [show m + N - n = (m - n) + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod_eq m₁ hm₁_lt, hmod_eq m₂ hm₂_lt] at hmod; split_ifs at hmod <;> omega
  · refine ⟨(k + n) % N, Finset.mem_range.mpr (Nat.mod_lt _ (NeZero.pos N)), ?_⟩
    have hk_lt := Finset.mem_range.mp hk
    by_cases hsum : k + n < N
    · rw [Nat.mod_eq_of_lt hsum, show k + n + N - n = k + N by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hk_lt]
    · have hmod : (k + n) % N = k + n - N := by
        conv_lhs => rw [show k + n = (k + n - N) + N by omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod, show k + n - N + N - n = k by omega, Nat.mod_eq_of_lt hk_lt]
  · refine Finset.prod_congr rfl fun j _ ↦ congrArg (thetaKernel φ (ψ j)) ?_
    have hz : ((m : ℤ) - (n : ℤ)) =
        (((m + N - n) % N : ℕ) : ℤ) + ((((m + N - n) / N : ℕ) : ℤ) - 1) * (N : ℤ) := by
      have hnatZ : (((m + N - n) % N : ℕ) : ℤ) +
          (N : ℤ) * (((m + N - n) / N : ℕ) : ℤ) = ((m + N - n : ℕ) : ℤ) := by
        exact_mod_cast Nat.mod_add_div (m + N - n) N
      have hsubZ : ((m + N - n : ℕ) : ℤ) = (m : ℤ) + (N : ℤ) - (n : ℤ) := by omega
      linarith
    have hdiff : ((m : ℝ) - (n : ℝ)) = (((m + N - n) % N : ℕ) : ℝ) +
        (((((m + N - n) / N : ℕ) : ℤ) - 1 : ℤ) : ℝ) * (N : ℝ) := by
      simpa only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast] using
        congrArg (Int.cast (R := ℝ)) hz
    rw [show ((m : ℝ) - (n : ℝ)) * (z j : ℝ) / (N : ℝ) =
        ((((m + N - n) % N : ℕ) : ℝ) * (z j : ℝ) / (N : ℝ)) +
          ((((((m + N - n) / N : ℕ) : ℤ) - 1) * (z j : ℤ) : ℤ) : ℝ) by
      rw [hdiff]; field_simp [hN]; push_cast; ring, Int.fract_add_intCast]

/-- Componentwise kernel formula `Eq. (2.5)` for the shift-averaged squared worst-case
error when $N \ne 0$:
`[e^{sh}_{s,N}(z)]^2 = ∑_{∅ ≠ u ⊆ {1:s}} (γ_u / N) ∑_{n=0}^{N-1} ∏_{j ∈ u} θ_j({n z_j / N})`. -/
theorem shiftAvgWorstCaseErrorSq_eq_sum_thetaKernel {s : ℕ} (N : ℕ) [NeZero N] (φ : ℝ → ℝ)
    (ψ : Fin s → ℝ → ℝ) (γ : Finset (Fin s) → ℝ) [IsProbDensity φ] [IsPositiveWeight ψ]
    [IsPositiveWeights γ] [StrongerCondition φ ψ] (z : Fin s → ℕ) :
    shiftAvgWorstCaseErrorSq N φ ψ γ z =
      ∑ u ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅, (γ u / (N : ℝ)) *
        ∑ n ∈ Finset.range N, ∏ j ∈ u,
          thetaKernel φ (ψ j) (Int.fract ((n : ℝ) * (z j : ℝ) / (N : ℝ))) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [shiftAvgWorstCaseErrorSq_def]
  have hker : (fun Δ : Fin s → ℝ ↦ shiftWorstCaseErrorSq N φ ψ γ z Δ) =
      fun Δ ↦ (N : ℝ)⁻¹ ^ 2 * ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
        ∑ u ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅,
          γ u * ∏ j ∈ u, etaFactor φ (ψ j)
            (invTransform φ (shiftedLatticePoint N z Δ m) j)
            (invTransform φ (shiftedLatticePoint N z Δ n) j) :=
    funext (shiftWorstCaseErrorSq_eq_kernel_sum N z)
  have hint_n : ∀ m n : ℕ, IntegrableOn (fun Δ : Fin s → ℝ ↦
      ∑ u ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅, γ u * ∏ j ∈ u, etaFactor φ (ψ j)
        (invTransform φ (shiftedLatticePoint N z Δ m) j)
        (invTransform φ (shiftedLatticePoint N z Δ n) j)) (QMC.unitCube s) volume := fun m n ↦
    integrable_finsetSum _ fun u _ ↦ (integrableOn_prod_etaFactor_shifted N z m n u).const_mul (γ u)
  rw [hker, integral_const_mul,
    integral_finsetSum (Finset.range N)
      (fun m _ ↦ integrable_finsetSum (Finset.range N) fun n _ ↦ hint_n m n)]
  simp_rw [integral_finsetSum (Finset.range N) (fun n _ ↦ hint_n _ n),
    integral_finsetSum _
      (fun u _ ↦ (integrableOn_prod_etaFactor_shifted N z _ _ u).const_mul (γ u)),
    integral_const_mul]
  have hprod_factor : ∀ (m n : ℕ) (u : Finset (Fin s)),
      (∫ Δ in QMC.unitCube s, ∏ j ∈ u, etaFactor φ (ψ j)
        (invTransform φ (shiftedLatticePoint N z Δ m) j)
        (invTransform φ (shiftedLatticePoint N z Δ n) j)) =
      ∏ j ∈ u, thetaKernel φ (ψ j) (Int.fract (((m : ℝ) - (n : ℝ)) * (z j : ℝ) / (N : ℝ))) := by
    intro m n u
    let g : Fin s → ℝ → ℝ := fun j r ↦
      if j ∈ u then etaFactor φ (ψ j)
        ((densityMeasure φ).quantile (Int.fract ((m : ℝ) * (z j : ℝ) / (N : ℝ) + r)))
        ((densityMeasure φ).quantile (Int.fract ((n : ℝ) * (z j : ℝ) / (N : ℝ) + r)))
      else 1
    have hfactor : (fun Δ : Fin s → ℝ ↦ ∏ j ∈ u, etaFactor φ (ψ j)
          (invTransform φ (shiftedLatticePoint N z Δ m) j)
          (invTransform φ (shiftedLatticePoint N z Δ n) j)) =
        fun Δ : Fin s → ℝ ↦ ∏ j : Fin s, g j (Δ j) := by
      ext Δ; rw [← Finset.prod_filter (p := fun j ↦ j ∈ u)]
      simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, invTransform_apply,
        shiftedLatticePoint_apply]
    have _ : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Ico (0 : ℝ) 1)) := ⟨by simp⟩
    change ∫ Δ, (∏ j ∈ u, _) ∂((volume : Measure (Fin s → ℝ)).restrict (QMC.unitCube s)) = _
    rw [hfactor, volume_restrict_unitCube_eq_pi_Ico, integral_fintype_prod_eq_prod]
    have hcoord : ∀ j : Fin s, (∫ r in Ico (0 : ℝ) 1, g j r) =
        if j ∈ u then thetaKernel φ (ψ j)
          (Int.fract (((m : ℝ) - (n : ℝ)) * (z j : ℝ) / (N : ℝ))) else 1 := fun j ↦ by
      by_cases hj : j ∈ u
      · simp only [g, hj, ↓reduceIte]
        set cm := (m : ℝ) * (z j : ℝ) / (N : ℝ); set cn := (n : ℝ) * (z j : ℝ) / (N : ℝ)
        set umn := ((m : ℝ) - (n : ℝ)) * (z j : ℝ) / (N : ℝ)
        let h_fn : ℝ → ℝ := fun r' ↦ etaFactor φ (ψ j)
          ((densityMeasure φ).quantile (Int.fract (r' + umn))) ((densityMeasure φ).quantile r')
        have h_meas : Measurable h_fn := (measurable_etaFactor j).comp
          (((Measure.measurable_quantile (densityMeasure φ)).comp
            (measurable_fract.comp (measurable_id.add_const umn))).prodMk
            (Measure.measurable_quantile (densityMeasure φ)))
        have hcomp_eq : (fun r : ℝ ↦ etaFactor φ (ψ j)
            ((densityMeasure φ).quantile (Int.fract (cm + r)))
            ((densityMeasure φ).quantile (Int.fract (cn + r)))) =
            fun r ↦ h_fn (Int.fract (r + cn)) := by
          ext r; dsimp [h_fn]
          have hc : cm + r = r + cn + umn := by dsimp [cm, cn, umn]; ring
          have hfl : r + cn + umn = (Int.fract (r + cn) + umn) + (⌊r + cn⌋ : ℤ) := by
            linarith [Int.floor_add_fract (r + cn)]
          rw [hc, hfl, Int.fract_add_intCast, add_comm cn r]
        have hmp := measurePreserving_fractAdd cn
        have heq : ∫ x in Ico (0 : ℝ) 1, h_fn (Int.fract (x + cn)) =
            ∫ y in Ico (0 : ℝ) 1, h_fn y := by
          have hi := integral_map
            (μ := (volume : Measure ℝ).restrict (Ico (0 : ℝ) 1))
            (φ := fun x : ℝ ↦ Int.fract (x + cn))
            hmp.measurable.aemeasurable h_meas.aestronglyMeasurable
          rw [hmp.map_eq] at hi
          exact hi.symm
        rw [hcomp_eq, heq]
        exact integral_etaFactor_quantile_fract_add j umn
      · simp [g, hj, measureReal_def]
    simp_rw [hcoord, Finset.prod_ite_mem, Finset.univ_inter]
  simp_rw [hprod_factor]
  have hswap : (∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
        ∑ u ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅,
          γ u * ∏ j ∈ u, thetaKernel φ (ψ j)
            (Int.fract (((m : ℝ) - (n : ℝ)) * (z j : ℝ) / (N : ℝ)))) =
      ∑ u ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅, γ u *
        ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
          ∏ j ∈ u, thetaKernel φ (ψ j)
            (Int.fract (((m : ℝ) - (n : ℝ)) * (z j : ℝ) / (N : ℝ))) := by
    trans ∑ m ∈ Finset.range N, ∑ u ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅,
        ∑ n ∈ Finset.range N, γ u * ∏ j ∈ u, thetaKernel φ (ψ j)
          (Int.fract (((m : ℝ) - (n : ℝ)) * (z j : ℝ) / (N : ℝ)))
    · congr 1; ext m; exact Finset.sum_comm
    · rw [Finset.sum_comm]
      congr 1; ext u
      rw [Finset.sum_comm, Finset.mul_sum]
      congr 1; ext n
      exact (Finset.mul_sum _ _ _).symm
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hinner : ∀ n ∈ Finset.range N,
      (∑ m ∈ Finset.range N, ∏ j ∈ u, thetaKernel φ (ψ j)
        (Int.fract (((m : ℝ) - (n : ℝ)) * (z j : ℝ) / (N : ℝ)))) =
      ∑ k ∈ Finset.range N, ∏ j ∈ u,
        thetaKernel φ (ψ j) (Int.fract ((k : ℝ) * (z j : ℝ) / (N : ℝ))) :=
    fun n hn ↦ sum_range_fract_sub_eq N φ ψ z u n (Finset.mem_range.mp hn)
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp [hN]

end ThetaKernel

/-! ### Part 2: Fourier Expansion of `thetaKernel`, Positivity, and Nichols--Kuo Lemma -/

section ThetaFourier

/-- Fourier coefficient $\widehat{\theta}_j(h)$ of $\theta_j$: vanishes at $h = 0$, and for
$h \ne 0$ equals
$\frac{1}{\pi^2 h^2} \int_{\mathbb{R}} \frac{\sin^2(\pi h \Phi(t))}{\psi_j^2(t)}\,dt$. -/
@[nolint defsWithUnderscore]
def thetaFourierCoeff (φ ψj : ℝ → ℝ) (h : ℤ) : ℝ :=
  if h = 0 then 0
  else ((Real.pi * (h : ℝ)) ^ 2)⁻¹ *
    ∫ t, (Real.sin (Real.pi * (h : ℝ) * cdf (densityMeasure φ) t)) ^ 2 / (ψj t) ^ 2

/-- Definitional equation for `thetaFourierCoeff`. -/
lemma thetaFourierCoeff_def (φ ψj : ℝ → ℝ) (h : ℤ) :
    thetaFourierCoeff φ ψj h =
      if h = 0 then 0
      else ((Real.pi * (h : ℝ)) ^ 2)⁻¹ *
        ∫ t, (Real.sin (Real.pi * (h : ℝ) * cdf (densityMeasure φ) t)) ^ 2 / (ψj t) ^ 2 := by rfl

/-- The $0$-th Fourier coefficient of `thetaKernel` vanishes. -/
@[simp]
theorem thetaFourierCoeff_zero (φ ψj : ℝ → ℝ) : thetaFourierCoeff φ ψj 0 = 0 := by
  simp [thetaFourierCoeff_def]

/-- Explicit formula for `thetaFourierCoeff φ ψj h` when $h \ne 0$:
$\widehat{\theta}_j(h) = \frac{1}{\pi^2 h^2}
  \int_{\mathbb{R}} \frac{\sin^2(\pi h \Phi(t))}{\psi_j^2(t)}\,dt$. -/
theorem thetaFourierCoeff_ne_zero (φ ψj : ℝ → ℝ) {h : ℤ} (hh : h ≠ 0) :
    thetaFourierCoeff φ ψj h =
      ((Real.pi * (h : ℝ)) ^ 2)⁻¹ *
        ∫ t, (Real.sin (Real.pi * (h : ℝ) * cdf (densityMeasure φ) t)) ^ 2 / (ψj t) ^ 2 := by
  rw [thetaFourierCoeff_def, ite_eq_right_iff.mpr fun H ↦ absurd H hh]

/-- Every Fourier coefficient `thetaFourierCoeff φ ψj h` is nonnegative. -/
theorem thetaFourierCoeff_nonneg (φ ψj : ℝ → ℝ) (h : ℤ) :
    0 ≤ thetaFourierCoeff φ ψj h := by
  rw [thetaFourierCoeff_def]; split_ifs
  · exact le_rfl
  · exact mul_nonneg (inv_nonneg.mpr (sq_nonneg _))
      (integral_nonneg fun t ↦ div_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Symmetry of the Fourier coefficients:
`thetaFourierCoeff φ ψj (-h) = thetaFourierCoeff φ ψj h`. -/
@[simp]
theorem thetaFourierCoeff_neg (φ ψj : ℝ → ℝ) (h : ℤ) :
    thetaFourierCoeff φ ψj (-h) = thetaFourierCoeff φ ψj h := by
  rw [thetaFourierCoeff_def, thetaFourierCoeff_def]
  by_cases hh : h = 0
  · simp [hh]
  · rw [ite_eq_right_iff.mpr (fun H ↦ absurd H (neg_ne_zero.mpr hh)),
      ite_eq_right_iff.mpr (fun H ↦ absurd H hh)]
    push_cast; simp only [mul_neg, neg_sq]
    congr 2; ext t; rw [neg_mul, Real.sin_neg, neg_sq]

private lemma sq_sin_div_pi_sq_le {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) {h : ℤ} (hh : h ≠ 0) :
    (Real.sin (Real.pi * (h : ℝ) * p)) ^ 2 / (Real.pi * (h : ℝ)) ^ 2 ≤ p * (1 - p) := by
  have hsum := hasSum_sq_sin_div_pi_sq hp
  exact hsum.summable.le_tsum (⟨h, hh⟩ : {k : ℤ // k ≠ 0})
    (fun _ _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)) |>.trans_eq hsum.tsum_eq

/-- Integrability of $t \mapsto \sin^2(\pi h \Phi(t)) / \psi_j^2(t)$ on $\mathbb{R}$ under
`StrongerCondition`. -/
theorem integrable_thetaFourierCoeff {s : ℕ} {φ : ℝ → ℝ} {ψ : Fin s → ℝ → ℝ}
    [IsProbDensity φ] [IsPositiveWeight ψ] [StrongerCondition φ ψ] (j : Fin s) (h : ℤ) :
    Integrable (fun t ↦ (Real.sin (Real.pi * (h : ℝ) * cdf (densityMeasure φ) t)) ^ 2 /
      (ψ j t) ^ 2) := by
  by_cases hh : h = 0
  · subst hh; simp
  · have hm : AEStronglyMeasurable (fun t ↦
        (Real.sin (Real.pi * (h : ℝ) * cdf (densityMeasure φ) t)) ^ 2 / (ψ j t) ^ 2) volume :=
      ((((Real.continuous_sin.measurable.comp
        (measurable_const.mul (continuous_cdf_densityMeasure φ).measurable)).pow_const 2).div
        ((IsPositiveWeight.measurable (ψ := ψ) j).pow_const 2))).aestronglyMeasurable
    refine ((integrable_sobolevL2Const (φ := φ) (ψ := ψ) j).const_mul
        ((Real.pi * (h : ℝ)) ^ 2)).mono' hm (ae_of_all _ fun t ↦ ?_)
    have hψ : 0 ≤ (ψ j t) ^ 2 := sq_nonneg _
    have hp : cdf (densityMeasure φ) t ∈ Icc (0 : ℝ) 1 :=
      ⟨cdf_densityMeasure_nonneg φ t, cdf_densityMeasure_le_one φ t⟩
    have hden_pos : 0 < (Real.pi * (h : ℝ)) ^ 2 :=
      sq_pos_of_ne_zero (mul_ne_zero Real.pi_ne_zero (Int.cast_ne_zero.mpr hh))
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hψ)]
    exact (div_le_div_of_nonneg_right ((div_le_iff₀' hden_pos).mp (sq_sin_div_pi_sq_le hp hh))
      hψ).trans_eq (mul_div_assoc _ _ _)

/-- For every nonzero $h \in \mathbb{Z}$, the Fourier coefficient `thetaFourierCoeff φ (ψ j) h` is
strictly positive under `IsProbDensity`, `IsPositiveWeight`, and `StrongerCondition`. -/
theorem thetaFourierCoeff_pos {s : ℕ} {φ : ℝ → ℝ} {ψ : Fin s → ℝ → ℝ}
    [IsProbDensity φ] [IsPositiveWeight ψ] [StrongerCondition φ ψ]
    (j : Fin s) {h : ℤ} (hh : h ≠ 0) :
    0 < thetaFourierCoeff φ (ψ j) h := by
  rw [thetaFourierCoeff_ne_zero φ (ψ j) hh]
  have hden_pos : 0 < ((Real.pi * (h : ℝ)) ^ 2)⁻¹ :=
    inv_pos.mpr (sq_pos_of_ne_zero (mul_ne_zero Real.pi_ne_zero (Int.cast_ne_zero.mpr hh)))
  refine mul_pos hden_pos ?_
  let F : ℝ → ℝ := cdf (densityMeasure φ)
  let g : ℝ → ℝ := fun t ↦ (Real.sin (Real.pi * (h : ℝ) * F t)) ^ 2 / (ψ j t) ^ 2
  have hg_nn : 0 ≤ g := fun t ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)
  rw [integral_pos_iff_support_of_nonneg hg_nn (integrable_thetaFourierCoeff j h)]
  set p₀ : ℝ := 1 / (2 * (h.natAbs : ℝ))
  have hh_pos : (0 : ℝ) < h.natAbs := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hh)
  have hp₀_pos : 0 < p₀ := by dsimp [p₀]; positivity
  have hp₀_lt : p₀ < 1 := by
    have h1 : (1 : ℝ) ≤ h.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hh
    dsimp [p₀]; rw [div_lt_one (by linarith)]; linarith
  obtain ⟨x₀, hx₀⟩ :=
    ((tendsto_cdf_atBot (densityMeasure φ)).eventually (Iio_mem_nhds hp₀_pos)).exists
  obtain ⟨x₁, hx₁⟩ :=
    ((tendsto_cdf_atTop (densityMeasure φ)).eventually (Ioi_mem_nhds hp₀_lt)).exists
  have hx01 : x₀ ≤ x₁ := by
    by_contra hlt
    have hle : F x₁ ≤ F x₀ := (monotone_cdf (densityMeasure φ)) (not_le.mp hlt).le
    linarith
  obtain ⟨c, _, hc⟩ := intermediate_value_Icc hx01
    (continuous_cdf_densityMeasure φ).continuousOn ⟨hx₀.le, hx₁.le⟩
  have hsin_c : Real.sin (Real.pi * (h : ℝ) * F c) ≠ 0 := by
    dsimp only [F]
    rw [hc]
    rcases Int.natAbs_eq h with hpos | hneg
    · have hcast : (h : ℝ) = (h.natAbs : ℝ) :=
        (congrArg (Int.cast (R := ℝ)) hpos).trans (Int.cast_natCast _)
      have harg : Real.pi * (h.natAbs : ℝ) * p₀ = Real.pi / 2 := by
        dsimp [p₀]; field_simp [hh_pos.ne']
      rw [hcast, harg, Real.sin_pi_div_two]
      exact one_ne_zero
    · have hcast : (h : ℝ) = -(h.natAbs : ℝ) :=
        (congrArg (Int.cast (R := ℝ)) hneg).trans (by rw [Int.cast_neg, Int.cast_natCast])
      have harg : Real.pi * -(h.natAbs : ℝ) * p₀ = -(Real.pi / 2) := by
        dsimp [p₀]; field_simp [hh_pos.ne']
      rw [hcast, harg, Real.sin_neg, Real.sin_pi_div_two]
      norm_num
  have hcont_sin : Continuous (fun t ↦ Real.sin (Real.pi * (h : ℝ) * F t)) :=
    Real.continuous_sin.comp (continuous_const.mul (continuous_cdf_densityMeasure φ))
  have hopen : IsOpen {t : ℝ | Real.sin (Real.pi * (h : ℝ) * F t) ≠ 0} :=
    (isClosed_singleton (x := (0 : ℝ))).isOpen_compl.preimage hcont_sin
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hopen c hsin_c
  have hsub : Ioo (c - δ) (c + δ) ⊆ Function.support g := by
    intro t ht
    have hdist : dist t c < δ := by
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hsin_t : Real.sin (Real.pi * (h : ℝ) * F t) ≠ 0 := hball hdist
    have hg_pos : 0 < g t :=
      div_pos (sq_pos_of_ne_zero hsin_t) (sq_pos_of_ne_zero (IsPositiveWeight.pos j t).ne')
    exact hg_pos.ne'
  have hvol_pos : 0 < (volume : Measure ℝ) (Ioo (c - δ) (c + δ)) := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith)
  exact lt_of_lt_of_le hvol_pos (measure_mono hsub)

private def fourierIntegrandReal {s : ℕ} (φ : ℝ → ℝ) (ψ : Fin s → ℝ → ℝ)
    (j : Fin s) (h : ℤ) (t : ℝ) : ℝ :=
  if h = 0 then 0
  else (Real.sin (Real.pi * (h : ℝ) * cdf (densityMeasure φ) t)) ^ 2 /
    ((Real.pi * (h : ℝ)) ^ 2 * (ψ j t) ^ 2)

private lemma fourierIntegrandReal_nonneg {s : ℕ} (φ : ℝ → ℝ) (ψ : Fin s → ℝ → ℝ)
    (j : Fin s) (h : ℤ) (t : ℝ) : 0 ≤ fourierIntegrandReal φ ψ j h t := by
  dsimp [fourierIntegrandReal]; split_ifs
  · exact le_rfl
  · exact div_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))

private lemma integrable_fourierIntegrandReal {s : ℕ} {φ : ℝ → ℝ} {ψ : Fin s → ℝ → ℝ}
    [IsProbDensity φ] [IsPositiveWeight ψ] [StrongerCondition φ ψ] (j : Fin s) (h : ℤ) :
    Integrable (fourierIntegrandReal φ ψ j h) := by
  unfold fourierIntegrandReal; split_ifs
  · exact integrable_zero _ _ _
  · rw [show (fun t ↦ (Real.sin (Real.pi * (h : ℝ) * cdf (densityMeasure φ) t)) ^ 2 /
        ((Real.pi * (h : ℝ)) ^ 2 * (ψ j t) ^ 2)) = fun t ↦ ((Real.pi * (h : ℝ)) ^ 2)⁻¹ *
        ((Real.sin (Real.pi * (h : ℝ) * cdf (densityMeasure φ) t)) ^ 2 / (ψ j t) ^ 2) from
      funext fun _ ↦ by ring]
    exact (integrable_thetaFourierCoeff j h).const_mul _

private lemma integral_fourierIntegrandReal {s : ℕ} (φ : ℝ → ℝ) (ψ : Fin s → ℝ → ℝ)
    (j : Fin s) (h : ℤ) : ∫ t, fourierIntegrandReal φ ψ j h t = thetaFourierCoeff φ (ψ j) h := by
  unfold fourierIntegrandReal; rw [thetaFourierCoeff_def]; split_ifs
  · simp
  · rw [show (fun t ↦ (Real.sin (Real.pi * (h : ℝ) * cdf (densityMeasure φ) t)) ^ 2 /
        ((Real.pi * (h : ℝ)) ^ 2 * (ψ j t) ^ 2)) = fun t ↦ ((Real.pi * (h : ℝ)) ^ 2)⁻¹ *
        ((Real.sin (Real.pi * (h : ℝ) * cdf (densityMeasure φ) t)) ^ 2 / (ψ j t) ^ 2) from
      funext fun _ ↦ by ring, integral_const_mul]

private lemma hasSum_fourierIntegrandReal {s : ℕ} (φ : ℝ → ℝ) (ψ : Fin s → ℝ → ℝ)
    (j : Fin s) (t : ℝ) :
    HasSum (fun h : ℤ ↦ fourierIntegrandReal φ ψ j h t)
      (cdf (densityMeasure φ) t * (1 - cdf (densityMeasure φ) t) / (ψ j t) ^ 2) := by
  have hsub := (hasSum_sq_sin_div_pi_sq
    ⟨cdf_densityMeasure_nonneg φ t, cdf_densityMeasure_le_one φ t⟩).div_const ((ψ j t) ^ 2)
  rw [← hasSum_subtype_iff_of_support_subset (s := {h : ℤ | h ≠ 0}) (fun h hh ↦ by
    by_contra h0; rw [Set.mem_ofPred_eq, not_not] at h0; subst h0
    exact hh (by simp [fourierIntegrandReal]))]
  refine hsub.congr_fun fun ⟨h, hh⟩ ↦ ?_
  dsimp [fourierIntegrandReal]; rw [ite_eq_right_iff.mpr (fun H ↦ absurd H hh)]; ring

/-- Summability of the Fourier coefficients `thetaFourierCoeff φ (ψ j) h` over $h \in \mathbb{Z}$,
with exact Parseval sum `sobolevL2Const φ (ψ j)`. -/
theorem hasSum_thetaFourierCoeff {s : ℕ} {φ : ℝ → ℝ} {ψ : Fin s → ℝ → ℝ}
    [IsProbDensity φ] [IsPositiveWeight ψ] [StrongerCondition φ ψ] (j : Fin s) :
    HasSum (fun h : ℤ ↦ thetaFourierCoeff φ (ψ j) h) (sobolevL2Const φ (ψ j)) := by
  have hmeas : ∀ h : ℤ, Measurable (fourierIntegrandReal φ ψ j h) := fun h ↦ by
    unfold fourierIntegrandReal; split_ifs
    · exact measurable_const
    · exact ((Real.continuous_sin.measurable.comp
        (measurable_const.mul (continuous_cdf_densityMeasure φ).measurable)).pow_const 2).div
        (measurable_const.mul ((IsPositiveWeight.measurable (ψ := ψ) j).pow_const 2))
  have hlint_eq : ∀ h : ℤ,
      ∫⁻ t, ENNReal.ofReal (fourierIntegrandReal φ ψ j h t) =
        ENNReal.ofReal (thetaFourierCoeff φ (ψ j) h) := fun h ↦ by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_fourierIntegrandReal j h)
      (ae_of_all _ (fourierIntegrandReal_nonneg φ ψ j h)), integral_fourierIntegrandReal]
  have htonelli : ∑' h : ℤ, ENNReal.ofReal (thetaFourierCoeff φ (ψ j) h) =
      ∫⁻ t, ∑' h : ℤ, ENNReal.ofReal (fourierIntegrandReal φ ψ j h t) := by
    simp_rw [← hlint_eq]
    exact (lintegral_tsum fun h ↦ (hmeas h).ennreal_ofReal.aemeasurable).symm
  have htsum_t : ∀ t : ℝ, ∑' h : ℤ, ENNReal.ofReal (fourierIntegrandReal φ ψ j h t) =
      ENNReal.ofReal (cdf (densityMeasure φ) t * (1 - cdf (densityMeasure φ) t) / (ψ j t) ^ 2) :=
    fun t ↦ by
      have hs := hasSum_fourierIntegrandReal φ ψ j t
      rw [← ENNReal.ofReal_tsum_of_nonneg (fourierIntegrandReal_nonneg φ ψ j · t) hs.summable,
        hs.tsum_eq]
  simp_rw [htsum_t] at htonelli
  have hconst_nn : ∀ t : ℝ, 0 ≤ cdf (densityMeasure φ) t * (1 - cdf (densityMeasure φ) t) /
      (ψ j t) ^ 2 := fun t ↦
    div_nonneg (mul_nonneg (cdf_densityMeasure_nonneg φ t)
      (sub_nonneg.mpr (cdf_densityMeasure_le_one φ t))) (sq_nonneg _)
  have hlt_top : ∑' h : ℤ, ENNReal.ofReal (thetaFourierCoeff φ (ψ j) h) =
      ENNReal.ofReal (sobolevL2Const φ (ψ j)) := by
    rw [htonelli, ← ofReal_integral_eq_lintegral_ofReal
      (integrable_sobolevL2Const (φ := φ) (ψ := ψ) j) (ae_of_all _ hconst_nn), sobolevL2Const_def]
  have hnn : ∀ h : ℤ, 0 ≤ thetaFourierCoeff φ (ψ j) h := thetaFourierCoeff_nonneg φ (ψ j)
  have hsum : Summable (fun h : ℤ ↦ thetaFourierCoeff φ (ψ j) h) := by
    have hlt_coe : (∑' h : ℤ, ((thetaFourierCoeff φ (ψ j) h).toNNReal : ℝ≥0∞)) ≠ ⊤ := by
      simpa only [ENNReal.ofReal] using hlt_top.symm ▸ ENNReal.ofReal_ne_top
    exact (NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hlt_coe)).congr
      fun h ↦ Real.coe_toNNReal _ (hnn h)
  have heq_sum : ∑' h : ℤ, thetaFourierCoeff φ (ψ j) h = sobolevL2Const φ (ψ j) := by
    rw [← ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hnn) (sobolevL2Const_nonneg φ (ψ j)),
      ENNReal.ofReal_tsum_of_nonneg hnn hsum, hlt_top]
  exact heq_sum ▸ hsum.hasSum

/-- Summability of `h ↦ thetaFourierCoeff φ (ψ j) h` over $h \in \mathbb{Z}$. -/
theorem summable_thetaFourierCoeff {s : ℕ} {φ : ℝ → ℝ} {ψ : Fin s → ℝ → ℝ}
    [IsProbDensity φ] [IsPositiveWeight ψ] [StrongerCondition φ ψ] (j : Fin s) :
    Summable (fun h : ℤ ↦ thetaFourierCoeff φ (ψ j) h) := (hasSum_thetaFourierCoeff j).summable

/-- Total sum of the Fourier coefficients equals `sobolevL2Const φ (ψ j)`. -/
theorem tsum_thetaFourierCoeff_eq {s : ℕ} {φ : ℝ → ℝ} {ψ : Fin s → ℝ → ℝ}
    [IsProbDensity φ] [IsPositiveWeight ψ] [StrongerCondition φ ψ] (j : Fin s) :
    ∑' h : ℤ, thetaFourierCoeff φ (ψ j) h = sobolevL2Const φ (ψ j) :=
  (hasSum_thetaFourierCoeff j).tsum_eq

/-- Complex Fourier series representation of `thetaKernel φ (ψ j) (Int.fract u)` for any
`u : ℝ`:
$\sum_{h \in \mathbb{Z}} \widehat{\theta}_j(h)\, e^{2\pi i h u} = \theta_j(\mathrm{fract}(u))$. -/
theorem hasSum_thetaKernel_fourier_complex {s : ℕ} {φ : ℝ → ℝ} {ψ : Fin s → ℝ → ℝ}
    [IsProbDensity φ] [IsPositiveWeight ψ] [StrongerCondition φ ψ] (j : Fin s) (u : ℝ) :
    HasSum (fun h : ℤ ↦
        ((thetaFourierCoeff φ (ψ j) h : ℝ) : ℂ) * fourier h (u : UnitAddCircle))
      ((thetaKernel φ (ψ j) (Int.fract u) : ℝ) : ℂ) := by
  let F : ℤ → ℝ → ℂ := fun h t ↦
    ((fourierIntegrandReal φ ψ j h t : ℝ) : ℂ) * fourier h (u : UnitAddCircle)
  have hF_int : ∀ h : ℤ, Integrable (F h) volume := fun h ↦
    ((integrable_fourierIntegrandReal (φ := φ) (ψ := ψ) j h).ofReal (𝕜 := ℂ)).mul_const _
  have hF_norm : ∀ h : ℤ, ∫ t, ‖F h t‖ = thetaFourierCoeff φ (ψ j) h := fun h ↦ by
    rw [show (fun t ↦ ‖F h t‖) = fun t ↦ fourierIntegrandReal φ ψ j h t from funext fun t ↦ by
        rw [norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (fourierIntegrandReal_nonneg _ _ _ _ _),
          fourier_apply, Circle.norm_coe, mul_one],
      integral_fourierIntegrandReal]
  have hcomm := hasSum_integral_of_summable_integral_norm hF_int
    (by simp_rw [hF_norm]; exact summable_thetaFourierCoeff j)
  have hleft : (fun h : ℤ ↦ ∫ t, F h t) =
      fun h : ℤ ↦ ((thetaFourierCoeff φ (ψ j) h : ℝ) : ℂ) * fourier h (u : UnitAddCircle) :=
    funext fun h ↦ by
      dsimp [F]; rw [integral_mul_const, integral_complex_ofReal, integral_fourierIntegrandReal]
  have htsum_t : ∀ t : ℝ, ∑' h : ℤ, F h t =
      ((shiftWindow (cdf (densityMeasure φ) t) (Int.fract u) / (ψ j t) ^ 2 : ℝ) : ℂ) := fun t ↦ by
    have hsw := (shiftWindow_eq_tsum_fourier
      ⟨cdf_densityMeasure_nonneg φ t, cdf_densityMeasure_le_one φ t⟩ u).div_const
      (((ψ j t) ^ 2 : ℝ) : ℂ)
    rw [← tsum_subtype_eq_of_support_subset (s := {h : ℤ | h ≠ 0}) (f := fun h ↦ F h t)
      (fun h hh ↦ by
        by_contra h0; rw [Set.mem_ofPred_eq, not_not] at h0; subst h0
        exact hh (by simp [F, fourierIntegrandReal]))]
    have hcongr : (fun h : {h : ℤ // h ≠ 0} ↦ F h.1 t) =
        fun h : {h : ℤ // h ≠ 0} ↦
          ((((Real.sin (Real.pi * (h.1 : ℝ) * cdf (densityMeasure φ) t)) ^ 2 /
              (Real.pi * (h.1 : ℝ)) ^ 2 : ℝ) : ℂ) * fourier h.1 (u : UnitAddCircle)) /
            (((ψ j t) ^ 2 : ℝ) : ℂ) := by
      ext ⟨h, hh⟩; dsimp [F, fourierIntegrandReal]
      rw [ite_eq_right_iff.mpr (fun H ↦ absurd H hh)]; push_cast; ring
    change ∑' h : {h : ℤ // h ≠ 0}, F h.1 t = _
    rw [hcongr, hsw.tsum_eq]; push_cast; rfl
  have hright : (∫ t, ∑' h : ℤ, F h t) = ((thetaKernel φ (ψ j) (Int.fract u) : ℝ) : ℂ) := by
    simp_rw [htsum_t, integral_complex_ofReal, thetaKernel_def]
  rwa [hleft, hright] at hcomm

/-- Real cosine Fourier series representation of `thetaKernel φ (ψ j) (Int.fract u)`:
$\sum_{h \in \mathbb{Z}} \widehat{\theta}_j(h) \cos(2\pi h u) = \theta_j(\mathrm{fract}(u))$. -/
theorem thetaKernel_eq_tsum_fourier {s : ℕ} {φ : ℝ → ℝ} {ψ : Fin s → ℝ → ℝ}
    [IsProbDensity φ] [IsPositiveWeight ψ] [StrongerCondition φ ψ] (j : Fin s) (u : ℝ) :
    HasSum (fun h : ℤ ↦ thetaFourierCoeff φ (ψ j) h * Real.cos (2 * Real.pi * (h : ℝ) * u))
      (thetaKernel φ (ψ j) (Int.fract u)) := by
  have hre := Complex.reCLM.hasSum (hasSum_thetaKernel_fourier_complex (φ := φ) (ψ := ψ) j u)
  simp only [Complex.reCLM_apply, Complex.ofReal_re] at hre
  refine hre.congr_fun fun h ↦ ?_
  rw [Complex.re_ofReal_mul, fourier_coe_apply,
    show (2 : ℂ) * Real.pi * Complex.I * (h : ℂ) * (u : ℂ) / (1 : ℝ) =
      (((2 * Real.pi * (h : ℝ) * u : ℝ) : ℂ) * Complex.I) by push_cast; ring,
    Complex.exp_ofReal_mul_I_re]

/-- Complex Fourier series representation of `thetaKernel φ (ψ j) u` for `u ∈ Ico 0 1`. -/
theorem hasSum_thetaKernel_fourier_complex_of_mem_Ico {s : ℕ} {φ : ℝ → ℝ}
    {ψ : Fin s → ℝ → ℝ} [IsProbDensity φ] [IsPositiveWeight ψ] [StrongerCondition φ ψ]
    (j : Fin s) {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) :
    HasSum (fun h : ℤ ↦
        ((thetaFourierCoeff φ (ψ j) h : ℝ) : ℂ) * fourier h (u : UnitAddCircle))
      ((thetaKernel φ (ψ j) u : ℝ) : ℂ) := by
  simpa only [Int.fract_eq_self.mpr hu] using
    hasSum_thetaKernel_fourier_complex (φ := φ) (ψ := ψ) j u

/-- Real cosine Fourier series representation of `thetaKernel φ (ψ j) u` for `u ∈ Ico 0 1`. -/
theorem thetaKernel_eq_tsum_fourier_of_mem_Ico {s : ℕ} {φ : ℝ → ℝ} {ψ : Fin s → ℝ → ℝ}
    [IsProbDensity φ] [IsPositiveWeight ψ] [StrongerCondition φ ψ] (j : Fin s) {u : ℝ}
    (hu : u ∈ Ico (0 : ℝ) 1) :
    HasSum (fun h : ℤ ↦ thetaFourierCoeff φ (ψ j) h * Real.cos (2 * Real.pi * (h : ℝ) * u))
      (thetaKernel φ (ψ j) u) := by
  simpa only [Int.fract_eq_self.mpr hu] using thetaKernel_eq_tsum_fourier (φ := φ) (ψ := ψ) j u

private lemma hasSum_finset_prod_of_summable_norm {α : Type*} [NormedCommRing α]
    [CompleteSpace α] {ι : Type*} (a : ι → ℤ → α) (S : ι → α)
    (ha_norm : ∀ i, Summable (fun k : ℤ ↦ ‖a i k‖)) (ha_sum : ∀ i, HasSum (a i) (S i))
    (u : Finset ι) :
    Summable (fun h : ↥u → ℤ ↦ ‖∏ j : ↥u, a j.1 (h j)‖) ∧
      HasSum (fun h : ↥u → ℤ ↦ ∏ j : ↥u, a j.1 (h j)) (∏ j ∈ u, S j) := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    have _ : Unique (↥(∅ : Finset ι) → ℤ) := Unique.mk' _
    refine ⟨(hasSum_unique _).summable, ?_⟩
    convert hasSum_unique (fun h : ↥(∅ : Finset ι) → ℤ ↦ ∏ j : ↥(∅ : Finset ι), a j.1 (h j))
    simp
  | @insert i₀ u hi₀ ih =>
    let e : (↥(insert i₀ u) → ℤ) ≃ (ℤ × (↥u → ℤ)) :=
      { toFun := fun h ↦ (h ⟨i₀, Finset.mem_insert_self i₀ u⟩,
          fun j ↦ h ⟨j.1, Finset.mem_insert_of_mem j.2⟩)
        invFun := fun p j ↦ if hj : j.1 = i₀ then p.1
          else p.2 ⟨j.1, Finset.mem_of_mem_insert_of_ne j.2 hj⟩
        left_inv := fun h ↦ by
          ext j; dsimp only; split_ifs with hj
          · exact congrArg h (Subtype.ext hj.symm)
          · rfl
        right_inv := fun p ↦ by
          ext x
          · simp
          · dsimp only; split_ifs with hx
            · exact absurd (hx ▸ x.2) hi₀
            · rfl }
    have hprod_eq : ∀ h : ↥(insert i₀ u) → ℤ,
        (∏ j : ↥(insert i₀ u), a j.1 (h j)) = a i₀ (e h).1 * ∏ j : ↥u, a j.1 ((e h).2 j) := by
      intro h
      let f_ins : ι → α := fun j ↦ if hj : j ∈ insert i₀ u then a j (h ⟨j, hj⟩) else 1
      have h1 : (∏ j : ↥(insert i₀ u), a j.1 (h j)) = ∏ j ∈ insert i₀ u, f_ins j := by
        rw [← Finset.prod_coe_sort (insert i₀ u) f_ins]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        dsimp only [f_ins]; split_ifs with hj; · rfl
        · exact absurd j.2 hj
      have h2 : (∏ j ∈ u, f_ins j) = ∏ j : ↥u, a j.1 ((e h).2 j) := by
        rw [← Finset.prod_coe_sort u f_ins]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        dsimp only [f_ins, e]; split_ifs with hj; · rfl
        · exact absurd (Finset.mem_insert_of_mem j.2) hj
      rw [h1, Finset.prod_insert hi₀, h2]
      dsimp only [f_ins, e]; split_ifs with hj; · rfl
      · exact absurd (Finset.mem_insert_self i₀ u) hj
    have hmul_norm := (ha_norm i₀).mul_norm ih.1
    have hprod_sum : HasSum (fun p : ℤ × (↥u → ℤ) ↦ a i₀ p.1 * ∏ j : ↥u, a j.1 (p.2 j))
        (S i₀ * ∏ j ∈ u, S j) :=
      (ha_sum i₀).mul ih.2 hmul_norm.of_norm
    refine ⟨?_, ?_⟩
    · have h0 := (e.summable_iff (f := fun p : ℤ × (↥u → ℤ) ↦
          ‖a i₀ p.1 * ∏ j : ↥u, a j.1 (p.2 j)‖)).mpr hmul_norm
      exact h0.congr fun h ↦ congrArg norm (hprod_eq h).symm
    · have h1 := (e.hasSum_iff (f := fun p : ℤ × (↥u → ℤ) ↦
          a i₀ p.1 * ∏ j : ↥u, a j.1 (p.2 j))).mpr hprod_sum
      rw [Finset.prod_insert hi₀]
      exact h1.congr_fun fun h ↦ by simpa only [Function.comp_apply] using hprod_eq h

/-- Summability of the product Fourier coefficients restricted to `latticeDotZero h z N` and
nonzero coordinate indices `∀ j, h j ≠ 0`. -/
theorem summable_thetaFourierCoeff_prod_latticeDotZero {s : ℕ} (N : ℕ) {φ : ℝ → ℝ}
    {ψ : Fin s → ℝ → ℝ} [IsProbDensity φ] [IsPositiveWeight ψ] [StrongerCondition φ ψ]
    (u : Finset (Fin s)) (z : Fin s → ℕ) :
    Summable (fun h : u → ℤ ↦
      if (∀ j, h j ≠ 0) ∧ latticeDotZero h z N then
        ∏ j : u, thetaFourierCoeff φ (ψ j.1) (h j)
      else 0) := by
  classical
  have ha_norm : ∀ j : Fin s, Summable (fun k : ℤ ↦ ‖thetaFourierCoeff φ (ψ j) k‖) :=
    fun j ↦ (summable_thetaFourierCoeff j).congr fun k ↦
      (Real.norm_of_nonneg (thetaFourierCoeff_nonneg _ _ _)).symm
  have hprod_sum : Summable (fun h : u → ℤ ↦ ∏ j : u, thetaFourierCoeff φ (ψ j.1) (h j)) :=
    (hasSum_finset_prod_of_summable_norm (fun j k ↦ thetaFourierCoeff φ (ψ j) k)
      (fun j ↦ ∑' k : ℤ, thetaFourierCoeff φ (ψ j) k) ha_norm
      (fun j ↦ (summable_thetaFourierCoeff j).hasSum) u).2.summable
  refine Summable.of_nonneg_of_le (fun h ↦ ?_) (fun h ↦ ?_) hprod_sum
  · split_ifs
    · exact Finset.prod_nonneg fun j _ ↦ thetaFourierCoeff_nonneg _ _ _
    · exact le_rfl
  · split_ifs
    · exact le_rfl
    · exact Finset.prod_nonneg fun j _ ↦ thetaFourierCoeff_nonneg _ _ _

/-- **Nichols--Kuo Lemma** (`Lemma 3.1`, `Eq. (3.2)`): for $N \ne 0$, the
shift-averaged squared worst-case error expands in the Fourier coefficients of $\theta_j$ as
`[e^{sh}_{s,N}(z)]^2 = ∑_{∅ ≠ u ⊆ {1:s}} γ_u ∑_{h ∈ (ℤ\{0})^{|u|}, N ∣ h⋅z_u} ...`. -/
theorem shiftAvgWorstCaseErrorSq_eq_tsum_fourier {s : ℕ} (N : ℕ) [NeZero N] (φ : ℝ → ℝ)
    (ψ : Fin s → ℝ → ℝ) (γ : Finset (Fin s) → ℝ) [IsProbDensity φ] [IsPositiveWeight ψ]
    [IsPositiveWeights γ] [StrongerCondition φ ψ] (z : Fin s → ℕ) :
    shiftAvgWorstCaseErrorSq N φ ψ γ z =
      ∑ u ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅, γ u *
        ∑' h : u → ℤ,
          if (∀ j, h j ≠ 0) ∧ latticeDotZero h z N then
            ∏ j : u, thetaFourierCoeff φ (ψ j.1) (h j)
          else 0 := by
  classical
  rw [shiftAvgWorstCaseErrorSq_eq_sum_thetaKernel]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [div_eq_mul_inv, mul_assoc]; congr 1
  have hterm : ∀ n : ℕ, HasSum
      (fun h : u → ℤ ↦ ((∏ j : u, thetaFourierCoeff φ (ψ j.1) (h j) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I *
          (((n : ℕ) : ℂ) * ((∑ j : u, h j * (z j.1 : ℤ) : ℤ) : ℂ) / (N : ℂ))))
      ((∏ j ∈ u, thetaKernel φ (ψ j)
        (Int.fract ((n : ℝ) * (z j : ℝ) / (N : ℝ))) : ℝ) : ℂ) := fun n ↦ by
    let a : Fin s → ℤ → ℂ := fun j k ↦ ((thetaFourierCoeff φ (ψ j) k : ℝ) : ℂ) *
      fourier k (((n : ℝ) * (z j : ℝ) / (N : ℝ) : ℝ) : UnitAddCircle)
    let S : Fin s → ℂ := fun j ↦
      ((thetaKernel φ (ψ j) (Int.fract ((n : ℝ) * (z j : ℝ) / (N : ℝ))) : ℝ) : ℂ)
    have ha_norm : ∀ j : Fin s, Summable (fun k : ℤ ↦ ‖a j k‖) := fun j ↦ by
      rw [show (fun k : ℤ ↦ ‖a j k‖) = fun k ↦ thetaFourierCoeff φ (ψ j) k from funext fun k ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (thetaFourierCoeff_nonneg _ _ _),
          fourier_apply, Circle.norm_coe, mul_one]]
      exact summable_thetaFourierCoeff j
    have hprod := (hasSum_finset_prod_of_summable_norm a S ha_norm
      (fun j ↦ hasSum_thetaKernel_fourier_complex (φ := φ) (ψ := ψ) j _) u).2
    have hS : (∏ j ∈ u, S j) = ((∏ j ∈ u, thetaKernel φ (ψ j)
        (Int.fract ((n : ℝ) * (z j : ℝ) / (N : ℝ))) : ℝ) : ℂ) := by
      dsimp [S]; rw [← Complex.ofReal_prod]
    rw [hS] at hprod
    refine hprod.congr_fun fun h ↦ ?_
    have hprod_a : (∏ j : u, a j.1 (h j)) =
        ((∏ j : u, thetaFourierCoeff φ (ψ j.1) (h j) : ℝ) : ℂ) *
          ∏ j : u, fourier (h j) (((n : ℝ) * (z j.1 : ℝ) / (N : ℝ) : ℝ) : UnitAddCircle) := by
      simp [a, Finset.prod_mul_distrib]
    have hprod_f : (∏ j : u,
          fourier (h j) (((n : ℝ) * (z j.1 : ℝ) / (N : ℝ) : ℝ) : UnitAddCircle)) =
        Complex.exp (2 * Real.pi * Complex.I *
          (((n : ℕ) : ℂ) * ((∑ j : u, h j * (z j.1 : ℤ) : ℤ) : ℂ) / (N : ℂ))) := by
      simp only [fourier_coe_apply, ← Complex.exp_sum, Complex.ofReal_one, div_one]
      congr 1; push_cast
      simp_rw [Finset.mul_sum, Finset.sum_div]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hprod_a, hprod_f]
  have havg := (hasSum_sum (s := (Finset.univ : Finset (Fin N)))
    (f := fun (n : Fin N) (h : u → ℤ) ↦
      ((∏ j : u, thetaFourierCoeff φ (ψ j.1) (h j) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I *
          ((((n : ℕ) : ℂ) * ((∑ j : u, h j * (z j.1 : ℤ) : ℤ) : ℂ) / (N : ℂ)))))
    (fun n _ ↦ hterm n)).mul_left (1 / (N : ℂ))
  have hcongr_lhs : (fun h : u → ℤ ↦ (1 / (N : ℂ)) * ∑ n : Fin N,
        ((∏ j : u, thetaFourierCoeff φ (ψ j.1) (h j) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I *
            (((n : ℕ) : ℂ) * ((∑ j : u, h j * (z j.1 : ℤ) : ℤ) : ℂ) / (N : ℂ)))) =
      fun h : u → ℤ ↦ ((if (∀ j, h j ≠ 0) ∧ latticeDotZero h z N then
        ∏ j : u, thetaFourierCoeff φ (ψ j.1) (h j) else 0 : ℝ) : ℂ) := by
    ext h
    rw [← Finset.mul_sum, mul_left_comm, sum_exp_div_eq_ite_dvd N (∑ j : u, h j * (z j.1 : ℤ))]
    simp only [← latticeDotZero_def]
    split_ifs with hdot hboth hboth'
    · simp
    · have hnotnz : ¬ ∀ j, h j ≠ 0 := fun H ↦ hboth ⟨H, hdot⟩
      push Not at hnotnz
      obtain ⟨j₀, hj₀⟩ := hnotnz
      have hprod0 : (∏ j : u, thetaFourierCoeff φ (ψ j.1) (h j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j₀) (by rw [hj₀, thetaFourierCoeff_zero])
      rw [hprod0]
      simp
    · exact absurd hboth'.2 hdot
    · simp
  have hrhs_eq : (1 / (N : ℂ)) * ∑ n : Fin N,
      ((∏ j ∈ u, thetaKernel φ (ψ j)
        (Int.fract ((n : ℝ) * (z j : ℝ) / (N : ℝ))) : ℝ) : ℂ) =
      (((N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ∏ j ∈ u, thetaKernel φ (ψ j)
        (Int.fract ((n : ℝ) * (z j : ℝ) / (N : ℝ))) : ℝ) : ℂ) := by
    push_cast; rw [one_div]; congr 1
    exact Fin.sum_univ_eq_sum_range (fun n ↦ ∏ j ∈ u,
      ((thetaKernel φ (ψ j) (Int.fract ((n : ℝ) * (z j : ℝ) / (N : ℝ))) : ℝ) : ℂ)) N
  rw [hcongr_lhs, hrhs_eq] at havg
  have hre := Complex.reCLM.hasSum havg
  simp only [Complex.reCLM_apply, Complex.ofReal_re] at hre
  exact hre.tsum_eq.symm

/-- For $s \ge 1$ and $N \ne 0$, the shift-averaged squared worst-case error is strictly positive
for every generating vector `z : Fin s → ℕ`. -/
theorem shiftAvgWorstCaseErrorSq_pos {s : ℕ} (hs : 1 ≤ s) (N : ℕ) [NeZero N] (φ : ℝ → ℝ)
    (ψ : Fin s → ℝ → ℝ) (γ : Finset (Fin s) → ℝ) [IsProbDensity φ] [IsPositiveWeight ψ]
    [IsPositiveWeights γ] [StrongerCondition φ ψ] (z : Fin s → ℕ) :
    0 < shiftAvgWorstCaseErrorSq N φ ψ γ z := by
  classical
  rw [shiftAvgWorstCaseErrorSq_eq_tsum_fourier]
  let j₀ : Fin s := ⟨0, hs⟩
  let u₀ : Finset (Fin s) := {j₀}
  have hu₀_mem : u₀ ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅ :=
    Finset.mem_erase.mpr ⟨Finset.singleton_ne_empty j₀, Finset.mem_univ _⟩
  have hterm_nn : ∀ u ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅,
      0 ≤ γ u * ∑' h : u → ℤ,
        if (∀ j, h j ≠ 0) ∧ latticeDotZero h z N then
          ∏ j : u, thetaFourierCoeff φ (ψ j.1) (h j)
        else 0 := fun u _ ↦ mul_nonneg (IsPositiveWeights.pos u).le
    (tsum_nonneg fun h ↦ by
      split_ifs
      · exact Finset.prod_nonneg fun j _ ↦ thetaFourierCoeff_nonneg _ _ _
      · exact le_rfl)
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum hterm_nn hu₀_mem)
  refine mul_pos (IsPositiveWeights.pos u₀) ?_
  let h₀ : u₀ → ℤ := fun _ ↦ (N : ℤ)
  have hh₀_nz : ∀ j : u₀, h₀ j ≠ 0 := fun _ ↦ Int.natCast_ne_zero.mpr (NeZero.ne N)
  have hh₀_dot : latticeDotZero h₀ z N := by
    rw [latticeDotZero_def]
    exact Finset.dvd_sum fun _ _ ↦ dvd_mul_right (N : ℤ) _
  have hsumm := summable_thetaFourierCoeff_prod_latticeDotZero (φ := φ) (ψ := ψ) N u₀ z
  have hle := hsumm.le_tsum h₀ fun h _ ↦ by
    split_ifs
    · exact Finset.prod_nonneg fun j _ ↦ thetaFourierCoeff_nonneg _ _ _
    · exact le_rfl
  rw [ite_eq_left_iff.mpr fun H ↦ absurd ⟨hh₀_nz, hh₀_dot⟩ H] at hle
  exact lt_of_lt_of_le
    (Finset.prod_pos fun j _ ↦ thetaFourierCoeff_pos j.1 (hh₀_nz j)) hle

end ThetaFourier

/-! ### Part 3: Component-by-Component (CBC) Algorithm (`Algorithm 1`) -/

section CBCAlgorithm

/-- Coordinate weight functions restricted to the first `k ≤ s` coordinates. -/
@[nolint defsWithUnderscore]
def cbcPrefixPsi {s : ℕ} (ψ : Fin s → ℝ → ℝ) {k : ℕ} (hk : k ≤ s) : Fin k → ℝ → ℝ :=
  fun i ↦ ψ (Fin.castLE hk i)

/-- Definitional equation for `cbcPrefixPsi`. -/
lemma cbcPrefixPsi_def {s : ℕ} (ψ : Fin s → ℝ → ℝ) {k : ℕ} (hk : k ≤ s) :
    cbcPrefixPsi ψ hk = fun i ↦ ψ (Fin.castLE hk i) := by rfl

instance isPositiveWeight_cbcPrefixPsi {s : ℕ} {ψ : Fin s → ℝ → ℝ} [IsPositiveWeight ψ]
    {k : ℕ} (hk : k ≤ s) : IsPositiveWeight (cbcPrefixPsi ψ hk) where
  pos i y := IsPositiveWeight.pos (Fin.castLE hk i) y
  measurable i := IsPositiveWeight.measurable (Fin.castLE hk i)

instance strongerCondition_cbcPrefixPsi {s : ℕ} {φ : ℝ → ℝ} {ψ : Fin s → ℝ → ℝ}
    [StrongerCondition φ ψ] {k : ℕ} (hk : k ≤ s) :
    StrongerCondition φ (cbcPrefixPsi ψ hk) where
  integrableOn_Iic i c := StrongerCondition.integrableOn_Iic (Fin.castLE hk i) c
  integrableOn_Ici i c := StrongerCondition.integrableOn_Ici (Fin.castLE hk i) c

/-- Subset weight parameters restricted to the first `k ≤ s` coordinates, obtained by mapping
subsets `u' ⊆ {0, ..., k - 1}` along `Fin.castLEEmb hk`. -/
@[nolint defsWithUnderscore]
def cbcPrefixWeights {s : ℕ} (γ : Finset (Fin s) → ℝ) {k : ℕ} (hk : k ≤ s) :
    Finset (Fin k) → ℝ :=
  fun u' ↦ γ (u'.map (Fin.castLEEmb hk))

/-- Definitional equation for `cbcPrefixWeights`. -/
lemma cbcPrefixWeights_def {s : ℕ} (γ : Finset (Fin s) → ℝ) {k : ℕ} (hk : k ≤ s) :
    cbcPrefixWeights γ hk = fun u' ↦ γ (u'.map (Fin.castLEEmb hk)) := by rfl

instance isPositiveWeights_cbcPrefixWeights {s : ℕ} {γ : Finset (Fin s) → ℝ}
    [IsPositiveWeights γ] {k : ℕ} (hk : k ≤ s) :
    IsPositiveWeights (cbcPrefixWeights γ hk) where
  pos u' := IsPositiveWeights.pos (γ := γ) (u'.map (Fin.castLEEmb hk))

/-- Recursive prefix builder for `Algorithm 1`: constructs the first
`k ≤ s` coordinates of the CBC generating vector in `coprimeVectors k N`. -/
@[nolint defsWithUnderscore]
noncomputable def cbcPrefixVector {s : ℕ} (N : ℕ) [NeZero N] (φ : ℝ → ℝ)
    (ψ : Fin s → ℝ → ℝ) (γ : Finset (Fin s) → ℝ)
    [IsProbDensity φ] [IsPositiveWeight ψ] [IsPositiveWeights γ] [StrongerCondition φ ψ] :
    ∀ k : ℕ, k ≤ s → Fin k → ℕ
  | 0, _ => Fin.elim0
  | 1, _ => fun _ ↦ 1
  | d + 2, hds =>
    let w := cbcPrefixVector N φ ψ γ (d + 1) (Nat.le_of_succ_le hds)
    Fin.snoc w <| Classical.choose <| (coprimeUnits N).exists_min_image
      (fun z_d ↦ shiftAvgWorstCaseErrorSq N φ (cbcPrefixPsi ψ hds) (cbcPrefixWeights γ hds)
        (Fin.snoc w z_d))
      coprimeUnits_nonempty

/-- **Algorithm 1**: component-by-component (CBC) construction of a
rank-1 lattice generating vector `z ∈ coprimeVectors s N` for `WeightedSobolevSpace φ ψ γ`. -/
@[nolint defsWithUnderscore]
noncomputable def cbcGeneratingVector (s N : ℕ) [NeZero N] (φ : ℝ → ℝ)
    (ψ : Fin s → ℝ → ℝ) (γ : Finset (Fin s) → ℝ)
    [IsProbDensity φ] [IsPositiveWeight ψ] [IsPositiveWeights γ] [StrongerCondition φ ψ] :
    Fin s → ℕ :=
  cbcPrefixVector N φ ψ γ s le_rfl

private lemma cbcPrefixVector_mem_coprimeVectors {s : ℕ} (N : ℕ) [NeZero N] (φ : ℝ → ℝ)
    (ψ : Fin s → ℝ → ℝ) (γ : Finset (Fin s) → ℝ)
    [IsProbDensity φ] [IsPositiveWeight ψ] [IsPositiveWeights γ] [StrongerCondition φ ψ] :
    ∀ (k : ℕ) (hk : k ≤ s), cbcPrefixVector N φ ψ γ k hk ∈ coprimeVectors k N
  | 0, _ => mem_coprimeVectors.mpr fun i ↦ Fin.elim0 i
  | 1, _ => mem_coprimeVectors.mpr fun _ ↦ one_mem_coprimeUnits
  | d + 2, hds => by
    rw [cbcPrefixVector, mem_coprimeVectors]
    intro i
    refine Fin.lastCases ?_ ?_ i
    · rw [Fin.snoc_last]
      exact (Classical.choose_spec ((coprimeUnits N).exists_min_image
        (fun z_d ↦ shiftAvgWorstCaseErrorSq N φ (cbcPrefixPsi ψ hds) (cbcPrefixWeights γ hds)
          (Fin.snoc (cbcPrefixVector N φ ψ γ (d + 1) (Nat.le_of_succ_le hds)) z_d))
        coprimeUnits_nonempty)).1
    · intro j
      rw [Fin.snoc_castSucc]
      exact mem_coprimeVectors.mp
        (cbcPrefixVector_mem_coprimeVectors N φ ψ γ (d + 1) (Nat.le_of_succ_le hds)) j

private lemma cbcPrefixVector_castLE {s : ℕ} (N : ℕ) [NeZero N] (φ : ℝ → ℝ)
    (ψ : Fin s → ℝ → ℝ) (γ : Finset (Fin s) → ℝ)
    [IsProbDensity φ] [IsPositiveWeight ψ] [IsPositiveWeights γ] [StrongerCondition φ ψ] :
    ∀ (k₂ k₁ : ℕ) (hk₁₂ : k₁ ≤ k₂) (hk₂ : k₂ ≤ s) (i : Fin k₁),
      cbcPrefixVector N φ ψ γ k₂ hk₂ (Fin.castLE hk₁₂ i) =
        cbcPrefixVector N φ ψ γ k₁ (hk₁₂.trans hk₂) i
  | 0, _, hk₁₂, _, i => False.elim (Nat.not_lt_zero _ (lt_of_lt_of_le i.isLt hk₁₂))
  | 1, k₁, hk₁₂, _, i => by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk₁₂ with rfl | rfl
    · exact Fin.elim0 i
    · rfl
  | d + 2, k₁, hk₁₂, hk₂, i => by
    rcases lt_or_eq_of_le hk₁₂ with hlt | rfl
    · have hk₁_le : k₁ ≤ d + 1 := Nat.lt_succ_iff.mp hlt
      have hcast : Fin.castLE hk₁₂ i = (Fin.castLE hk₁_le i).castSucc := rfl
      rw [cbcPrefixVector, hcast, Fin.snoc_castSucc]
      exact cbcPrefixVector_castLE N φ ψ γ (d + 1) k₁ hk₁_le (Nat.le_of_succ_le hk₂) i
    · rfl

/-- The CBC generating vector belongs to `coprimeVectors s N`. -/
theorem cbcGeneratingVector_mem_coprimeVectors (s N : ℕ) [NeZero N] (φ : ℝ → ℝ)
    (ψ : Fin s → ℝ → ℝ) (γ : Finset (Fin s) → ℝ)
    [IsProbDensity φ] [IsPositiveWeight ψ] [IsPositiveWeights γ] [StrongerCondition φ ψ] :
    cbcGeneratingVector s N φ ψ γ ∈ coprimeVectors s N :=
  cbcPrefixVector_mem_coprimeVectors N φ ψ γ s le_rfl

/-- For $s \ge 1$, the first coordinate of `cbcGeneratingVector` is `1` ($z_1 = 1$). -/
theorem cbcGeneratingVector_zero {s : ℕ} (hs : 1 ≤ s) (N : ℕ) [NeZero N] (φ : ℝ → ℝ)
    (ψ : Fin s → ℝ → ℝ) (γ : Finset (Fin s) → ℝ)
    [IsProbDensity φ] [IsPositiveWeight ψ] [IsPositiveWeights γ] [StrongerCondition φ ψ] :
    cbcGeneratingVector s N φ ψ γ ⟨0, hs⟩ = 1 := by
  have h := cbcPrefixVector_castLE N φ ψ γ s 1 hs le_rfl 0
  change cbcPrefixVector N φ ψ γ s le_rfl (Fin.castLE hs (0 : Fin 1)) = 1
  simpa [cbcPrefixVector] using h

private lemma shiftAvgWorstCaseErrorSq_dim_one_eq_one (N : ℕ) [NeZero N] (φ : ℝ → ℝ)
    (ψ₁ : Fin 1 → ℝ → ℝ) (γ₁ : Finset (Fin 1) → ℝ)
    [IsProbDensity φ] [IsPositiveWeight ψ₁] [IsPositiveWeights γ₁] [StrongerCondition φ ψ₁]
    {a : ℕ} (ha : a ∈ coprimeUnits N) :
    shiftAvgWorstCaseErrorSq N φ ψ₁ γ₁ (fun _ ↦ a) =
      shiftAvgWorstCaseErrorSq N φ ψ₁ γ₁ (fun _ ↦ 1) := by
  rw [shiftAvgWorstCaseErrorSq_eq_sum_thetaKernel, shiftAvgWorstCaseErrorSq_eq_sum_thetaKernel]
  have huniv : (Finset.univ : Finset (Finset (Fin 1))).erase ∅ = {Finset.univ} := by
    ext u
    simp only [Finset.mem_erase, Finset.mem_univ, Finset.mem_singleton, and_true]
    constructor
    · intro hu
      obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hu
      ext k
      exact ⟨fun _ ↦ Finset.mem_univ k, fun _ ↦ by rwa [Subsingleton.elim k j]⟩
    · rintro rfl
      exact Finset.ne_empty_of_mem (Finset.mem_univ 0)
  rw [huniv, Finset.sum_singleton, Finset.sum_singleton]
  congr 1
  simp_rw [Fin.prod_univ_one]
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hbij : ∀ n : ℕ, (n : ℝ) * (a : ℝ) / (N : ℝ) =
      (((n * a) % N : ℕ) : ℝ) / (N : ℝ) + ((((n * a) / N : ℕ) : ℤ) : ℝ) := fun n ↦ by
    have hdiv : (n * a : ℕ) = (n * a) % N + N * ((n * a) / N) := (Nat.mod_add_div (n * a) N).symm
    have hdivR : (n : ℝ) * (a : ℝ) =
        (((n * a) % N : ℕ) : ℝ) + (N : ℝ) * (((n * a) / N : ℕ) : ℝ) := by
      conv_lhs => rw [← Nat.cast_mul, hdiv, Nat.cast_add, Nat.cast_mul]
    rw [hdivR, Int.cast_natCast]; field_simp [hN]
  have hrewrite : ∀ n : ℕ,
      thetaKernel φ (ψ₁ 0) (Int.fract ((n : ℝ) * (a : ℝ) / (N : ℝ))) =
        thetaKernel φ (ψ₁ 0) (Int.fract ((((n * a) % N : ℕ) : ℝ) / (N : ℝ))) := fun n ↦ by
    rw [hbij n, Int.fract_add_intCast]
  simp_rw [hrewrite, show ∀ n : ℕ, (n : ℝ) * ((1 : ℕ) : ℝ) / (N : ℝ) = (n : ℝ) / (N : ℝ) from
    fun n ↦ by simp]
  let ua : (ZMod N)ˣ := coprimeUnitsEquivZModUnits N ⟨a, ha⟩
  refine Finset.sum_bij (fun n _ ↦ (n * a) % N)
    (fun n _ ↦ Finset.mem_range.mpr (Nat.mod_lt _ (NeZero.pos N)))
    (fun n₁ hn₁ n₂ hn₂ hmod ↦ ?_) (fun k hk ↦ ?_) (fun _ _ ↦ rfl)
  · have hz : ((n₁ * a : ℕ) : ZMod N) = ((n₂ * a : ℕ) : ZMod N) :=
      (ZMod.natCast_eq_natCast_iff' (n₁ * a) (n₂ * a) N).mpr hmod
    rw [Nat.cast_mul, Nat.cast_mul, ← coe_coprimeUnitsEquivZModUnits N ⟨a, ha⟩] at hz
    have hz' := congrArg (· * ((ua⁻¹ : (ZMod N)ˣ) : ZMod N)) hz
    change (n₁ : ZMod N) * (ua : ZMod N) * ((ua⁻¹ : (ZMod N)ˣ) : ZMod N) =
      (n₂ : ZMod N) * (ua : ZMod N) * ((ua⁻¹ : (ZMod N)ˣ) : ZMod N) at hz'
    simp only [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one] at hz'
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (Finset.mem_range.mp hn₁),
      Nat.mod_eq_of_lt (Finset.mem_range.mp hn₂)] at hz'
    exact hz'
  · let n : ℕ := ((k : ZMod N) * ((ua⁻¹ : (ZMod N)ˣ) : ZMod N)).val
    refine ⟨n, Finset.mem_range.mpr (ZMod.val_lt _), ?_⟩
    conv_rhs => rw [← Nat.mod_eq_of_lt (Finset.mem_range.mp hk)]
    rw [← ZMod.natCast_eq_natCast_iff']
    push_cast
    rw [show (n : ZMod N) = (k : ZMod N) * ((ua⁻¹ : (ZMod N)ˣ) : ZMod N) from
        ZMod.natCast_zmod_val _,
      ← coe_coprimeUnitsEquivZModUnits N ⟨a, ha⟩]
    change (k : ZMod N) * ((ua⁻¹ : (ZMod N)ˣ) : ZMod N) * (ua : ZMod N) = (k : ZMod N)
    rw [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]

/-- Stepwise optimality of `cbcGeneratingVector` (`Algorithm 1`): at every
coordinate step `d < s`, `z d` minimizes the `(d + 1)`-dimensional shift-averaged squared
worst-case error over `coprimeUnits N` with the prefix `(z 0, ..., z (d - 1))` fixed. -/
theorem cbcGeneratingVector_minimizer {s : ℕ} (N : ℕ) [NeZero N] (φ : ℝ → ℝ)
    (ψ : Fin s → ℝ → ℝ) (γ : Finset (Fin s) → ℝ)
    [IsProbDensity φ] [IsPositiveWeight ψ] [IsPositiveWeights γ] [StrongerCondition φ ψ]
    {d : ℕ} (hd : d < s) {a : ℕ} (ha : a ∈ coprimeUnits N) :
    shiftAvgWorstCaseErrorSq N φ (cbcPrefixPsi ψ hd) (cbcPrefixWeights γ hd)
        (Fin.snoc (fun i : Fin d ↦ cbcGeneratingVector s N φ ψ γ (Fin.castLE hd.le i))
          (cbcGeneratingVector s N φ ψ γ ⟨d, hd⟩)) ≤
      shiftAvgWorstCaseErrorSq N φ (cbcPrefixPsi ψ hd) (cbcPrefixWeights γ hd)
        (Fin.snoc (fun i : Fin d ↦ cbcGeneratingVector s N φ ψ γ (Fin.castLE hd.le i)) a) := by
  rcases d with _ | d'
  · have h1 : Fin.snoc
        (fun i : Fin 0 ↦ cbcGeneratingVector s N φ ψ γ (Fin.castLE hd.le i))
        (cbcGeneratingVector s N φ ψ γ ⟨0, hd⟩) = fun _ : Fin 1 ↦ 1 := by
      ext i
      have hi0 : i = 0 := Fin.ext (by omega)
      subst hi0
      change cbcGeneratingVector s N φ ψ γ ⟨0, hd⟩ = 1
      exact cbcGeneratingVector_zero hd N φ ψ γ
    have h2 : Fin.snoc
        (fun i : Fin 0 ↦ cbcGeneratingVector s N φ ψ γ (Fin.castLE hd.le i)) a =
        fun _ : Fin 1 ↦ a := by
      ext i
      have hi0 : i = 0 := Fin.ext (by omega)
      subst hi0
      rfl
    rw [h1, h2]
    exact (shiftAvgWorstCaseErrorSq_dim_one_eq_one N φ _ _ ha).ge
  · have hw : (fun i : Fin (d' + 1) ↦ cbcGeneratingVector s N φ ψ γ (Fin.castLE hd.le i)) =
        cbcPrefixVector N φ ψ γ (d' + 1) (Nat.le_of_succ_le hd) := by
      ext i; exact cbcPrefixVector_castLE N φ ψ γ s (d' + 1) hd.le le_rfl i
    have hlast : cbcGeneratingVector s N φ ψ γ ⟨d' + 1, hd⟩ =
        Classical.choose ((coprimeUnits N).exists_min_image
          (fun z_d ↦ shiftAvgWorstCaseErrorSq N φ (cbcPrefixPsi ψ hd) (cbcPrefixWeights γ hd)
            (Fin.snoc (cbcPrefixVector N φ ψ γ (d' + 1) (Nat.le_of_succ_le hd)) z_d))
          coprimeUnits_nonempty) := by
      have hcast := cbcPrefixVector_castLE N φ ψ γ s (d' + 2) hd le_rfl (Fin.last (d' + 1))
      have hidx : Fin.castLE hd (Fin.last (d' + 1)) = ⟨d' + 1, hd⟩ := rfl
      rw [hidx] at hcast
      rw [cbcGeneratingVector, hcast, cbcPrefixVector, Fin.snoc_last]
    rw [hw, hlast]
    exact (Classical.choose_spec ((coprimeUnits N).exists_min_image
      (fun z_d ↦ shiftAvgWorstCaseErrorSq N φ (cbcPrefixPsi ψ hd) (cbcPrefixWeights γ hd)
        (Fin.snoc (cbcPrefixVector N φ ψ γ (d' + 1) (Nat.le_of_succ_le hd)) z_d))
      coprimeUnits_nonempty)).2 a ha

end CBCAlgorithm

end Papers.arxiv_2503_05334
