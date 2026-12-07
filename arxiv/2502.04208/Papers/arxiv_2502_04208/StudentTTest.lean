module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter D. Grünwald, Wouter M. Koolen,
   "Supermartingales for One-Sided Tests: Sufficient Monotone Likelihood Ratios are Sufficient",
   arXiv:2502.04208, https://arxiv.org/abs/2502.04208. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2502_04208.StudentTTestMLR

import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Independence.InfinitePi

/-!
# Sequential Scale-Invariant One-Sided Student-`t` Test: Law Compatibility & Test Supermartingales

Formalization of the coordinate-density law compatibility, sequential test supermartingale, test
martingale, and concrete i.i.d. Gaussian non-vacuity witness for the scale-invariant one-sided
Student-`t` test of Grünwald and Koolen (`arXiv:2502.04208v2`, Section 2 Example 2 `\label{ex:t2}`,
`\label{eq:t-test}`) under standard Lean axioms, building on the statistic, noncentral-`t` MLR,
and Neyman–Fisher sufficiency infrastructure in `Papers.«arxiv-2502.04208».StudentTTestMLR`:

1. **Exact polar marginal density proof for `U_i = Y_i / |Y_0|`**: radial-polar integration and
   product-box pushforward establishing `gaussianReal_pi_scaleInv_map` and
   `gaussianReal_pi_scaleInv_map_one`.
2. **Coordinate-density law compatibility (`\label{ex:t2}`)**:
   `hasCoordinateDensityLaw_scaleInv_of_iIndepFun` under i.i.d. `Y_i ~ N(δ * σ, σ ^ 2)` (`σ > 0`).
3. **Sequential test supermartingale and martingale (`\label{eq:t-test}`)**:
   `isTestSupermartingale_scaleInvTTest_of_iIndepFun` (`δ ≤ δ₀ ≤ δPlus`),
   `isTestMartingale_scaleInvTTest_of_iIndepFun` (`δ = δ₀`), and
   `exists_scaleInvTTest_sufficient_mlr_witness`.

## Main declarations

- `Papers.«arxiv-2502.04208».hasCoordinateDensityLaw_scaleInv_of_iIndepFun`,
  `Papers.«arxiv-2502.04208».isTestSupermartingale_scaleInvTTest_of_iIndepFun`,
  `Papers.«arxiv-2502.04208».isTestMartingale_scaleInvTTest_of_iIndepFun`,
  `Papers.«arxiv-2502.04208».exists_scaleInvTTest_sufficient_mlr_witness`.

## Source correspondence

From `arxivsubmission.tex` (`arXiv:2502.04208v2`):
- `\label{ex:t2}`, `\label{eq:t-test}` (Section 2, Example 2):
  `hasCoordinateDensityLaw_scaleInv_of_iIndepFun`,
  `isTestSupermartingale_scaleInvTTest_of_iIndepFun`,
  `isTestMartingale_scaleInvTTest_of_iIndepFun`,
  `exists_scaleInvTTest_sufficient_mlr_witness`.

## Formalization notes

None in the results formalized in this module.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal BigOperators MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2502_04208

/-! #### Exact Polar Marginal Density Proof for `U_i = Y_i / |Y_0|` -/

section SufficiencyAndSupermartingale

private lemma ae_volume_fin_succ_zero_ne (k : ℕ) (u₀ : ℝ) :
    ∀ᵐ w ∂(volume : Measure (Fin (k + 1) → ℝ)), w 0 ≠ u₀ := by
  have hvol0 : (volume : Measure (Fin (k + 1) → ℝ)) {w | w 0 = u₀} = 0 := by
    rw [volume_pi]
    have hset : {w : Fin (k + 1) → ℝ | w 0 = u₀} =
        univ.pi fun j : Fin (k + 1) ↦ if j = 0 then {u₀} else univ := by
      ext w; simp only [mem_ofPred_eq, mem_univ_pi]
      exact ⟨fun hw j ↦ by split_ifs with hj <;> simp [hj, hw], fun h ↦ by simpa using h 0⟩
    rw [hset, Measure.pi_pi, Fin.prod_univ_succ]; simp
  exact compl_mem_ae_iff.mpr (by simpa [Set.compl_def] using hvol0)

private lemma lintegral_fJointScaleInv_radial (δ : ℝ) (k : ℕ)
    (u : ∀ i : Fin (k + 2), EScaleInv i.val)
    (hu : u ∈ suppJoint suppStepScaleInv (k + 2)) :
    (∫⁻ r in Ioi (0 : ℝ),
        (∏ i : Fin (k + 2), gaussianPDF δ 1 (r * u i)) * ENNReal.ofReal (r ^ (k + 1))) =
      ENNReal.ofReal (fJointScaleInv δ k u) := by
  let S2 : ℝ := ∑ i : Fin (k + 2), u i ^ 2
  have hS2_pos : 0 < S2 := zero_lt_one.trans_le (one_le_sum_sq_of_mem_suppJoint_scaleInv hu)
  have hsqrtS2_pos : 0 < Real.sqrt S2 := Real.sqrt_pos.2 hS2_pos
  let ν : ℝ := (k + 1 : ℝ)
  have hν_pos : 0 < ν := by positivity
  let m : ℝ := (k + 2 : ℝ)
  have hm_pos : 0 < m := by positivity
  let lam : ℝ := Real.sqrt m * δ
  let t : ℝ := scaleInvTStat (k + 1) u
  let θ : ℝ := lam * noncentralTPsi ν t
  have hquad : ∀ r : ℝ,
      ∑ i : Fin (k + 2), (r * u i - δ) ^ 2 =
        (r * Real.sqrt S2) ^ 2 - 2 * θ * (r * Real.sqrt S2) + lam ^ 2 := by
    intro r
    have hsum_expand : ∑ i : Fin (k + 2), (r * u i - δ) ^ 2 =
        r ^ 2 * S2 - 2 * r * δ * (∑ i : Fin (k + 2), u i) + m * δ ^ 2 := by
      simp_rw [show ∀ i : Fin (k + 2), (r * u i - δ) ^ 2 = r ^ 2 * u i ^ 2 - 2 * r * δ * u i + δ ^ 2
        from fun i ↦ by ring, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [S2, m]; push_cast; ring
    have hSS_pos : 0 < sampleSumSqDev u := sampleSumSqDev_pos_of_mem_suppJoint_scaleInv hu
    have hS2_eq : S2 = sampleSumSqDev u + (1 / m) * (∑ i, u i) ^ 2 := by
      have h := sum_sq_sub_inv_mul_sq_sum_eq_sampleSumSqDev (k + 1) u
      dsimp only [S2, m]; push_cast at h ⊢; linarith [show ∑ i, u i ^ 2 -
        1 / ((k : ℝ) + 2) * (∑ i, u i) ^ 2 = ∑ i, u i ^ 2 - 1 / ((k : ℝ) + 1 + 1) * (∑ i, u i) ^ 2
        by ring]
    have hν_add_t2 : ν + t ^ 2 = ν * (S2 / sampleSumSqDev u) := by
      have ht_sq : t ^ 2 = ((1 / m) * (∑ i, u i) ^ 2) / ((1 / ν) * sampleSumSqDev u) := by
        dsimp only [t, ν, m]
        rw [scaleInvTStat_apply, sum_sq_sub_inv_mul_sq_sum_eq_sampleSumSqDev, div_pow, mul_pow,
          one_div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        push_cast; ring
      rw [ht_sq, hS2_eq]; field_simp [hν_pos.ne', hSS_pos.ne', hm_pos.ne']
    have hpsi : noncentralTPsi ν t * Real.sqrt S2 = (1 / Real.sqrt m) * ∑ i, u i := by
      dsimp only [t, ν, m]
      rw [noncentralTPsi_def, hν_add_t2, Real.sqrt_mul hν_pos.le, Real.sqrt_div hS2_pos.le,
        scaleInvTStat_apply, sum_sq_sub_inv_mul_sq_sum_eq_sampleSumSqDev,
        Real.sqrt_mul (by positivity)]
      push_cast
      have h1 : Real.sqrt ((k : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
      have h2 : Real.sqrt (sampleSumSqDev u) ≠ 0 := (Real.sqrt_pos.2 hSS_pos).ne'
      rw [show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring]; field_simp [h1, h2, hsqrtS2_pos.ne']
      have hinv : Real.sqrt (1 / ((k : ℝ) + 1)) * Real.sqrt ((k : ℝ) + 1) = 1 := by
        rw [← Real.sqrt_mul (by positivity), one_div_mul_cancel (by positivity), Real.sqrt_one]
      dsimp only [ν]; linear_combination -(∑ i, u i) * hinv
    have hcross : θ * (r * Real.sqrt S2) = r * δ * ∑ i, u i := by
      dsimp only [θ, lam]; have hm_sqrt : Real.sqrt m ≠ 0 := (Real.sqrt_pos.2 hm_pos).ne'
      calc
        Real.sqrt m * δ * noncentralTPsi ν t * (r * Real.sqrt S2) =
            r * δ * (Real.sqrt m * (noncentralTPsi ν t * Real.sqrt S2)) := by ring
        _ = r * δ * ∑ i, u i := by rw [hpsi]; field_simp [hm_sqrt]
    rw [hsum_expand, mul_pow, Real.sq_sqrt hS2_pos.le, show lam ^ 2 = m * δ ^ 2 by
      dsimp only [lam]; rw [mul_pow, Real.sq_sqrt hm_pos.le]]
    dsimp only [θ, lam] at hcross ⊢
    linear_combination 2 * hcross
  have hprod_eq : ∀ r : ℝ, 0 < r →
      (∏ i : Fin (k + 2), gaussianPDF δ 1 (r * u i)) * ENNReal.ofReal (r ^ (k + 1)) =
        ENNReal.ofReal ((2 * Real.pi) ^ (-(ν + 1) / 2) * Real.exp (-lam ^ 2 / 2) *
          S2 ^ (-ν / 2)) *
          ENNReal.ofReal ((Real.sqrt S2 * r) ^ ν *
            Real.exp (-(Real.sqrt S2 * r) ^ 2 / 2 + θ * (Real.sqrt S2 * r))) := by
    intro r hr
    have hprod_real :
        ∏ i : Fin (k + 2), gaussianPDFReal δ 1 (r * u i) =
          (2 * Real.pi) ^ (-(ν + 1) / 2) * Real.exp (-lam ^ 2 / 2) *
            Real.exp (-(Real.sqrt S2 * r) ^ 2 / 2 + θ * (Real.sqrt S2 * r)) := by
      simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_sum]
      have hpow : ((Real.sqrt (2 * Real.pi))⁻¹) ^ (k + 2) = (2 * Real.pi) ^ (-(ν + 1) / 2) := by
        rw [inv_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          ← Real.rpow_neg (by positivity)]
        congr 1; dsimp only [ν]; push_cast; ring
      have hexp :
          Real.exp (∑ i : Fin (k + 2), -(r * u i - δ) ^ 2 / 2) =
            Real.exp (-lam ^ 2 / 2) *
              Real.exp (-(Real.sqrt S2 * r) ^ 2 / 2 + θ * (Real.sqrt S2 * r)) := by
        have hsum_neg : (∑ i : Fin (k + 2), -(r * u i - δ) ^ 2 / 2) =
            -(∑ i : Fin (k + 2), (r * u i - δ) ^ 2) / 2 := by
          rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ neg_div _ _
        rw [← Real.exp_add]; congr 1; rw [hsum_neg, hquad r]; ring
      rw [hpow, hexp]; ring
    have hr_pow : (r : ℝ) ^ (k + 1) = S2 ^ (-ν / 2) * (Real.sqrt S2 * r) ^ ν := by
      have hsqrt_pow : (Real.sqrt S2) ^ ν = S2 ^ (ν / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hS2_pos.le]; congr 1; ring
      rw [show (r : ℝ) ^ (k + 1) = r ^ ν by dsimp only [ν]; norm_cast,
        Real.mul_rpow hsqrtS2_pos.le hr.le, hsqrt_pow, ← mul_assoc, ← Real.rpow_add hS2_pos,
        show -ν / 2 + ν / 2 = 0 by ring, Real.rpow_zero, one_mul]
    have hprod_enn : (∏ i : Fin (k + 2), gaussianPDF δ 1 (r * u i)) =
        ENNReal.ofReal (∏ i : Fin (k + 2), gaussianPDFReal δ 1 (r * u i)) :=
      (ENNReal.ofReal_prod_of_nonneg fun i _ ↦ gaussianPDFReal_nonneg _ _ _).symm
    rw [hprod_enn, hprod_real, hr_pow, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  rw [setLIntegral_congr_fun measurableSet_Ioi hprod_eq,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hsubst := TauCeti.setLIntegral_comp_mul_left_mul_rpow
    (fun ρ : ℝ ↦ ENNReal.ofReal (ρ ^ ν * Real.exp (-ρ ^ 2 / 2 + θ * ρ)))
    hsqrtS2_pos (S := Ioi (0 : ℝ)) (T := Ioi (0 : ℝ)) measurableSet_Ioi
    (fun s ↦ ⟨fun hs ↦ mul_pos hsqrtS2_pos hs, fun hs ↦ pos_of_mul_pos_right hs hsqrtS2_pos.le⟩)
    Ioi_subset_Ici_self (0 : ℝ)
  simp only [Real.rpow_zero, ENNReal.ofReal_one, mul_one, zero_add] at hsubst
  have hmoment_int :
      (∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal (ρ ^ ν * Real.exp (-ρ ^ 2 / 2 + θ * ρ))) =
        ENNReal.ofReal (noncentralTRadialMoment ν θ) := by
    rw [noncentralTRadialMoment_def,
      ofReal_integral_eq_lintegral_ofReal
        (integrableOn_noncentralTRadialMoment_integrand (by linarith : -1 < ν) θ)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun ρ (hρ : 0 < ρ) ↦ by positivity)]
  rw [hsubst, hmoment_int, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hbk := bhowmikKingPrefactor_mul_noncentralTPDFReal hν_pos lam t
  have hS2_pow : Real.sqrt S2 ^ (-(1 : ℝ)) * S2 ^ (-ν / 2) = S2 ^ (-((k + 1 : ℝ) + 1) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hS2_pos.le, ← Real.rpow_add hS2_pos]
    congr 1; dsimp only [ν]; ring
  rw [fJointScaleInv_def, scaleInvQFactor_succ]
  calc
    (2 * Real.pi) ^ (-(ν + 1) / 2) * Real.exp (-lam ^ 2 / 2) * S2 ^ (-ν / 2) *
        Real.sqrt S2 ^ (-(1 : ℝ)) * noncentralTRadialMoment ν θ =
        ((2 * Real.pi) ^ (-(ν + 1) / 2) * Real.exp (-lam ^ 2 / 2) * noncentralTRadialMoment ν θ) *
          (Real.sqrt S2 ^ (-(1 : ℝ)) * S2 ^ (-ν / 2)) := by ring
    _ = noncentralTPDFReal (k + 1 : ℝ) (Real.sqrt (k + 2 : ℝ) * δ) (scaleInvTStat (k + 1) u) *
          (bhowmikKingPrefactor (k + 1 : ℝ) (scaleInvTStat (k + 1) u) *
            (∑ i : Fin (k + 2), u i ^ 2) ^ (-((k + 1 : ℝ) + 1) / 2)) := by
        rw [← hbk, hS2_pow]; dsimp only [ν, lam, t, S2]; ring

private lemma gaussianReal_div_abs_map (δ : ℝ) :
    (gaussianReal δ 1).map (fun x : ℝ ↦ x / |x|) =
      (nuStepScaleInv 0).withDensity (fun u₀ ↦ ENNReal.ofReal (fStep0 δ u₀)) := by
  let _ : IsProbabilityMeasure (gaussianReal (0 : ℝ) 1) := instIsProbabilityMeasureGaussianReal _ _
  let _ : IsProbabilityMeasure (gaussianReal δ 1) := instIsProbabilityMeasureGaussianReal _ _
  have hm : Measurable fun x : ℝ ↦ x / |x| := by fun_prop
  have hIio_Ioi : Disjoint (Iio (0 : ℝ)) (Ioi 0) :=
    Set.disjoint_iff.2 fun _ ⟨hy1, hy2⟩ ↦ lt_asymm hy1 hy2
  have hIio : (gaussianReal δ 1) (Iio 0) = ENNReal.ofReal (stdNormalCDF (-δ)) := by
    have hmap : gaussianReal δ 1 = (gaussianReal 0 1).map (fun z ↦ δ + z) := by
      simpa using (gaussianReal_map_const_add (μ := (0 : ℝ)) (v := 1) δ).symm
    have hpre : ((fun z : ℝ ↦ δ + z) ⁻¹' Iio 0) = Iio (-δ) := by
      ext z; simp only [mem_preimage, mem_Iio]; constructor <;> intro h <;> linarith
    have hIic : (gaussianReal (0 : ℝ) 1) (Iic (-δ)) = (gaussianReal (0 : ℝ) 1) (Iio (-δ)) := by
      rw [← Iio_union_right, measure_union (Set.disjoint_singleton_right.mpr (lt_irrefl _))
        (MeasurableSet.singleton (-δ)), gaussianReal_singleton_eq_zero, add_zero]
    rw [hmap, Measure.map_apply (measurable_const_add δ) measurableSet_Iio, hpre, ← hIic,
      stdNormalCDF_def, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hIoi : (gaussianReal δ 1) (Ioi 0) = ENNReal.ofReal (stdNormalCDF δ) := by
    have hpart : (gaussianReal δ 1) (Iio 0) + (gaussianReal δ 1) (Ioi 0) = 1 := by
      have hu : Iio (0 : ℝ) ∪ Ioi 0 = {(0 : ℝ)}ᶜ := by
        ext x; simp only [mem_union, mem_Iio, mem_Ioi, mem_compl_iff, mem_singleton_iff]
        exact ⟨by rintro (hx | hx) <;> linarith, lt_or_gt_of_ne⟩
      rw [← measure_union hIio_Ioi measurableSet_Ioi, hu,
        prob_compl_eq_one_sub (MeasurableSet.singleton 0), gaussianReal_singleton_eq_zero,
        tsub_zero]
    rw [hIio] at hpart
    have h1 : ENNReal.ofReal (stdNormalCDF (-δ)) + ENNReal.ofReal (stdNormalCDF δ) = 1 := by
      rw [← ENNReal.ofReal_add (stdNormalCDF_pos (-δ)).le (stdNormalCDF_pos δ).le,
        add_comm, stdNormalCDF_add_neg δ, ENNReal.ofReal_one]
    exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).1 (hpart.trans h1.symm)
  ext A hA
  rw [Measure.map_apply hm hA, withDensity_apply _ hA]
  let P_A := (fun x : ℝ ↦ x / |x|) ⁻¹' A
  have hsplit : (gaussianReal δ 1) P_A =
      (gaussianReal δ 1) (Iio 0 ∩ P_A) + (gaussianReal δ 1) (Ioi 0 ∩ P_A) := by
    have huniv : P_A = ({(0 : ℝ)} ∩ P_A) ∪ (Iio 0 ∩ P_A) ∪ (Ioi 0 ∩ P_A) := by
      ext x; simp only [mem_union, mem_inter_iff, mem_singleton_iff, mem_Iio, mem_Ioi]
      rcases lt_trichotomy x 0 with hx | rfl | hx <;> tauto
    have hd0 : Disjoint ({(0 : ℝ)} ∩ P_A) (Iio 0 ∩ P_A) :=
      Disjoint.mono inter_subset_left inter_subset_left
        (Set.disjoint_singleton_left.mpr (lt_irrefl 0))
    have hd1 : Disjoint (({(0 : ℝ)} ∩ P_A) ∪ (Iio 0 ∩ P_A)) (Ioi 0 ∩ P_A) :=
      disjoint_union_left.2 ⟨Disjoint.mono inter_subset_left inter_subset_left
        (Set.disjoint_singleton_left.mpr (lt_irrefl 0)),
        Disjoint.mono inter_subset_left inter_subset_left hIio_Ioi⟩
    conv_lhs => rw [huniv]
    rw [measure_union hd1 (measurableSet_Ioi.inter (hm hA)),
      measure_union hd0 (measurableSet_Iio.inter (hm hA)),
      measure_mono_null inter_subset_left (gaussianReal_singleton_eq_zero δ 0), zero_add]
  have hbranch0 : ∀ (s : Set ℝ) (u₀ : ℝ),
      (∀ x ∈ s, x / |x| = u₀) → (gaussianReal δ 1) s = ENNReal.ofReal (fStep0 δ u₀) →
      (gaussianReal δ 1) (s ∩ P_A) = A.indicator (fun z ↦ ENNReal.ofReal (fStep0 δ z)) u₀ := by
    intro s u₀ hconst hs_eq
    by_cases huA : u₀ ∈ A
    · have hsub : s ∩ P_A = s := by
        ext x; simp only [P_A, mem_inter_iff, mem_preimage, and_iff_left_iff_imp]
        intro hx; rw [hconst x hx]; exact huA
      rw [hsub, hs_eq, indicator_of_mem huA]
    · have hsub : s ∩ P_A = ∅ := by
        ext x; simp only [P_A, mem_inter_iff, mem_preimage, mem_empty_iff_false, iff_false, not_and]
        intro hx hmem; rw [hconst x hx] at hmem; exact huA hmem
      rw [hsub, measure_empty, indicator_of_notMem huA]
  have hneg := hbranch0 (Iio 0) (-1) (fun x hx ↦ by rw [abs_of_neg hx, div_neg, div_self hx.ne])
    (by rw [hIio, fStep0_neg_one])
  have hpos := hbranch0 (Ioi 0) 1 (fun x hx ↦ by rw [abs_of_pos hx, div_self hx.ne'])
    (by rw [hIoi, fStep0_one])
  classical
  rw [hsplit, hneg, hpos, nuStepScaleInv_zero, Measure.restrict_add, lintegral_add_measure,
    setLIntegral_dirac, setLIntegral_dirac]
  by_cases hm1 : (-1 : ℝ) ∈ A <;> by_cases hp1 : (1 : ℝ) ∈ A <;> simp [hm1, hp1]

private lemma gaussianReal_pi_div_abs_box (δ : ℝ) (k : ℕ)
    {s : Fin (k + 2) → Set ℝ} (hs : ∀ i, MeasurableSet (s i)) :
    ((Measure.pi fun _ : Fin (k + 2) ↦ gaussianReal δ 1).map
        (fun z : Fin (k + 2) → ℝ ↦ fun i ↦ z i / |z 0|)) (univ.pi s) =
      ∑ u₀ ∈ ({-1, 1} : Finset ℝ),
        (s 0).indicator 1 u₀ *
          ∫⁻ w : Fin (k + 1) → ℝ,
            (∏ j : Fin (k + 1), (s j.succ).indicator 1 (w j)) *
              ENNReal.ofReal (fJointScaleInv δ k (Fin.cons u₀ w)) ∂volume := by
  let _ : IsProbabilityMeasure (gaussianReal δ 1) := instIsProbabilityMeasureGaussianReal _ _
  have hm_proj : Measurable fun z : Fin (k + 2) → ℝ ↦ fun i ↦ z i / |z 0| :=
    Measurable.of_eval fun i ↦
      (measurable_pi_apply i).div (measurable_pi_apply (0 : Fin (k + 2))).norm
  rw [Measure.map_apply hm_proj (MeasurableSet.univ_pi hs)]
  let e0 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 2) ↦ ℝ) 0
  let mp := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 2) ↦ gaussianReal δ 1) 0
  let S_pre : Set (Fin (k + 2) → ℝ) :=
    ((fun z : Fin (k + 2) → ℝ ↦ z 0 / |z 0|) ⁻¹' s 0) ∩
      ⋂ j : Fin (k + 1), ((fun z : Fin (k + 2) → ℝ ↦ z j.succ / |z 0|) ⁻¹' s j.succ)
  have hS_meas : MeasurableSet S_pre :=
    ((hs 0).preimage ((measurable_pi_apply (0 : Fin (k + 2))).comp hm_proj)).inter
      (MeasurableSet.iInter fun j : Fin (k + 1) ↦
        (hs j.succ).preimage ((measurable_pi_apply j.succ).comp hm_proj))
  have hpre_eq : ((fun z : Fin (k + 2) → ℝ ↦ fun i ↦ z i / |z 0|) ⁻¹' univ.pi s) = S_pre := by
    ext z
    simp only [S_pre, mem_preimage, mem_inter_iff, mem_iInter, mem_univ_pi, Fin.forall_fin_succ]
  rw [hpre_eq, ← mp.symm.measure_preimage hS_meas.nullMeasurableSet,
    Measure.prod_apply (e0.symm.measurable hS_meas)]
  have hfiber : ∀ z₀ : ℝ, z₀ ≠ 0 →
      (Measure.pi fun _ : Fin (k + 1) ↦ gaussianReal δ 1)
        (Prod.mk z₀ ⁻¹' (e0.symm ⁻¹' S_pre)) =
      (s 0).indicator 1 (z₀ / |z₀|) *
        ∏ j : Fin (k + 1), ENNReal.ofReal |z₀| * ∫⁻ w in s j.succ, gaussianPDF δ 1 (|z₀| * w) := by
    intro z₀ hz₀
    have hr : 0 < |z₀| := abs_pos.mpr hz₀
    by_cases h0 : z₀ / |z₀| ∈ s 0
    · have hset : (Prod.mk z₀ ⁻¹' (e0.symm ⁻¹' S_pre)) =
          univ.pi (fun j : Fin (k + 1) ↦ {x : ℝ | x / |z₀| ∈ s j.succ}) := by
        ext z'
        simp only [S_pre, e0, mem_preimage, mem_inter_iff, mem_iInter, mem_univ_pi, mem_ofPred_eq,
          MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons, Fin.cons_zero, Fin.cons_succ,
          h0, true_and]
      rw [hset, indicator_of_mem h0, Pi.one_apply, one_mul, Measure.pi_pi]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hm_div : Measurable fun x : ℝ ↦ x / |z₀| := by fun_prop
      rw [gaussianReal_of_var_ne_zero δ one_ne_zero,
        show {x : ℝ | x / |z₀| ∈ s j.succ} = (fun x : ℝ ↦ x / |z₀|) ⁻¹' s j.succ from rfl,
        withDensity_apply _ ((hs j.succ).preimage hm_div)]
      have hpre_mul : (MeasurableEquiv.mulLeft₀ |z₀| hr.ne' ⁻¹'
          ((fun x : ℝ ↦ x / |z₀|) ⁻¹' s j.succ)) = s j.succ := by
        ext w; simp [MeasurableEquiv.coe_mulLeft₀, mul_div_cancel_left₀ _ hr.ne']
      have hscale := TauCeti.setLIntegral_comp_preimage_of_map_eq_smul
        (e := MeasurableEquiv.mulLeft₀ |z₀| hr.ne')
        (by
          have hmap := Real.map_volume_mul_left hr.ne'
          simpa [MeasurableEquiv.coe_mulLeft₀] using hmap)
        (gaussianPDF δ 1) ((fun x : ℝ ↦ x / |z₀|) ⁻¹' s j.succ)
      rw [hpre_mul] at hscale
      simp only [MeasurableEquiv.coe_mulLeft₀] at hscale
      rw [hscale, ← mul_assoc, ← ENNReal.ofReal_mul hr.le, mul_inv_cancel₀ hr.ne',
        ENNReal.ofReal_one, one_mul]
    · have hset : (Prod.mk z₀ ⁻¹' (e0.symm ⁻¹' S_pre)) = ∅ := by
        ext z'
        simp only [S_pre, e0, mem_preimage, mem_inter_iff, mem_iInter, mem_empty_iff_false,
          MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons, Fin.cons_zero, h0, false_and]
      rw [hset, measure_empty, indicator_of_notMem h0, zero_mul]
  have hae_ne : ∀ᵐ z₀ ∂gaussianReal δ 1, z₀ ≠ 0 := by
    rw [ae_iff]; simp only [Classical.not_not, ofPred_eq_eq_singleton]
    exact gaussianReal_singleton_eq_zero δ 0
  rw [lintegral_congr_ae (by filter_upwards [hae_ne] with z₀ hz₀ using hfiber z₀ hz₀)]
  have hm_prod : Measurable fun z₀ : ℝ ↦
      (s 0).indicator 1 (z₀ / |z₀|) *
        ∏ j : Fin (k + 1), ENNReal.ofReal |z₀| * ∫⁻ w in s j.succ, gaussianPDF δ 1 (|z₀| * w) := by
    refine Measurable.mul ((measurable_indicator_const_iff 1).2 (hs 0) |>.comp (by fun_prop))
      (Finset.measurable_prod _ fun j _ ↦
        Measurable.mul (ENNReal.measurable_ofReal.comp measurable_norm) ?_)
    have hm_int := Measurable.lintegral_prod_right' (ν := (volume : Measure ℝ))
      (f := fun p : ℝ × ℝ ↦ (s j.succ).indicator (fun w ↦ gaussianPDF δ 1 (|p.1| * w)) p.2)
      (((measurable_gaussianPDF δ 1).comp
        ((measurable_norm.comp measurable_fst).mul measurable_snd)).indicator
        (measurable_snd (hs j.succ)))
    simpa [lintegral_indicator (hs j.succ)] using hm_int
  rw [gaussianReal_of_var_ne_zero δ one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF δ 1) hm_prod]
  let F0 : ℝ → ℝ≥0∞ := fun z₀ ↦ gaussianPDF δ 1 z₀ * ((s 0).indicator 1 (z₀ / |z₀|) *
    ∏ j : Fin (k + 1), ENNReal.ofReal |z₀| * ∫⁻ w in s j.succ, gaussianPDF δ 1 (|z₀| * w))
  have hIio_Ioi : Disjoint (Iio (0 : ℝ)) (Ioi 0) :=
    Set.disjoint_iff.2 fun _ ⟨hy1, hy2⟩ ↦ lt_asymm hy1 hy2
  have hsplit_R :
      (∫⁻ z₀ : ℝ, F0 z₀) = (∫⁻ z₀ in Iio (0 : ℝ), F0 z₀) + (∫⁻ z₀ in Ioi (0 : ℝ), F0 z₀) := by
    have hIio_Ioi_eq : {(0 : ℝ)}ᶜ = Iio 0 ∪ Ioi 0 := by
      ext x; simp only [mem_compl_iff, mem_singleton_iff, mem_union, mem_Iio, mem_Ioi]
      exact ⟨lt_or_gt_of_ne, by rintro (hx | hx) <;> linarith⟩
    rw [← lintegral_add_compl F0 (MeasurableSet.singleton 0),
      setLIntegral_measure_zero _ _ (by simp), zero_add, hIio_Ioi_eq,
      lintegral_union measurableSet_Ioi hIio_Ioi]
  have hbranch : ∀ (u₀ : ℝ) (hu₀ : u₀ ∈ ({-1, 1} : Set ℝ)),
      (∫⁻ r in Ioi (0 : ℝ), gaussianPDF δ 1 (r * u₀) * ((s 0).indicator 1 u₀ *
          ∏ j : Fin (k + 1), ENNReal.ofReal r * ∫⁻ w in s j.succ, gaussianPDF δ 1 (r * w))) =
        (s 0).indicator 1 u₀ *
          ∫⁻ w : Fin (k + 1) → ℝ, (∏ j : Fin (k + 1), (s j.succ).indicator 1 (w j)) *
            ENNReal.ofReal (fJointScaleInv δ k (Fin.cons u₀ w)) ∂volume := by
    intro u₀ hu₀
    have hcongr_r : ∀ r ∈ Ioi (0 : ℝ),
        gaussianPDF δ 1 (r * u₀) * ((s 0).indicator 1 u₀ *
            ∏ j : Fin (k + 1), ENNReal.ofReal r * ∫⁻ w in s j.succ, gaussianPDF δ 1 (r * w)) =
          (s 0).indicator 1 u₀ *
            ∫⁻ w : Fin (k + 1) → ℝ, (∏ j : Fin (k + 1), (s j.succ).indicator 1 (w j)) *
              ((∏ i : Fin (k + 2),
                gaussianPDF δ 1 (r * Fin.cons (α := fun _ : Fin (k + 2) ↦ ℝ) u₀ w i)) *
                ENNReal.ofReal (r ^ (k + 1))) ∂volume := by
      intro r (hr0 : 0 < r)
      have hprod_w :
          (∏ j : Fin (k + 1), ENNReal.ofReal r * ∫⁻ w in s j.succ, gaussianPDF δ 1 (r * w)) =
            ENNReal.ofReal (r ^ (k + 1)) *
              ∫⁻ w : Fin (k + 1) → ℝ, (∏ j : Fin (k + 1), (s j.succ).indicator 1 (w j)) *
                (∏ j : Fin (k + 1), gaussianPDF δ 1 (r * w j)) ∂volume := by
        simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← ENNReal.ofReal_pow hr0.le, ← lintegral_indicator (hs _) _]
        rw [volume_pi, ← TauCeti.lintegral_fintype_prod_eq_prod
          (fun _ : Fin (k + 1) ↦ (volume : Measure ℝ))
          (f := fun j : Fin (k + 1) ↦ (s j.succ).indicator (fun x ↦ gaussianPDF δ 1 (r * x)))
          (fun j : Fin (k + 1) ↦
            ((measurable_gaussianPDF δ 1).comp (measurable_const_mul r)).indicator (hs j.succ))]
        congr 1; refine lintegral_congr fun w ↦ ?_
        rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun j _ ↦ ?_
        by_cases hw : w j ∈ s j.succ <;> simp [hw]
      rw [hprod_w, ← mul_assoc, ← mul_assoc,
        mul_comm (gaussianPDF δ 1 (r * u₀)) ((s 0).indicator 1 u₀),
        mul_assoc ((s 0).indicator 1 u₀), mul_assoc ((s 0).indicator 1 u₀),
        ← lintegral_const_mul' _ _
          (ENNReal.mul_ne_top (by rw [gaussianPDF_def]; exact ENNReal.ofReal_ne_top)
            ENNReal.ofReal_ne_top)]
      congr 1; refine lintegral_congr fun w ↦ ?_
      rw [Fin.prod_univ_succ (f := fun i : Fin (k + 2) ↦
        gaussianPDF δ 1 (r * Fin.cons (α := fun _ : Fin (k + 2) ↦ ℝ) u₀ w i))]
      simp only [Fin.cons_zero, Fin.cons_succ]
      ring
    rw [setLIntegral_congr_fun measurableSet_Ioi hcongr_r]
    by_cases h0 : u₀ ∈ s 0
    · simp only [indicator_of_mem h0, Pi.one_apply, one_mul]
      rw [lintegral_lintegral_swap]
      · refine lintegral_congr_ae ?_
        filter_upwards [ae_volume_fin_succ_zero_ne k u₀] with w hw
        by_cases hbox : ∀ j : Fin (k + 1), w j ∈ s j.succ
        · simp_rw [Finset.prod_eq_one fun j _ ↦
            (indicator_of_mem (hbox j) (1 : ℝ → ℝ≥0∞)).trans rfl, one_mul]
          exact lintegral_fJointScaleInv_radial δ k (Fin.cons u₀ w)
            ((mem_suppJoint_scaleInv_succ_succ_iff k _).2 ⟨hu₀, hw⟩)
        · push Not at hbox; obtain ⟨j, hj⟩ := hbox
          rw [Finset.prod_eq_zero (Finset.mem_univ j)
            (indicator_of_notMem hj (1 : ℝ → ℝ≥0∞)), zero_mul]; simp
      · refine AEMeasurable.mul
          (((Finset.measurable_prod _ fun (j : Fin (k + 1)) _ ↦
            ((measurable_indicator_const_iff 1).2 (hs j.succ)).comp
              (measurable_pi_apply j)).comp measurable_snd).aemeasurable)
          (AEMeasurable.mul ?_ ((ENNReal.measurable_ofReal.comp
            (measurable_id.pow_const (k + 1))).comp measurable_fst).aemeasurable)
        refine (Finset.measurable_prod _ fun (i : Fin (k + 2)) _ ↦ ?_).aemeasurable
        refine (measurable_gaussianPDF δ 1).comp ?_
        cases i using Fin.cases with
        | zero => exact measurable_fst.mul_const u₀
        | succ j => exact measurable_fst.mul ((measurable_pi_apply j).comp measurable_snd)
    · simp [indicator_of_notMem h0]
  have hIio_eq : (∫⁻ z₀ in Iio (0 : ℝ), F0 z₀) =
      ∫⁻ r in Ioi (0 : ℝ), gaussianPDF δ 1 (r * (-1)) * ((s 0).indicator 1 (-1) *
        ∏ j : Fin (k + 1), ENNReal.ofReal r * ∫⁻ w in s j.succ, gaussianPDF δ 1 (r * w)) := by
    have hmp_neg : MeasurePreserving (MeasurableEquiv.neg ℝ) volume volume :=
      ⟨measurable_neg, Measure.map_neg_eq_self volume⟩
    rw [← lintegral_indicator measurableSet_Iio _,
      ← hmp_neg.lintegral_comp_emb (MeasurableEquiv.neg ℝ).measurableEmbedding _,
      ← lintegral_indicator measurableSet_Ioi _]
    refine lintegral_congr fun r ↦ ?_
    by_cases hr0 : 0 < r
    · have hrneg : (MeasurableEquiv.neg ℝ) r ∈ Iio (0 : ℝ) := neg_lt_zero.mpr hr0
      rw [indicator_of_mem hrneg, indicator_of_mem (show r ∈ Ioi (0 : ℝ) from hr0)]
      dsimp only [F0]; simp only [MeasurableEquiv.neg_apply]
      rw [abs_neg, abs_of_pos hr0, neg_div, div_self hr0.ne', mul_neg_one]
    · have hrneg : (MeasurableEquiv.neg ℝ) r ∉ Iio (0 : ℝ) := by
        simp only [MeasurableEquiv.neg_apply, mem_Iio]; linarith
      rw [indicator_of_notMem hrneg, indicator_of_notMem (show r ∉ Ioi (0 : ℝ) from hr0)]
  have hIoi_eq : (∫⁻ z₀ in Ioi (0 : ℝ), F0 z₀) =
      ∫⁻ r in Ioi (0 : ℝ), gaussianPDF δ 1 (r * 1) * ((s 0).indicator 1 1 *
        ∏ j : Fin (k + 1), ENNReal.ofReal r * ∫⁻ w in s j.succ, gaussianPDF δ 1 (r * w)) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr0 : 0 < r) ↦ ?_
    dsimp only [F0]; rw [abs_of_pos hr0, div_self hr0.ne', mul_one]
  change (∫⁻ z₀ : ℝ, F0 z₀) = _
  rw [hsplit_R, hIio_eq, hIoi_eq, hbranch (-1) (by simp), hbranch 1 (by simp),
    Finset.sum_pair (by norm_num)]

private lemma nuStepScaleInv_withDensity_box (δ : ℝ) (k : ℕ)
    {s : Fin (k + 2) → Set ℝ} (hs : ∀ i, MeasurableSet (s i)) :
    ((Measure.pi fun i : Fin (k + 2) ↦ nuStepScaleInv i.val).withDensity
        (fun u ↦ ENNReal.ofReal (fJoint fCondScaleInv δ (k + 2) u))) (univ.pi s) =
      ∑ u₀ ∈ ({-1, 1} : Finset ℝ),
        (s 0).indicator 1 u₀ *
          ∫⁻ w : Fin (k + 1) → ℝ,
            (∏ j : Fin (k + 1), (s j.succ).indicator 1 (w j)) *
              ENNReal.ofReal (fJointScaleInv δ k (Fin.cons u₀ w)) ∂volume := by
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← lintegral_indicator (MeasurableSet.univ_pi hs) _]
  let eR := MeasurableEquiv.piFinSuccAbove (fun i : Fin (k + 2) ↦ EScaleInv i.val) 0
  let mpR := measurePreserving_piFinSuccAbove (fun i : Fin (k + 2) ↦ nuStepScaleInv i.val) 0
  have hf_meas : Measurable (fun p : EScaleInv 0 ×
        (∀ j : Fin (k + 1), EScaleInv (Fin.succAbove 0 j)) ↦
      (univ.pi s).indicator (fun u ↦ ENNReal.ofReal (fJoint fCondScaleInv δ (k + 2) u))
        (eR.symm p)) :=
    ((ENNReal.measurable_ofReal.comp
      (hasElementaryCondDensities_scaleInv.measurable_fJoint (mem_univ δ) (k + 2))).indicator
        (MeasurableSet.univ_pi hs)).comp eR.symm.measurable
  rw [← mpR.symm.lintegral_comp_emb eR.symm.measurableEmbedding _,
    lintegral_prod _ hf_meas.aemeasurable]
  simp only [eR, MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons,
    Fin.val_zero, Fin.succAbove_zero, Fin.val_succ, nuStepScaleInv_succ, ← volume_pi]
  have hinner : ∀ u₀ : ℝ, u₀ ∈ ({-1, 1} : Set ℝ) →
      (∫⁻ w : Fin (k + 1) → ℝ,
          (univ.pi s).indicator (fun u ↦ ENNReal.ofReal (fJoint fCondScaleInv δ (k + 2) u))
            (Fin.cons u₀ w) ∂volume) =
        (s 0).indicator 1 u₀ *
          ∫⁻ w : Fin (k + 1) → ℝ, (∏ j : Fin (k + 1), (s j.succ).indicator 1 (w j)) *
            ENNReal.ofReal (fJointScaleInv δ k (Fin.cons u₀ w)) ∂volume := by
    intro u₀ hu₀
    by_cases h0 : u₀ ∈ s 0
    · simp only [indicator_of_mem h0, Pi.one_apply, one_mul]
      refine lintegral_congr_ae ?_
      filter_upwards [ae_volume_fin_succ_zero_ne k u₀] with w hw
      by_cases hbox : ∀ j : Fin (k + 1), w j ∈ s j.succ
      · have hmem : Fin.cons u₀ w ∈ univ.pi s := by
          rw [mem_univ_pi, Fin.forall_fin_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
          exact ⟨h0, hbox⟩
        rw [indicator_of_mem hmem, Finset.prod_eq_one fun j _ ↦ indicator_of_mem (hbox j) _,
          one_mul, fJoint_fCondScaleInv_eq_fMarginal δ
            ((mem_suppJoint_scaleInv_succ_succ_iff k _).2 ⟨hu₀, hw⟩), fMarginalScaleInv_succ]
      · have hnot : Fin.cons u₀ w ∉ univ.pi s := by
          rw [mem_univ_pi, Fin.forall_fin_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
          exact fun h ↦ hbox h.2
        push Not at hbox; obtain ⟨j, hj⟩ := hbox
        rw [indicator_of_notMem hnot,
          Finset.prod_eq_zero (Finset.mem_univ j) (indicator_of_notMem hj _), zero_mul]
    · have hnot : ∀ w : Fin (k + 1) → ℝ, Fin.cons u₀ w ∉ univ.pi s := fun w ↦ by
        rw [mem_univ_pi, Fin.forall_fin_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
        exact fun h ↦ h0 h.1
      simp [indicator_of_notMem h0, hnot]
  rw [nuStepScaleInv_zero, lintegral_add_measure, lintegral_dirac, lintegral_dirac,
    hinner (-1) (by simp), hinner 1 (by simp), Finset.sum_pair (by norm_num)]

private lemma gaussianReal_pi_scaleInv_map (δ : ℝ) (k : ℕ) :
    (Measure.pi fun _ : Fin (k + 2) ↦ gaussianReal δ 1).map
        (fun z : Fin (k + 2) → ℝ ↦ fun i ↦ z i / |z 0|) =
      (Measure.pi fun i : Fin (k + 2) ↦ nuStepScaleInv i.val).withDensity
        (fun u ↦ ENNReal.ofReal (fJoint fCondScaleInv δ (k + 2) u)) := by
  let _ : IsProbabilityMeasure (gaussianReal δ 1) := instIsProbabilityMeasureGaussianReal _ _
  exact Measure.ext_pi fun s hs ↦
    (gaussianReal_pi_div_abs_box δ k hs).trans (nuStepScaleInv_withDensity_box δ k hs).symm

private lemma gaussianReal_pi_scaleInv_map_one (δ : ℝ) :
    (Measure.pi fun _ : Fin 1 ↦ gaussianReal δ 1).map
        (fun z : Fin 1 → ℝ ↦ fun _ : Fin 1 ↦ z 0 / |z 0|) =
      (Measure.pi fun _ : Fin 1 ↦ nuStepScaleInv 0).withDensity
        (fun u ↦ ENNReal.ofReal (fJoint fCondScaleInv δ 1 u)) := by
  let _ : IsProbabilityMeasure (gaussianReal δ 1) := instIsProbabilityMeasureGaussianReal _ _
  let e : ℝ ≃ᵐ (∀ i : Fin 1, EScaleInv i.val) :=
    { toFun := fun x _ ↦ x, invFun := fun u ↦ u 0, left_inv := fun _ ↦ rfl,
      right_inv := fun u ↦ by ext ⟨j, hj⟩; cases j with | zero => rfl | succ _ => omega,
      measurable_toFun := measurable_pi_iff.2 fun _ ↦ measurable_id,
      measurable_invFun := measurable_pi_apply 0 }
  have hmdiv : Measurable fun x : ℝ ↦ x / |x| := by fun_prop
  have hev : (Measure.pi fun _ : Fin 1 ↦ gaussianReal δ 1).map (fun z : Fin 1 → ℝ ↦ z 0) =
      gaussianReal δ 1 := by
    ext A hA
    rw [Measure.map_apply (measurable_pi_apply (0 : Fin 1)) hA,
      show ((fun z : Fin 1 → ℝ ↦ z 0) ⁻¹' A) = univ.pi fun _ : Fin 1 ↦ A by ext z; simp,
      Measure.pi_pi, Fin.prod_univ_one]
  rw [show (fun z : Fin 1 → ℝ ↦ fun _ : Fin 1 ↦ z 0 / |z 0|) =
        e ∘ ((fun x : ℝ ↦ x / |x|) ∘ fun z : Fin 1 → ℝ ↦ z 0) from rfl,
    ← Measure.map_map e.measurable (hmdiv.comp (measurable_pi_apply (0 : Fin 1))),
    ← Measure.map_map hmdiv (measurable_pi_apply (0 : Fin 1)), hev, gaussianReal_div_abs_map δ]
  have hpi1 : (Measure.pi fun _ : Fin 1 ↦ nuStepScaleInv 0) = (nuStepScaleInv 0).map e := by
    symm; refine (Measure.pi_eq fun s hs ↦ ?_).symm
    rw [Measure.map_apply e.measurable (MeasurableSet.univ_pi hs), Fin.prod_univ_one,
      show e ⁻¹' univ.pi s = s 0 by ext x; simp [e]]
  rw [hpi1]; ext B hB
  rw [Measure.map_apply e.measurable hB, withDensity_apply _ (e.measurable hB),
    withDensity_apply _ hB, ← lintegral_indicator (e.measurable hB) _,
    ← lintegral_indicator hB _]
  change (∫⁻ x, (e ⁻¹' B).indicator (fun z ↦ ENNReal.ofReal (fStep0 δ z)) x ∂nuStepScaleInv 0) =
    ∫⁻ u, B.indicator (ENNReal.ofReal ∘ fJoint fCondScaleInv δ 1) u ∂((nuStepScaleInv 0).map e)
  rw [lintegral_map ((ENNReal.measurable_ofReal.comp
    (hasElementaryCondDensities_scaleInv.measurable_fJoint (mem_univ δ) 1)).indicator hB)
    e.measurable]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : e x ∈ B
  · simp only [indicator_of_mem hx, indicator_of_mem (show x ∈ e ⁻¹' B from hx),
      Function.comp_apply]
    rw [fJoint_succ, fJoint_zero, one_mul, fCondScaleInv_zero]; rfl
  · simp [hx, show x ∉ e ⁻¹' B from hx]

/-- **Joint law compatibility (`HasCoordinateDensityLaw`) of the scale-invariant `t`-test model**:
under i.i.d. `Y_i ~ N(δ * σ, σ ^ 2)` (`0 < σ`), the maximal scale-invariant process
`U_i = Y_i / |Y_0|` and statistic `tStatScaleInv` satisfy `HasCoordinateDensityLaw` on `Δ = ℝ`. -/
theorem hasCoordinateDensityLaw_scaleInv_of_iIndepFun
    {Ω : Type*} [MeasurableSpace Ω] {P : ℝ → Measure Ω} {Y : ℕ → Ω → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hY_meas : ∀ i : ℕ, Measurable (Y i)) (hP : ∀ δ : ℝ, IsProbabilityMeasure (P δ))
    (hind : ∀ δ : ℝ, iIndepFun Y (P δ))
    (hY : ∀ δ : ℝ, ∀ i : ℕ, HasLaw (Y i) (gaussianReal (δ * σ) ⟨σ ^ 2, sq_nonneg σ⟩) (P δ)) :
    HasCoordinateDensityLaw P univ
      (fun i ω ↦ scaleInvariantObs (fun k ↦ Y k ω) i)
      nuStepScaleInv fCondScaleInv tStatScaleInv nuStatScaleInv fStatScaleInv := by
  let U : ∀ i, Ω → EScaleInv i := fun i ω ↦ scaleInvariantObs (fun k ↦ Y k ω) i
  have hU_meas : ∀ i : ℕ, Measurable (U i) := fun i ↦
    (measurable_scaleInvariantObs_coord i).comp (Measurable.of_eval hY_meas)
  have hZ_law_all : ∀ δ : ℝ, ∀ i : ℕ,
      HasLaw (fun ω ↦ Y i ω / σ) (gaussianReal δ 1) (P δ) := fun δ i ↦ by
    let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
    have hm : (gaussianReal (δ * σ) v).map (fun x : ℝ ↦ x / σ) = gaussianReal δ 1 := by
      rw [gaussianReal_map_div_const, mul_div_cancel_right₀ _ hσ.ne']
      congr 1; apply NNReal.coe_injective; change σ ^ 2 / σ ^ 2 = 1
      exact div_self (pow_ne_zero 2 hσ.ne')
    exact (HasLaw.mk (map_eq := hm)).fun_comp (hY δ i)
  refine ⟨hU_meas, fun δ _ ↦ hP δ, fun δ _ n ↦ ?_, fun δ _ n ↦ ?_⟩
  · let _ : IsProbabilityMeasure (P δ) := hP δ
    let _ : IsProbabilityMeasure (gaussianReal δ 1) := instIsProbabilityMeasureGaussianReal _ _
    let Z : ℕ → Ω → ℝ := fun i ω ↦ Y i ω / σ
    have hZ_ind : iIndepFun Z (P δ) :=
      (hind δ).comp (fun _ x ↦ x / σ) (fun _ ↦ measurable_id.div_const σ)
    have hU_eq_Z : ∀ i ω, U i ω = Z i ω / |Z 0 ω| := fun i ω ↦ by
      dsimp only [U, Z]
      rw [scaleInvariantObs_apply, abs_div, abs_of_pos hσ, div_div_div_cancel_right₀ hσ.ne']
    cases n with
    | zero =>
      have hsub : Subsingleton (∀ i : Fin 0, EScaleInv i.val) := inferInstance
      let _ : ∀ i : Fin 0, SigmaFinite (nuStepScaleInv i.val) := fun i ↦ Fin.elim0 i
      ext s hs
      rcases Set.eq_empty_or_nonempty s with rfl | ⟨u₀, hu₀⟩
      · simp
      · have hsu : s = univ := eq_univ_of_forall fun u ↦ Subsingleton.elim u₀ u ▸ hu₀
        rw [hsu, Measure.map_apply (measurable_prefixObs hU_meas 0) MeasurableSet.univ,
          preimage_univ, measure_univ,
          show (univ : Set (∀ i : Fin 0, EScaleInv i.val)) = univ.pi fun _ ↦ univ by ext u; simp,
          withDensity_apply _ (MeasurableSet.univ_pi fun _ ↦ MeasurableSet.univ)]
        simp [fJoint_zero]
    | succ m =>
      have hZ_pi : (P δ).map (prefixObs Z (m + 1)) =
          Measure.pi fun _ : Fin (m + 1) ↦ gaussianReal δ 1 :=
        ((hZ_ind.precomp Fin.val_injective).hasLaw_pi
          fun i : Fin (m + 1) ↦ hZ_law_all δ i.val).map_eq
      have hpref_comp : prefixObs U (m + 1) =
          (fun z : Fin (m + 1) → ℝ ↦ fun i : Fin (m + 1) ↦ z i / |z 0|) ∘
            prefixObs Z (m + 1) := by ext ω i; exact hU_eq_Z i.val ω
      have hm_proj : Measurable fun z : Fin (m + 1) → ℝ ↦ fun i : Fin (m + 1) ↦ z i / |z 0| :=
        Measurable.of_eval fun i ↦
          (measurable_pi_apply i).div (measurable_pi_apply (0 : Fin (m + 1))).norm
      rw [hpref_comp, ← Measure.map_map hm_proj
        (measurable_prefixObs (fun i ↦ (hY_meas i).div_const σ) (m + 1)), hZ_pi]
      cases m with
      | zero =>
        have heq_fn : (fun z : Fin 1 → ℝ ↦ fun i : Fin 1 ↦ z i / |z 0|) =
            fun z : Fin 1 → ℝ ↦ fun _ : Fin 1 ↦ z 0 / |z 0| :=
          funext fun z ↦ funext fun ⟨j, hj⟩ ↦ by cases j with | zero => rfl | succ _ => omega
        have hnu1 : (fun i : Fin 1 ↦ nuStepScaleInv i.val) = fun _ : Fin 1 ↦ nuStepScaleInv 0 :=
          funext fun ⟨j, hj⟩ ↦ by cases j with | zero => rfl | succ _ => omega
        rw [heq_fn, hnu1]; exact gaussianReal_pi_scaleInv_map_one δ
      | succ k => exact gaussianReal_pi_scaleInv_map δ k
  · cases n with
    | zero =>
      have hU0 : (fun ω ↦ tStatScaleInv 0 (prefixObs U 1 ω)) =
          (fun x : ℝ ↦ x / |x|) ∘ (fun ω ↦ Y 0 ω / σ) := by
        ext ω
        dsimp only [Function.comp_apply, U]
        rw [tStatScaleInv_zero, prefixObs_apply, Fin.val_zero, scaleInvariantObs_apply, abs_div,
          abs_of_pos hσ, div_div_div_cancel_right₀ hσ.ne']
      rw [hU0, ← Measure.map_map (by fun_prop) ((hY_meas 0).div_const σ), (hZ_law_all δ 0).map_eq,
        gaussianReal_div_abs_map, nuStepScaleInv_zero, nuStatScaleInv_zero]
      simp [fStatScaleInv_zero]
    | succ k =>
      have hT := hasLaw_scaleInvTStat_scaleInvariantObs_of_iIndepFun (Nat.succ_pos k) hσ
        (hind δ) (hY δ)
      rw [Nat.cast_succ, add_assoc, one_add_one_eq_two] at hT
      have hpdf : (fun t ↦ ENNReal.ofReal (fStatScaleInv (k + 1) δ t)) =
          noncentralTPDF (k + 1 : ℝ) (Real.sqrt (k + 2 : ℝ) * δ) :=
        funext fun t ↦ (by
          rw [fStatScaleInv_succ, noncentralTPDF_eq_ofReal])
      have hcomp : (fun ω ↦ tStatScaleInv (k + 1) (prefixObs U (k + 1 + 1) ω)) =
          fun ω ↦ scaleInvTStat (k + 1) (prefixObs U (k + 1 + 1) ω) :=
        funext fun ω ↦ tStatScaleInv_succ k _
      rw [hcomp, hT.map_eq, noncentralTMeasure_eq_withDensity, ← hpdf, nuStatScaleInv_succ]

/-- **Main Example 2 Theorem (`\label{ex:t2}`, `\label{eq:t-test}`)**: for i.i.d. observations
`Y_i ~ N(δ * σ, σ ^ 2)` (`0 < σ`) and any `δ ≤ δ₀ ≤ δPlus`, both the joint likelihood-ratio
process `jointLRProcess` and the product of past-conditional `t`-statistic likelihood ratios
`prodCondStatLRProcess` of the maximal scale-invariant process `U_i = Y_i / |Y_0|` are test
supermartingales on `(Ω, prefixFiltration U, P δ)`. -/
theorem isTestSupermartingale_scaleInvTTest_of_iIndepFun
    {Ω : Type*} [MeasurableSpace Ω] {P : ℝ → Measure Ω} {Y : ℕ → Ω → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hY_meas : ∀ i : ℕ, Measurable (Y i)) (hP : ∀ δ : ℝ, IsProbabilityMeasure (P δ))
    (hind : ∀ δ : ℝ, iIndepFun Y (P δ))
    (hY : ∀ δ : ℝ, ∀ i : ℕ, HasLaw (Y i) (gaussianReal (δ * σ) ⟨σ ^ 2, sq_nonneg σ⟩) (P δ))
    {δ δ₀ δPlus : ℝ} (hle₀ : δ ≤ δ₀) (hlePlus : δ₀ ≤ δPlus) :
    let U : ∀ i, Ω → EScaleInv i := fun i ω ↦ scaleInvariantObs (fun k ↦ Y k ω) i
    let hLaw := hasCoordinateDensityLaw_scaleInv_of_iIndepFun hσ hY_meas hP hind hY
    IsTestSupermartingale (jointLRProcess U fCondScaleInv δ₀ δPlus)
        (prefixFiltration U hLaw.measurable_U) (P δ) ∧
      IsTestSupermartingale (prodCondStatLRProcess U fCondScaleInv tStatScaleInv fStatScaleInv
        suppStatScaleInv δ₀ δPlus) (prefixFiltration U hLaw.measurable_U) (P δ) := by
  dsimp only
  have hLaw := hasCoordinateDensityLaw_scaleInv_of_iIndepFun hσ hY_meas hP hind hY
  exact ⟨isTestSupermartingale_jointLRProcess_of_sufficient_mlr hasElementaryCondDensities_scaleInv
      hasNeymanFisherSufficiency_scaleInv hLaw (mem_univ δ) (mem_univ δ₀) (mem_univ δPlus)
      hle₀ hlePlus,
    isTestSupermartingale_prodCondStatLRProcess_of_sufficient_mlr
      hasElementaryCondDensities_scaleInv hasNeymanFisherSufficiency_scaleInv hLaw
      (mem_univ δ) (mem_univ δ₀) (mem_univ δPlus) hle₀ hlePlus⟩

/-- At the simple null `δ = δ₀`, both `jointLRProcess` and `prodCondStatLRProcess` of the
sequential scale-invariant `t`-test are test martingales on `(Ω, prefixFiltration U, P δ₀)`. -/
theorem isTestMartingale_scaleInvTTest_of_iIndepFun
    {Ω : Type*} [MeasurableSpace Ω] {P : ℝ → Measure Ω} {Y : ℕ → Ω → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hY_meas : ∀ i : ℕ, Measurable (Y i)) (hP : ∀ δ : ℝ, IsProbabilityMeasure (P δ))
    (hind : ∀ δ : ℝ, iIndepFun Y (P δ))
    (hY : ∀ δ : ℝ, ∀ i : ℕ, HasLaw (Y i) (gaussianReal (δ * σ) ⟨σ ^ 2, sq_nonneg σ⟩) (P δ))
    (δ₀ δPlus : ℝ) :
    let U : ∀ i, Ω → EScaleInv i := fun i ω ↦ scaleInvariantObs (fun k ↦ Y k ω) i
    let hLaw := hasCoordinateDensityLaw_scaleInv_of_iIndepFun hσ hY_meas hP hind hY
    IsTestMartingale (jointLRProcess U fCondScaleInv δ₀ δPlus)
        (prefixFiltration U hLaw.measurable_U) (P δ₀) ∧
      IsTestMartingale (prodCondStatLRProcess U fCondScaleInv tStatScaleInv fStatScaleInv
        suppStatScaleInv δ₀ δPlus) (prefixFiltration U hLaw.measurable_U) (P δ₀) :=
  isTestMartingale_jointLRProcess_and_prodCondStatLRProcess
    hasElementaryCondDensities_scaleInv hasNeymanFisherSufficiency_scaleInv
    (hasCoordinateDensityLaw_scaleInv_of_iIndepFun hσ hY_meas hP hind hY)
    (mem_univ δ₀) (mem_univ δPlus)

/-- **Concrete sequential scale-invariant `t`-test non-vacuity witness**: on the canonical i.i.d.
Gaussian sequence space `Ω = ℕ → ℝ` (`P δ = Measure.infinitePi fun _ : ℕ ↦ gaussianReal δ 1`),
the maximal scale-invariant process `U_i(ω) = ω_i / |ω_0|` simultaneously satisfies
`HasElementaryCondDensities`, `HasNeymanFisherSufficiency`, and `HasCoordinateDensityLaw`, with
genuinely nonconstant likelihood ratios that form a test martingale under `δ = 0` and a test
supermartingale under `δ = -1 < 0` against `δPlus = 1`. -/
theorem exists_scaleInvTTest_sufficient_mlr_witness :
    let P : ℝ → Measure (ℕ → ℝ) := fun δ ↦ Measure.infinitePi fun _ : ℕ ↦ gaussianReal δ 1
    let U : ∀ i, (ℕ → ℝ) → EScaleInv i := fun i ω ↦ scaleInvariantObs ω i
    let hU : ∀ i, Measurable (U i) := measurable_scaleInvariantObs_coord
    HasElementaryCondDensities univ suppStepScaleInv fCondScaleInv ∧
      HasNeymanFisherSufficiency univ suppStepScaleInv fCondScaleInv tStatScaleInv
        suppStatScaleInv nuStatScaleInv fStatScaleInv scaleInvQFactor ∧
      HasCoordinateDensityLaw P univ U nuStepScaleInv fCondScaleInv tStatScaleInv
        nuStatScaleInv fStatScaleInv ∧
      jointLRProcess U fCondScaleInv 0 1 2
          (fun i ↦ if i = 0 then 1 else if i = 1 then 0 else 2) ≠
        jointLRProcess U fCondScaleInv 0 1 2
          (fun i ↦ if i = 0 then 1 else if i = 1 then 2 else 0) ∧
      IsTestMartingale (jointLRProcess U fCondScaleInv 0 1) (prefixFiltration U hU) (P 0) ∧
      IsTestSupermartingale (jointLRProcess U fCondScaleInv 0 1)
        (prefixFiltration U hU) (P (-1)) := by
  dsimp only
  let P : ℝ → Measure (ℕ → ℝ) := fun δ ↦ Measure.infinitePi fun _ : ℕ ↦ gaussianReal δ 1
  let U : ∀ i, (ℕ → ℝ) → EScaleInv i := fun i ω ↦ scaleInvariantObs ω i
  have hP : ∀ δ : ℝ, IsProbabilityMeasure (P δ) := fun δ ↦ by
    let _ : IsProbabilityMeasure (gaussianReal δ 1) := instIsProbabilityMeasureGaussianReal _ _
    dsimp only [P]; infer_instance
  have hind : ∀ δ : ℝ, iIndepFun (fun i (ω : ℕ → ℝ) ↦ ω i) (P δ) := fun δ ↦ by
    let _ : IsProbabilityMeasure (gaussianReal δ 1) := instIsProbabilityMeasureGaussianReal _ _
    exact TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ gaussianReal δ 1)
  have hY : ∀ δ : ℝ, ∀ i : ℕ,
      HasLaw (fun ω : ℕ → ℝ ↦ ω i) (gaussianReal (δ * 1) ⟨1 ^ 2, sq_nonneg 1⟩) (P δ) := fun δ i ↦ by
    let _ : IsProbabilityMeasure (gaussianReal δ 1) := instIsProbabilityMeasureGaussianReal _ _
    rw [show gaussianReal (δ * 1) ⟨1 ^ 2, sq_nonneg 1⟩ = gaussianReal δ 1 by
      rw [mul_one]; congr 1; apply Subtype.ext; norm_num]
    exact HasLaw.mk (aemeasurable := (measurable_pi_apply i).aemeasurable)
      (map_eq := Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ gaussianReal δ 1) i)
  have hne : jointLRProcess U fCondScaleInv 0 1 2
        (fun i ↦ if i = 0 then 1 else if i = 1 then 0 else 2) ≠
      jointLRProcess U fCondScaleInv 0 1 2
        (fun i ↦ if i = 0 then 1 else if i = 1 then 2 else 0) := by
    have hp₁ : prefixObs U 2 (fun i ↦ if i = 0 then 1 else if i = 1 then 0 else 2) = ![1, 0] := by
      ext j; fin_cases j <;> simp [prefixObs_apply, U]
    have hp₂ : prefixObs U 2 (fun i ↦ if i = 0 then 1 else if i = 1 then 2 else 0) = ![1, 2] := by
      ext j; fin_cases j <;> simp [prefixObs_apply, U]
    have hm₁ : (![1, 0] : ∀ i : Fin 2, EScaleInv i.val) ∈ suppJoint suppStepScaleInv 2 := by
      rw [mem_suppJoint_scaleInv_succ_succ_iff]; norm_num
    have hm₂ : (![1, 2] : ∀ i : Fin 2, EScaleInv i.val) ∈ suppJoint suppStepScaleInv 2 := by
      rw [mem_suppJoint_scaleInv_succ_succ_iff]; norm_num
    rw [jointLRProcess_def, jointLRProcess_def, hp₁, hp₂,
      jointLR_scaleInv_eq_noncentralTPDFReal_div hm₁,
      jointLR_scaleInv_eq_noncentralTPDFReal_div hm₂,
      show scaleInvTStat 1 ![1, 0] = 1 by rw [scaleInvTStat_fin_two_one]; norm_num,
      show scaleInvTStat 1 ![1, 2] = 3 by
        rw [scaleInvTStat_fin_two_one, show (1 : ℝ) - 2 = -1 by norm_num,
          abs_of_neg (by norm_num : (-1 : ℝ) < 0)]; norm_num]
    simpa [Nat.cast_zero, zero_add, Nat.cast_one, mul_zero, mul_one] using
      (strictMono_noncentralTPDFReal_div one_pos
        (mul_lt_mul_of_pos_left zero_lt_one (Real.sqrt_pos.2 (by norm_num)))
        (by norm_num : (1 : ℝ) < 3)).ne
  exact ⟨hasElementaryCondDensities_scaleInv, hasNeymanFisherSufficiency_scaleInv,
    hasCoordinateDensityLaw_scaleInv_of_iIndepFun zero_lt_one measurable_pi_apply hP hind hY, hne,
    (isTestMartingale_scaleInvTTest_of_iIndepFun zero_lt_one measurable_pi_apply hP hind hY 0 1).1,
    (isTestSupermartingale_scaleInvTTest_of_iIndepFun zero_lt_one measurable_pi_apply
      hP hind hY (by norm_num : (-1 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 1)).1⟩

end SufficiencyAndSupermartingale

end Papers.arxiv_2502_04208

end
