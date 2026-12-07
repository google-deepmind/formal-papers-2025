module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey G. Bobkov, Friedrich Götze,
   "A Quantitative Cramér-Wold Theorem for Zolotarev Distances", arXiv:2506.17745,
   https://arxiv.org/abs/2506.17745. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_17745.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Papers.arxiv_2506_17745.FourierBounds
import Papers.arxiv_2506_17745.Smoothing
import Papers.arxiv_2506_17745.Truncation
import Papers.arxiv_2506_17745.WassersteinSmoothing
import Papers.arxiv_2506_17745.ZolotarevSeminorm

/-!
# Proof of Theorem 1.2 and Corollary 1.3 (Section 7)

Formalization of Section 7 (`Proof of Theorem 1.2`) and Corollary 1.3 of Sergey G. Bobkov and
Friedrich Götze, *A Quantitative Cramér–Wold Theorem for Zolotarev Distances* (`arXiv:2506.17745`),
proving the sharp homogeneous repair `b^{p(1 - β)}` of eq. `(1.4)` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2506_17745.theorem_1_2_zolotarev_cramer_wold`:
  Repaired Theorem 1.2 (`ζ_p(μ, ν) ≤ (c d)^p b^{p(1 - β)} (sup_{|θ|=1} ζ_p(μ_θ, ν_θ))^β`,
  `β = 2 / (2 + d q / (p (q - p)))`) under standard Lean axioms.
- `Papers.arxiv_2506_17745.corollary_1_3_zolotarev_unit_ball`:
  Corollary 1.3 for probability measures supported on the closed unit ball `B_1 ⊆ ℝ^d` with
  exponent `2 / (2 + d / p)`.

## Source correspondence

- `Cramer-Wold.for.Zolotarev.distance.4.tex`, Section 1
  (Theorem 1.2, eq. `(1.4)`, lines 228–243; Corollary 1.3, lines 246–252) and Section 7
  (lines 1104–1315).
-/

namespace Papers.arxiv_2506_17745

open MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

public section

/-! ### Elementary inequalities and Cauchy–Schwarz -/

private theorem pow_le_three_pow_mul_factorial (p : ℕ) :
    (p : ℝ) ^ p ≤ (3 : ℝ) ^ p * (p.factorial : ℝ) := by
  induction p with
  | zero => simp
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · norm_num
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      have hexp1 : Real.exp 1 ≤ 3 := by
        have h := Real.exp_one_lt_d9
        linarith
      have h1plus : (1 + 1 / (n : ℝ)) ^ n ≤ 3 := by
        calc (1 + 1 / (n : ℝ)) ^ n
            ≤ (Real.exp (1 / (n : ℝ))) ^ n := by
              refine pow_le_pow_left₀ (by positivity) ?_ n
              linarith [Real.add_one_le_exp (1 / (n : ℝ))]
          _ = Real.exp ((n : ℝ) * (1 / (n : ℝ))) := (Real.exp_nat_mul _ n).symm
          _ = Real.exp 1 := by field_simp [hn_pos.ne']
          _ ≤ 3 := hexp1
      have hfac : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hpow_split : ((n : ℝ) + 1) ^ (n + 1) =
          ((n : ℝ) + 1) * (1 + 1 / (n : ℝ)) ^ n * (n : ℝ) ^ n := by
        rw [pow_succ']
        have h1 : (n : ℝ) + 1 = (1 + 1 / (n : ℝ)) * (n : ℝ) := by field_simp [hn_pos.ne']
        conv_lhs => rhs; rw [h1, mul_pow]
        ring
      rw [Nat.cast_add, Nat.cast_one, hpow_split, hfac, pow_succ]
      calc ((n : ℝ) + 1) * (1 + 1 / (n : ℝ)) ^ n * (n : ℝ) ^ n
          ≤ ((n : ℝ) + 1) * 3 * ((3 : ℝ) ^ n * (n.factorial : ℝ)) := by
            have : 0 ≤ (n : ℝ) + 1 := by positivity
            have : 0 ≤ (1 + 1 / (n : ℝ)) ^ n := by positivity
            have : 0 ≤ (n : ℝ) ^ n := by positivity
            gcongr
        _ = (3 : ℝ) ^ n * 3 * (((n : ℝ) + 1) * (n.factorial : ℝ)) := by ring

private theorem integral_mul_le_sqrt_mul_sqrt_cw {d : ℕ}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Integrable (fun x ↦ f x ^ 2) volume) (hg : Integrable (fun x ↦ g x ^ 2) volume)
    (hfm : AEStronglyMeasurable f volume) (hgm : AEStronglyMeasurable g volume) :
    Integrable (fun x ↦ f x * g x) volume ∧
      ∫ x, f x * g x ≤ Real.sqrt (∫ x, f x ^ 2) * Real.sqrt (∫ x, g x ^ 2) := by
  have hflp : MemLp f 2 volume := (memLp_two_iff_integrable_sq_norm hfm).mpr <| by
    simpa [Real.norm_eq_abs, sq_abs] using hf
  have hglp : MemLp g 2 volume := (memLp_two_iff_integrable_sq_norm hgm).mpr <| by
    simpa [Real.norm_eq_abs, sq_abs] using hg
  have hfg : Integrable (fun x ↦ f x * g x) volume := hflp.integrable_mul hglp
  refine ⟨hfg, ?_⟩
  set A : ℝ := ∫ x, f x ^ 2
  set B : ℝ := ∫ x, g x ^ 2
  have hA : 0 ≤ A := integral_nonneg fun x ↦ sq_nonneg (f x)
  have hB : 0 ≤ B := integral_nonneg fun x ↦ sq_nonneg (g x)
  have hquad : ∀ t : ℝ, 0 < t → ∫ x, f x * g x ≤ (t / 2) * A + (1 / (2 * t)) * B := by
    intro t ht
    have hpt : ∀ x, f x * g x ≤ (t / 2) * f x ^ 2 + (1 / (2 * t)) * g x ^ 2 := fun x ↦ by
      have hsq : 0 ≤ (Real.sqrt t * f x - (1 / Real.sqrt t) * g x) ^ 2 := sq_nonneg _
      have hst : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
      have hst0 : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
      have hexp : (Real.sqrt t * f x - (1 / Real.sqrt t) * g x) ^ 2 =
          t * f x ^ 2 - 2 * (f x * g x) + (1 / t) * g x ^ 2 := by
        have hinv : (1 / Real.sqrt t) ^ 2 = 1 / t := by
          rw [div_pow, one_pow, hst]
        calc (Real.sqrt t * f x - (1 / Real.sqrt t) * g x) ^ 2
            = Real.sqrt t ^ 2 * f x ^ 2 -
                2 * (Real.sqrt t * (1 / Real.sqrt t)) * (f x * g x) +
                (1 / Real.sqrt t) ^ 2 * g x ^ 2 := by ring
          _ = t * f x ^ 2 - 2 * (f x * g x) + (1 / t) * g x ^ 2 := by
              rw [hst, hinv, mul_one_div_cancel hst0, mul_one]
      have h12 : 1 / (2 * t) = (1 / t) / 2 := by field_simp [ht.ne']
      rw [hexp] at hsq
      rw [h12]
      linarith
    calc ∫ x, f x * g x
        ≤ ∫ x, ((t / 2) * f x ^ 2 + (1 / (2 * t)) * g x ^ 2) :=
          integral_mono hfg ((hf.const_mul _).add (hg.const_mul _)) hpt
      _ = (t / 2) * A + (1 / (2 * t)) * B := by
          rw [integral_add (hf.const_mul _) (hg.const_mul _),
            integral_const_mul, integral_const_mul]
  rcases eq_or_lt_of_le hA with hA0 | hA_pos
  · rw [← hA0, Real.sqrt_zero, zero_mul]
    by_contra hlt; push Not at hlt
    have h1 := hquad ((B + 1) / (∫ x, f x * g x)) (by positivity)
    rw [← hA0, mul_zero, zero_add] at h1
    have hI : 0 < ∫ x, f x * g x := hlt
    have hrew : 1 / (2 * ((B + 1) / ∫ x, f x * g x)) * B =
        (B / (2 * (B + 1))) * ∫ x, f x * g x := by field_simp [hI.ne', (by linarith : B + 1 ≠ 0)]
    rw [hrew] at h1
    have hfrac : B / (2 * (B + 1)) < 1 := by
      rw [div_lt_one (by linarith)]; linarith
    nlinarith
  · rcases eq_or_lt_of_le hB with hB0 | hB_pos
    · rw [← hB0, Real.sqrt_zero, mul_zero]
      by_contra hlt; push Not at hlt
      have h1 := hquad ((∫ x, f x * g x) / (A + 1)) (by positivity)
      rw [← hB0, mul_zero, add_zero] at h1
      have hrew : (∫ x, f x * g x) / (A + 1) / 2 * A =
          (A / (2 * (A + 1))) * ∫ x, f x * g x := by field_simp [(by linarith : A + 1 ≠ 0)]
      rw [hrew] at h1
      have hfrac : A / (2 * (A + 1)) < 1 := by
        rw [div_lt_one (by linarith)]; linarith
      nlinarith
    · have h1 := hquad (Real.sqrt B / Real.sqrt A) (by positivity)
      have hsqA : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA
      have hsqB : Real.sqrt B ^ 2 = B := Real.sq_sqrt hB
      have hA_ne : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA_pos).ne'
      have hB_ne : Real.sqrt B ≠ 0 := (Real.sqrt_pos.mpr hB_pos).ne'
      refine h1.trans_eq ?_
      calc Real.sqrt B / Real.sqrt A / 2 * A + 1 / (2 * (Real.sqrt B / Real.sqrt A)) * B
          = Real.sqrt B / Real.sqrt A / 2 * (Real.sqrt A ^ 2) +
              1 / (2 * (Real.sqrt B / Real.sqrt A)) * (Real.sqrt B ^ 2) := by
            rw [hsqA, hsqB]
        _ = Real.sqrt A * Real.sqrt B := by field_simp [hA_ne, hB_ne]; ring

/-! ### Moment comparisons and signed-measure helpers -/

private theorem integrable_norm_rpow_of_hasMomentBound {d : ℕ} {p q b : ℝ}
    (hp : 0 < p) (hpq : p < q) (hb : 0 ≤ b)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : HasMomentBound q b μ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ p) μ ∧
      ∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ p ∂μ ≤ b ^ p := by
  have hμ' := (hasMomentBound_iff q b μ).mp hμ
  have : IsProbabilityMeasure μ := hμ'.1
  have hq : 0 < q := lt_trans hp hpq
  have hmeas : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ p) μ :=
    (continuous_norm.rpow_const fun _ ↦ Or.inr hp.le).aestronglyMeasurable
  have hdom : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ) + ‖x‖ ^ q) μ :=
    (integrable_const 1).add hμ'.2.1
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ p) μ := by
    refine hdom.mono' hmeas (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) p)]
    by_cases hx : ‖x‖ ≤ 1
    · have h1 : ‖x‖ ^ p ≤ 1 :=
        (Real.rpow_le_rpow (norm_nonneg x) hx hp.le).trans_eq (Real.one_rpow p)
      linarith [Real.rpow_nonneg (norm_nonneg x) q]
    · push Not at hx
      have h2 : ‖x‖ ^ p ≤ ‖x‖ ^ q := Real.rpow_le_rpow_of_exponent_le hx.le hpq.le
      linarith
  refine ⟨hint, ?_⟩
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · rw [Real.zero_rpow hp.ne']
    have hq0 : ∫ x, ‖x‖ ^ q ∂μ ≤ 0 := by
      simpa [Real.zero_rpow hq.ne'] using hμ'.2.2
    have hae_q : ∀ᵐ x ∂μ, ‖x‖ ^ q = 0 := by
      have h0 : ∫ x, ‖x‖ ^ q ∂μ = 0 :=
        le_antisymm hq0 (integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg x) q)
      exact (integral_eq_zero_iff_of_nonneg (fun x ↦ Real.rpow_nonneg (norm_nonneg x) q)
        hμ'.2.1).mp h0
    have hae_p : ∀ᵐ x ∂μ, ‖x‖ ^ p = 0 := hae_q.mono fun x hx ↦ by
      have hx0 : ‖x‖ = 0 := by
        by_contra hne
        have hpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hne)
        exact (Real.rpow_pos_of_pos hpos q).ne' hx
      rw [hx0, Real.zero_rpow hp.ne']
    exact (integral_eq_zero_of_ae hae_p).le
  · have hqp : 1 < q / p := (one_lt_div hp).mpr hpq
    have hconj : (q / p).HolderConjugate (q / (q - p)) := by
      refine Real.holderConjugate_iff.mpr ⟨hqp, ?_⟩
      have hqp0 : q - p ≠ 0 := (sub_pos.mpr hpq).ne'
      field_simp [hp.ne', hq.ne', hqp0]; ring
    have hpt : ∀ x : EuclideanSpace ℝ (Fin d),
        ‖x‖ ^ p ≤ (p / q) * b ^ (p - q) * ‖x‖ ^ q + ((q - p) / q) * b ^ p := fun x ↦ by
      have hY := Real.young_inequality_of_nonneg (a := (‖x‖ / b) ^ p) (b := (1 : ℝ))
        (Real.rpow_nonneg (div_nonneg (norm_nonneg x) hb_pos.le) p) zero_le_one hconj
      rw [mul_one, ← Real.rpow_mul (div_nonneg (norm_nonneg x) hb_pos.le),
        mul_div_cancel₀ q hp.ne', Real.one_rpow] at hY
      have hmul := mul_le_mul_of_nonneg_left hY (Real.rpow_nonneg hb_pos.le p)
      rw [Real.div_rpow (norm_nonneg x) hb_pos.le p,
        Real.div_rpow (norm_nonneg x) hb_pos.le q] at hmul
      have hlhs : b ^ p * (‖x‖ ^ p / b ^ p) = ‖x‖ ^ p :=
        mul_div_cancel₀ _ (Real.rpow_pos_of_pos hb_pos p).ne'
      have hbpq : b ^ p / b ^ q = b ^ (p - q) := (Real.rpow_sub hb_pos p q).symm
      rw [hlhs, mul_add] at hmul
      refine hmul.trans_eq ?_
      have h1 : b ^ p * (‖x‖ ^ q / b ^ q / (q / p)) = (p / q) * b ^ (p - q) * ‖x‖ ^ q := by
        rw [← hbpq]; field_simp [hp.ne', hq.ne', (Real.rpow_pos_of_pos hb_pos q).ne']
      have h2 : b ^ p * (1 / (q / (q - p))) = ((q - p) / q) * b ^ p := by
        have hqp0 : q - p ≠ 0 := (sub_pos.mpr hpq).ne'
        field_simp [hq.ne', hqp0]
      rw [h1, h2]
    calc ∫ x, ‖x‖ ^ p ∂μ
        ≤ ∫ x, ((p / q) * b ^ (p - q) * ‖x‖ ^ q + ((q - p) / q) * b ^ p) ∂μ :=
          integral_mono hint ((hμ'.2.1.const_mul _).add (integrable_const _)) hpt
      _ = (p / q) * b ^ (p - q) * (∫ x, ‖x‖ ^ q ∂μ) + ((q - p) / q) * b ^ p := by
          rw [integral_add (hμ'.2.1.const_mul _) (integrable_const _), integral_const_mul,
            integral_const, probReal_univ, one_smul]
      _ ≤ (p / q) * b ^ (p - q) * b ^ q + ((q - p) / q) * b ^ p := by
          have : 0 ≤ (p / q) * b ^ (p - q) := by positivity
          gcongr; exact hμ'.2.2
      _ = b ^ p := by
          have hadd : b ^ (p - q) * b ^ q = b ^ p := by
            rw [← Real.rpow_add hb_pos, sub_add_cancel]
          calc (p / q) * b ^ (p - q) * b ^ q + ((q - p) / q) * b ^ p
              = (p / q) * (b ^ (p - q) * b ^ q) + ((q - p) / q) * b ^ p := by ring
            _ = (p / q) * b ^ p + ((q - p) / q) * b ^ p := by rw [hadd]
            _ = ((p / q) + (q - p) / q) * b ^ p := by ring
            _ = b ^ p := by field_simp [hq.ne']; ring

private theorem zolotarevESeminorm_neg {d p : ℕ}
    (s : SignedMeasure (EuclideanSpace ℝ (Fin d))) :
    zolotarevESeminorm p (-s) = zolotarevESeminorm p s := by
  rw [zolotarevESeminorm_def, zolotarevESeminorm_def]
  refine iSup_congr fun u ↦ iSup_congr fun _ ↦ ?_
  rw [signedIntegral_neg_measure, abs_neg]

private theorem tvNorm_toSignedMeasure_sub_le_two {d : ℕ}
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    tvNorm (μ.toSignedMeasure - ν.toSignedMeasure) ≤ 2 := by
  rw [tvNorm_def]
  have hle := totalVariation_toSignedMeasure_sub_le μ ν
  have h1 : (μ.toSignedMeasure - ν.toSignedMeasure).totalVariation Set.univ ≤
      (μ + ν) Set.univ := hle Set.univ
  have h2 : (μ + ν) Set.univ = 2 := by
    simp [measure_univ]; norm_num
  rw [h2] at h1
  exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using h1)

/-! ### Step 1: Truncated semi-norm bound via Plancherel and Lemma 6.1–6.2 -/

private theorem zolotarevTruncSeminorm_conv_le {d p : ℕ} (hd : 1 ≤ d) (hp : 1 ≤ p)
    {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r)
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hM_fin : maxSlicedZolotarevEDist p μ ν ≠ ⊤) :
    zolotarevTruncSeminorm p r
        ((μ.toSignedMeasure - ν.toSignedMeasure).conv (signedScale ε (smoothingKernel d p))) ≤
      2 * maxSlicedZolotarevDist p μ ν * (8 * (d : ℝ)) ^ ((p : ℝ) / 2) *
        ((p : ℝ) * r / ε) ^ ((d : ℝ) / 2) * Real.sqrt (p : ℝ) := by
  set M : ℝ := maxSlicedZolotarevDist p μ ν
  set sε := (μ.toSignedMeasure - ν.toSignedMeasure).conv (signedScale ε (smoothingKernel d p))
  have hM0 : 0 ≤ M := maxSlicedZolotarevDist_nonneg p μ ν
  have hrhs0 : 0 ≤ 2 * M * (8 * (d : ℝ)) ^ ((p : ℝ) / 2) *
      ((p : ℝ) * r / ε) ^ ((d : ℝ) / 2) * Real.sqrt (p : ℝ) := by positivity
  rw [zolotarevTruncSeminorm_def]
  refine ENNReal.toReal_le_of_le_ofReal hrhs0 ?_
  rw [zolotarevTruncESeminorm_def]
  refine iSup₂_le fun u hu ↦ ENNReal.ofReal_le_ofReal ?_
  obtain ⟨hcd, hsupp, _, hbpd⟩ := (isCompactTestFun_iff p r u).mp hu
  obtain ⟨hF_int, hplanch⟩ := signedIntegral_conv_smoothingKernel_eq_fourier hp hε μ ν
    hcd.continuous hsupp
  obtain ⟨h61_int, h61_le⟩ := lemma_6_1_fourier_l2_bound hd hp hr.le hbpd hsupp
  obtain ⟨h_l2_int, h_l2_le⟩ := fourierTransformCW_smoothingDensity_l2_bound (d := d) hp hε
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun t ↦ ‖fourierTransformCW u t‖ * ‖t‖ ^ p
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun t ↦
    ‖fourierTransformCW (smoothingDensity d p) (ε • t)‖
  have hf_sq : (fun t ↦ f t ^ 2) = fun t ↦ ‖fourierTransformCW u t‖ ^ 2 * ‖t‖ ^ (2 * p) :=
    funext fun t ↦ by dsimp only [f]; rw [mul_pow, ← pow_mul, mul_comm p 2]
  have hf_meas : AEStronglyMeasurable f volume := by
    have hcs : HasCompactSupport u := HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall 0 r) fun x hx ↦ by
        simp only [Metric.mem_closedBall, dist_zero_right]
        by_contra hlt; push Not at hlt; exact hx (hsupp x hlt)
    have hu_int : Integrable u volume := hcd.continuous.integrable_of_hasCompactSupport hcs
    have hu_lp : MemLp u 2 volume := hcd.continuous.memLp_of_hasCompactSupport hcs
    have hft_m : AEStronglyMeasurable (fourierTransformCW u) volume := by
      have hfun : fourierTransformCW u = fun t ↦
          ((2 * Real.pi) ^ ((d : ℝ) / 2) : ℝ) • bochnerFourier (fun x ↦ (u x : ℂ)) (-t) :=
        funext fun t ↦ by
          rw [fourierTransformCW_eq_bochnerFourierInv, bochnerFourierInv_eq_bochnerFourier_neg]
      rw [hfun]
      exact (((Complex.ofRealCLM.integrable_comp hu_int).memLp_bochnerFourier_two
        (Complex.ofRealCLM.comp_memLp' hu_lp)).aestronglyMeasurable.comp_measurePreserving
        (Measure.measurePreserving_neg volume)).const_smul ((2 * Real.pi) ^ ((d : ℝ) / 2) : ℝ)
    exact hft_m.norm.mul (continuous_norm.pow p).aestronglyMeasurable
  have hg_meas : AEStronglyMeasurable g volume := by
    have hfun : (fun t : EuclideanSpace ℝ (Fin d) ↦
          fourierTransformCW (smoothingDensity d p) (ε • t)) = fun t ↦
        ((2 * Real.pi) ^ ((d : ℝ) / 2) : ℝ) •
          bochnerFourier (fun x ↦ (smoothingDensity d p x : ℂ)) (-(ε • t)) :=
      funext fun t ↦ by
        rw [fourierTransformCW_eq_bochnerFourierInv, bochnerFourierInv_eq_bochnerFourier_neg]
    have hlp := (Complex.ofRealCLM.integrable_comp
        (smoothingDensity_integrable d p)).memLp_bochnerFourier_two
      (Complex.ofRealCLM.comp_memLp' (smoothingDensity_memLp d p))
    have hmap : Measure.map (fun t : EuclideanSpace ℝ (Fin d) ↦ -(ε • t)) volume ≪ volume := by
      have h1 : Measure.map (fun t : EuclideanSpace ℝ (Fin d) ↦ ε • t) volume =
          ENNReal.ofReal |(ε ^ d)⁻¹| • volume := by
        simpa [finrank_euclideanSpace] using
          Measure.map_addHaar_smul (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) hε.ne'
      have h2 : Measure.map (fun t : EuclideanSpace ℝ (Fin d) ↦ -(ε • t)) volume =
          ENNReal.ofReal |(ε ^ d)⁻¹| • volume := by
        rw [show (fun t : EuclideanSpace ℝ (Fin d) ↦ -(ε • t)) =
            Neg.neg ∘ (fun t ↦ ε • t) from rfl,
          ← Measure.map_map measurable_neg (continuous_const_smul ε).measurable, h1,
          Measure.map_smul, Measure.map_neg_eq_self]
        exact measurable_neg.aemeasurable
      rw [h2]
      exact Measure.smul_absolutelyContinuous
    have hm_comp : AEStronglyMeasurable
        (fun t : EuclideanSpace ℝ (Fin d) ↦
          bochnerFourier (fun x ↦ (smoothingDensity d p x : ℂ)) (-(ε • t))) volume :=
      (hlp.aestronglyMeasurable.mono_ac hmap).comp_measurable
        (measurable_neg.comp (continuous_const_smul ε).measurable)
    have hm_ft : AEStronglyMeasurable
        (fun t : EuclideanSpace ℝ (Fin d) ↦
          fourierTransformCW (smoothingDensity d p) (ε • t)) volume := by
      rw [hfun]
      exact hm_comp.const_smul ((2 * Real.pi) ^ ((d : ℝ) / 2) : ℝ)
    exact hm_ft.norm
  obtain ⟨hfg_int, hcs_le⟩ := integral_mul_le_sqrt_mul_sqrt_cw
    (by rwa [hf_sq]) h_l2_int hf_meas hg_meas
  have hnorm_eq : |signedIntegral sε u| =
      ((2 * Real.pi) ^ d)⁻¹ * ‖∫ t, fourierTransformCW u t *
        starRingEnd ℂ (charFun μ t - charFun ν t) *
        fourierTransformCW (smoothingDensity d p) (ε • t)‖ := by
    have h1 := congrArg (fun z : ℂ ↦ ‖z‖) hplanch
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_inv,
      show ‖((2 * Real.pi) ^ d : ℂ)‖ = (2 * Real.pi) ^ d by
        rw [norm_pow, show (2 : ℂ) * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_of_nonneg (by positivity)]] at h1
    exact h1
  have hpt_bd : ∀ t : EuclideanSpace ℝ (Fin d),
      ‖fourierTransformCW u t * starRingEnd ℂ (charFun μ t - charFun ν t) *
        fourierTransformCW (smoothingDensity d p) (ε • t)‖ ≤ 2 * M * (f t * g t) := fun t ↦ by
    rw [norm_mul, norm_mul, Complex.norm_conj]
    have h62 := lemma_6_2_charFun_sub_le (p := p) μ ν hM_fin t
    calc ‖fourierTransformCW u t‖ * ‖charFun μ t - charFun ν t‖ * g t
        ≤ ‖fourierTransformCW u t‖ * (2 * ‖t‖ ^ p * M) * g t := by gcongr
      _ = 2 * M * (f t * g t) := by dsimp only [f]; ring
  have hint_le : ‖∫ t, fourierTransformCW u t * starRingEnd ℂ (charFun μ t - charFun ν t) *
        fourierTransformCW (smoothingDensity d p) (ε • t)‖ ≤
      2 * M * (Real.sqrt (∫ t, f t ^ 2) * Real.sqrt (∫ t, g t ^ 2)) := by
    calc ‖∫ t, fourierTransformCW u t * starRingEnd ℂ (charFun μ t - charFun ν t) *
            fourierTransformCW (smoothingDensity d p) (ε • t)‖
        ≤ ∫ t, ‖fourierTransformCW u t * starRingEnd ℂ (charFun μ t - charFun ν t) *
            fourierTransformCW (smoothingDensity d p) (ε • t)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t, 2 * M * (f t * g t) :=
          integral_mono hF_int.norm (hfg_int.const_mul _) hpt_bd
      _ = 2 * M * ∫ t, f t * g t := integral_const_mul _ _
      _ ≤ 2 * M * (Real.sqrt (∫ t, f t ^ 2) * Real.sqrt (∫ t, g t ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs_le (by positivity)
  have hprod_sqrt :
      Real.sqrt ((d : ℝ) ^ p * unitBallVol d * (2 * Real.pi * r) ^ d) *
        Real.sqrt ((2 * Real.pi) ^ d * ε ^ (-(d : ℝ)) * (unitBallVol d)⁻¹ *
          (p : ℝ) ^ (d + 1) * (8 : ℝ) ^ p) =
      (2 * Real.pi) ^ d * (8 * (d : ℝ)) ^ ((p : ℝ) / 2) *
        ((p : ℝ) * r / ε) ^ ((d : ℝ) / 2) * Real.sqrt (p : ℝ) := by
    have hω : 0 < unitBallVol d := unitBallVol_pos d
    have h2pi : 0 < (2 * Real.pi) ^ d := by positivity
    rw [← Real.sqrt_mul (by positivity)]
    have hε_neg : ε ^ (-(d : ℝ)) = (ε ^ d)⁻¹ := by
      rw [Real.rpow_neg hε.le, Real.rpow_natCast]
    have hinside :
        (d : ℝ) ^ p * unitBallVol d * (2 * Real.pi * r) ^ d *
          ((2 * Real.pi) ^ d * ε ^ (-(d : ℝ)) * (unitBallVol d)⁻¹ *
            (p : ℝ) ^ (d + 1) * (8 : ℝ) ^ p) =
        ((2 * Real.pi) ^ d) ^ 2 * ((8 * (d : ℝ)) ^ p * (((p : ℝ) * r / ε) ^ d * (p : ℝ))) := by
      rw [hε_neg, mul_pow (2 * Real.pi) r d, pow_succ (p : ℝ) d, mul_pow 8 (d : ℝ) p,
        div_pow, mul_pow (p : ℝ) r d]
      field_simp [hω.ne', (pow_pos hε d).ne']
    rw [hinside, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h2pi.le,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
    have h1 : Real.sqrt ((8 * (d : ℝ)) ^ p) = (8 * (d : ℝ)) ^ ((p : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (8 * (d : ℝ)) p,
        ← Real.rpow_mul (by positivity)]; ring_nf
    have h2 : Real.sqrt (((p : ℝ) * r / ε) ^ d) = ((p : ℝ) * r / ε) ^ ((d : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((p : ℝ) * r / ε) d,
        ← Real.rpow_mul (by positivity)]; ring_nf
    rw [h1, h2]; ring
  calc |signedIntegral sε u|
      ≤ ((2 * Real.pi) ^ d)⁻¹ *
          (2 * M * (Real.sqrt (∫ t, f t ^ 2) * Real.sqrt (∫ t, g t ^ 2))) := by
        rw [hnorm_eq]; exact mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ ≤ ((2 * Real.pi) ^ d)⁻¹ *
          (2 * M * (Real.sqrt ((d : ℝ) ^ p * unitBallVol d * (2 * Real.pi * r) ^ d) *
            Real.sqrt ((2 * Real.pi) ^ d * ε ^ (-(d : ℝ)) * (unitBallVol d)⁻¹ *
              (p : ℝ) ^ (d + 1) * (8 : ℝ) ^ p))) := by
        have h1 : Real.sqrt (∫ t, f t ^ 2) ≤
            Real.sqrt ((d : ℝ) ^ p * unitBallVol d * (2 * Real.pi * r) ^ d) :=
          Real.sqrt_le_sqrt (by rw [hf_sq]; exact h61_le)
        have h2 : Real.sqrt (∫ t, g t ^ 2) ≤
            Real.sqrt ((2 * Real.pi) ^ d * ε ^ (-(d : ℝ)) * (unitBallVol d)⁻¹ *
              (p : ℝ) ^ (d + 1) * (8 : ℝ) ^ p) :=
          Real.sqrt_le_sqrt h_l2_le
        gcongr
    _ = 2 * M * (8 * (d : ℝ)) ^ ((p : ℝ) / 2) *
          ((p : ℝ) * r / ε) ^ ((d : ℝ) / 2) * Real.sqrt (p : ℝ) := by
        rw [hprod_sqrt]
        have h2pi_ne : ((2 * Real.pi) ^ d : ℝ) ≠ 0 := by positivity
        field_simp [h2pi_ne]

/-! ### Step 2: Unit-scale bound (`b = 1`) and parameter optimization -/

private theorem signedSub_moment_and_zeroMoments {d p : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ_p : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ (p : ℝ)) μ)
    (hν_p : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ (p : ℝ)) ν)
    (heq : HasEqualMomentsUpTo p μ ν) :
    HasFiniteMomentSM (p : ℝ) (μ.toSignedMeasure - ν.toSignedMeasure) ∧
      HasZeroMomentsUpTo p (μ.toSignedMeasure - ν.toSignedMeasure) := by
  refine ⟨(hasFiniteMomentSM_iff (p : ℝ) _).mpr
    ((hμ_p.add_measure hν_p).mono_measure (totalVariation_toSignedMeasure_sub_le μ ν)),
    (hasZeroMomentsUpTo_iff p _).mpr fun α hα ↦ ?_⟩
  rw [signedIntegral_toSignedMeasure_sub μ ν
    (integrable_multiIndexPow_of_measure hμ_p α (by omega))
    (integrable_multiIndexPow_of_measure hν_p α (by omega)),
    (hasEqualMomentsUpTo_iff p μ ν).mp heq α hα, sub_self]

private theorem zolotarev_unit_scale_param_bound {d p : ℕ} (hd : 1 ≤ d) (hp : 1 ≤ p)
    {q s δ : ℝ} (hq : (p : ℝ) < q) (hs_pos : 0 < s) (hδ_pos : 0 < δ)
    (hδ_le : 4 * (p : ℝ) * δ ≤ 1)
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : HasMomentBound q 1 μ) (hν : HasMomentBound q 1 ν) (heq : HasEqualMomentsUpTo p μ ν) :
    zolotarevDist p μ ν ≤
      ((16 * truncConst) * (d : ℝ)) ^ p *
        (maxSlicedZolotarevDist p μ ν * (s / δ) ^ ((d : ℝ) / 2) +
          s ^ ((p : ℝ) - q) + δ ^ p) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hq0 : 0 < q := lt_trans hp_pos hq
  set lam := μ.toSignedMeasure - ν.toSignedMeasure
  obtain ⟨hμ_p, _⟩ := integrable_norm_rpow_of_hasMomentBound hp_pos hq zero_le_one hμ
  obtain ⟨hν_p, _⟩ := integrable_norm_rpow_of_hasMomentBound hp_pos hq zero_le_one hν
  obtain ⟨hlam_p, hlam_zm⟩ := signedSub_moment_and_zeroMoments hμ_p hν_p heq
  have hM_fin : maxSlicedZolotarevEDist p μ ν ≠ ⊤ :=
    ne_top_of_le_ne_top
      (by rw [zolotarevEDist_def]; exact zolotarevESeminorm_ne_top hp hlam_p hlam_zm)
      (maxSlicedZolotarevEDist_le_zolotarevEDist hμ_p hν_p)
  let r : ℝ := 4 * s
  let ε : ℝ := 4 * (p : ℝ) * δ
  have hr : 0 < r := by positivity
  have hε : 0 < ε := by positivity
  set sε := lam.conv (signedScale ε (smoothingKernel d p))
  obtain ⟨hsε_q, hsε_int_le⟩ := moment_bound_conv_smoothingKernel hp hq hε μ ν hμ hν
  have hsε_p : HasFiniteMomentSM (p : ℝ) sε :=
    hasFiniteMomentSM_of_le (Nat.cast_nonneg p) hq.le hsε_q
  have hsε_zm : HasZeroMomentsUpTo p sε :=
    hasZeroMomentsUpTo_conv_signedScale hε hlam_p hlam_zm (isSmoothingKernel_smoothingKernel hp)
  have hdiff_p : HasFiniteMomentSM (p : ℝ) (-(sε - lam)) := by
    rw [hasFiniteMomentSM_iff, SignedMeasure.totalVariation_neg]
    have htv : (sε - lam).totalVariation ≤ sε.totalVariation + lam.totalVariation := by
      have heq_sub : sε - lam =
          (sε.toJordanDecomposition.posPart +
              lam.toJordanDecomposition.negPart).toSignedMeasure -
            (sε.toJordanDecomposition.negPart +
              lam.toJordanDecomposition.posPart).toSignedMeasure := by
        ext A hA
        simp only [sub_apply, Measure.toSignedMeasure_apply, hA, ↓reduceIte, Measure.real,
          add_apply, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
        rw [SignedMeasure.apply_eq_posPart_real_sub_negPart_real sε hA,
          SignedMeasure.apply_eq_posPart_real_sub_negPart_real lam hA]
        simp only [Measure.real]; ring
      rw [heq_sub]
      refine (totalVariation_toSignedMeasure_sub_le _ _).trans_eq ?_
      change (sε.toJordanDecomposition.posPart + lam.toJordanDecomposition.negPart) +
          (sε.toJordanDecomposition.negPart + lam.toJordanDecomposition.posPart) =
        (sε.toJordanDecomposition.posPart + sε.toJordanDecomposition.negPart) +
          (lam.toJordanDecomposition.posPart + lam.toJordanDecomposition.negPart)
      abel
    exact (((hasFiniteMomentSM_iff (p : ℝ) sε).mp hsε_p).add_measure
      ((hasFiniteMomentSM_iff (p : ℝ) lam).mp hlam_p)).mono_measure htv
  have hdiff_fin : zolotarevESeminorm p (-(sε - lam)) ≠ ⊤ := by
    rw [zolotarevESeminorm_neg]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (corollary_3_3_smoothing_error_eseminorm hp hε hlam_p)
  have htri : zolotarevSeminorm p lam ≤
      zolotarevSeminorm p sε + ((8 * (d : ℝ) * ε) ^ p / ((p - 1).factorial : ℝ)) := by
    have h1 : zolotarevSeminorm p lam ≤
        zolotarevSeminorm p sε + zolotarevSeminorm p (-(sε - lam)) := by
      simpa [sub_eq_add_neg, add_assoc] using
        zolotarevSeminorm_add_le hsε_p hdiff_p (zolotarevESeminorm_ne_top hp hsε_p hsε_zm) hdiff_fin
    have h2 : zolotarevSeminorm p (-(sε - lam)) = zolotarevSeminorm p (sε - lam) := by
      rw [zolotarevSeminorm_def, zolotarevESeminorm_neg, ← zolotarevSeminorm_def]
    have h3 : zolotarevSeminorm p (sε - lam) ≤
        ((8 * (d : ℝ) * ε) ^ p / ((p - 1).factorial : ℝ)) := by
      calc zolotarevSeminorm p (sε - lam)
          ≤ ((8 * (d : ℝ) * ε) ^ p / (2 * ((p - 1).factorial : ℝ))) * tvNorm lam :=
            corollary_3_3_smoothing_error hp hε hlam_p
        _ ≤ ((8 * (d : ℝ) * ε) ^ p / (2 * ((p - 1).factorial : ℝ))) * 2 :=
            mul_le_mul_of_nonneg_left (tvNorm_toSignedMeasure_sub_le_two μ ν) (by positivity)
        _ = (8 * (d : ℝ) * ε) ^ p / ((p - 1).factorial : ℝ) := by
            have hf0 : ((p - 1).factorial : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (p - 1))
            field_simp [hf0]
    linarith
  let bε : ℝ := ((p : ℝ) * (2 : ℝ) ^ (3 * p)) ^ (1 / q) * (1 + ε)
  have hbε0 : 0 ≤ bε := by positivity
  have hbε_pow : bε ^ q = (p : ℝ) * (2 : ℝ) ^ (3 * p) * (1 + ε) ^ q := by
    dsimp only [bε]
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
      one_div_mul_cancel hq0.ne', Real.rpow_one]
  have hsε_mom : HasMomentBoundSM q bε sε := (hasMomentBoundSM_iff q bε sε).mpr
    ⟨hsε_q, hbε_pow ▸ hsε_int_le⟩
  have h51 := lemma_5_1_compact_reduction_explicit hp hq hbε0 hr hsε_zm hsε_mom
  have htrunc := zolotarevTruncSeminorm_conv_le hd hp hε hr μ ν hM_fin
  have hfac_eq : (p.factorial : ℝ) = (p : ℝ) * ((p - 1).factorial : ℝ) := by
    exact_mod_cast (show p.factorial = p * (p - 1).factorial by
      cases p with | zero => omega | succ m => simp [Nat.factorial_succ])
  have hf_ne : ((p - 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (p - 1))
  have hf_ge1 : (1 : ℝ) ≤ ((p - 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (p - 1)
  have hd_half_le : (d : ℝ) ^ ((p : ℝ) / 2) ≤ (d : ℝ) ^ p := by
    rw [← Real.rpow_natCast (d : ℝ) p]
    exact Real.rpow_le_rpow_of_exponent_le hd1 (by linarith)
  have hd_half_sq : (d : ℝ) ^ ((p : ℝ) / 2) * (d : ℝ) ^ ((p : ℝ) / 2) = (d : ℝ) ^ p := by
    rw [← Real.rpow_add hd_pos, add_halves, Real.rpow_natCast]
  have hK_pos : 0 < 16 * truncConst := by have := truncConst_pos; positivity
  have hK_ge32 : (32 : ℝ) ≤ 16 * truncConst := by rw [truncConst_def]; norm_num
  have hK_ge192 : (192 : ℝ) ≤ 16 * truncConst := by rw [truncConst_def]; norm_num
  -- Bound Term 1
  have hterm1 : truncConst ^ p * (d : ℝ) ^ ((p : ℝ) / 2) * zolotarevTruncSeminorm p r sε ≤
      (16 * truncConst * (d : ℝ)) ^ p *
        (maxSlicedZolotarevDist p μ ν * (s / δ) ^ ((d : ℝ) / 2)) := by
    have hM0 : 0 ≤ maxSlicedZolotarevDist p μ ν := maxSlicedZolotarevDist_nonneg p μ ν
    have hpr_eq : (p : ℝ) * r / ε = s / δ := by
      dsimp only [r, ε]; field_simp [hp_pos.ne', hδ_pos.ne']
    have h8d : (8 * (d : ℝ)) ^ ((p : ℝ) / 2) =
        (8 : ℝ) ^ ((p : ℝ) / 2) * (d : ℝ) ^ ((p : ℝ) / 2) :=
      Real.mul_rpow (by norm_num) hd_pos.le
    have hconst_le : 2 * (8 : ℝ) ^ ((p : ℝ) / 2) * Real.sqrt (p : ℝ) ≤ (16 : ℝ) ^ p := by
      have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ p := by
        simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hp)
      have h8 : (8 : ℝ) ^ ((p : ℝ) / 2) ≤ (4 : ℝ) ^ p := by
        calc (8 : ℝ) ^ ((p : ℝ) / 2)
            ≤ (16 : ℝ) ^ ((p : ℝ) / 2) :=
              Real.rpow_le_rpow (by norm_num) (by norm_num) (by positivity)
          _ = ((4 : ℝ) ^ (2 : ℝ)) ^ ((p : ℝ) / 2) := by norm_num
          _ = (4 : ℝ) ^ p := by
              rw [← Real.rpow_mul (by norm_num), mul_div_cancel₀ _ two_ne_zero, Real.rpow_natCast]
      have hsp : Real.sqrt (p : ℝ) ≤ (2 : ℝ) ^ p := by
        have hle1 : Real.sqrt (p : ℝ) ≤ (p : ℝ) := by
          rw [Real.sqrt_le_left hp_pos.le]; nlinarith
        have hle2 : (p : ℝ) ≤ (2 : ℝ) ^ p := by exact_mod_cast Nat.lt_two_pow_self.le
        exact hle1.trans hle2
      calc 2 * (8 : ℝ) ^ ((p : ℝ) / 2) * Real.sqrt (p : ℝ)
          ≤ (2 : ℝ) ^ p * (4 : ℝ) ^ p * (2 : ℝ) ^ p := by gcongr
        _ = (16 : ℝ) ^ p := by rw [← mul_pow, ← mul_pow]; norm_num
    have hmul_le : truncConst ^ p * (d : ℝ) ^ ((p : ℝ) / 2) * zolotarevTruncSeminorm p r sε ≤
        truncConst ^ p * (d : ℝ) ^ ((p : ℝ) / 2) *
          (2 * maxSlicedZolotarevDist p μ ν * (8 * (d : ℝ)) ^ ((p : ℝ) / 2) *
            ((p : ℝ) * r / ε) ^ ((d : ℝ) / 2) * Real.sqrt (p : ℝ)) :=
      mul_le_mul_of_nonneg_left htrunc (by have := truncConst_pos; positivity)
    refine hmul_le.trans ?_
    rw [hpr_eq, h8d]
    have hrew : truncConst ^ p * (d : ℝ) ^ ((p : ℝ) / 2) *
          (2 * maxSlicedZolotarevDist p μ ν *
            ((8 : ℝ) ^ ((p : ℝ) / 2) * (d : ℝ) ^ ((p : ℝ) / 2)) *
            (s / δ) ^ ((d : ℝ) / 2) * Real.sqrt (p : ℝ)) =
        (2 * (8 : ℝ) ^ ((p : ℝ) / 2) * Real.sqrt (p : ℝ)) * truncConst ^ p * (d : ℝ) ^ p *
          (maxSlicedZolotarevDist p μ ν * (s / δ) ^ ((d : ℝ) / 2)) := by
      rw [← hd_half_sq]; ring
    rw [hrew, mul_pow (16 * truncConst) (d : ℝ) p, mul_pow 16 truncConst p]
    have : 0 ≤ truncConst := truncConst_pos.le
    gcongr
  -- Bound Term 2
  have hterm2 : (p.factorial : ℝ)⁻¹ * (d : ℝ) ^ ((p : ℝ) / 2) * (2 / r) ^ (q - (p : ℝ)) * bε ^ q ≤
      (16 * truncConst * (d : ℝ)) ^ p * s ^ ((p : ℝ) - q) := by
    rw [hbε_pow]
    have h1e : (1 + ε) ^ q ≤ (2 : ℝ) ^ q :=
      Real.rpow_le_rpow (by positivity) (by dsimp only [ε]; linarith) hq0.le
    have h2q : (2 : ℝ) ^ q = (2 : ℝ) ^ p * (2 : ℝ) ^ (q - (p : ℝ)) := by
      rw [← Real.rpow_natCast (2 : ℝ) p, ← Real.rpow_add two_pos, add_sub_cancel]
    have h2r : (2 / r) ^ (q - (p : ℝ)) * (2 : ℝ) ^ (q - (p : ℝ)) = s ^ ((p : ℝ) - q) := by
      rw [← Real.mul_rpow (by positivity) (by norm_num)]
      have hsr : 2 / r * 2 = s⁻¹ := by dsimp only [r]; field_simp [hs_pos.ne']; ring
      rw [hsr, Real.inv_rpow hs_pos.le, ← Real.rpow_neg hs_pos.le, neg_sub]
    have hpow8 : (2 : ℝ) ^ (3 * p) = (8 : ℝ) ^ p := by rw [pow_mul]; norm_num
    have hfac_simp : (p.factorial : ℝ)⁻¹ * ((p : ℝ) * (2 : ℝ) ^ (3 * p)) =
        ((p - 1).factorial : ℝ)⁻¹ * (8 : ℝ) ^ p := by
      rw [hfac_eq, hpow8]; field_simp [hp_pos.ne', hf_ne]
    calc (p.factorial : ℝ)⁻¹ * (d : ℝ) ^ ((p : ℝ) / 2) * (2 / r) ^ (q - (p : ℝ)) *
            ((p : ℝ) * (2 : ℝ) ^ (3 * p) * (1 + ε) ^ q)
        ≤ (p.factorial : ℝ)⁻¹ * (d : ℝ) ^ ((p : ℝ) / 2) * (2 / r) ^ (q - (p : ℝ)) *
            ((p : ℝ) * (2 : ℝ) ^ (3 * p) * (2 : ℝ) ^ q) := by gcongr
      _ = ((p.factorial : ℝ)⁻¹ * ((p : ℝ) * (2 : ℝ) ^ (3 * p))) * (d : ℝ) ^ ((p : ℝ) / 2) *
            (2 : ℝ) ^ p * ((2 / r) ^ (q - (p : ℝ)) * (2 : ℝ) ^ (q - (p : ℝ))) := by
          rw [h2q]; ring
      _ = ((p - 1).factorial : ℝ)⁻¹ * (16 : ℝ) ^ p * (d : ℝ) ^ ((p : ℝ) / 2) *
            s ^ ((p : ℝ) - q) := by
          rw [hfac_simp, h2r]
          have h16 : (8 : ℝ) ^ p * (2 : ℝ) ^ p = (16 : ℝ) ^ p := by rw [← mul_pow]; norm_num
          calc ((p - 1).factorial : ℝ)⁻¹ * (8 : ℝ) ^ p * (d : ℝ) ^ ((p : ℝ) / 2) *
                (2 : ℝ) ^ p * s ^ ((p : ℝ) - q)
              = ((p - 1).factorial : ℝ)⁻¹ * ((8 : ℝ) ^ p * (2 : ℝ) ^ p) *
                  (d : ℝ) ^ ((p : ℝ) / 2) * s ^ ((p : ℝ) - q) := by ring
            _ = ((p - 1).factorial : ℝ)⁻¹ * (16 : ℝ) ^ p * (d : ℝ) ^ ((p : ℝ) / 2) *
                  s ^ ((p : ℝ) - q) := by rw [h16]
      _ ≤ (1 : ℝ) * (32 : ℝ) ^ p * (d : ℝ) ^ p * s ^ ((p : ℝ) - q) := by
          have hinv : ((p - 1).factorial : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hf_ge1
          have h16_32 : (16 : ℝ) ^ p ≤ (32 : ℝ) ^ p :=
            pow_le_pow_left₀ (by norm_num) (by norm_num) p
          gcongr
      _ ≤ (16 * truncConst * (d : ℝ)) ^ p * s ^ ((p : ℝ) - q) := by
          rw [one_mul, mul_pow (16 * truncConst) (d : ℝ) p]
          have hpowK : (32 : ℝ) ^ p ≤ (16 * truncConst) ^ p :=
            pow_le_pow_left₀ (by norm_num) hK_ge32 p
          gcongr
  -- Bound Term 3
  have hterm3 : (8 * (d : ℝ) * ε) ^ p / ((p - 1).factorial : ℝ) ≤
      (16 * truncConst * (d : ℝ)) ^ p * δ ^ p := by
    have hp_le_2p : (p : ℝ) ≤ (2 : ℝ) ^ p := by exact_mod_cast Nat.lt_two_pow_self.le
    have hpp : (p : ℝ) ^ p / ((p - 1).factorial : ℝ) ≤ (6 : ℝ) ^ p := by
      rw [div_le_iff₀ (by positivity)]
      have h1 := pow_le_three_pow_mul_factorial p
      rw [hfac_eq] at h1
      calc (p : ℝ) ^ p
          ≤ (3 : ℝ) ^ p * ((p : ℝ) * ((p - 1).factorial : ℝ)) := h1
        _ ≤ (3 : ℝ) ^ p * ((2 : ℝ) ^ p * ((p - 1).factorial : ℝ)) := by gcongr
        _ = (6 : ℝ) ^ p * ((p - 1).factorial : ℝ) := by
            rw [← mul_assoc, ← mul_pow]; norm_num
    have hrew : (8 * (d : ℝ) * ε) ^ p / ((p - 1).factorial : ℝ) =
        ((p : ℝ) ^ p / ((p - 1).factorial : ℝ)) * (32 : ℝ) ^ p * (d : ℝ) ^ p * δ ^ p := by
      dsimp only [ε]
      have h1 : 8 * (d : ℝ) * (4 * (p : ℝ) * δ) = (p : ℝ) * 32 * (d : ℝ) * δ := by ring
      rw [h1, mul_pow, mul_pow, mul_pow]; ring
    rw [hrew, mul_pow (16 * truncConst) (d : ℝ) p]
    calc ((p : ℝ) ^ p / ((p - 1).factorial : ℝ)) * (32 : ℝ) ^ p * (d : ℝ) ^ p * δ ^ p
        ≤ (6 : ℝ) ^ p * (32 : ℝ) ^ p * (d : ℝ) ^ p * δ ^ p := by gcongr
      _ = (192 : ℝ) ^ p * (d : ℝ) ^ p * δ ^ p := by rw [← mul_pow]; norm_num
      _ ≤ (16 * truncConst) ^ p * (d : ℝ) ^ p * δ ^ p := by
          have hpowK : (192 : ℝ) ^ p ≤ (16 * truncConst) ^ p :=
            pow_le_pow_left₀ (by norm_num) hK_ge192 p
          gcongr
  have hdist_eq : zolotarevDist p μ ν = zolotarevSeminorm p lam := by
    rw [zolotarevDist_def, zolotarevEDist_def, zolotarevSeminorm_def]
  rw [hdist_eq]
  linarith

private theorem zolotarev_unit_scale_bound {d p : ℕ} (hd : 1 ≤ d) (hp : 1 ≤ p)
    {q : ℝ} (hq : (p : ℝ) < q)
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : HasMomentBound q 1 μ) (hν : HasMomentBound q 1 ν) (heq : HasEqualMomentsUpTo p μ ν) :
    zolotarevDist p μ ν ≤
      ((48 * truncConst) * (d : ℝ)) ^ p *
        (maxSlicedZolotarevDist p μ ν) ^ (zolotarevBeta d p q) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq0 : 0 < q := lt_trans hp_pos hq
  set K : ℝ := 16 * truncConst
  have hK_pos : 0 < K := by have := truncConst_pos; positivity
  set M : ℝ := maxSlicedZolotarevDist p μ ν
  set β : ℝ := zolotarevBeta d p q
  have hβ_pos : 0 < β := zolotarevBeta_pos hp hq
  rcases eq_or_lt_of_le (maxSlicedZolotarevDist_nonneg p μ ν) with hM0 | hM_pos
  · change 0 = M at hM0
    have hzero : zolotarevDist p μ ν = 0 := by
      refine le_antisymm (le_of_forall_pos_le_add fun η hη ↦ ?_) (zolotarevDist_nonneg p μ ν)
      rw [zero_add]
      set C0 : ℝ := (K * (d : ℝ)) ^ p
      have hC0 : 0 < C0 := by positivity
      let δ : ℝ := min (1 / (4 * (p : ℝ))) (min 1 (η / (2 * C0)))
      have hδ_pos : 0 < δ := by positivity
      have hδ_le1 : 4 * (p : ℝ) * δ ≤ 1 := by
        have h1 : δ ≤ 1 / (4 * (p : ℝ)) := min_le_left _ _
        calc 4 * (p : ℝ) * δ ≤ 4 * (p : ℝ) * (1 / (4 * (p : ℝ))) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = 1 := mul_one_div_cancel (by positivity)
      have hδ_pow : δ ^ p ≤ η / (2 * C0) := by
        have hle1 : δ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
        have hle2 : δ ≤ η / (2 * C0) := (min_le_right _ _).trans (min_le_right _ _)
        calc δ ^ p ≤ δ ^ 1 := pow_le_pow_of_le_one hδ_pos.le hle1 hp
          _ = δ := pow_one δ
          _ ≤ η / (2 * C0) := hle2
      let s : ℝ := (2 * C0 / η) ^ (1 / (q - (p : ℝ)))
      have hs_pos : 0 < s := by positivity
      have hs_pow : s ^ ((p : ℝ) - q) = η / (2 * C0) := by
        dsimp only [s]
        have hqp : 0 < q - (p : ℝ) := sub_pos.mpr hq
        rw [← Real.rpow_mul (by positivity),
          show 1 / (q - (p : ℝ)) * ((p : ℝ) - q) = -1 by field_simp [hqp.ne']; ring,
          Real.rpow_neg_one, inv_div]
      have hparam := zolotarev_unit_scale_param_bound hd hp hq hs_pos hδ_pos hδ_le1 hμ hν heq
      have hM0' : maxSlicedZolotarevDist p μ ν = 0 := hM0.symm
      rw [hM0', zero_mul, zero_add, hs_pow] at hparam
      calc zolotarevDist p μ ν
          ≤ C0 * (η / (2 * C0) + δ ^ p) := hparam
        _ ≤ C0 * (η / (2 * C0) + η / (2 * C0)) := by gcongr
        _ = η := by field_simp [hC0.ne']; ring
    rw [hzero]
    have : 0 < truncConst := truncConst_pos
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (maxSlicedZolotarevDist_nonneg p μ ν) β)
  · set α : ℝ := q - (p : ℝ)
    set γ : ℝ := (d : ℝ) / 2
    have hα : 0 < α := sub_pos.mpr hq
    have hγ : 0 < γ := by positivity
    set σ : ℝ := α * γ / (α + γ)
    have hσ : 0 < σ := by positivity
    set A : ℝ := M ^ (α / (α + γ))
    have hA : 0 < A := Real.rpow_pos_of_pos hM_pos _
    set δ : ℝ := A ^ (1 / (σ + (p : ℝ)))
    have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hA _
    have hexp_eq : α / (α + γ) * ((p : ℝ) / (σ + (p : ℝ))) = β := by
      dsimp only [β, σ, α, γ]
      rw [zolotarevBeta_def]
      have h1 : q - (p : ℝ) ≠ 0 := hα.ne'
      have h2 : q - (p : ℝ) + (d : ℝ) / 2 ≠ 0 := by positivity
      have h3 : (q - (p : ℝ)) * ((d : ℝ) / 2) / (q - (p : ℝ) + (d : ℝ) / 2) + (p : ℝ) ≠ 0 := by
        positivity
      have h4 : 2 + (d : ℝ) * q / ((p : ℝ) * (q - (p : ℝ))) ≠ 0 := by positivity
      field_simp [hp_pos.ne', h1, h2, h3, h4]
      ring
    have hδp_eq : δ ^ p = M ^ β := by
      dsimp only [δ, A]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hA.le, ← Real.rpow_mul hM_pos.le,
        one_div_mul_eq_div, hexp_eq]
    by_cases hδ_le : 4 * (p : ℝ) * δ ≤ 1
    · set s : ℝ := (δ ^ γ / M) ^ (1 / (α + γ))
      have hs_pos : 0 < s := by positivity
      have hparam := zolotarev_unit_scale_param_bound hd hp hq hs_pos hδ_pos hδ_le hμ hν heq
      have hA_δσ : A * δ ^ (-σ) = M ^ β := by
        have hδ_sp : δ ^ (σ + (p : ℝ)) = A := by
          dsimp only [δ]
          rw [← Real.rpow_mul hA.le, one_div_mul_cancel (by positivity), Real.rpow_one]
        rw [← hδ_sp, ← Real.rpow_add hδ_pos, show σ + (p : ℝ) + -σ = (p : ℝ) by ring,
          Real.rpow_natCast, hδp_eq]
      have hs_neg : s ^ ((p : ℝ) - q) = A * δ ^ (-σ) := by
        dsimp only [s, A]
        rw [show (p : ℝ) - q = -α by dsimp only [α]; ring,
          Real.div_rpow (Real.rpow_nonneg hδ_pos.le γ) hM_pos.le,
          Real.div_rpow (Real.rpow_nonneg (Real.rpow_nonneg hδ_pos.le γ) _)
            (Real.rpow_nonneg hM_pos.le _),
          ← Real.rpow_mul (Real.rpow_nonneg hδ_pos.le γ),
          ← Real.rpow_mul hδ_pos.le, ← Real.rpow_mul hM_pos.le,
          div_eq_mul_inv, ← Real.rpow_neg hM_pos.le]
        have h1 : γ * (1 / (α + γ) * -α) = -σ := by
          dsimp only [σ]; field_simp [(by positivity : α + γ ≠ 0)]
        have h2 : -(1 / (α + γ) * -α) = α / (α + γ) := by
          field_simp [(by positivity : α + γ ≠ 0)]
        rw [h1, h2, mul_comm]
      have hM_term : M * (s / δ) ^ γ = A * δ ^ (-σ) := by
        rw [Real.div_rpow hs_pos.le hδ_pos.le]
        dsimp only [s, A]
        rw [Real.div_rpow (Real.rpow_nonneg hδ_pos.le γ) hM_pos.le,
          Real.div_rpow (Real.rpow_nonneg (Real.rpow_nonneg hδ_pos.le γ) _)
            (Real.rpow_nonneg hM_pos.le _),
          ← Real.rpow_mul (Real.rpow_nonneg hδ_pos.le γ),
          ← Real.rpow_mul hδ_pos.le, ← Real.rpow_mul hM_pos.le]
        have hM_comb : M / M ^ (1 / (α + γ) * γ) = M ^ (α / (α + γ)) := by
          conv_lhs => lhs; rw [← Real.rpow_one M]
          rw [← Real.rpow_sub hM_pos]
          congr 1; field_simp [(by positivity : α + γ ≠ 0)]; ring
        have hδ_comb : δ ^ (γ * (1 / (α + γ) * γ)) / δ ^ γ = δ ^ (-σ) := by
          rw [← Real.rpow_sub hδ_pos]
          congr 1; dsimp only [σ]; field_simp [(by positivity : α + γ ≠ 0)]; ring
        calc M * (δ ^ (γ * (1 / (α + γ) * γ)) / M ^ (1 / (α + γ) * γ) / δ ^ γ)
            = (M / M ^ (1 / (α + γ) * γ)) * (δ ^ (γ * (1 / (α + γ) * γ)) / δ ^ γ) := by ring
          _ = M ^ (α / (α + γ)) * δ ^ (-σ) := by rw [hM_comb, hδ_comb]
      rw [hM_term, hs_neg, hA_δσ, hδp_eq] at hparam
      have h3_le : (3 : ℝ) ≤ (3 : ℝ) ^ p := by
        simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hp)
      calc zolotarevDist p μ ν
          ≤ (K * (d : ℝ)) ^ p * (M ^ β + M ^ β + M ^ β) := hparam
        _ = 3 * (K * (d : ℝ)) ^ p * M ^ β := by ring
        _ ≤ (3 : ℝ) ^ p * (K * (d : ℝ)) ^ p * M ^ β := by gcongr
        _ = (48 * truncConst * (d : ℝ)) ^ p * M ^ β := by
            rw [← mul_pow]; congr 1; dsimp only [K]; ring
    · push Not at hδ_le
      have hMβ_gt : ((4 * (p : ℝ)) ^ p)⁻¹ < M ^ β := by
        rw [← hδp_eq, ← inv_pow]
        refine pow_lt_pow_left₀ ?_ (by positivity) (by omega)
        rw [inv_lt_iff_one_lt_mul₀ (by positivity)]
        linarith
      obtain ⟨hμ_p, hμ_p_le⟩ := integrable_norm_rpow_of_hasMomentBound hp_pos hq zero_le_one hμ
      obtain ⟨hν_p, hν_p_le⟩ := integrable_norm_rpow_of_hasMomentBound hp_pos hq zero_le_one hν
      set lam := μ.toSignedMeasure - ν.toSignedMeasure
      obtain ⟨hlam_p, hlam_zm⟩ := signedSub_moment_and_zeroMoments hμ_p hν_p heq
      have h24 := corollary_2_4_zolotarevSeminorm_le hp hlam_p hlam_zm
      have hmom_le : ∫ x, ‖x‖ ^ p ∂lam.totalVariation ≤ 2 := by
        have hμ_nat : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ p) μ := by
          simpa only [Real.rpow_natCast] using hμ_p
        have hν_nat : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ p) ν := by
          simpa only [Real.rpow_natCast] using hν_p
        have hmono := integral_mono_measure (totalVariation_toSignedMeasure_sub_le μ ν)
          (ae_of_all _ fun x ↦ pow_nonneg (norm_nonneg x) p) (hμ_nat.add_measure hν_nat)
        rw [integral_add_measure hμ_nat hν_nat] at hmono
        have h1 : ∫ x, ‖x‖ ^ p ∂μ ≤ 1 := by
          simpa only [Real.rpow_natCast, Real.one_rpow, one_pow] using hμ_p_le
        have h2 : ∫ x, ‖x‖ ^ p ∂ν ≤ 1 := by
          simpa only [Real.rpow_natCast, Real.one_rpow, one_pow] using hν_p_le
        linarith
      have hd_half : (d : ℝ) ^ ((p : ℝ) / 2) ≤ (d : ℝ) ^ p := by
        rw [← Real.rpow_natCast (d : ℝ) p]
        exact Real.rpow_le_rpow_of_exponent_le hd1 (by linarith)
      have h24_bd : zolotarevDist p μ ν ≤ 2 * (p.factorial : ℝ)⁻¹ * (d : ℝ) ^ p := by
        rw [zolotarevDist_def, zolotarevEDist_def, ← zolotarevSeminorm_def]
        calc zolotarevSeminorm p lam
            ≤ (p.factorial : ℝ)⁻¹ * (d : ℝ) ^ ((p : ℝ) / 2) *
                ∫ x, ‖x‖ ^ p ∂lam.totalVariation := h24
          _ ≤ (p.factorial : ℝ)⁻¹ * (d : ℝ) ^ p * 2 := by gcongr
          _ = 2 * (p.factorial : ℝ)⁻¹ * (d : ℝ) ^ p := by ring
      have h2_le : (2 : ℝ) ≤ (2 : ℝ) ^ p := by
        simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hp)
      have hfac_bd : 2 * (p.factorial : ℝ)⁻¹ * (4 * (p : ℝ)) ^ p ≤ (48 * truncConst) ^ p := by
        have hpp := pow_le_three_pow_mul_factorial p
        have hfac_pos : (0 : ℝ) < (p.factorial : ℝ) :=
          Nat.cast_pos.mpr (Nat.factorial_pos p)
        have h1 : (p.factorial : ℝ)⁻¹ * (p : ℝ) ^ p ≤ (3 : ℝ) ^ p := by
          rw [inv_mul_le_iff₀ hfac_pos]; linarith
        have h24_le : (24 : ℝ) ≤ 48 * truncConst := by rw [truncConst_def]; norm_num
        calc 2 * (p.factorial : ℝ)⁻¹ * (4 * (p : ℝ)) ^ p
            = 2 * (4 : ℝ) ^ p * ((p.factorial : ℝ)⁻¹ * (p : ℝ) ^ p) := by rw [mul_pow]; ring
          _ ≤ (2 : ℝ) ^ p * (4 : ℝ) ^ p * (3 : ℝ) ^ p := by gcongr
          _ = (24 : ℝ) ^ p := by rw [← mul_pow, ← mul_pow]; norm_num
          _ ≤ (48 * truncConst) ^ p := pow_le_pow_left₀ (by norm_num) h24_le p
      calc zolotarevDist p μ ν
          ≤ 2 * (p.factorial : ℝ)⁻¹ * (d : ℝ) ^ p := h24_bd
        _ = (2 * (p.factorial : ℝ)⁻¹ * (4 * (p : ℝ)) ^ p) * (d : ℝ) ^ p *
              ((4 * (p : ℝ)) ^ p)⁻¹ := by
            have hne : (4 * (p : ℝ)) ^ p ≠ 0 := by positivity
            field_simp [hne]
        _ ≤ (48 * truncConst) ^ p * (d : ℝ) ^ p * M ^ β := by
            have h1 : ((4 * (p : ℝ)) ^ p)⁻¹ ≤ M ^ β := hMβ_gt.le
            have : 0 < truncConst := truncConst_pos
            have : 0 ≤ (48 * truncConst) ^ p := by positivity
            gcongr
        _ = (48 * truncConst * (d : ℝ)) ^ p * M ^ β := by rw [← mul_pow]

/-! ### Step 3: Theorem 1.2 (repaired) and Corollary 1.3 -/

private theorem hasEqualMomentsUpTo_map_smul {d p : ℕ} {c : ℝ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    (heq : HasEqualMomentsUpTo p μ ν) :
    HasEqualMomentsUpTo p (μ.map (c • ·)) (ν.map (c • ·)) := by
  rw [hasEqualMomentsUpTo_iff]
  intro α hα
  have hm : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ c • x) :=
    (continuous_const_smul c).measurable
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ multiIndexPow x α) := by
    simp_rw [multiIndexPow_def]
    fun_prop
  rw [integral_map hm.aemeasurable hcont.aestronglyMeasurable,
    integral_map hm.aemeasurable hcont.aestronglyMeasurable]
  simp_rw [multiIndexPow_smul, integral_const_mul]
  rw [(hasEqualMomentsUpTo_iff p μ ν).mp heq α hα]

/-- **Theorem 1.2** (`Cramer-Wold.for.Zolotarev.distance.4.tex:228-237`, eq. `(1.4)`,
homogeneous repair `b^{p(1 - β)}`):
for all `d : ℕ`, `p ≥ 1`, `q > p`, `b ≥ 0`, and probability measures `μ, ν ∈ 𝔓_q(b)` on `ℝ^d`
with equal mixed moments up to order `p - 1`,
`ζ_p(μ, ν) ≤ (c d)^p b^{p(1 - β)} (sup_{|θ| = 1} ζ_p(μ_θ, ν_θ))^β`,
where `β = 2 / (2 + d q / (p (q - p)))` and `c > 0` is an absolute constant. -/
theorem theorem_1_2_zolotarev_cramer_wold :
    ∃ c : ℝ, 0 < c ∧ ∀ {d p : ℕ}, 1 ≤ p → ∀ {q b : ℝ}, (p : ℝ) < q → 0 ≤ b →
      ∀ {μ ν : Measure (EuclideanSpace ℝ (Fin d))},
        [IsProbabilityMeasure μ] → [IsProbabilityMeasure ν] →
        HasMomentBound q b μ → HasMomentBound q b ν → HasEqualMomentsUpTo p μ ν →
        zolotarevDist p μ ν ≤
          (c * (d : ℝ)) ^ p * b ^ ((p : ℝ) * (1 - zolotarevBeta d p q)) *
            (maxSlicedZolotarevDist p μ ν) ^ (zolotarevBeta d p q) := by
  refine ⟨48 * truncConst, by have := truncConst_pos; positivity,
    fun {d p} hp {q b} hq hb {μ ν} _ _ hμ hν heq ↦ ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hμν : μ = ν := by
      ext s _
      by_cases h0 : (0 : EuclideanSpace ℝ (Fin 0)) ∈ s
      · have hs : s = Set.univ := Set.eq_univ_iff_forall.mpr fun x ↦ by
          simpa [Subsingleton.elim x 0] using h0
        simp [hs]
      · have hs : s = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
          h0 (by simpa [Subsingleton.elim x 0] using hx)
        simp [hs]
    subst hμν
    have hz : zolotarevDist p μ μ = 0 := by
      rw [zolotarevDist_def, zolotarevEDist_def, sub_self, zolotarevESeminorm_def]
      simp [signedIntegral_zero_measure]
    rw [hz]
    have h1 : 0 ≤ (48 * truncConst * ((0 : ℕ) : ℝ)) ^ p := by
      have := truncConst_pos; positivity
    have h2 : 0 ≤ b ^ ((p : ℝ) * (1 - zolotarevBeta 0 p q)) := Real.rpow_nonneg hb _
    have h3 : 0 ≤ (maxSlicedZolotarevDist p μ μ) ^ (zolotarevBeta 0 p q) :=
      Real.rpow_nonneg (maxSlicedZolotarevDist_nonneg p μ μ) _
    positivity
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq1 : 1 < q := lt_of_le_of_lt (by exact_mod_cast hp) hq
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · obtain ⟨hμ_p, hμ_le⟩ := integrable_norm_rpow_of_hasMomentBound hp_pos hq le_rfl hμ
    obtain ⟨hν_p, hν_le⟩ := integrable_norm_rpow_of_hasMomentBound hp_pos hq le_rfl hν
    set lam := μ.toSignedMeasure - ν.toSignedMeasure
    obtain ⟨hlam_p, hlam_zm⟩ := signedSub_moment_and_zeroMoments hμ_p hν_p heq
    have h24 := corollary_2_4_zolotarevSeminorm_le hp hlam_p hlam_zm
    have hmom0 : ∫ x, ‖x‖ ^ p ∂lam.totalVariation ≤ 0 := by
      have hμ_nat : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ p) μ := by
        simpa only [Real.rpow_natCast] using hμ_p
      have hν_nat : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ p) ν := by
        simpa only [Real.rpow_natCast] using hν_p
      have hmono := integral_mono_measure (totalVariation_toSignedMeasure_sub_le μ ν)
        (ae_of_all _ fun x ↦ pow_nonneg (norm_nonneg x) p) (hμ_nat.add_measure hν_nat)
      rw [integral_add_measure hμ_nat hν_nat] at hmono
      have h1 : ∫ x, ‖x‖ ^ p ∂μ ≤ 0 := by
        simpa only [Real.rpow_natCast, Real.zero_rpow hp_pos.ne'] using hμ_le
      have h2 : ∫ x, ‖x‖ ^ p ∂ν ≤ 0 := by
        simpa only [Real.rpow_natCast, Real.zero_rpow hp_pos.ne'] using hν_le
      linarith
    have hdist0 : zolotarevDist p μ ν ≤ 0 := by
      rw [zolotarevDist_def, zolotarevEDist_def, ← zolotarevSeminorm_def]
      exact h24.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hmom0)
    have hrhs0 : 0 ≤ (48 * truncConst * (d : ℝ)) ^ p *
        (0 : ℝ) ^ ((p : ℝ) * (1 - zolotarevBeta d p q)) *
        maxSlicedZolotarevDist p μ ν ^ zolotarevBeta d p q := by
      have := truncConst_pos
      have := Real.rpow_nonneg le_rfl ((p : ℝ) * (1 - zolotarevBeta d p q))
      have := Real.rpow_nonneg (maxSlicedZolotarevDist_nonneg p μ ν) (zolotarevBeta d p q)
      positivity
    exact hdist0.trans hrhs0
  · set μ₁ := μ.map (b⁻¹ • ·)
    set ν₁ := ν.map (b⁻¹ • ·)
    have hμ₁ : HasMomentBound q 1 μ₁ := hasMomentBound_map_smul_inv hq1 hb_pos hμ
    have hν₁ : HasMomentBound q 1 ν₁ := hasMomentBound_map_smul_inv hq1 hb_pos hν
    have : IsProbabilityMeasure μ₁ := ((hasMomentBound_iff q 1 μ₁).mp hμ₁).1
    have : IsProbabilityMeasure ν₁ := ((hasMomentBound_iff q 1 ν₁).mp hν₁).1
    have hunit := zolotarev_unit_scale_bound hd hp hq hμ₁ hν₁ (hasEqualMomentsUpTo_map_smul heq)
    rw [zolotarevDist_def, maxSlicedZolotarevDist_def,
      zolotarevEDist_map_smul (inv_pos.mpr hb_pos),
      maxSlicedZolotarevEDist_map_smul (inv_pos.mpr hb_pos),
      ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg (inv_nonneg.mpr hb_pos.le) p),
      ← zolotarevDist_def, ← maxSlicedZolotarevDist_def,
      Real.mul_rpow (pow_nonneg (inv_nonneg.mpr hb_pos.le) p)
        (maxSlicedZolotarevDist_nonneg p μ ν)] at hunit
    have hmul := mul_le_mul_of_nonneg_left hunit (pow_nonneg hb_pos.le p)
    rw [← mul_assoc, inv_pow, mul_inv_cancel₀ (pow_pos hb_pos p).ne', one_mul] at hmul
    have hbp : b ^ p * ((b ^ p)⁻¹) ^ (zolotarevBeta d p q) =
        b ^ ((p : ℝ) * (1 - zolotarevBeta d p q)) := by
      rw [Real.inv_rpow (pow_nonneg hb_pos.le p), ← Real.rpow_neg (pow_nonneg hb_pos.le p),
        ← Real.rpow_natCast b p, ← Real.rpow_mul hb_pos.le, ← Real.rpow_add hb_pos]
      congr 1; ring
    calc zolotarevDist p μ ν
        ≤ b ^ p * ((48 * truncConst * (d : ℝ)) ^ p *
            (((b ^ p)⁻¹) ^ zolotarevBeta d p q *
              maxSlicedZolotarevDist p μ ν ^ zolotarevBeta d p q)) := hmul
      _ = (48 * truncConst * (d : ℝ)) ^ p *
            (b ^ p * ((b ^ p)⁻¹) ^ zolotarevBeta d p q) *
            maxSlicedZolotarevDist p μ ν ^ zolotarevBeta d p q := by ring
      _ = (48 * truncConst * (d : ℝ)) ^ p *
            b ^ ((p : ℝ) * (1 - zolotarevBeta d p q)) *
            maxSlicedZolotarevDist p μ ν ^ zolotarevBeta d p q := by rw [hbp]

/-- **Corollary 1.3** (`Cramer-Wold.for.Zolotarev.distance.4.tex:246-252`):
for all `d : ℕ`, `p ≥ 1`, and probability measures `μ, ν` supported on the closed unit Euclidean
ball `B_1 ⊆ ℝ^d` with equal mixed moments up to order `p - 1`,
`ζ_p(μ, ν) ≤ (c d)^p (sup_{|θ| = 1} ζ_p(μ_θ, ν_θ))^{2 / (2 + d / p)}`. -/
theorem corollary_1_3_zolotarev_unit_ball :
    ∃ c : ℝ, 0 < c ∧ ∀ {d p : ℕ}, 1 ≤ p →
      ∀ {μ ν : Measure (EuclideanSpace ℝ (Fin d))},
        [IsProbabilityMeasure μ] → [IsProbabilityMeasure ν] →
        μ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ = 0 →
        ν (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ = 0 →
        HasEqualMomentsUpTo p μ ν →
        zolotarevDist p μ ν ≤
          (c * (d : ℝ)) ^ p *
            (maxSlicedZolotarevDist p μ ν) ^ ((2 : ℝ) / (2 + (d : ℝ) / (p : ℝ))) := by
  obtain ⟨c, hc, hthm⟩ := theorem_1_2_zolotarev_cramer_wold
  refine ⟨c, hc, fun {d p} hp {μ ν} _ _ hμ_supp hν_supp heq ↦ ?_⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmb : ∀ (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ],
      ρ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ = 0 →
      ∀ {q : ℝ}, (p : ℝ) < q → HasMomentBound q 1 ρ := fun ρ _ hsupp q hq ↦ by
    rw [hasMomentBound_iff]
    have hq0 : 0 < q := lt_trans hp_pos hq
    have hae : ∀ᵐ x ∂ρ, ‖x‖ ≤ 1 := by
      rw [ae_iff]
      exact measure_mono_null
        (fun x hx ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hx) hsupp
    have hbd_ae : ∀ᵐ x ∂ρ, ‖‖x‖ ^ q‖ ≤ 1 := by
      filter_upwards [hae] with x hx
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) q)]
      exact (Real.rpow_le_rpow (norm_nonneg x) hx hq0.le).trans_eq (Real.one_rpow q)
    have hint : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ q) ρ :=
      Integrable.of_bound
        (continuous_norm.rpow_const fun _ ↦ Or.inr hq0.le).aestronglyMeasurable 1 hbd_ae
    refine ⟨inferInstance, hint, ?_⟩
    rw [Real.one_rpow]
    calc ∫ x, ‖x‖ ^ q ∂ρ
        ≤ ∫ _x, (1 : ℝ) ∂ρ := integral_mono_ae hint (integrable_const 1) (by
          filter_upwards [hbd_ae] with x hx
          rwa [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) q)] at hx)
      _ = 1 := by rw [integral_const, probReal_univ, one_smul]
  set M : ℝ := maxSlicedZolotarevDist p μ ν
  have hbound_all : ∀ q : ℝ, (p : ℝ) < q →
      zolotarevDist p μ ν ≤ (c * (d : ℝ)) ^ p * M ^ (zolotarevBeta d p q) := fun q hq ↦ by
    simpa [Real.one_rpow, M] using
      hthm hp hq zero_le_one (hmb μ hμ_supp hq) (hmb ν hν_supp hq) heq
  rcases eq_or_lt_of_le (maxSlicedZolotarevDist_nonneg p μ ν) with hM0 | hM_pos
  · change 0 = M at hM0
    have h1 := hbound_all ((p : ℝ) + 1) (by linarith)
    have hβ1 : 0 < zolotarevBeta d p ((p : ℝ) + 1) := zolotarevBeta_pos hp (by linarith)
    rw [← hM0, Real.zero_rpow hβ1.ne', mul_zero] at h1
    rw [← hM0, Real.zero_rpow (by positivity : ((2 : ℝ) / (2 + (d : ℝ) / (p : ℝ))) ≠ 0), mul_zero]
    exact h1
  · have htend_ratio : Tendsto (fun q : ℝ ↦ q / (q - (p : ℝ))) atTop (𝓝 (1 : ℝ)) := by
      have hsub : Tendsto (fun q : ℝ ↦ 1 - (p : ℝ) * q⁻¹) atTop (𝓝 ((1 : ℝ) - (p : ℝ) * 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_inv_atTop_zero)
      rw [mul_zero, sub_zero] at hsub
      refine (by simpa using hsub.inv₀ one_ne_zero :
        Tendsto (fun q : ℝ ↦ (1 - (p : ℝ) * q⁻¹)⁻¹) atTop (𝓝 (1 : ℝ))).congr' ?_
      filter_upwards [eventually_gt_atTop (p : ℝ)] with q hq
      have hq0 : q ≠ 0 := (lt_trans hp_pos hq).ne'
      have hqp0 : q - (p : ℝ) ≠ 0 := (sub_pos.mpr hq).ne'
      field_simp [hq0, hqp0]
    have htend_beta : Tendsto (fun q : ℝ ↦ zolotarevBeta d p q) atTop
        (𝓝 ((2 : ℝ) / (2 + (d : ℝ) / (p : ℝ)))) := by
      have hden : Tendsto (fun q : ℝ ↦ 2 + ((d : ℝ) / (p : ℝ)) * (q / (q - (p : ℝ)))) atTop
          (𝓝 (2 + ((d : ℝ) / (p : ℝ)) * 1)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.mul htend_ratio)
      rw [mul_one] at hden
      have hdiv : Tendsto (fun q : ℝ ↦
            (2 : ℝ) / (2 + ((d : ℝ) / (p : ℝ)) * (q / (q - (p : ℝ))))) atTop
          (𝓝 ((2 : ℝ) / (2 + (d : ℝ) / (p : ℝ)))) :=
        (tendsto_const_nhds (x := (2 : ℝ))).div hden (by positivity)
      refine hdiv.congr' ?_
      filter_upwards [eventually_gt_atTop (p : ℝ)] with q hq
      have hqp0 : q - (p : ℝ) ≠ 0 := (sub_pos.mpr hq).ne'
      rw [zolotarevBeta_def]
      congr 2
      field_simp [hp_pos.ne', hqp0]
    have hcont_rhs : Continuous (fun x : ℝ ↦ (c * (d : ℝ)) ^ p * M ^ x) :=
      continuous_const.mul (continuous_const.rpow continuous_id fun _ ↦ Or.inl hM_pos.ne')
    refine ge_of_tendsto ((hcont_rhs.tendsto _).comp htend_beta) ?_
    filter_upwards [eventually_gt_atTop (p : ℝ)] with q hq
    exact hbound_all q hq

end

end Papers.arxiv_2506_17745
