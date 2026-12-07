module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Nicodeme, "Bounded Discrete
   Bridges", arXiv:2506.02982 (v3), https://arxiv.org/abs/2506.02982v3. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_02982.Defs
public import Papers.arxiv_2506_02982.StructuralAndDomination
public import Papers.arxiv_2506_02982.PeriodicWalks
public import Papers.arxiv_2506_02982.RayleighAndProbRefutations
public import Papers.arxiv_2506_02982.ContourBounds

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Contour Integration Refutations (Lemmas 2(ii), 6(i), 6(iii), 7, and `eq:Isimp`)

This module formalizes the public standard-axiom disproofs for the aperiodic contour of
Section 4 (Lemma 2(ii), `eq:limcauchy`, and `eq:Isimp`/`eq:limint0`) and the `p`-periodic contour
of Section 5 (Lemma 6(i), Lemma 6(iii), and Lemma 7 `eq:collect`) of Pierre Nicodème,
*Bounded Discrete Bridges* (`arXiv:2506.02982v3`):

1. `lemma_contourrho_part_ii_false` and `lemma_contourrho_limcauchy_false`: on the aperiodic
   reduced Motzkin walk at strictly positive height `h = 1 > 0` (`n = 4`, `s(r) = r^13`), the
   circular arc integral converges to `-2πi ≠ 0`, refuting `= o(r^4)`.
2. `arc_cpow_integral_eq` and `eq_Isimp_noninteger_blowup`: exact evaluation and blow-up to `+∞`
   of the non-integer power-law arc integral in `eq:Isimp`/`eq:limint0`.
3. `lemma_gammaper_part_i_false`, `lemma_gammaper_part_iii_false`, and `lemma_collect_false`: on
   the periodic reduced Dyck walk (`p = 2`) at strictly positive height `h = 1 > 0`, refuting
   Lemma 6(i), Lemma 6(iii) (in both its typo-repaired and literal forms), and Lemma 7
   (`eq:collect`).

All proofs use standard Lean axioms only.
-/

namespace Papers.arxiv_2506_02982

public section

open scoped BigOperators Topology
open Finset Filter MeasureTheory

/-! ### 1. Shared Helpers -/

private lemma norm_ofReal_mul_exp_I (r ν : ℝ) (hr : 0 ≤ r) :
    ‖(r : ℂ) * Complex.exp (Complex.I * (ν : ℂ))‖ = r := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr,
    show Complex.I * (ν : ℂ) = (ν : ℂ) * Complex.I by ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma norm_add_mul_I_sq (x t : ℝ) :
    ‖(x : ℂ) + (t : ℂ) * Complex.I‖ ^ 2 = x ^ 2 + t ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [pow_two]

private lemma motzkin_bridgeExceedingCount_one_four :
    motzkinWalk.bridgeExceedingCount 1 4 = 1 := by
  have h := motzkin_bridgeExceedingCount_eq_target 1 4
  have h2 := motzkin_walkTargetCount_even 4 2
  simp only [Nat.cast_one] at h
  norm_num at h h2
  rw [h, h2]
  norm_num [Finset.sum_range_succ, Nat.choose]

private lemma dyck_bridgeExceedingCount_one_four :
    dyckWalk.bridgeExceedingCount 1 4 = 1 := by
  have h := dyck_bridgeExceedingCount 1 2
  simpa using h

private lemma tendsto_r_pow_div_r_pow (k m : ℕ) (hkm : m < k) :
    Tendsto (fun r : ℝ => r ^ k / r ^ m) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have h1 : Tendsto (fun r : ℝ => r ^ (k - m)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h0 : (0 : ℝ) ^ (k - m) = 0 := zero_pow (Nat.sub_ne_zero_of_lt hkm)
    simpa [h0] using ((continuous_pow (k - m)).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr0 : r ≠ 0 := ne_of_gt hr
  rw [div_eq_mul_inv, ← pow_sub₀ r hr0 (le_of_lt hkm)]

private lemma not_tendsto_div_pow_zero {f : ℝ → ℂ} {L : ℂ} (hL : L ≠ 0) (n : ℕ)
    (hf : Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (nhds L)) :
    ¬ Tendsto (fun r : ℝ => ‖f r‖ / r ^ n) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  intro hzero
  have hpow : Tendsto (fun r : ℝ => r ^ n) (nhdsWithin 0 (Set.Ioi 0)) (nhds ((0 : ℝ) ^ n)) :=
    ((continuous_pow n).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hmul : Tendsto (fun r : ℝ => (‖f r‖ / r ^ n) * r ^ n)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 * (0 : ℝ) ^ n)) := hzero.mul hpow
  rw [zero_mul] at hmul
  have hnorm_zero : Tendsto (fun r : ℝ => ‖f r‖) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact div_mul_cancel₀ _ (pow_ne_zero n (ne_of_gt hr))
  have hnorm_L : Tendsto (fun r : ℝ => ‖f r‖) (nhdsWithin 0 (Set.Ioi 0)) (nhds ‖L‖) := hf.norm
  have hEq : ‖L‖ = 0 := tendsto_nhds_unique hnorm_L hnorm_zero
  exact hL (norm_eq_zero.mp hEq)

/-! ### 2. Disproofs of Lemma 2(ii), `eq:limcauchy`, and `eq:Isimp` -/

/-- Standard-axiom refutation of Lemma 2(ii) (`lem:contourrho` part (ii), `rhbridge.tex:1022–1039`):
on the aperiodic reduced Motzkin walk at strictly positive height `h = 1 > 0` (`n = 4`,
`s(r) = r^13 = o(r^12)`), the circular arc integral `I_r = ∫_{Γ_r} B_1(z)/z^5 dz` converges to
`-2πi ≠ 0`, and therefore is NOT `o(r^4)`. -/
theorem lemma_contourrho_part_ii_false :
    (motzkinWalk.SatisfiesAssumption1 ∧ motzkinWalk.IsAperiodic ∧ motzkinWalk.IsReduced) ∧
    (0 < (1 : ℝ)) ∧
    Tendsto (fun r : ℝ => r ^ 13 / r ^ 12) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
    Tendsto
      (fun r : ℝ =>
        gammaArcIntegral (fun z => motzkinWalk.bridgeExceedingGF 1 z / z ^ 5) r (r ^ 13))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-2 * Real.pi * Complex.I)) ∧
    ¬ Tendsto
      (fun r : ℝ =>
        ‖gammaArcIntegral (fun z => motzkinWalk.bridgeExceedingGF 1 z / z ^ 5) r (r ^ 13)‖ / r ^ 4)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hR : (1 / 6 : ℝ) < motzkinWalk.domSingularity := by
    rw [motzkinWalk_domSingularity]; norm_num
  obtain ⟨M, hM0, hM⟩ := norm_gammaArcIntegral_sub_le motzkinWalk 1 4 hR
  have hlim : Tendsto
      (fun r : ℝ =>
        gammaArcIntegral (fun z => motzkinWalk.bridgeExceedingGF 1 z / z ^ 5) r (r ^ 13))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-2 * Real.pi * Complex.I)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have htop : Tendsto (fun r : ℝ => Real.pi * M * r ^ 8)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have h0 : Tendsto (fun r : ℝ => (Real.pi * M) * r ^ 8)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds ((Real.pi * M) * (0 : ℝ) ^ 8)) :=
        (((continuous_pow 8).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds).const_mul (Real.pi * M)
      simpa using h0
    have hlt : ∀ᶠ r in nhdsWithin 0 (Set.Ioi 0), Real.pi * M * r ^ 8 < ε :=
      htop.eventually (gt_mem_nhds hε)
    have hsmall : ∀ᶠ r in nhdsWithin 0 (Set.Ioi 0), r < (1 / 6 : ℝ) :=
      eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds (by norm_num))
    filter_upwards [self_mem_nhdsWithin, hlt, hsmall] with r hr0 hrε hr16
    have hr_pos : 0 < r := hr0
    have hs_pos : 0 < r ^ 13 := pow_pos hr_pos 13
    have hsr : r ^ 13 < r := by
      have hr1 : r < 1 := by linarith
      calc r ^ 13 = r * r ^ 12 := by ring
        _ < r * 1 := mul_lt_mul_of_pos_left (pow_lt_one₀ (le_of_lt hr_pos) hr1 (by norm_num)) hr_pos
        _ = r := mul_one r
    have h1 := hM r (r ^ 13) hs_pos hsr (le_of_lt hr16)
    rw [motzkin_bridgeExceedingCount_one_four, Rat.cast_one, mul_one] at h1
    rw [dist_eq_norm]
    calc ‖gammaArcIntegral (fun z => motzkinWalk.bridgeExceedingGF 1 z / z ^ 5) r (r ^ 13) -
            (-2 * Real.pi * Complex.I)‖
        ≤ Real.pi * M * r ^ 13 / r ^ 5 := h1
      _ = Real.pi * M * r ^ 8 := by field_simp [ne_of_gt hr_pos]
      _ < ε := hrε
  have hL : (-2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  exact ⟨motzkinWalk_standing_hypotheses, by norm_num, tendsto_r_pow_div_r_pow 13 12 (by norm_num),
    hlim, not_tendsto_div_pow_zero hL 4 hlim⟩

/-- Standard-axiom refutation of `eq:limcauchy` (`rhbridge.tex:1035–1037`):
on `motzkinWalk` at strictly positive height `h = 1 > 0` (`n = 4`, `y = 1/6 < 1/3 = ρ`,
`s(r) = r^13 = o(r^12)`), `(1/(2πi)) (∫_{C_r} - ∫_{γ^+ ∪ γ^-})` converges to `-1 ≠ 0` as
`r → 0^+`, refuting `= o(r^4)`. -/
theorem lemma_contourrho_limcauchy_false :
    let F : ℂ → ℂ := fun z => motzkinWalk.bridgeExceedingGF 1 z / z ^ 5
    (motzkinWalk.SatisfiesAssumption1 ∧ motzkinWalk.IsAperiodic ∧ motzkinWalk.IsReduced) ∧
    (0 < (1 : ℝ)) ∧
    (0 < (1 / 6 : ℝ) ∧ (1 / 6 : ℝ) < motzkinWalk.domSingularity) ∧
    Tendsto (fun r : ℝ => r ^ 13 / r ^ 12) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
    Tendsto
      (fun r : ℝ =>
        (1 / (2 * Real.pi * Complex.I)) *
          (contourCrIntegral F r (r ^ 13) (1 / 6) -
            (gammaPlusIntegral F r (r ^ 13) (1 / 6) + gammaMinusIntegral F r (r ^ 13) (1 / 6))))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-1)) ∧
    ¬ Tendsto
      (fun r : ℝ =>
        ‖(1 / (2 * Real.pi * Complex.I)) *
          (contourCrIntegral F r (r ^ 13) (1 / 6) -
            (gammaPlusIntegral F r (r ^ 13) (1 / 6) + gammaMinusIntegral F r (r ^ 13) (1 / 6)))‖ /
          r ^ 4)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  intro F
  have hy_lt : (1 / 6 : ℝ) < motzkinWalk.domSingularity := by
    rw [motzkinWalk_domSingularity]; norm_num
  obtain ⟨C, hC0, s₀, hs₀, hperp⟩ :=
    lemma_contourrho_part_i motzkinWalk 1 4 (by norm_num : (0 : ℝ) < 1 / 6) hy_lt
  have hperp_lim : Tendsto (fun r : ℝ => gammaPerpIntegral F (r ^ 13) (1 / 6))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hpow13 : Tendsto (fun r : ℝ => r ^ 13) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa using ((continuous_pow 13).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    have hs1 : ∀ᶠ r in nhdsWithin 0 (Set.Ioi 0), r ^ 13 < s₀ :=
      hpow13.eventually (gt_mem_nhds hs₀)
    have hs2 : ∀ᶠ r in nhdsWithin 0 (Set.Ioi 0), C * r ^ 13 < ε :=
      (hpow13.const_mul C).eventually (by simpa using gt_mem_nhds hε)
    filter_upwards [self_mem_nhdsWithin, hs1, hs2] with r hr0 h1 h2
    rw [dist_zero_right]
    exact lt_of_le_of_lt (hperp (r ^ 13) (pow_pos hr0 13) (le_of_lt h1)) h2
  have harc_lim := lemma_contourrho_part_ii_false.2.2.2.1
  have hpiI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hlim : Tendsto
      (fun r : ℝ =>
        (1 / (2 * Real.pi * Complex.I)) *
          (contourCrIntegral F r (r ^ 13) (1 / 6) -
            (gammaPlusIntegral F r (r ^ 13) (1 / 6) + gammaMinusIntegral F r (r ^ 13) (1 / 6))))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-1)) := by
    have hadd := (hperp_lim.add harc_lim).const_mul (1 / (2 * (Real.pi : ℂ) * Complex.I))
    have hval : (1 / (2 * (Real.pi : ℂ) * Complex.I)) * (0 + -2 * (Real.pi : ℂ) * Complex.I) =
        -1 := by
      field_simp [hpiI]; ring
    rw [hval] at hadd
    refine hadd.congr fun r => ?_
    rw [contourCrIntegral_def]; ring
  exact ⟨motzkinWalk_standing_hypotheses, by norm_num, ⟨by norm_num, hy_lt⟩,
    tendsto_r_pow_div_r_pow 13 12 (by norm_num), hlim,
    not_tendsto_div_pow_zero (by norm_num) 4 hlim⟩

/-- Exact fundamental-theorem evaluation of the power-law arc integral appearing in `eq:Isimp`. -/
theorem arc_cpow_integral_eq {M : ℝ} (hM : M ≠ -1) (r α : ℝ) :
    ∫ ν in α..(2 * Real.pi - α),
      ((r : ℂ) ^ ((M + 1 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((M + 1 : ℝ) : ℂ) * (ν : ℂ)) * Complex.I =
    ((r : ℂ) ^ ((M + 1 : ℝ) : ℂ) / ((M + 1 : ℝ) : ℂ)) *
      (Complex.exp (Complex.I * ((M + 1 : ℝ) : ℂ) * ((2 * Real.pi - α : ℝ) : ℂ)) -
        Complex.exp (Complex.I * ((M + 1 : ℝ) : ℂ) * (α : ℂ))) := by
  set c : ℂ := ((M + 1 : ℝ) : ℂ)
  have hc0 : c ≠ 0 := Complex.ofReal_ne_zero.mpr (fun h => hM (by linarith))
  have hderiv : ∀ ν ∈ Set.uIcc α (2 * Real.pi - α),
      HasDerivAt
        (fun t : ℝ => ((r : ℂ) ^ c / c) * Complex.exp (Complex.I * c * (t : ℂ)))
        (((r : ℂ) ^ c) * Complex.exp (Complex.I * c * (ν : ℂ)) * Complex.I) ν := by
    intro ν _
    have h1 : HasDerivAt (fun t : ℝ => Complex.I * c * (t : ℂ)) (Complex.I * c) ν := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := ν)).const_mul (Complex.I * c)
    have h2 := ((Complex.hasDerivAt_exp _).comp ν h1).const_mul ((r : ℂ) ^ c / c)
    exact h2.congr_deriv (by field_simp [hc0])
  have hint : IntervalIntegrable
      (fun ν : ℝ => ((r : ℂ) ^ c) * Complex.exp (Complex.I * c * (ν : ℂ)) * Complex.I)
      volume α (2 * Real.pi - α) :=
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

/-- Refutation of `eq:Isimp`/`eq:limint0` (`rhbridge.tex:1149–1264`):
for any non-integer real exponent `M < -1`, the exact arc integral of `r^{M+1} e^{i(M+1)ν} i dν`
over `[arcsin(s/r), 2π - arcsin(s/r)]` blows up to `+∞` in norm as `r → 0^+` whenever `s/r → 0`. -/
theorem eq_Isimp_noninteger_blowup {M : ℝ} (hMlt : M < -1) (hMni : ∀ k : ℤ, M ≠ k)
    {s : ℝ → ℝ} (hs : Tendsto (fun r : ℝ => s r / r) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) :
    Tendsto
      (fun r : ℝ =>
        ‖∫ ν in Real.arcsin (s r / r)..(2 * Real.pi - Real.arcsin (s r / r)),
          ((r : ℂ) ^ ((M + 1 : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((M + 1 : ℝ) : ℂ) * (ν : ℂ)) * Complex.I‖)
      (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  set c : ℂ := ((M + 1 : ℝ) : ℂ)
  have hMne : M ≠ -1 := ne_of_lt hMlt
  have hc0 : c ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hexp_ne : Complex.exp (Complex.I * c * ((2 * Real.pi : ℝ) : ℂ)) - 1 ≠ 0 := by
    intro h0
    have heq : Complex.exp (Complex.I * c * ((2 * Real.pi : ℝ) : ℂ)) = 1 := sub_eq_zero.mp h0
    rw [show Complex.I * c * ((2 * Real.pi : ℝ) : ℂ) =
      ((M + 1 : ℝ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by simp only [c]; push_cast; ring,
      Complex.exp_eq_one_iff] at heq
    obtain ⟨k, hk⟩ := heq
    have hpiI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hck : ((M + 1 : ℝ) : ℂ) = (k : ℂ) := mul_right_cancel₀ hpiI hk
    have hMk : M + 1 = (k : ℝ) := by exact_mod_cast hck
    exact hMni (k - 1) (by push_cast; linarith)
  set L : ℝ := ‖(Complex.exp (Complex.I * c * ((2 * Real.pi : ℝ) : ℂ)) - 1) / c‖
  have hL_pos : 0 < L := norm_pos_iff.mpr (div_ne_zero hexp_ne hc0)
  have hα_lim : Tendsto (fun r : ℝ => Real.arcsin (s r / r))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hcomp := (Real.continuous_arcsin.tendsto 0).comp hs
    rwa [Real.arcsin_zero] at hcomp
  have hfac_lim : Tendsto
      (fun r : ℝ =>
        ‖(Complex.exp (Complex.I * c * ((2 * Real.pi - Real.arcsin (s r / r) : ℝ) : ℂ)) -
            Complex.exp (Complex.I * c * (Real.arcsin (s r / r) : ℂ))) / c‖)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds L) := by
    have hcont : Continuous (fun α : ℝ =>
        ‖(Complex.exp (Complex.I * c * ((2 * Real.pi - α : ℝ) : ℂ)) -
            Complex.exp (Complex.I * c * (α : ℂ))) / c‖) := by fun_prop
    have hcomp := (hcont.tendsto 0).comp hα_lim
    have h0 : ‖(Complex.exp (Complex.I * c * ((2 * Real.pi - (0 : ℝ) : ℝ) : ℂ)) -
        Complex.exp (Complex.I * c * ((0 : ℝ) : ℂ))) / c‖ = L := by
      simp [L]
    rw [h0] at hcomp
    exact hcomp
  have hrpow_top : Tendsto (fun r : ℝ => r ^ (M + 1)) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    have h1 : Tendsto (fun r : ℝ => r ^ (-(M + 1))) (nhdsWithin 0 (Set.Ioi 0))
        (nhdsWithin 0 (Set.Ioi 0)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hcont0 : ContinuousAt (fun x : ℝ => x ^ (-(M + 1))) 0 :=
          Real.continuousAt_rpow_const 0 (-(M + 1)) (Or.inr (by linarith))
        have hval0 : (0 : ℝ) ^ (-(M + 1)) = 0 := Real.zero_rpow (by linarith)
        have ht0 := hcont0.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
        rwa [hval0] at ht0
      · filter_upwards [self_mem_nhdsWithin] with r hr
        exact Real.rpow_pos_of_pos hr _
    have h2 := tendsto_inv_nhdsGT_zero.comp h1
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    simp only [Function.comp_apply]
    rw [Real.rpow_neg (le_of_lt hr), inv_inv]
  have hprod := Filter.Tendsto.atTop_mul_pos hL_pos hrpow_top hfac_lim
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [arc_cpow_integral_eq hMne r (Real.arcsin (s r / r))]
  rw [show ((r : ℂ) ^ c / c) *
        (Complex.exp (Complex.I * c * ((2 * Real.pi - Real.arcsin (s r / r) : ℝ) : ℂ)) -
          Complex.exp (Complex.I * c * (Real.arcsin (s r / r) : ℂ))) =
      (r : ℂ) ^ c *
        ((Complex.exp (Complex.I * c * ((2 * Real.pi - Real.arcsin (s r / r) : ℝ) : ℂ)) -
          Complex.exp (Complex.I * c * (Real.arcsin (s r / r) : ℂ))) / c) by ring]
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hr]
  simp [c]

/-! ### 3. Disproofs of Lemma 6(i), Lemma 6(iii), and Lemma 7 (`eq:collect`) -/

/-- Standard-axiom refutation of Lemma 6(i) (`lem:gammaper` part (i), `rhbridge.tex:2206–2214`):
on the periodic reduced Dyck walk at strictly positive height `h = 1 > 0` (`p = 2`, `n = 2`,
`pn = 4`, `s(r) = r^7 = o(r^6)`), the sum of the two circular arcs `∑_{ℓ<2} Γ_{r,ℓ}` converges to
`-2πi ≠ 0`, refuting `= o(r^2)`. -/
theorem lemma_gammaper_part_i_false :
    (dyckWalk.SatisfiesAssumption1 ∧ dyckWalk.fundamentalPeriod = 2 ∧ dyckWalk.IsReduced) ∧
    (0 < (1 : ℝ)) ∧
    Tendsto (fun r : ℝ => r ^ 7 / r ^ 6) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
    Tendsto
      (fun r : ℝ =>
        ∑ ℓ ∈ Finset.range 2,
          periodicArcIntegral 2 ℓ (fun z => dyckWalk.bridgeExceedingGF 1 z / z ^ 5) r (r ^ 7))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-2 * Real.pi * Complex.I)) ∧
    ¬ Tendsto
      (fun r : ℝ =>
        ‖∑ ℓ ∈ Finset.range 2,
          periodicArcIntegral 2 ℓ (fun z => dyckWalk.bridgeExceedingGF 1 z / z ^ 5) r (r ^ 7)‖ /
          r ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hR : (1 / 4 : ℝ) < dyckWalk.domSingularity := by
    rw [dyckWalk_domSingularity]; norm_num
  obtain ⟨M, hM0, hM⟩ :=
    norm_sum_periodicArcIntegral_sub_le dyckWalk 1 4 (p := 2) (by norm_num) hR
  have hlim : Tendsto
      (fun r : ℝ =>
        ∑ ℓ ∈ Finset.range 2,
          periodicArcIntegral 2 ℓ (fun z => dyckWalk.bridgeExceedingGF 1 z / z ^ 5) r (r ^ 7))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-2 * Real.pi * Complex.I)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have htop : Tendsto (fun r : ℝ => 2 * Real.pi * M * r ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have h0 : Tendsto (fun r : ℝ => (2 * Real.pi * M) * r ^ 2)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds ((2 * Real.pi * M) * (0 : ℝ) ^ 2)) :=
        (((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds).const_mul
          (2 * Real.pi * M)
      simpa using h0
    have hlt : ∀ᶠ r in nhdsWithin 0 (Set.Ioi 0), 2 * Real.pi * M * r ^ 2 < ε :=
      htop.eventually (gt_mem_nhds hε)
    have hsmall : ∀ᶠ r in nhdsWithin 0 (Set.Ioi 0), r < (1 / 4 : ℝ) :=
      eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds (by norm_num))
    filter_upwards [self_mem_nhdsWithin, hlt, hsmall] with r hr0 hrε hr14
    have hr_pos : 0 < r := hr0
    have hs_pos : 0 < r ^ 7 := pow_pos hr_pos 7
    have hsr : r ^ 7 < r := by
      have hr1 : r < 1 := by linarith
      calc r ^ 7 = r * r ^ 6 := by ring
        _ < r * 1 := mul_lt_mul_of_pos_left (pow_lt_one₀ (le_of_lt hr_pos) hr1 (by norm_num)) hr_pos
        _ = r := mul_one r
    have h1 := hM r (r ^ 7) hs_pos hsr (le_of_lt hr14)
    rw [dyck_bridgeExceedingCount_one_four, Rat.cast_one, mul_one] at h1
    rw [dist_eq_norm]
    calc ‖(∑ ℓ ∈ Finset.range 2,
            periodicArcIntegral 2 ℓ (fun z => dyckWalk.bridgeExceedingGF 1 z / z ^ 5) r (r ^ 7)) -
            (-2 * Real.pi * Complex.I)‖
        ≤ (2 : ℝ) * Real.pi * M * r ^ 7 / r ^ 5 := by simpa using h1
      _ = 2 * Real.pi * M * r ^ 2 := by field_simp [ne_of_gt hr_pos]
      _ < ε := hrε
  have hL : (-2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  exact ⟨dyckWalk_standing_hypotheses, by norm_num, tendsto_r_pow_div_r_pow 7 6 (by norm_num),
    hlim, not_tendsto_div_pow_zero hL 2 hlim⟩

private lemma periodRoot_two_one : periodRoot 2 1 = -1 := by
  rw [periodRoot_def]
  have harg : 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) / ((2 : ℕ) : ℂ) =
      (Real.pi : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_pi_mul_I]

private lemma dyck_bridgeExceedingGF_neg (h : ℝ) (z : ℂ) :
    dyckWalk.bridgeExceedingGF h (-z) = dyckWalk.bridgeExceedingGF h z := by
  rw [DirectedWalk.bridgeExceedingGF_def, DirectedWalk.bridgeExceedingGF_def]
  congr 1
  ext k
  by_cases hk : 2 ∣ k
  · rcases hk with ⟨m, rfl⟩
    rw [pow_mul, neg_sq, ← pow_mul]
  · have h0 : dyckWalk.bridgeExceedingCount h k = 0 := by
      have hndvd : ¬ dyckWalk.fundamentalPeriod ∣ k := by
        rwa [dyckWalk_standing_hypotheses.2.1]
      exact dyckWalk.bridgeExceedingCount_eq_zero_of_not_dvd
        dyckWalk_standing_hypotheses.2.2 h hndvd
    simp [h0]

private lemma periodicContourCrIntegral_dyck_two_scale {r s y : ℝ} (hr0 : 0 < r) (hs0 : 0 < s)
    (hsr : s < r) :
    let F : ℂ → ℂ := fun z => dyckWalk.bridgeExceedingGF 1 z / z ^ 5
    let Flit : ℂ → ℂ := fun z => dyckWalk.bridgeExceedingGF 1 (2 * z) / z ^ 5
    periodicContourCrIntegral 2 Flit r s y =
      16 * periodicContourCrIntegral 2 F (2 * r) (2 * s) (2 * y) := by
  intro F Flit
  have hFlit : ∀ z : ℂ, Flit z = 32 * F (2 * z) := fun z => by
    simp only [Flit, F, mul_pow]; ring
  have hsqrt : 2 * Real.sqrt (r ^ 2 - s ^ 2) = Real.sqrt ((2 * r) ^ 2 - (2 * s) ^ 2) := by
    have hnn : 0 ≤ r ^ 2 - s ^ 2 := by nlinarith
    rw [show (2 * r) ^ 2 - (2 * s) ^ 2 = 2 ^ 2 * (r ^ 2 - s ^ 2) by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hscale_lin : ∀ (a b : ℝ) (g : ℝ → ℂ),
      (∫ t in a..b, (32 : ℂ) * g (2 * t)) = (16 : ℂ) * ∫ u in (2 * a)..(2 * b), g u := by
    intro a b g
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left g (c := (2 : ℝ)) (by norm_num)]
    simp only [Complex.real_smul]
    push_cast; ring
  have hscale_plus : ∀ ℓ : ℕ,
      periodicGammaPlusIntegral 2 ℓ Flit r s y =
        16 * periodicGammaPlusIntegral 2 ℓ F (2 * r) (2 * s) (2 * y) := by
    intro ℓ
    rw [periodicGammaPlusIntegral_def, periodicGammaPlusIntegral_def, gammaPlusIntegral_def,
      gammaPlusIntegral_def]
    have hcongr :
        (∫ t in Real.sqrt (r ^ 2 - s ^ 2)..y,
          Flit (periodRoot 2 ℓ * ((t : ℂ) + (s : ℂ) * Complex.I)) * periodRoot 2 ℓ) =
        ∫ t in Real.sqrt (r ^ 2 - s ^ 2)..y,
          (32 : ℂ) * (F (periodRoot 2 ℓ * (((2 * t : ℝ) : ℂ) + ((2 * s : ℝ) : ℂ) * Complex.I)) *
            periodRoot 2 ℓ) := by
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [hFlit]
      have hz : 2 * (periodRoot 2 ℓ * ((t : ℂ) + (s : ℂ) * Complex.I)) =
          periodRoot 2 ℓ * (((2 * t : ℝ) : ℂ) + ((2 * s : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      rw [hz]; ring
    rw [hcongr, hscale_lin _ _ (fun u : ℝ =>
      F (periodRoot 2 ℓ * ((u : ℂ) + ((2 * s : ℝ) : ℂ) * Complex.I)) * periodRoot 2 ℓ), hsqrt]
  have hscale_perp : ∀ ℓ : ℕ,
      periodicGammaPerpIntegral 2 ℓ Flit s y =
        16 * periodicGammaPerpIntegral 2 ℓ F (2 * s) (2 * y) := by
    intro ℓ
    rw [periodicGammaPerpIntegral_def, periodicGammaPerpIntegral_def, gammaPerpIntegral_def,
      gammaPerpIntegral_def]
    have hcongr :
        (∫ t in s..(-s),
          Flit (periodRoot 2 ℓ * ((y : ℂ) + (t : ℂ) * Complex.I)) * periodRoot 2 ℓ * Complex.I) =
        ∫ t in s..(-s),
          (32 : ℂ) * (F (periodRoot 2 ℓ * (((2 * y : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I)) *
            periodRoot 2 ℓ * Complex.I) := by
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [hFlit]
      have hz : 2 * (periodRoot 2 ℓ * ((y : ℂ) + (t : ℂ) * Complex.I)) =
          periodRoot 2 ℓ * (((2 * y : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      rw [hz]; ring
    rw [hcongr, hscale_lin _ _ (fun u : ℝ =>
      F (periodRoot 2 ℓ * (((2 * y : ℝ) : ℂ) + (u : ℂ) * Complex.I)) * periodRoot 2 ℓ * Complex.I),
      mul_neg]
  have hscale_minus : ∀ ℓ : ℕ,
      periodicGammaMinusIntegral 2 ℓ Flit r s y =
        16 * periodicGammaMinusIntegral 2 ℓ F (2 * r) (2 * s) (2 * y) := by
    intro ℓ
    rw [periodicGammaMinusIntegral_def, periodicGammaMinusIntegral_def, gammaMinusIntegral_def,
      gammaMinusIntegral_def]
    have hcongr :
        (∫ t in y..Real.sqrt (r ^ 2 - s ^ 2),
          Flit (periodRoot 2 ℓ * ((t : ℂ) - (s : ℂ) * Complex.I)) * periodRoot 2 ℓ) =
        ∫ t in y..Real.sqrt (r ^ 2 - s ^ 2),
          (32 : ℂ) * (F (periodRoot 2 ℓ * (((2 * t : ℝ) : ℂ) - ((2 * s : ℝ) : ℂ) * Complex.I)) *
            periodRoot 2 ℓ) := by
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [hFlit]
      have hz : 2 * (periodRoot 2 ℓ * ((t : ℂ) - (s : ℂ) * Complex.I)) =
          periodRoot 2 ℓ * (((2 * t : ℝ) : ℂ) - ((2 * s : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      rw [hz]; ring
    rw [hcongr, hscale_lin _ _ (fun u : ℝ =>
      F (periodRoot 2 ℓ * ((u : ℂ) - ((2 * s : ℝ) : ℂ) * Complex.I)) * periodRoot 2 ℓ), hsqrt]
  have hscale_arc : ∀ ℓ : ℕ,
      periodicArcIntegral 2 ℓ Flit r s = 16 * periodicArcIntegral 2 ℓ F (2 * r) (2 * s) := by
    intro ℓ
    rw [periodicArcIntegral_def, periodicArcIntegral_def, ← intervalIntegral.integral_const_mul]
    have hdiv : 2 * s / (2 * r) = s / r := by field_simp [ne_of_gt hr0]
    rw [hdiv]
    refine intervalIntegral.integral_congr fun ν _ => ?_
    rw [hFlit]
    have hz : 2 * ((r : ℂ) * Complex.exp (Complex.I * (ν : ℂ))) =
        ((2 * r : ℝ) : ℂ) * Complex.exp (Complex.I * (ν : ℂ)) := by push_cast; ring
    rw [hz]; push_cast; ring
  rw [periodicContourCrIntegral_def, periodicContourCrIntegral_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [hscale_plus ℓ, hscale_perp ℓ, hscale_minus ℓ, hscale_arc ℓ]
  ring

/-- Standard-axiom refutation of Lemma 6(iii) (`lem:gammaper` part (iii), `rhbridge.tex:2216–2220`):
on the periodic reduced Dyck walk at strictly positive height `h = 1 > 0` (`p = 2`, `n = 2`,
`pn = 4`, `y = 1/8` so `2 y = 1/4 < 1/2 = ρ`, `s(r) = r^7 = o(r^6)`), BOTH:
1. the typo-repaired form (`B_1(z) / z^5` summed over `0 ≤ ℓ < 2`) has difference converging to
   `-1 ≠ 0` (hence NOT `o(r^2)`), and
2. the literal form (`B_1(2z) / z^5` on the LHS and empty sum `0 < ℓ < p - 1` on the RHS) has
   difference converging to `-16 ≠ 0` (hence NOT `o(r^2)`). -/
theorem lemma_gammaper_part_iii_false :
    let F : ℂ → ℂ := fun z => dyckWalk.bridgeExceedingGF 1 z / z ^ 5
    let Flit : ℂ → ℂ := fun z => dyckWalk.bridgeExceedingGF 1 (2 * z) / z ^ 5
    (dyckWalk.SatisfiesAssumption1 ∧ dyckWalk.fundamentalPeriod = 2 ∧ dyckWalk.IsReduced) ∧
    (0 < (1 : ℝ)) ∧
    (0 < (1 / 8 : ℝ) ∧ 2 * (1 / 8 : ℝ) < dyckWalk.domSingularity) ∧
    Tendsto (fun r : ℝ => r ^ 7 / r ^ 6) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
    Tendsto
      (fun r : ℝ =>
        (1 / (2 * Real.pi * Complex.I)) *
          (periodicContourCrIntegral 2 F r (r ^ 7) (1 / 8) -
            ∑ ℓ ∈ Finset.range 2,
              (periodicGammaPlusIntegral 2 ℓ F r (r ^ 7) (1 / 8) +
                periodicGammaMinusIntegral 2 ℓ F r (r ^ 7) (1 / 8))))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-1)) ∧
    ¬ Tendsto
      (fun r : ℝ =>
        ‖(1 / (2 * Real.pi * Complex.I)) *
          (periodicContourCrIntegral 2 F r (r ^ 7) (1 / 8) -
            ∑ ℓ ∈ Finset.range 2,
              (periodicGammaPlusIntegral 2 ℓ F r (r ^ 7) (1 / 8) +
                periodicGammaMinusIntegral 2 ℓ F r (r ^ 7) (1 / 8)))‖ / r ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
    Tendsto
      (fun r : ℝ =>
        (1 / (2 * Real.pi * Complex.I)) * periodicContourCrIntegral 2 Flit r (r ^ 7) (1 / 8))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-16)) ∧
    ¬ Tendsto
      (fun r : ℝ =>
        ‖(1 / (2 * Real.pi * Complex.I)) * periodicContourCrIntegral 2 Flit r (r ^ 7) (1 / 8)‖ /
          r ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  intro F Flit
  have hy2_lt : 2 * (1 / 8 : ℝ) < dyckWalk.domSingularity := by
    rw [dyckWalk_domSingularity]; norm_num
  have hy_lt : (1 / 8 : ℝ) < dyckWalk.domSingularity := by linarith
  have hpiI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  -- Part 1: Typo-repaired form
  obtain ⟨C, hC0, s₀, hs₀, hperp⟩ :=
    lemma_gammaper_part_ii dyckWalk 1 2 (by norm_num : (0 : ℝ) < 1 / 8) hy_lt
  rw [dyckWalk_standing_hypotheses.2.1] at hperp
  have hperp_lim : Tendsto
      (fun r : ℝ => ∑ ℓ ∈ Finset.range 2, periodicGammaPerpIntegral 2 ℓ F (r ^ 7) (1 / 8))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hpow7 : Tendsto (fun r : ℝ => r ^ 7) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa using ((continuous_pow 7).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    have hs1 : ∀ᶠ r in nhdsWithin 0 (Set.Ioi 0), r ^ 7 < s₀ :=
      hpow7.eventually (gt_mem_nhds hs₀)
    have hs2 : ∀ᶠ r in nhdsWithin 0 (Set.Ioi 0), C * r ^ 7 < ε :=
      (hpow7.const_mul C).eventually (by simpa using gt_mem_nhds hε)
    filter_upwards [self_mem_nhdsWithin, hs1, hs2] with r hr0 h1 h2
    rw [dist_zero_right]
    exact lt_of_le_of_lt (hperp (r ^ 7) (pow_pos hr0 7) (le_of_lt h1)) h2
  have harc_lim := lemma_gammaper_part_i_false.2.2.2.1
  have hlim_rep : Tendsto
      (fun r : ℝ =>
        (1 / (2 * Real.pi * Complex.I)) *
          (periodicContourCrIntegral 2 F r (r ^ 7) (1 / 8) -
            ∑ ℓ ∈ Finset.range 2,
              (periodicGammaPlusIntegral 2 ℓ F r (r ^ 7) (1 / 8) +
                periodicGammaMinusIntegral 2 ℓ F r (r ^ 7) (1 / 8))))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-1)) := by
    have hadd := (hperp_lim.add harc_lim).const_mul (1 / (2 * (Real.pi : ℂ) * Complex.I))
    have hval : (1 / (2 * (Real.pi : ℂ) * Complex.I)) * (0 + -2 * (Real.pi : ℂ) * Complex.I) =
        -1 := by field_simp [hpiI]; ring
    rw [hval] at hadd
    refine hadd.congr fun r => ?_
    rw [periodicContourCrIntegral_def, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun ℓ _ => by ring
  -- Part 2: Literal form via scaling and Dyck even symmetry
  have hF_even : ∀ z : ℂ, F (-z) * (-1) = F z := fun z => by
    simp only [F, dyck_bridgeExceedingGF_neg]
    have hpow : (-z) ^ 5 = -(z ^ 5) := by ring
    rw [hpow, div_neg]; ring
  have hrot_eq : ∀ r s y : ℝ,
      ∑ ℓ ∈ Finset.range 2,
        (periodicGammaPlusIntegral 2 ℓ F r s y + periodicGammaPerpIntegral 2 ℓ F s y +
          periodicGammaMinusIntegral 2 ℓ F r s y) =
      2 * (gammaPlusIntegral F r s y + gammaPerpIntegral F s y +
        gammaMinusIntegral F r s y) := by
    intro r s y
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    have h0p : periodicGammaPlusIntegral 2 0 F r s y = gammaPlusIntegral F r s y := by
      simp [periodicGammaPlusIntegral_def, gammaPlusIntegral_def]
    have h0q : periodicGammaPerpIntegral 2 0 F s y = gammaPerpIntegral F s y := by
      simp [periodicGammaPerpIntegral_def, gammaPerpIntegral_def]
    have h0m : periodicGammaMinusIntegral 2 0 F r s y = gammaMinusIntegral F r s y := by
      simp [periodicGammaMinusIntegral_def, gammaMinusIntegral_def]
    have h1p : periodicGammaPlusIntegral 2 1 F r s y = gammaPlusIntegral F r s y := by
      rw [periodicGammaPlusIntegral_def, gammaPlusIntegral_def, gammaPlusIntegral_def]
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [Nat.cast_one, periodRoot_two_one, neg_one_mul, hF_even]
    have h1q : periodicGammaPerpIntegral 2 1 F s y = gammaPerpIntegral F s y := by
      rw [periodicGammaPerpIntegral_def, gammaPerpIntegral_def, gammaPerpIntegral_def]
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [Nat.cast_one, periodRoot_two_one, neg_one_mul, hF_even]
    have h1m : periodicGammaMinusIntegral 2 1 F r s y = gammaMinusIntegral F r s y := by
      rw [periodicGammaMinusIntegral_def, gammaMinusIntegral_def, gammaMinusIntegral_def]
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [Nat.cast_one, periodRoot_two_one, neg_one_mul, hF_even]
    rw [h0p, h0q, h0m, h1p, h1q, h1m]; ring
  have hR_lt : (1 / 4 : ℝ) < dyckWalk.domSingularity := by
    rw [dyckWalk_domSingularity]; norm_num
  obtain ⟨M, hM0, hM⟩ := exists_bound_bridgeExceedingGF dyckWalk 1 hR_lt
  obtain ⟨Ma, hMa0, hMa⟩ :=
    norm_sum_periodicArcIntegral_sub_le dyckWalk 1 4 (p := 2) (by norm_num) hR_lt
  have hrect_lim : Tendsto
      (fun r : ℝ =>
        ∑ ℓ ∈ Finset.range 2,
          (periodicGammaPlusIntegral 2 ℓ F (2 * r) (2 * r ^ 7) (1 / 4) +
            periodicGammaPerpIntegral 2 ℓ F (2 * r ^ 7) (1 / 4) +
            periodicGammaMinusIntegral 2 ℓ F (2 * r) (2 * r ^ 7) (1 / 4)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have htop : Tendsto (fun r : ℝ => 8 * M * r ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have h0 : Tendsto (fun r : ℝ => (8 * M) * r ^ 2)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds ((8 * M) * (0 : ℝ) ^ 2)) :=
        (((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds).const_mul (8 * M)
      simpa using h0
    have hlt : ∀ᶠ r in nhdsWithin 0 (Set.Ioi 0), 8 * M * r ^ 2 < ε :=
      htop.eventually (gt_mem_nhds hε)
    have hsmall : ∀ᶠ r in nhdsWithin 0 (Set.Ioi 0), r < (1 / 8 : ℝ) :=
      eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds (by norm_num))
    filter_upwards [self_mem_nhdsWithin, hlt, hsmall] with r hr0 hrε hr18
    have hr_pos : 0 < r := hr0
    have hs_pos : 0 < 2 * r ^ 7 := by positivity
    have hsr : 2 * r ^ 7 ≤ (2 * r) / 2 := by
      have hr6 : r ^ 6 ≤ 1 / 2 := by
        calc r ^ 6 ≤ (1 / 8 : ℝ) ^ 6 := pow_le_pow_left₀ (le_of_lt hr_pos) (le_of_lt hr18) 6
          _ ≤ 1 / 2 := by norm_num
      nlinarith
    have hys : (1 / 4 : ℝ) ^ 2 + (2 * r ^ 7) ^ 2 < dyckWalk.domSingularity ^ 2 := by
      rw [dyckWalk_domSingularity]
      have : 2 * r ^ 7 < 1 / 4 := by nlinarith
      nlinarith
    have hid := horizontal_perp_eq_neg_left_edge dyckWalk 1 4 hs_pos (by linarith)
      (by linarith : 2 * r < 1 / 4) hys
    set x : ℝ := Real.sqrt ((2 * r) ^ 2 - (2 * r ^ 7) ^ 2)
    have hx_lb : r ≤ x := by
      have h1 : r ^ 2 ≤ (2 * r) ^ 2 - (2 * r ^ 7) ^ 2 := by nlinarith
      calc r = Real.sqrt (r ^ 2) := (Real.sqrt_sq (le_of_lt hr_pos)).symm
        _ ≤ Real.sqrt ((2 * r) ^ 2 - (2 * r ^ 7) ^ 2) := Real.sqrt_le_sqrt h1
    have hbound : ∀ t : ℝ, t ∈ Set.uIoc (-(2 * r ^ 7)) (2 * r ^ 7) →
        ‖F ((x : ℂ) + (t : ℂ) * Complex.I) * Complex.I‖ ≤ M / r ^ 5 := by
      intro t ht
      rw [Set.uIoc_of_le (by linarith : -(2 * r ^ 7) ≤ 2 * r ^ 7)] at ht
      have ht2 : t ^ 2 ≤ (2 * r ^ 7) ^ 2 := by nlinarith [ht.1, ht.2]
      have hz_sq : ‖(x : ℂ) + (t : ℂ) * Complex.I‖ ^ 2 = x ^ 2 + t ^ 2 := norm_add_mul_I_sq x t
      have hx_sq : x ^ 2 = (2 * r) ^ 2 - (2 * r ^ 7) ^ 2 := Real.sq_sqrt (by nlinarith)
      have hz_le : ‖(x : ℂ) + (t : ℂ) * Complex.I‖ ≤ 1 / 4 := by
        have hz_2r : ‖(x : ℂ) + (t : ℂ) * Complex.I‖ ≤ 2 * r := by
          nlinarith [norm_nonneg ((x : ℂ) + (t : ℂ) * Complex.I)]
        linarith
      have hz_ge : r ≤ ‖(x : ℂ) + (t : ℂ) * Complex.I‖ := by
        have hx_le : x ≤ ‖(x : ℂ) + (t : ℂ) * Complex.I‖ := by
          nlinarith [sq_nonneg t, norm_nonneg ((x : ℂ) + (t : ℂ) * Complex.I),
            Real.sqrt_nonneg ((2 * r) ^ 2 - (2 * r ^ 7) ^ 2)]
        exact le_trans hx_lb hx_le
      simp only [F, norm_mul, Complex.norm_I, mul_one, norm_div, norm_pow]
      exact div_le_div₀ hM0 (hM _ hz_le) (pow_pos hr_pos 5)
        (pow_le_pow_left₀ (le_of_lt hr_pos) hz_ge 5)
    have hint_le : ‖∫ t in (-(2 * r ^ 7))..(2 * r ^ 7),
        F ((x : ℂ) + (t : ℂ) * Complex.I) * Complex.I‖ ≤ 4 * M * r ^ 2 := by
      calc ‖∫ t in (-(2 * r ^ 7))..(2 * r ^ 7),
              F ((x : ℂ) + (t : ℂ) * Complex.I) * Complex.I‖
          ≤ (M / r ^ 5) * |2 * r ^ 7 - -(2 * r ^ 7)| :=
            intervalIntegral.norm_integral_le_of_norm_le_const hbound
        _ = 4 * M * r ^ 2 := by
            rw [show 2 * r ^ 7 - -(2 * r ^ 7) = 4 * r ^ 7 by ring,
              abs_of_pos (by positivity)]
            field_simp [ne_of_gt hr_pos]
    rw [dist_zero_right, hrot_eq, hid, norm_mul, norm_neg,
      show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
    linarith
  have harc2_lim : Tendsto
      (fun r : ℝ => ∑ ℓ ∈ Finset.range 2, periodicArcIntegral 2 ℓ F (2 * r) (2 * r ^ 7))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-2 * Real.pi * Complex.I)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have htop : Tendsto (fun r : ℝ => (Real.pi * Ma / 8) * r ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have h0 : Tendsto (fun r : ℝ => (Real.pi * Ma / 8) * r ^ 2)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds ((Real.pi * Ma / 8) * (0 : ℝ) ^ 2)) :=
        (((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds).const_mul
          (Real.pi * Ma / 8)
      simpa using h0
    have hlt : ∀ᶠ r in nhdsWithin 0 (Set.Ioi 0), (Real.pi * Ma / 8) * r ^ 2 < ε :=
      htop.eventually (gt_mem_nhds hε)
    have hsmall : ∀ᶠ r in nhdsWithin 0 (Set.Ioi 0), r < (1 / 8 : ℝ) :=
      eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds (by norm_num))
    filter_upwards [self_mem_nhdsWithin, hlt, hsmall] with r hr0 hrε hr18
    have hr_pos : 0 < r := hr0
    have hsr : 2 * r ^ 7 < 2 * r := by
      have hr1 : r < 1 := by linarith
      calc 2 * r ^ 7 = 2 * r * r ^ 6 := by ring
        _ < 2 * r * 1 := mul_lt_mul_of_pos_left
            (pow_lt_one₀ (le_of_lt hr_pos) hr1 (by norm_num)) (by positivity)
        _ = 2 * r := mul_one _
    have h1 := hMa (2 * r) (2 * r ^ 7) (by positivity) hsr (by linarith)
    rw [dyck_bridgeExceedingCount_one_four, Rat.cast_one, mul_one] at h1
    rw [dist_eq_norm]
    calc ‖(∑ ℓ ∈ Finset.range 2, periodicArcIntegral 2 ℓ F (2 * r) (2 * r ^ 7)) -
            (-2 * Real.pi * Complex.I)‖
        ≤ (2 : ℝ) * Real.pi * Ma * (2 * r ^ 7) / (2 * r) ^ 5 := by simpa using h1
      _ = (Real.pi * Ma / 8) * r ^ 2 := by field_simp [ne_of_gt hr_pos]; ring
      _ < ε := hrε
  have hlim_lit : Tendsto
      (fun r : ℝ =>
        (1 / (2 * Real.pi * Complex.I)) * periodicContourCrIntegral 2 Flit r (r ^ 7) (1 / 8))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-16)) := by
    have hadd := (hrect_lim.add harc2_lim).const_mul (16 / (2 * (Real.pi : ℂ) * Complex.I))
    have hval : (16 / (2 * (Real.pi : ℂ) * Complex.I)) * (0 + -2 * (Real.pi : ℂ) * Complex.I) =
        -16 := by field_simp [hpiI]; ring
    rw [hval] at hadd
    refine hadd.congr' ?_
    have hsmall : ∀ᶠ r in nhdsWithin 0 (Set.Ioi 0), r < (1 / 8 : ℝ) :=
      eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds (by norm_num))
    filter_upwards [self_mem_nhdsWithin, hsmall] with r hr0 hr18
    have hr_pos : 0 < r := hr0
    have hsr : r ^ 7 < r := by
      have hr1 : r < 1 := by linarith
      calc r ^ 7 = r * r ^ 6 := by ring
        _ < r * 1 := mul_lt_mul_of_pos_left (pow_lt_one₀ (le_of_lt hr_pos) hr1 (by norm_num)) hr_pos
        _ = r := mul_one r
    have hsc := periodicContourCrIntegral_dyck_two_scale hr_pos (pow_pos hr_pos 7) hsr (y := 1 / 8)
    rw [show 2 * (1 / 8 : ℝ) = 1 / 4 by norm_num] at hsc
    rw [hsc, periodicContourCrIntegral_def, ← Finset.sum_add_distrib]
    ring
  exact ⟨dyckWalk_standing_hypotheses, by norm_num, ⟨by norm_num, hy2_lt⟩,
    tendsto_r_pow_div_r_pow 7 6 (by norm_num),
    hlim_rep, not_tendsto_div_pow_zero (by norm_num) 2 hlim_rep,
    hlim_lit, not_tendsto_div_pow_zero (by norm_num) 2 hlim_lit⟩

/-- Standard-axiom refutation of Lemma 7 (`eq:collect`, `rhbridge.tex:2227–2234`):
on the periodic reduced Dyck walk at strictly positive height `h = 1 > 0` (`p = 2`, `n = 4`,
`y = 1/4 < 1/2 = ρ`, `s(r) = r^13 = o(r^12)`), for `F̄(z) = B̄_1(z)/z^4 = B_1(z)/z^5`, the
difference `(1/(2πi)) (∫_{\widehat{C}_r} F̄ - ∑_{ℓ<2} (∫_{γ_ℓ^+} F̄ + ∫_{γ_ℓ^-} F̄))` converges to
`-1 ≠ 0` as `r → 0^+`, refuting `= o(r^4)`. -/
theorem lemma_collect_false :
    let Fbar : ℂ → ℂ := fun z => dyckWalk.bridgeExceedingGFBar 1 z / z ^ 4
    (dyckWalk.SatisfiesAssumption1 ∧ dyckWalk.fundamentalPeriod = 2 ∧ dyckWalk.IsReduced) ∧
    (0 < (1 : ℝ)) ∧
    (0 < (1 / 4 : ℝ) ∧ (1 / 4 : ℝ) < dyckWalk.domSingularity) ∧
    Tendsto (fun r : ℝ => r ^ 13 / r ^ 12) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
    Tendsto
      (fun r : ℝ =>
        (1 / (2 * Real.pi * Complex.I)) *
          (periodicContourCrIntegral 2 Fbar r (r ^ 13) (1 / 4) -
            ∑ ℓ ∈ Finset.range 2,
              (periodicGammaPlusIntegral 2 ℓ Fbar r (r ^ 13) (1 / 4) +
                periodicGammaMinusIntegral 2 ℓ Fbar r (r ^ 13) (1 / 4))))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-1)) ∧
    ¬ Tendsto
      (fun r : ℝ =>
        ‖(1 / (2 * Real.pi * Complex.I)) *
          (periodicContourCrIntegral 2 Fbar r (r ^ 13) (1 / 4) -
            ∑ ℓ ∈ Finset.range 2,
              (periodicGammaPlusIntegral 2 ℓ Fbar r (r ^ 13) (1 / 4) +
                periodicGammaMinusIntegral 2 ℓ Fbar r (r ^ 13) (1 / 4)))‖ / r ^ 4)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  intro Fbar
  set F : ℂ → ℂ := fun z => dyckWalk.bridgeExceedingGF 1 z / z ^ 5
  have hy_lt : (1 / 4 : ℝ) < dyckWalk.domSingularity := by
    rw [dyckWalk_domSingularity]; norm_num
  have hFbar_eq : ∀ z : ℂ, z ≠ 0 → ‖z‖ < dyckWalk.domSingularity → Fbar z = F z := by
    intro z hz0 hzρ
    have hmul := dyckWalk.bridgeExceedingGF_eq_mul_bar (by norm_num : (0 : ℝ) ≤ 1)
      (by rwa [Metric.mem_ball, dist_zero_right])
    simp only [Fbar, F, hmul]
    field_simp [hz0]
  obtain ⟨C, hC0, s₀, hs₀, hperp⟩ :=
    lemma_gammaper_part_ii dyckWalk 1 2 (by norm_num : (0 : ℝ) < 1 / 4) hy_lt
  rw [dyckWalk_standing_hypotheses.2.1] at hperp
  obtain ⟨M, hM0, hM⟩ :=
    norm_sum_periodicArcIntegral_sub_le dyckWalk 1 4 (p := 2) (by norm_num) hy_lt
  have hperp_lim : Tendsto
      (fun r : ℝ => ∑ ℓ ∈ Finset.range 2, periodicGammaPerpIntegral 2 ℓ F (r ^ 13) (1 / 4))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hpow13 : Tendsto (fun r : ℝ => r ^ 13) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa using ((continuous_pow 13).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    have hs1 : ∀ᶠ r in nhdsWithin 0 (Set.Ioi 0), r ^ 13 < s₀ :=
      hpow13.eventually (gt_mem_nhds hs₀)
    have hs2 : ∀ᶠ r in nhdsWithin 0 (Set.Ioi 0), C * r ^ 13 < ε :=
      (hpow13.const_mul C).eventually (by simpa using gt_mem_nhds hε)
    filter_upwards [self_mem_nhdsWithin, hs1, hs2] with r hr0 h1 h2
    rw [dist_zero_right]
    exact lt_of_le_of_lt (hperp (r ^ 13) (pow_pos hr0 13) (le_of_lt h1)) h2
  have harc_lim : Tendsto
      (fun r : ℝ => ∑ ℓ ∈ Finset.range 2, periodicArcIntegral 2 ℓ F r (r ^ 13))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-2 * Real.pi * Complex.I)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have htop : Tendsto (fun r : ℝ => 2 * Real.pi * M * r ^ 8)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have h0 : Tendsto (fun r : ℝ => (2 * Real.pi * M) * r ^ 8)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds ((2 * Real.pi * M) * (0 : ℝ) ^ 8)) :=
        (((continuous_pow 8).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds).const_mul
          (2 * Real.pi * M)
      simpa using h0
    have hlt : ∀ᶠ r in nhdsWithin 0 (Set.Ioi 0), 2 * Real.pi * M * r ^ 8 < ε :=
      htop.eventually (gt_mem_nhds hε)
    have hsmall : ∀ᶠ r in nhdsWithin 0 (Set.Ioi 0), r < (1 / 4 : ℝ) :=
      eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds (by norm_num))
    filter_upwards [self_mem_nhdsWithin, hlt, hsmall] with r hr0 hrε hr14
    have hr_pos : 0 < r := hr0
    have hs_pos : 0 < r ^ 13 := pow_pos hr_pos 13
    have hsr : r ^ 13 < r := by
      have hr1 : r < 1 := by linarith
      calc r ^ 13 = r * r ^ 12 := by ring
        _ < r * 1 := mul_lt_mul_of_pos_left (pow_lt_one₀ (le_of_lt hr_pos) hr1 (by norm_num)) hr_pos
        _ = r := mul_one r
    have h1 := hM r (r ^ 13) hs_pos hsr (le_of_lt hr14)
    rw [dyck_bridgeExceedingCount_one_four, Rat.cast_one, mul_one] at h1
    rw [dist_eq_norm]
    calc ‖(∑ ℓ ∈ Finset.range 2, periodicArcIntegral 2 ℓ F r (r ^ 13)) -
            (-2 * Real.pi * Complex.I)‖
        ≤ (2 : ℝ) * Real.pi * M * r ^ 13 / r ^ 5 := by simpa using h1
      _ = 2 * Real.pi * M * r ^ 8 := by field_simp [ne_of_gt hr_pos]
      _ < ε := hrε
  have hpiI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hlim_F : Tendsto
      (fun r : ℝ =>
        (1 / (2 * Real.pi * Complex.I)) *
          ((∑ ℓ ∈ Finset.range 2, periodicGammaPerpIntegral 2 ℓ F (r ^ 13) (1 / 4)) +
            ∑ ℓ ∈ Finset.range 2, periodicArcIntegral 2 ℓ F r (r ^ 13)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-1)) := by
    have hadd := (hperp_lim.add harc_lim).const_mul (1 / (2 * (Real.pi : ℂ) * Complex.I))
    have hval : (1 / (2 * (Real.pi : ℂ) * Complex.I)) * (0 + -2 * (Real.pi : ℂ) * Complex.I) =
        -1 := by field_simp [hpiI]; ring
    rwa [hval] at hadd
  have hlim : Tendsto
      (fun r : ℝ =>
        (1 / (2 * Real.pi * Complex.I)) *
          (periodicContourCrIntegral 2 Fbar r (r ^ 13) (1 / 4) -
            ∑ ℓ ∈ Finset.range 2,
              (periodicGammaPlusIntegral 2 ℓ Fbar r (r ^ 13) (1 / 4) +
                periodicGammaMinusIntegral 2 ℓ Fbar r (r ^ 13) (1 / 4))))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-1)) := by
    refine hlim_F.congr' ?_
    have hsmall : ∀ᶠ r in nhdsWithin 0 (Set.Ioi 0), r < (1 / 4 : ℝ) :=
      eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds (by norm_num))
    filter_upwards [self_mem_nhdsWithin, hsmall] with r hr0 hr14
    have hr_pos : 0 < r := hr0
    have hdiff_alg :
        periodicContourCrIntegral 2 Fbar r (r ^ 13) (1 / 4) -
          ∑ ℓ ∈ Finset.range 2,
            (periodicGammaPlusIntegral 2 ℓ Fbar r (r ^ 13) (1 / 4) +
              periodicGammaMinusIntegral 2 ℓ Fbar r (r ^ 13) (1 / 4)) =
        (∑ ℓ ∈ Finset.range 2, periodicGammaPerpIntegral 2 ℓ Fbar (r ^ 13) (1 / 4)) +
          ∑ ℓ ∈ Finset.range 2, periodicArcIntegral 2 ℓ Fbar r (r ^ 13) := by
      rw [periodicContourCrIntegral_def, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ℓ _ => by ring
    rw [hdiff_alg]
    congr 1; congr 1
    · refine Finset.sum_congr rfl fun ℓ _ => ?_
      rw [periodicGammaPerpIntegral_def, periodicGammaPerpIntegral_def,
        gammaPerpIntegral_def, gammaPerpIntegral_def]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_ge (by linarith [pow_pos hr_pos 13] : -(r ^ 13) ≤ r ^ 13)] at ht
      have hrt : r ^ 13 < 1 / 4 := by
        have hr1 : r < 1 := by linarith
        calc r ^ 13 ≤ r := by
              calc r ^ 13 = r * r ^ 12 := by ring
                _ ≤ r * 1 := mul_le_mul_of_nonneg_left
                    (pow_le_one₀ (le_of_lt hr_pos) (le_of_lt hr1)) (le_of_lt hr_pos)
                _ = r := mul_one r
          _ < 1 / 4 := hr14
      have hz_sq : ‖((1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I‖ ^ 2 = (1 / 4 : ℝ) ^ 2 + t ^ 2 :=
        norm_add_mul_I_sq (1 / 4) t
      have hz_ne : periodRoot 2 ℓ * (((1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
        refine mul_ne_zero (periodRoot_ne_zero 2 ℓ) fun h0 => ?_
        have := congr_arg Complex.re h0; simp at this
      have hz_lt : ‖periodRoot 2 ℓ * (((1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ <
          dyckWalk.domSingularity := by
        rw [norm_mul, norm_periodRoot, one_mul, dyckWalk_domSingularity]
        have ht2 : t ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by nlinarith [ht.1, ht.2]
        nlinarith [norm_nonneg (((1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I)]
      rw [hFbar_eq _ hz_ne hz_lt]
    · refine Finset.sum_congr rfl fun ℓ _ => ?_
      rw [periodicArcIntegral_def, periodicArcIntegral_def]
      refine intervalIntegral.integral_congr fun ν _ => ?_
      have hz_ne : (r : ℂ) * Complex.exp (Complex.I * (ν : ℂ)) ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hr_pos)) (Complex.exp_ne_zero _)
      have hz_lt : ‖(r : ℂ) * Complex.exp (Complex.I * (ν : ℂ))‖ < dyckWalk.domSingularity := by
        rw [norm_ofReal_mul_exp_I r ν (le_of_lt hr_pos)]
        exact lt_trans hr14 hy_lt
      rw [hFbar_eq _ hz_ne hz_lt]
  exact ⟨dyckWalk_standing_hypotheses, by norm_num, ⟨by norm_num, hy_lt⟩,
    tendsto_r_pow_div_r_pow 13 12 (by norm_num), hlim,
    not_tendsto_div_pow_zero (by norm_num) 4 hlim⟩

end

end Papers.arxiv_2506_02982
