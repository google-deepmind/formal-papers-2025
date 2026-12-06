module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhashree Patra, Subarna Bhattacharjee,
   "Use of Lambert W function in the simulation of Weibull and non-Weibull distributions",
   arXiv:2503.19524 (v1), https://arxiv.org/abs/2503.19524. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_19524.ClosedFormWeibullBasic
public import Papers.arxiv_2503_19524.ClosedFormWeibullThreeParam
public import Papers.arxiv_2503_19524.IntractableWeibullThree
public import Papers.arxiv_2503_19524.IntractableWeibullExt
public import Papers.arxiv_2503_19524.NonWeibull

/-!
# Counterexamples for Source Discrepancies in arXiv:2503.19524v1

Explicit counterexamples on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers under
standard Lean axioms witnessing every source erratum documented in
`main.tex` (`arXiv:2503.19524v1`).

## Source correspondence and errata

* `GW(a, b)` (`main.tex:337`): `gw2_erratum_not_isCdf`.
* `FW(a, b)` (`main.tex:363`): `fwSourceQuantile`, `fw_erratum_plus_neg`,
  `fw_erratum_minus_branch_neg`.
* `XTG(a, b, c)` (`main.tex:393`): `xtgSourceQuantile`, `xtg_erratum_quantile`.
* `KW_3(a, b, c)` (`main.tex:397`): `kw3_erratum_not_isCdf`.
* `GW_3(a, b, c)` (`main.tex:404`): `gw3_erratum_support_bound`.
* `EW(a, b, c)` (`main.tex:413,417`): `ew_erratum_nonpos_c_not_isCdf`, `ewSourceQuantile`,
  `ew_erratum_quantile`.
* `EKumW(a, b, c, d, e)` (`main.tex:468`): `ekumwSourceQuantile`, `ekumw_erratum_quantile`.
* `WL(a, b, c)` (`main.tex:904`): `wl_erratum_bathtub_zero_c`.
* `IW(a, b, c)` (`main.tex:928`): `iw_erratum_boundary_not_isCdf`,
  `iw_erratum_zero_a_rc_extension`.
* `SMW(a, b, c, d)` (`main.tex:995,1008,1012,1016`): `smw_erratum_zero_a_not_isCdf`,
  `smw_erratum_proof_exponent`.
* `AW(a, b, c, d)` and `NK(a, b, c, d)` (`main.tex:1028-1029`):
  `aw_erratum_boundary_not_isCdf`, `aw_erratum_zero_d_rc_extension`, `nk_erratum_zero_c_not_isCdf`.
* `MLL`, `GM`, `MPL` (`main.tex:1171,1196,1236`): `nonweibull_errata_boundary_not_isCdf`.
* `MPIV(a, b, c, d, μ)` (`main.tex:1258,1260-1261,1278-1279`): `mpivSourceCdf`,
  `mpiv_erratum_source_support_not_isCdf`, `mpiv_erratum_boundary_not_isCdf`,
  `mpivSourceQuantile`, `mpiv_erratum_quantile`.
* `MLN(a, b, c, d, μ)` (`main.tex:1282`): `mlnSourcePhi`, `mlnSourceCdf`,
  `mlnSourcePhi_lt_half`, `mln_erratum_source_not_isCdf`, `mlnLiteralLogCdf`,
  `mln_erratum_literal_log_not_isCdf`, `mln_erratum_boundary_not_isCdf`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace Papers.arxiv_2503_19524

section Helpers

private lemma not_isCdf_of_le_lt_one {F : ℝ → ℝ} {c : ℝ} (hc : c < 1) (hle : ∀ t, F t ≤ c) :
    ¬ IsCdf F :=
  fun h ↦ absurd (le_of_tendsto h.tendsto_atTop (Eventually.of_forall hle)) hc.not_ge

private lemma not_isCdf_of_zero_lt_Ioi {F : ℝ → ℝ} {c : ℝ} (hF0 : F 0 = 0) (hc : 0 < c)
    (hle : ∀ t > 0, c ≤ F t) : ¬ IsCdf F := by
  intro h
  have h0 : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    simpa [hF0] using (h.continuousWithinAt_Ici 0).tendsto.mono_left
      (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  have hle' : c ≤ 0 := ge_of_tendsto h0 (eventually_nhdsWithin_of_forall fun t ht ↦ hle t ht)
  linarith

private lemma quantile_ne_of_cdf_ne {μ : Measure ℝ} {F : ℝ → ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (hF : cdf μ = F) {u q : ℝ} (hu : u ∈ Ioo 0 1) (hne : F q ≠ u) :
    μ.quantile u ≠ q := by
  have hcdf : F (μ.quantile u) = u := by
    simpa [hF] using Measure.cdf_quantile_of_noAtoms μ hu.1 hu.2
  exact fun hq ↦ hne (hq ▸ hcdf)

private lemma not_continuousAt_zero_of_Iio_Ioi {F : ℝ → ℝ} {c : ℝ} (hc : c ≠ 0)
    (hleft : ∀ t < 0, F t = 0) (hright : Tendsto F (𝓝[>] 0) (𝓝 c)) :
    ¬ ContinuousAt F 0 := by
  intro hcont
  have h0 : F 0 = 0 := tendsto_nhds_unique
    (tendsto_nhdsWithin_of_tendsto_nhds hcont.tendsto)
    ((tendsto_const_nhds (x := (0 : ℝ))).congr'
      (eventually_nhdsWithin_of_forall fun t ht ↦ (hleft t (mem_Iio.mp ht)).symm))
  have hc' : F 0 = c := tendsto_nhds_unique
    (tendsto_nhdsWithin_of_tendsto_nhds hcont.tendsto) hright
  exact hc (hc'.symm.trans h0)

end Helpers

/-! ### 1. Gompertz `GW(a, b)` -/

section GompertzErratum

/-- For `b = -1`, `gw2Cdf 1 (-1)` stays strictly below `1 - exp (-1)` and thus fails to be a
valid cumulative distribution function. -/
theorem gw2_erratum_not_isCdf : ¬ IsCdf (gw2Cdf 1 (-1)) := by
  refine not_isCdf_of_le_lt_one (c := 1 - Real.exp (-1)) (by linarith [Real.exp_pos (-1)])
    fun t ↦ ?_
  by_cases ht : t ≤ 0
  · rw [gw2Cdf_apply, ite_eq_left_iff.mpr fun h ↦ absurd ht h]
    have hlt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  · rw [gw2Cdf_apply, ite_eq_right_iff.mpr fun h ↦ absurd h ht]
    have hlt : -1 < (1 / (-1 : ℝ)) * (1 - Real.exp ((-1) * t)) := by
      have hexp : 0 < Real.exp ((-1) * t) := Real.exp_pos _
      linarith
    linarith [Real.exp_lt_exp.mpr hlt]

end GompertzErratum

/-! ### 2. Flexible Weibull `FW(a, b)` -/

section FlexibleWeibullErratum

/-- Erroneous source inverse CDF formula for `FW(a, b)` with sign selector `s ∈ {-1, 1}`
(outer `-log` applied to the quadratic root). -/
@[nolint defsWithUnderscore]
noncomputable def fwSourceQuantile (a b u s : ℝ) : ℝ :=
  (-Real.log (-Real.log (1 - u) +
    s * √((Real.log (-Real.log (1 - u))) ^ 2 + 4 * a * b))) / (2 * a)

/-- Function-level unfolding of `fwSourceQuantile`. -/
theorem fwSourceQuantile_def (a b u : ℝ) :
    fwSourceQuantile a b u = fun s ↦ (-Real.log (-Real.log (1 - u) +
      s * √((Real.log (-Real.log (1 - u))) ^ 2 + 4 * a * b))) / (2 * a) := by rfl

/-- Pointwise evaluation of `fwSourceQuantile`. -/
@[simp] theorem fwSourceQuantile_apply (a b u s : ℝ) :
    fwSourceQuantile a b u s = (-Real.log (-Real.log (1 - u) +
      s * √((Real.log (-Real.log (1 - u))) ^ 2 + 4 * a * b))) / (2 * a) := by rfl

/-- At `a = b = 1`, `u = 1 / 2`, and `s = 1`, the source quantile formula yields a negative value,
fails to invert `fwCdf 1 1`, and disagrees with `(fwMeasure 1 1).quantile (1 / 2)`. -/
theorem fw_erratum_plus_neg :
    fwSourceQuantile 1 1 (1 / 2) 1 < 0 ∧
      fwCdf 1 1 (fwSourceQuantile 1 1 (1 / 2) 1) ≠ (1 / 2 : ℝ) ∧
      fwSourceQuantile 1 1 (1 / 2) 1 ≠ (fwMeasure 1 1).quantile (1 / 2) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have harg_eq : -Real.log (1 - (1 / 2 : ℝ)) = Real.log 2 := by
    rw [show (1 - (1 / 2 : ℝ)) = 2⁻¹ by norm_num, Real.log_inv, neg_neg]
  have hsqrt_ge : 2 ≤ √((Real.log (-Real.log (1 - (1 / 2 : ℝ)))) ^ 2 + 4 * 1 * 1) := by
    have h4 : (2 : ℝ) ^ 2 ≤ (Real.log (-Real.log (1 - (1 / 2 : ℝ)))) ^ 2 + 4 * 1 * 1 := by
      nlinarith [sq_nonneg (Real.log (-Real.log (1 - (1 / 2 : ℝ))))]
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] using Real.sqrt_le_sqrt h4
  have hgt1 : 1 < -Real.log (1 - (1 / 2 : ℝ)) +
      1 * √((Real.log (-Real.log (1 - (1 / 2 : ℝ)))) ^ 2 + 4 * 1 * 1) := by
    rw [harg_eq] at hsqrt_ge ⊢
    linarith
  have hq_neg : fwSourceQuantile 1 1 (1 / 2) 1 < 0 := by
    rw [fwSourceQuantile_apply]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (Real.log_pos hgt1)) (by norm_num)
  have hcdf_ne : fwCdf 1 1 (fwSourceQuantile 1 1 (1 / 2) 1) ≠ (1 / 2 : ℝ) := by
    rw [fwCdf_apply, ite_eq_left_iff.mpr fun h ↦ absurd hq_neg.le h]
    norm_num
  have hquant_pos : 0 < (fwMeasure 1 1).quantile (1 / 2) := by
    rw [quantile_fwMeasure zero_lt_one zero_lt_one ⟨by norm_num, by norm_num⟩, fwQuantile_apply]
    set y := Real.log (-Real.log (1 - (1 / 2 : ℝ)))
    have hsq_lt : |y| < √(y ^ 2 + 4 * 1 * 1) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg y) (by linarith)
    exact div_pos (by linarith [neg_abs_le y]) (by norm_num)
  exact ⟨hq_neg, hcdf_ne, ne_of_lt (hq_neg.trans hquant_pos)⟩

/-- At `a = b = 1` and `u = 1 / 2`, both the minus-branch argument inside the source's outer
logarithm and the minus-branch root of the repaired quadratic equation are strictly negative. -/
theorem fw_erratum_minus_branch_neg :
    (-Real.log (1 - (1 / 2 : ℝ)) -
        √((Real.log (-Real.log (1 - (1 / 2 : ℝ)))) ^ 2 + 4 * 1 * 1) < 0) ∧
      ((Real.log (-Real.log (1 - (1 / 2 : ℝ))) -
        √((Real.log (-Real.log (1 - (1 / 2 : ℝ)))) ^ 2 + 4 * 1 * 1)) / (2 * 1) < 0) := by
  have hlog2_lt : Real.log 2 < 2 := by
    have hexp2 : (2 : ℝ) < Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    exact (Real.log_lt_iff_lt_exp two_pos).mpr hexp2
  have harg_eq : -Real.log (1 - (1 / 2 : ℝ)) = Real.log 2 := by
    rw [show (1 - (1 / 2 : ℝ)) = 2⁻¹ by norm_num, Real.log_inv, neg_neg]
  have hsqrt_ge : 2 ≤ √((Real.log (-Real.log (1 - (1 / 2 : ℝ)))) ^ 2 + 4 * 1 * 1) := by
    have h4 : (2 : ℝ) ^ 2 ≤ (Real.log (-Real.log (1 - (1 / 2 : ℝ)))) ^ 2 + 4 * 1 * 1 := by
      nlinarith [sq_nonneg (Real.log (-Real.log (1 - (1 / 2 : ℝ))))]
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] using Real.sqrt_le_sqrt h4
  refine ⟨?_, ?_⟩
  · rw [harg_eq] at hsqrt_ge ⊢
    linarith
  · set y := Real.log (-Real.log (1 - (1 / 2 : ℝ)))
    have hlt : y < √(y ^ 2 + 4 * 1 * 1) := by
      have hsq : |y| < √(y ^ 2 + 4 * 1 * 1) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_lt_sqrt (sq_nonneg y) (by linarith)
      exact (le_abs_self y).trans_lt hsq
    exact div_neg_of_neg_of_pos (sub_neg.mpr hlt) (by norm_num)

end FlexibleWeibullErratum

/-! ### 3. Xie--Tang--Goh Modified Weibull Extension `XTG(a, b, c)` -/

section XieTangGohErratum

/-- Erroneous source inverse CDF formula for `XTG(a, b, c)` with leading factor `a` in place
of `b`. -/
@[nolint defsWithUnderscore]
noncomputable def xtgSourceQuantile (a b c u : ℝ) : ℝ :=
  a * (Real.log (1 - (1 / (a * b)) * Real.log (1 - u))) ^ (1 / c)

/-- Function-level unfolding of `xtgSourceQuantile`. -/
theorem xtgSourceQuantile_def (a b c : ℝ) :
    xtgSourceQuantile a b c =
      fun u ↦ a * (Real.log (1 - (1 / (a * b)) * Real.log (1 - u))) ^ (1 / c) := by rfl

/-- Pointwise evaluation of `xtgSourceQuantile`. -/
@[simp] theorem xtgSourceQuantile_apply (a b c u : ℝ) :
    xtgSourceQuantile a b c u =
      a * (Real.log (1 - (1 / (a * b)) * Real.log (1 - u))) ^ (1 / c) := by rfl

/-- At `a = 1`, `b = 2`, `c = 1`, and `u = 1 - exp (-2)`, `xtgSourceQuantile` returns `log 2`
whereas the true `xtgMeasure` quantile is `2 * log 2`. -/
theorem xtg_erratum_quantile :
    (xtgMeasure 1 2 1).quantile (1 - Real.exp (-2)) ≠
        xtgSourceQuantile 1 2 1 (1 - Real.exp (-2)) ∧
      xtgCdf 1 2 1 (xtgSourceQuantile 1 2 1 (1 - Real.exp (-2))) ≠ 1 - Real.exp (-2) := by
  let u : ℝ := 1 - Real.exp (-2)
  have hu : u ∈ Ioo 0 1 := ⟨sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num)),
    sub_lt_self 1 (Real.exp_pos (-2))⟩
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hsrc : xtgSourceQuantile 1 2 1 u = Real.log 2 := by
    rw [xtgSourceQuantile_apply]
    simp [u, Real.log_exp]; norm_num
  have hcdf_ne : xtgCdf 1 2 1 (xtgSourceQuantile 1 2 1 u) ≠ u := by
    rw [hsrc, xtgCdf_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hlog2_pos.not_ge]
    have hexp_lt : Real.exp (Real.log 2 / 2) < 2 := by
      calc Real.exp (Real.log 2 / 2) < Real.exp (Real.log 2) :=
            Real.exp_lt_exp.mpr (by linarith)
        _ = 2 := Real.exp_log two_pos
    have hgt : -2 < 1 * 2 * (1 - Real.exp ((Real.log 2 / 2) ^ (1 : ℝ))) := by
      rw [Real.rpow_one]; linarith
    have hexp_gt :
        Real.exp (-2) < Real.exp (1 * 2 * (1 - Real.exp ((Real.log 2 / 2) ^ (1 : ℝ)))) :=
      Real.exp_lt_exp.mpr hgt
    dsimp only [u]; linarith
  let _ := isProbabilityMeasure_xtgMeasure zero_lt_one two_pos zero_lt_one
  let _ := nullSingletonClass_xtgMeasure zero_lt_one two_pos zero_lt_one
  refine ⟨quantile_ne_of_cdf_ne (funext (cdf_xtgMeasure zero_lt_one two_pos zero_lt_one)) hu
    hcdf_ne, hcdf_ne⟩

end XieTangGohErratum

/-! ### 4. Exponentiated Inverse Weibull `KW_3(a, b, c)` -/

section ExponentiatedInverseWeibullErratum

/-- For `b = -1`, `kw3Cdf 1 (-1) 1` is strictly negative at `t = 1`, violating `IsCdf.nonneg`. -/
theorem kw3_erratum_not_isCdf : ¬ IsCdf (kw3Cdf 1 (-1) 1) := by
  intro h
  have h1 : kw3Cdf 1 (-1) 1 1 < 0 := by
    rw [kw3Cdf_apply, ite_eq_right_iff.mpr (by norm_num)]
    have hexp_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hsub_pos : 0 < 1 - Real.exp (-1) := sub_pos.mpr hexp_lt
    have hsub_lt : 1 - Real.exp (-1) < 1 := by linarith [Real.exp_pos (-1)]
    have hinv_gt : 1 < (1 - Real.exp (-1))⁻¹ := (one_lt_inv₀ hsub_pos).mpr hsub_lt
    simp [Real.rpow_neg_one]
    linarith
  linarith [h.nonneg 1]

end ExponentiatedInverseWeibullErratum

/-! ### 5. Generalized Weibull `GW_3(a, b, c)` -/

section GeneralizedWeibullErratum

/-- At `a = 2, b = 1, c = 1`, the source upper bound `(a * c) ^ (1 / b) = 2` exceeds the true
upper support endpoint `(a * c) ^ (-(1 / b)) = 1 / 2`: at `t = 1` the survival expression is
negative, while at `t = 1 / 2` the distribution already attains mass `1`. -/
theorem gw3_erratum_support_bound :
    (2 * 1 : ℝ) ^ (-(1 / (1 : ℝ))) < (2 * 1 : ℝ) ^ (1 / (1 : ℝ)) ∧
      1 - 2 * 1 * (1 : ℝ) ^ (1 : ℝ) < 0 ∧
      gw3Cdf 2 1 1 (1 / 2) = 1 ∧
      gw3Measure 2 1 1 (Ioi (1 / 2)) = 0 := by
  have hcdf : gw3Cdf 2 1 1 (1 / 2) = 1 := by
    rw [gw3Cdf_apply, ite_eq_right_iff.mpr (by norm_num), ite_eq_right_iff.mpr]
    norm_num
  have hmeas : gw3Measure 2 1 1 (Ioi (1 / 2)) = 0 := by
    let _ := isProbabilityMeasure_gw3Measure two_pos zero_lt_one zero_lt_one
    have hreal : (gw3Measure 2 1 1).real (Ioi (1 / 2)) = 0 := by
      rw [Measure.measureReal_Ioi_eq_one_sub_cdf, cdf_gw3Measure two_pos zero_lt_one zero_lt_one,
        hcdf, sub_self]
    exact (measureReal_eq_zero_iff (μ := gw3Measure 2 1 1)).mp hreal
  refine ⟨?_, by norm_num, hcdf, hmeas⟩
  norm_num [Real.rpow_neg_one]

end GeneralizedWeibullErratum

/-! ### 6. Extended Weibull `EW(a, b, c)` -/

section ExtendedWeibullErratum

/-- Omitting `0 < c` breaks `IsCdf`: at `c = 0`, `ewCdf 1 1 0` stays constant at `1 - exp (-1)`
for `t > 0`; at `c = -1`, `ewCdf 1 1 (-1)` is strictly decreasing on `(0, ∞)`. -/
theorem ew_erratum_nonpos_c_not_isCdf : ¬ IsCdf (ewCdf 1 1 0) ∧ ¬ IsCdf (ewCdf 1 1 (-1)) := by
  refine ⟨?_, ?_⟩
  · refine not_isCdf_of_le_lt_one (c := 1 - Real.exp (-1)) (by linarith [Real.exp_pos (-1)])
      fun t ↦ ?_
    by_cases ht : t ≤ 0
    · rw [ewCdf_apply, ite_eq_left_iff.mpr fun h ↦ absurd ht h]
      linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
    · rw [ewCdf_apply, ite_eq_right_iff.mpr fun h ↦ absurd h ht]
      simp [Real.rpow_zero]
  · intro h
    have hmono := h.monotone (by norm_num : (1 / 2 : ℝ) ≤ 1)
    rw [ewCdf_apply, ite_eq_right_iff.mpr (by norm_num),
      ewCdf_apply, ite_eq_right_iff.mpr (by norm_num)] at hmono
    norm_num [Real.rpow_neg_one] at hmono
    have hexp : Real.exp (-2) < Real.exp (-1) := Real.exp_lt_exp.mpr (by norm_num)
    linarith

/-- Erroneous source inverse CDF formula for `EW(a, b, c)` printing
`((2 * a - 1) + u * (1 - a)) / u` instead of `(1 - u * (1 - a)) / (1 - u)`. -/
@[nolint defsWithUnderscore]
noncomputable def ewSourceQuantile (a b c u : ℝ) : ℝ :=
  (1 / b) * (Real.log (((2 * a - 1) + u * (1 - a)) / u)) ^ (1 / c)

/-- Function-level unfolding of `ewSourceQuantile`. -/
theorem ewSourceQuantile_def (a b c : ℝ) :
    ewSourceQuantile a b c =
      fun u ↦ (1 / b) * (Real.log (((2 * a - 1) + u * (1 - a)) / u)) ^ (1 / c) := by rfl

/-- Pointwise evaluation of `ewSourceQuantile`. -/
@[simp] theorem ewSourceQuantile_apply (a b c u : ℝ) :
    ewSourceQuantile a b c u =
      (1 / b) * (Real.log (((2 * a - 1) + u * (1 - a)) / u)) ^ (1 / c) := by rfl

/-- At `a = 2, b = 1, c = 1, u = 1 / 2`, `ewSourceQuantile` returns `log 5`, giving
`ewCdf 2 1 1 (log 5) = 2 / 3 ≠ 1 / 2`. -/
theorem ew_erratum_quantile :
    (ewMeasure 2 1 1).quantile (1 / 2) ≠ ewSourceQuantile 2 1 1 (1 / 2) ∧
      ewCdf 2 1 1 (ewSourceQuantile 2 1 1 (1 / 2)) ≠ (1 / 2 : ℝ) := by
  have hu : (1 / 2 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hsrc : ewSourceQuantile 2 1 1 (1 / 2) = Real.log 5 := by
    rw [ewSourceQuantile_apply]
    norm_num
  have hcdf_ne : ewCdf 2 1 1 (ewSourceQuantile 2 1 1 (1 / 2)) ≠ (1 / 2 : ℝ) := by
    rw [hsrc, ewCdf_apply, ite_eq_right_iff.mpr fun h ↦
      absurd h (Real.log_pos (by norm_num : (1 : ℝ) < 5)).not_ge]
    simp only [one_mul, Real.rpow_one, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 5)]
    norm_num
  let _ := isProbabilityMeasure_ewMeasure two_pos zero_lt_one zero_lt_one
  let _ := nullSingletonClass_ewMeasure two_pos zero_lt_one zero_lt_one
  refine ⟨quantile_ne_of_cdf_ne (funext (cdf_ewMeasure two_pos zero_lt_one zero_lt_one)) hu
    hcdf_ne, hcdf_ne⟩

end ExtendedWeibullErratum

/-! ### 7. Exponentiated Kumaraswamy Weibull `EKumW(a, b, c, d, e)` -/

section EkumwErratum

/-- Erroneous source inverse CDF formula for `EKumW(a, b, c, d, e)` printing `(1 - u) ^ (1 / c)`
instead of `u ^ (1 / c)`. -/
@[nolint defsWithUnderscore]
noncomputable def ekumwSourceQuantile (a b c d e u : ℝ) : ℝ :=
  (-Real.log (1 - (1 - (1 - (1 - u) ^ (1 / c)) ^ (1 / b)) ^ (1 / a)) / d) ^ (1 / e)

/-- Function-level unfolding of `ekumwSourceQuantile`. -/
theorem ekumwSourceQuantile_def (a b c d e : ℝ) :
    ekumwSourceQuantile a b c d e = fun u ↦
      (-Real.log (1 - (1 - (1 - (1 - u) ^ (1 / c)) ^ (1 / b)) ^ (1 / a)) / d) ^ (1 / e) := by
  rfl

/-- Pointwise evaluation of `ekumwSourceQuantile`. -/
@[simp] theorem ekumwSourceQuantile_apply (a b c d e u : ℝ) :
    ekumwSourceQuantile a b c d e u =
      (-Real.log (1 - (1 - (1 - (1 - u) ^ (1 / c)) ^ (1 / b)) ^ (1 / a)) / d) ^ (1 / e) := by
  rfl

/-- At `a = b = d = e = 1, c = 2, u = 3 / 4`, `ekumwSourceQuantile` gives `log 2`, yielding
`ekumwCdf 1 1 2 1 1 (log 2) = 1 / 4 ≠ 3 / 4`. -/
theorem ekumw_erratum_quantile :
    (ekumwMeasure 1 1 2 1 1).quantile (3 / 4) ≠ ekumwSourceQuantile 1 1 2 1 1 (3 / 4) ∧
      ekumwCdf 1 1 2 1 1 (ekumwSourceQuantile 1 1 2 1 1 (3 / 4)) ≠ (3 / 4 : ℝ) := by
  have hu : (3 / 4 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hquarter : (1 - (3 / 4 : ℝ)) ^ (1 / (2 : ℝ)) = 1 / 2 := by
    have hsq : (1 - (3 / 4 : ℝ)) = (1 / 2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [hsq, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hsrc : ekumwSourceQuantile 1 1 2 1 1 (3 / 4) = Real.log 2 := by
    rw [ekumwSourceQuantile_apply]
    simp only [div_one, Real.rpow_one, hquarter]
    rw [show 1 - (1 - (1 - (1 / 2 : ℝ))) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg]
  have hcdf_ne : ekumwCdf 1 1 2 1 1 (ekumwSourceQuantile 1 1 2 1 1 (3 / 4)) ≠ (3 / 4 : ℝ) := by
    rw [hsrc, ekumwCdf_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h (Real.log_pos one_lt_two).not_ge]
    simp only [Real.rpow_one, neg_mul, one_mul, Real.exp_neg, Real.exp_log two_pos]
    norm_num
  have hcdf_eq : cdf (ekumwMeasure 1 1 2 1 1) = ekumwCdf 1 1 2 1 1 := funext fun t ↦ by
    rw [cdf_ekumwMeasure zero_lt_one zero_lt_one two_pos zero_lt_one zero_lt_one, ekumwCdf_apply]
  let _ :=
    isProbabilityMeasure_ekumwMeasure zero_lt_one zero_lt_one two_pos zero_lt_one zero_lt_one
  let _ := nullSingletonClass_ekumwMeasure zero_lt_one zero_lt_one two_pos zero_lt_one zero_lt_one
  refine ⟨quantile_ne_of_cdf_ne hcdf_eq hu hcdf_ne, hcdf_ne⟩

end EkumwErratum

/-! ### 8. Lai--Xie--Murthy `WL(a, b, c)` Bathtub Boundary (`c = 0`) -/

section LaiXieMurthyErratum

/-- Omitting `0 < c` in `main.tex:904` breaks the bathtub claim for `0 < b < 1`: at `c = 0`,
`wlHazardRate 1 (1 / 2) 0` is strictly decreasing on `(0, ∞)` and attains no minimum on
`(0, ∞)` (`wlMeasure 1 (1 / 2) 0` is `IsDFR`). -/
theorem wl_erratum_bathtub_zero_c :
    StrictAntiOn (wlHazardRate 1 (1 / 2) 0) (Ioi 0) ∧
      ∀ t > 0, ∃ t' > 0, wlHazardRate 1 (1 / 2) 0 t' < wlHazardRate 1 (1 / 2) 0 t := by
  have hanti : StrictAntiOn (wlHazardRate 1 (1 / 2) 0) (Ioi 0) :=
    wlHazardRate_strictAntiOn_of_zero zero_lt_one (by norm_num) (by norm_num)
  refine ⟨hanti, fun t ht ↦
    ⟨t + 1, by linarith, hanti ht (mem_Ioi.mpr (by linarith)) (by linarith)⟩⟩

end LaiXieMurthyErratum

/-! ### 9. Inverse Modified Weibull `IW(a, b, c)` -/

section InverseModifiedWeibullErratum

/-- Boundary parameters `b = 0` (`iwCdf 1 0 1 ≤ exp (-1)`) and `a = 0` (`iwCdf 0 1 1` jumps from
`0` at `0` to `1` on `(0, ∞)` under the `F 0 = 0` cutoff, breaking right-continuity at `0`) fail
`IsCdf`. -/
theorem iw_erratum_boundary_not_isCdf : ¬ IsCdf (iwCdf 1 0 1) ∧ ¬ IsCdf (iwCdf 0 1 1) := by
  refine ⟨not_isCdf_of_le_lt_one (c := Real.exp (-1))
    (Real.exp_lt_one_iff.mpr (by norm_num)) fun t ↦ ?_, ?_⟩
  · by_cases ht : t ≤ 0
    · rw [iwCdf_eq, ite_eq_left_iff.mpr fun h ↦ absurd ht h]; exact (Real.exp_pos (-1)).le
    · rw [iwCdf_eq, ite_eq_right_iff.mpr fun h ↦ absurd h ht]
      simp only [Real.rpow_zero, neg_mul, one_mul]
      have hgt1 : 1 < Real.exp (1 / t) :=
        Real.one_lt_exp_iff.mpr (one_div_pos.mpr (not_le.mp ht))
      exact (Real.exp_lt_exp.mpr (by linarith)).le
  · refine not_isCdf_of_zero_lt_Ioi (by simp [iwCdf_eq]) zero_lt_one fun t ht ↦ ?_
    rw [iwCdf_eq, ite_eq_right_iff.mpr fun h ↦ absurd h ht.not_ge]
    simp

/-- Without the `F 0 = 0` cutoff, the genuine right-continuous extension
`t ↦ if t < 0 then 0 else 1` of `iwCdf 0 1 1` on `(0, ∞)` equals `cdf (Measure.dirac 0)` (which
satisfies `IsCdf` with a unit atom at `0`), and no function agreeing with `0` on `(-∞, 0)` and
`iwCdf 0 1 1` on `(0, ∞)` is continuous at `0` (violating Section 3's continuous nonnegative RV
assumption in `main.tex:326`). -/
theorem iw_erratum_zero_a_rc_extension :
    (cdf (Measure.dirac (0 : ℝ)) : ℝ → ℝ) = (fun t ↦ if t < 0 then 0 else 1) ∧
      IsCdf (fun t : ℝ ↦ if t < 0 then 0 else 1) ∧
      ∀ F : ℝ → ℝ, (∀ t < 0, F t = 0) → (∀ t > 0, F t = iwCdf 0 1 1 t) →
        ¬ ContinuousAt F 0 := by
  have hdirac : (cdf (Measure.dirac (0 : ℝ)) : ℝ → ℝ) = fun t ↦ if t < 0 then 0 else 1 := by
    ext t
    rw [ProbabilityTheory.cdf_eq_real, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic]
    split_ifs with ht
    · have hmem : (0 : ℝ) ∉ Iic t := fun h ↦ absurd (mem_Iic.mp h) ht.not_ge
      simp [Set.indicator_of_notMem hmem]
    · have hmem : (0 : ℝ) ∈ Iic t := mem_Iic.mpr (not_lt.mp ht)
      simp [Set.indicator_of_mem hmem]
  refine ⟨hdirac, hdirac ▸ isCdf_cdf (Measure.dirac 0), fun F hleft hright ↦ ?_⟩
  refine not_continuousAt_zero_of_Iio_Ioi one_ne_zero hleft ?_
  refine (tendsto_const_nhds (x := (1 : ℝ))).congr' (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
  rw [hright t ht, iwCdf_eq, ite_eq_right_iff.mpr fun h ↦ absurd h ht.not_ge]
  simp

end InverseModifiedWeibullErratum

/-! ### 9. Shifted Modified Weibull `SMW(a, b, c, d)` -/

section ShiftedModifiedWeibullErratum

/-- At `a = 0`, `smwCdf 0 1 1 0` vanishes identically, violating normalization. -/
theorem smw_erratum_zero_a_not_isCdf : ¬ IsCdf (smwCdf 0 1 1 0) :=
  not_isCdf_of_le_lt_one zero_lt_one fun t ↦ by
    rw [smwCdf_eq]; split_ifs <;> simp

/-- Witness that the intermediate proof steps misprint `(c / a) * (t - d)` for `(c / b) * (t - d)`
inside the exponential: raising `a * (t - d) * exp ((c / a) * (t - d))` to `b = 2` at
`a = c = 1, d = 0, t = 1` gives `exp 2 ≠ exp 1`. -/
theorem smw_erratum_proof_exponent :
    ((1 : ℝ) * (1 - 0) * Real.exp ((1 / 1) * (1 - 0))) ^ (2 : ℝ) ≠
      (1 * (1 - 0)) ^ (2 : ℝ) * Real.exp (1 * (1 - 0)) := by
  simp only [sub_zero, mul_one, div_one, Real.one_rpow, one_mul]
  rw [← Real.exp_mul]
  exact Real.exp_injective.ne (by norm_num)

end ShiftedModifiedWeibullErratum

/-! ### 10. Additive Weibull `AW(a, b, c, d)` and Nadarajah--Kotz `NK(a, b, c, d)` -/

section AdditiveAndNKErrata

/-- Boundary failures for `AW`: `a = c = 0` yields the constant `0` function, while `d = 0`
produces a jump at `0` under the `F 0 = 0` cutoff (`awCdf 1 1 1 0 t ≥ 1 - exp (-1)` for
`t > 0`, breaking right-continuity at `0`). -/
theorem aw_erratum_boundary_not_isCdf :
    ¬ IsCdf (awCdf 0 1 0 1) ∧ ¬ IsCdf (awCdf 1 1 1 0) := by
  refine ⟨not_isCdf_of_le_lt_one zero_lt_one fun t ↦ ?_, ?_⟩
  · rw [awCdf_eq]; split_ifs <;> simp
  · refine not_isCdf_of_zero_lt_Ioi (by simp [awCdf_eq])
      (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0))) fun t ht ↦ ?_
    rw [awCdf_eq, ite_eq_right_iff.mpr fun h ↦ absurd h ht.not_ge]
    simp only [Real.rpow_one, Real.rpow_zero, mul_one, neg_mul, one_mul]
    linarith [Real.exp_lt_exp.mpr (by linarith : -t - 1 < -1)]

/-- Without the `F 0 = 0` cutoff, the genuine right-continuous extension
`t ↦ if t < 0 then 0 else 1 - exp (-t - 1)` of `awCdf 1 1 1 0` on `(0, ∞)` satisfies `IsCdf` with
an atom of mass `1 - exp (-1)` at `0`, and no function agreeing with `0` on `(-∞, 0)` and
`awCdf 1 1 1 0` on `(0, ∞)` is continuous at `0` (violating Section 3's continuous nonnegative RV
assumption in `main.tex:326`). -/
theorem aw_erratum_zero_d_rc_extension :
    IsCdf (fun t : ℝ ↦ if t < 0 then 0 else 1 - Real.exp (-t - 1)) ∧
      ∀ F : ℝ → ℝ, (∀ t < 0, F t = 0) → (∀ t > 0, F t = awCdf 1 1 1 0 t) →
        ¬ ContinuousAt F 0 := by
  refine ⟨isCdf_iff.mpr ⟨?_, ?_, ?_, ?_⟩, fun F hleft hright ↦ ?_⟩
  · intro x y hxy
    dsimp only
    split_ifs with hx hy hy
    · exact le_rfl
    · have hexp : Real.exp (-y - 1) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [not_lt.mp hy])
      linarith
    · exfalso; linarith
    · exact sub_le_sub_left (Real.exp_le_exp.mpr (by linarith)) 1
  · intro x
    by_cases hx : x < 0
    · have hcont : ContinuousAt (fun t : ℝ ↦ if t < 0 then (0 : ℝ) else 1 - Real.exp (-t - 1)) x :=
        (continuousAt_const (y := (0 : ℝ))).congr
          (Filter.EventuallyEq.symm (eventually_nhds_iff.mpr
            ⟨Iio 0, fun t ht ↦ ite_eq_left_iff.mpr fun h ↦ absurd ht h, isOpen_Iio, hx⟩))
      exact hcont.continuousWithinAt
    · have hg : ContinuousAt (fun t : ℝ ↦ 1 - Real.exp (-t - 1)) x :=
        (continuous_const.sub (Real.continuous_exp.comp
          (continuous_neg.sub continuous_const))).continuousAt
      refine hg.continuousWithinAt.congr_of_eventuallyEq (eventually_nhdsWithin_of_forall fun t ht ↦
        ite_eq_right_iff.mpr fun h ↦ absurd ((not_lt.mp hx).trans ht) h.not_ge)
        (ite_eq_right_iff.mpr fun h ↦ absurd h hx)
  · refine (tendsto_const_nhds (x := (0 : ℝ))).congr' ?_
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with t ht
    exact (ite_eq_left_iff.mpr fun h ↦ absurd ht h).symm
  · have hlim : Tendsto (fun t : ℝ ↦ 1 - Real.exp (-t - 1)) atTop (𝓝 1) := by
      have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-t - 1)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          (tendsto_atBot_add_const_right atTop (-1) tendsto_neg_atTop_atBot)
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hexp
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (ite_eq_right_iff.mpr fun h ↦ absurd h ht.not_gt).symm
  · refine not_continuousAt_zero_of_Iio_Ioi
      (sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)).ne') hleft ?_
    have hcont : Tendsto (fun t : ℝ ↦ 1 - Real.exp (-t - 1)) (𝓝[>] 0) (𝓝 (1 - Real.exp (-1))) := by
      have h0 : ContinuousAt (fun t : ℝ ↦ 1 - Real.exp (-t - 1)) 0 :=
        (continuous_const.sub (Real.continuous_exp.comp
          (continuous_neg.sub continuous_const))).continuousAt
      simpa using tendsto_nhdsWithin_of_tendsto_nhds h0.tendsto
    refine hcont.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
    rw [hright t ht, awCdf_eq, ite_eq_right_iff.mpr fun h ↦ absurd h ht.not_ge]
    simp [Real.rpow_zero]

/-- At `c = 0`, `nkCdf 1 1 0 1` vanishes identically, violating normalization. -/
theorem nk_erratum_zero_c_not_isCdf : ¬ IsCdf (nkCdf 1 1 0 1) :=
  not_isCdf_of_le_lt_one zero_lt_one fun t ↦ by
    rw [nkCdf_eq]; split_ifs <;> simp

end AdditiveAndNKErrata

/-! ### 11. Non-Weibull Boundary Cases (`MLL`, `GM`, `MPL`) -/

section NonWeibullBoundaryErrata

/-- Boundary parameters (`a = 0` or `b = 0` for `MLL`, `a = b = 0` for `GM`, and
`d = 0` for `MPL`) fail `IsCdf`. -/
theorem nonweibull_errata_boundary_not_isCdf :
    ¬ IsCdf (mllCdf 0 1 1) ∧ ¬ IsCdf (mllCdf 1 0 0) ∧
      ¬ IsCdf (gmCdf 0 0 1) ∧ ¬ IsCdf (mplCdf 1 1 1 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact not_isCdf_of_le_lt_one zero_lt_one fun t ↦ by
      rw [mllCdf_apply]; split_ifs <;> simp
  · refine not_isCdf_of_le_lt_one (c := 1 / 2) (by norm_num) fun t ↦ ?_
    rw [mllCdf_apply]; split_ifs <;> norm_num [Real.rpow_zero]
  · exact not_isCdf_of_le_lt_one zero_lt_one fun t ↦ by
      rw [gmCdf_apply]; split_ifs <;> simp
  · exact not_isCdf_of_le_lt_one zero_lt_one fun t ↦ by
      rw [mplCdf_apply]; split_ifs <;> simp

end NonWeibullBoundaryErrata

/-! ### 12. Modified Pareto IV `MPIV(a, b, c, d, μ)` -/

section MpivErratum

/-- Source cumulative distribution function of `MPIV(a, b, c, d, μ)` using the source cutoff
`t ≥ 0` (`main.tex:1258`) instead of `t > μ`. -/
@[nolint defsWithUnderscore]
noncomputable def mpivSourceCdf (a b c d μ t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else 1 - (1 + (a * (t - μ)) ^ (1 / b) * Real.exp (c * (t - μ))) ^ (-d)

/-- Function-level unfolding of `mpivSourceCdf`. -/
theorem mpivSourceCdf_def (a b c d μ : ℝ) :
    mpivSourceCdf a b c d μ = fun t ↦ if t ≤ 0 then 0 else
      1 - (1 + (a * (t - μ)) ^ (1 / b) * Real.exp (c * (t - μ))) ^ (-d) := by rfl

/-- Pointwise evaluation of `mpivSourceCdf`. -/
@[simp] theorem mpivSourceCdf_apply (a b c d μ t : ℝ) :
    mpivSourceCdf a b c d μ t = if t ≤ 0 then 0 else
      1 - (1 + (a * (t - μ)) ^ (1 / b) * Real.exp (c * (t - μ))) ^ (-d) := by rfl

/-- The source cutoff `t ≥ 0` in `main.tex:1258` fails `IsCdf` at strictly positive
parameters when `μ > 0`: at `a = b = c = d = μ = 1`, `mpivSourceCdf` is strictly negative at
`t = 1 / 2`; at `a = c = d = μ = 1, b = 1 / 2`, `mpivSourceCdf` violates monotonicity on
`(0, 1]` (`mpivSourceCdf ... (1 / 2) > 0 = mpivSourceCdf ... 1`). -/
theorem mpiv_erratum_source_support_not_isCdf :
    mpivSourceCdf 1 1 1 1 1 (1 / 2) < 0 ∧
      ¬ IsCdf (mpivSourceCdf 1 1 1 1 1) ∧
      ¬ IsCdf (mpivSourceCdf 1 (1 / 2) 1 1 1) := by
  have hexp_pos : 0 < Real.exp (-(1 / 2 : ℝ)) := Real.exp_pos _
  have hexp_lt : Real.exp (-(1 / 2 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hneg : mpivSourceCdf 1 1 1 1 1 (1 / 2) < 0 := by
    rw [mpivSourceCdf_apply, ite_eq_right_iff.mpr (by norm_num)]
    have hbase : 0 < 1 + (1 * ((1 / 2 : ℝ) - 1)) ^ (1 / (1 : ℝ)) *
        Real.exp (1 * (1 / 2 - 1)) := by
      simp only [one_mul, div_one, Real.rpow_one]
      linarith
    have hbase_lt : 1 + (1 * ((1 / 2 : ℝ) - 1)) ^ (1 / (1 : ℝ)) *
        Real.exp (1 * (1 / 2 - 1)) < 1 := by
      simp only [one_mul, div_one, Real.rpow_one]
      linarith
    rw [Real.rpow_neg_one]
    have hinv : 1 < (1 + (1 * ((1 / 2 : ℝ) - 1)) ^ (1 / (1 : ℝ)) *
        Real.exp (1 * (1 / 2 - 1)))⁻¹ := (one_lt_inv₀ hbase).mpr hbase_lt
    linarith
  refine ⟨hneg, fun h ↦ absurd (h.nonneg (1 / 2)) hneg.not_ge, fun h ↦ ?_⟩
  have hmono := h.monotone (by norm_num : (1 / 2 : ℝ) ≤ 1)
  rw [mpivSourceCdf_apply, ite_eq_right_iff.mpr (by norm_num),
    mpivSourceCdf_apply, ite_eq_right_iff.mpr (by norm_num)] at hmono
  have hhalf_eq : (1 * ((1 / 2 : ℝ) - 1)) ^ (1 / (1 / 2 : ℝ)) = 1 / 4 := by
    rw [show (1 / (1 / 2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hone_eq : (1 * ((1 : ℝ) - 1)) ^ (1 / (1 / 2 : ℝ)) = 0 := by
    rw [sub_self, mul_zero, Real.zero_rpow (by norm_num)]
  rw [hhalf_eq, hone_eq, zero_mul, add_zero, Real.one_rpow, sub_self, Real.rpow_neg_one] at hmono
  have hbase_gt : 1 < 1 + (1 / 4 : ℝ) * Real.exp (1 * (1 / 2 - 1)) := by
    rw [show (1 : ℝ) * (1 / 2 - 1) = -(1 / 2 : ℝ) by norm_num]
    linarith
  have hinv_lt : (1 + (1 / 4 : ℝ) * Real.exp (1 * (1 / 2 - 1)))⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ hbase_gt
  linarith

/-- Boundary parameters `a = 0` and `d = 0` fail `IsCdf` for `mpivCdf` (both vanish
identically on `ℝ`, violating normalization `tendsto_atTop`). -/
theorem mpiv_erratum_boundary_not_isCdf :
    ¬ IsCdf (mpivCdf 0 1 1 1 0) ∧ ¬ IsCdf (mpivCdf 1 1 1 0 0) := by
  refine ⟨not_isCdf_of_le_lt_one zero_lt_one fun t ↦ ?_,
    not_isCdf_of_le_lt_one zero_lt_one fun t ↦ ?_⟩
  · rw [mpivCdf_apply]; split_ifs <;> simp
  · rw [mpivCdf_apply]; split_ifs <;> simp

/-- Erroneous source inverse CDF formula for `MPIV(a, b, c, d, μ)` omitting the `a` parameter
and scaling inside `Real.lambertW`. -/
@[nolint defsWithUnderscore]
noncomputable def mpivSourceQuantile (b c d μ u : ℝ) : ℝ :=
  (1 / (c * b)) * Real.lambertW (((1 - u) ^ (-1 / d) - 1) ^ b) + μ

/-- Function-level unfolding of `mpivSourceQuantile`. -/
theorem mpivSourceQuantile_def (b c d μ : ℝ) :
    mpivSourceQuantile b c d μ =
      fun u ↦ (1 / (c * b)) * Real.lambertW (((1 - u) ^ (-1 / d) - 1) ^ b) + μ := by rfl

/-- Pointwise evaluation of `mpivSourceQuantile`. -/
@[simp] theorem mpivSourceQuantile_apply (b c d μ u : ℝ) :
    mpivSourceQuantile b c d μ u =
      (1 / (c * b)) * Real.lambertW (((1 - u) ^ (-1 / d) - 1) ^ b) + μ := by rfl

/-- At `a = 2, b = c = d = 1, μ = 0, u = 1 / 2`, `mpivSourceQuantile` returns `lambertW 1`,
giving `mpivCdf 2 1 1 1 0 (lambertW 1) = 2 / 3 ≠ 1 / 2`. -/
theorem mpiv_erratum_quantile :
    (mpivMeasure 2 1 1 1 0).quantile (1 / 2) ≠ mpivSourceQuantile 1 1 1 0 (1 / 2) ∧
      mpivCdf 2 1 1 1 0 (mpivSourceQuantile 1 1 1 0 (1 / 2)) ≠ (1 / 2 : ℝ) := by
  have hu : (1 / 2 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hsrc : mpivSourceQuantile 1 1 1 0 (1 / 2) = Real.lambertW 1 := by
    rw [mpivSourceQuantile_apply]
    norm_num [Real.rpow_neg_one]
  have hw_pos : 0 < Real.lambertW 1 := Real.lambertW_pos zero_lt_one
  have hw_eq : Real.lambertW 1 * Real.exp (Real.lambertW 1) = 1 :=
    Real.lambertW_mul_exp (by linarith [Real.exp_pos (-1)])
  have hcdf_ne : mpivCdf 2 1 1 1 0 (mpivSourceQuantile 1 1 1 0 (1 / 2)) ≠ (1 / 2 : ℝ) := by
    rw [hsrc, mpivCdf_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hw_pos.not_ge]
    simp only [sub_zero, div_one, Real.rpow_one, one_mul]
    rw [mul_assoc, hw_eq]
    norm_num [Real.rpow_neg_one]
  let _ := isProbabilityMeasure_mpivMeasure two_pos zero_lt_one zero_le_one zero_lt_one 0
  let _ := nullSingletonClass_mpivMeasure two_pos zero_lt_one zero_le_one zero_lt_one 0
  refine ⟨quantile_ne_of_cdf_ne (cdf_mpivMeasure two_pos zero_lt_one zero_le_one zero_lt_one 0) hu
    hcdf_ne, hcdf_ne⟩

end MpivErratum

/-! ### 13. Modified Lognormal `MLN(a, b, c, d, μ)` -/

section MlnErratum

/-- Source definition of `Φ` as an integral starting at `0` rather than `-∞`. -/
@[nolint defsWithUnderscore]
noncomputable def mlnSourcePhi (x : ℝ) : ℝ :=
  (1 / √(2 * π)) * ∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2 / 2)

/-- Function-level unfolding of `mlnSourcePhi`. -/
theorem mlnSourcePhi_def :
    mlnSourcePhi = fun x ↦ (1 / √(2 * π)) * ∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2 / 2) := by rfl

/-- Pointwise evaluation of `mlnSourcePhi`. -/
@[simp] theorem mlnSourcePhi_apply (x : ℝ) :
    mlnSourcePhi x = (1 / √(2 * π)) * ∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2 / 2) := by rfl

/-- Source `MLN` cumulative distribution function formed from `mlnSourcePhi`. -/
@[nolint defsWithUnderscore]
noncomputable def mlnSourceCdf (a b c d μ t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else mlnSourcePhi ((Real.log ((a * t) ^ b * Real.exp (c * t)) - d) / μ)

/-- Function-level unfolding of `mlnSourceCdf`. -/
theorem mlnSourceCdf_def (a b c d μ : ℝ) :
    mlnSourceCdf a b c d μ = fun t ↦ if t ≤ 0 then 0 else
      mlnSourcePhi ((Real.log ((a * t) ^ b * Real.exp (c * t)) - d) / μ) := by rfl

/-- Pointwise evaluation of `mlnSourceCdf`. -/
@[simp] theorem mlnSourceCdf_apply (a b c d μ t : ℝ) :
    mlnSourceCdf a b c d μ t = if t ≤ 0 then 0 else
      mlnSourcePhi ((Real.log ((a * t) ^ b * Real.exp (c * t)) - d) / μ) := by rfl

/-- Because the source integral starts at `0`, `mlnSourcePhi x` is strictly bounded above by
`1 / 2` for every `x : ℝ`. -/
theorem mlnSourcePhi_lt_half (x : ℝ) : mlnSourcePhi x < 1 / 2 := by
  have hpdf : ∀ t : ℝ, (1 / √(2 * π)) * Real.exp (-t ^ 2 / 2) = gaussianPDFReal 0 1 t :=
    fun t ↦ by
    rw [gaussianPDFReal_def]
    simp [one_div]
  have hint : mlnSourcePhi x = (TauCeti.Real.erf (x / √2)) / 2 := by
    rw [mlnSourcePhi_apply, ← intervalIntegral.integral_const_mul]
    simp_rw [hpdf]
    rw [TauCeti.Probability.intervalIntegral_gaussianPDFReal 0 (v := 1) 0 x]
    simp [TauCeti.Real.erf_zero]
  rw [hint]
  linarith [TauCeti.Real.erf_lt_one (x / √2)]

/-- For all parameters `a, b, c, d, μ : ℝ`, `mlnSourceCdf a b c d μ` stays strictly below `1 / 2`
everywhere and hence is never a cumulative distribution function. -/
theorem mln_erratum_source_not_isCdf (a b c d μ : ℝ) : ¬ IsCdf (mlnSourceCdf a b c d μ) := by
  refine not_isCdf_of_le_lt_one (c := 1 / 2) (by norm_num) fun t ↦ ?_
  rw [mlnSourceCdf_apply]
  split_ifs
  · norm_num
  · exact (mlnSourcePhi_lt_half _).le

/-- Literal unparenthesized `MLN` CDF from `main.tex:1282` (`\ln (at)^b \exp(ct)` parsed as
`Real.log ((a * t) ^ b) * Real.exp (c * t)` instead of `Real.log ((a * t) ^ b * Real.exp (c * t))`),
paired with the genuine standard normal CDF `cdf (gaussianReal 0 1)`. -/
@[nolint defsWithUnderscore]
noncomputable def mlnLiteralLogCdf (a b c d μ t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else
    cdf (gaussianReal 0 1) ((Real.log ((a * t) ^ b) * Real.exp (c * t) - d) / μ)

/-- Function-level unfolding of `mlnLiteralLogCdf`. -/
theorem mlnLiteralLogCdf_def (a b c d μ : ℝ) :
    mlnLiteralLogCdf a b c d μ = fun t ↦ if t ≤ 0 then 0 else
      cdf (gaussianReal 0 1) ((Real.log ((a * t) ^ b) * Real.exp (c * t) - d) / μ) := by rfl

/-- Pointwise evaluation of `mlnLiteralLogCdf`. -/
@[simp] theorem mlnLiteralLogCdf_apply (a b c d μ t : ℝ) :
    mlnLiteralLogCdf a b c d μ t = if t ≤ 0 then 0 else
      cdf (gaussianReal 0 1) ((Real.log ((a * t) ^ b) * Real.exp (c * t) - d) / μ) := by rfl

/-- Even with the genuine standard normal CDF `cdf (gaussianReal 0 1)`, the unparenthesized
expression `\ln(at)^b \exp(ct)` in `main.tex:1282` (`Real.log ((a * t) ^ b) * Real.exp (c * t)`)
is non-monotone on `(0, ∞)` (at `a = b = 1, c = 10, d = 0, μ = 1`, the value at `t = 1 / 2` is
strictly smaller than at `t = 1 / 4`) and hence fails `IsCdf`. -/
theorem mln_erratum_literal_log_not_isCdf :
    mlnLiteralLogCdf 1 1 10 0 1 (1 / 2) < mlnLiteralLogCdf 1 1 10 0 1 (1 / 4) ∧
      ¬ IsCdf (mlnLiteralLogCdf 1 1 10 0 1) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_half : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [one_div, Real.log_inv]
  have hlog_quarter : Real.log (1 / 4 : ℝ) = -2 * Real.log 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow, hlog_half]
    ring
  have hexp5 : Real.exp (5 : ℝ) = Real.exp (5 / 2) * Real.exp (5 / 2) := by
    rw [← Real.exp_add]; norm_num
  have hexp_ge : (7 / 2 : ℝ) ≤ Real.exp (5 / 2) := by
    linarith [Real.add_one_le_exp (5 / 2 : ℝ)]
  have hexp_lt : 2 * Real.exp (5 / 2) < Real.exp (5 : ℝ) := by
    rw [hexp5]
    nlinarith [Real.exp_pos (5 / 2 : ℝ)]
  have harg_lt : Real.log (1 / 2 : ℝ) * Real.exp 5 < Real.log (1 / 4 : ℝ) * Real.exp (5 / 2) := by
    rw [hlog_half, hlog_quarter]
    nlinarith
  have hlt : mlnLiteralLogCdf 1 1 10 0 1 (1 / 2) < mlnLiteralLogCdf 1 1 10 0 1 (1 / 4) := by
    rw [mlnLiteralLogCdf_apply, ite_eq_right_iff.mpr (by norm_num),
      mlnLiteralLogCdf_apply, ite_eq_right_iff.mpr (by norm_num)]
    simp only [one_mul, Real.rpow_one, sub_zero, div_one]
    norm_num only
    exact (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero) harg_lt
  exact ⟨hlt, fun h ↦ absurd (h.monotone (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)) hlt.not_ge⟩

/-- Non-positive parameters `(b = 0, c = 0)` (`mlnCdf 1 0 0 0 1` stays constant at
`cdf (gaussianReal 0 1) 0 = 1 / 2` on `(0, ∞)`, failing normalization), `μ < 0`
(`mlnCdf 1 1 0 0 (-1)` strictly decreases on `(0, ∞)`), and `b < 0, c = 0` (`mlnCdf 1 (-1) 0 0 1`
strictly decreases on `(0, ∞)`) fail `IsCdf` (while `a = 0` and `μ = 0` are domain singularities
yielding `ln 0` and division by zero respectively). -/
theorem mln_erratum_boundary_not_isCdf :
    ¬ IsCdf (mlnCdf 1 0 0 0 1) ∧ ¬ IsCdf (mlnCdf 1 1 0 0 (-1)) ∧
      ¬ IsCdf (mlnCdf 1 (-1) 0 0 1) := by
  have hzero : cdf (gaussianReal 0 1) 0 = 1 / 2 := by
    rw [TauCeti.Probability.cdf_gaussianReal_zero_one]
    simp [TauCeti.Real.erf_zero]
  refine ⟨?_, ?_, ?_⟩
  · refine not_isCdf_of_le_lt_one (c := 1 / 2) (by norm_num) fun t ↦ ?_
    rw [mlnCdf_apply]; split_ifs
    · norm_num
    · simp [hzero]
  · intro h
    have hmono := h.monotone (by norm_num : (1 : ℝ) ≤ 2)
    rw [mlnCdf_apply, ite_eq_right_iff.mpr (by norm_num),
      mlnCdf_apply, ite_eq_right_iff.mpr (by norm_num)] at hmono
    simp only [one_mul, Real.rpow_one, zero_mul, Real.exp_zero, mul_one,
      Real.log_one, sub_zero, div_neg, div_one, neg_zero] at hmono
    have hlt := (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero)
      (neg_lt_zero.mpr (Real.log_pos one_lt_two))
    linarith
  · intro h
    have hmono := h.monotone (by norm_num : (1 : ℝ) ≤ 2)
    rw [mlnCdf_apply, ite_eq_right_iff.mpr (by norm_num),
      mlnCdf_apply, ite_eq_right_iff.mpr (by norm_num)] at hmono
    simp only [one_mul, zero_mul, Real.exp_zero, mul_one,
      Real.log_one, sub_zero, div_one, Real.rpow_neg_one, Real.log_inv, neg_zero] at hmono
    have hlt := (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero)
      (neg_lt_zero.mpr (Real.log_pos one_lt_two))
    linarith

end MlnErratum

end Papers.arxiv_2503_19524
