module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Junquera, "A non-local quenching
   system with coupled and uncoupled singular absorption terms", arXiv:2512.13291,
   https://arxiv.org/abs/2512.13291. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_13291.QuenchingRates

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Papers.arxiv_2512_13291.WellPosedness

/-!
# Simultaneous Quenching Rates: Power-Law Regimes (Section 5, Theorem 1.4(i), (iv))

This module proves the power-law cases (i) and (iv) of Theorem 1.4 (`lema.qrate.sim`) of
`arXiv:2512.13291v1` (see `Papers.arxiv_2512_13291.SimultaneousSubcriticalRates` for
`simultaneous_quenching_rate_case_v`, and `Papers.arxiv_2512_13291.SimultaneousLogRates` for
the logarithmic boundary regimes (ii) and (iii) and the combined `simultaneous_quenching_rate`
theorem):

* `Papers.arxiv_2512_13291.asympEquiv_spatialMin_rpow_of_rhs_bounds`: ODE integration lemma
  concluding $\min_{\overline{\Omega}} u(\cdot, t) \sim (T - t)^{1/\gamma}$ from two-sided bounds
  on $-\gamma m_u(t)^{\gamma - 1} \partial_t u(x_u(t), t)$ for $\gamma > 0$.
* `Papers.arxiv_2512_13291.simultaneous_quenching_rate_case_i`: Theorem 1.4(i)
  ($p - \beta > 1$ and $q - \alpha > 1$), with non-vacuity witness
  `simultaneous_quenching_rate_case_i_nonvacuous`.
* `Papers.arxiv_2512_13291.simultaneous_quenching_rate_case_iv`: Theorem 1.4(iv)
  ($p - \beta = 1 = q - \alpha$), with the repaired exponents
  $\frac{\lambda}{(1 + \alpha)\lambda + (1 + \beta)\mu}$ and
  $\frac{\mu}{(1 + \alpha)\lambda + (1 + \beta)\mu}$ and non-vacuity witness
  `simultaneous_quenching_rate_case_iv_nonvacuous`
  (see `Papers/arxiv_2512_13291/README.md` (`## Formalization Notes`)).

## Source correspondence

* `quenching_system_with_extra_terms_251021.tex`
  (`arXiv:2512.13291v1`): Section 1 (Theorem 1.4 / `lema.qrate.sim`, lines 229–273) and
  Section 5 (lines 857–992).

## Formalization Notes

In Theorem 1.4(iv) (lines 259–266 and line 975), the printed exponents
$\frac{\lambda}{\lambda + \mu}$ and $\frac{\mu}{\lambda + \mu}$ omit the uncoupled-exponent
factors $1 + \alpha$ and $1 + \beta$. `simultaneous_quenching_rate_case_iv` proves the sharp
rates with denominators $(1 + \alpha)\lambda + (1 + \beta)\mu$; see
`Papers/arxiv_2512_13291/README.md` (`## Formalization Notes`) and
`theorem1_4_case_iv_printed_exponent_false`.
-/

public section

noncomputable section

open Filter MeasureTheory Topology
open scoped ContDiff ENNReal NNReal Interval

namespace Papers.arxiv_2512_13291

/-! ### Common Helper Lemmas for Simultaneous Quenching Rates -/

section SimultaneousRateHelpers

lemma isPosParams_swap_sim {lam mu p q alpha beta : ℝ}
    (hp : IsPosParams lam mu p q alpha beta) : IsPosParams mu lam q p beta alpha :=
  (isPosParams_iff mu lam q p beta alpha).mpr
    ⟨hp.mu_pos, hp.lam_pos, hp.q_pos, hp.p_pos, hp.beta_pos, hp.alpha_pos⟩

lemma isClassicalSolution_swap_sim {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {hΩ_bdd : Bornology.IsBounded Ω} {J : EuclideanSpace ℝ (Fin N) → ℝ}
    {lam mu p q alpha beta : ℝ} {u₀ v₀ : C(closure Ω, ℝ)} {T : WithTop ℝ}
    {u v : ℝ → C(closure Ω, ℝ)}
    (hsol : IsClassicalSolution Ω hΩ_bdd J lam mu p q alpha beta u₀ v₀ T u v) :
    IsClassicalSolution Ω hΩ_bdd J mu lam q p beta alpha v₀ u₀ T v u := by
  let : CompactSpace (closure Ω) :=
    isCompact_iff_compactSpace.mp
      (Metric.isCompact_of_isClosed_isBounded isClosed_closure hΩ_bdd.closure)
  rw [isClassicalSolution_iff] at hsol ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hsol
  refine ⟨h1, (contDiff_snd.comp_contDiffOn h2).prodMk (contDiff_fst.comp_contDiffOn h2),
    h4, h3, fun s hs y ↦ ⟨(h5 s hs y).2, (h5 s hs y).1⟩,
    fun s hs y ↦ ⟨(h6 s hs y).2, (h6 s hs y).1⟩⟩

lemma quenches_swap_sim {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {T_fin : ℝ} {u v : ℝ → C(closure Ω, ℝ)} (hq : Quenches T_fin u v) :
    Quenches T_fin v u := by
  rw [quenches_iff] at hq ⊢
  refine ⟨hq.1, ?_, fun ε hε ↦ ?_⟩
  · filter_upwards [hq.2.1] with t ht
    rwa [min_comm]
  · refine (hq.2.2 ε hε).mono fun t ht ↦ ?_
    rwa [min_comm]

lemma abs_nonlocalDiff_le_of_bounds_sim {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsNonlocalKernel J)
    {u : C(closure Ω, ℝ)} {M : ℝ} (hM : 1 ≤ M)
    (hu : ∀ y : closure Ω, 0 ≤ u y ∧ u y ≤ M) (x : closure Ω) :
    |nonlocalDiff Ω J u x| ≤ M := by
  let : CompactSpace (closure Ω) := hΩ.compactSpace_closure
  rw [nonlocalDiff_def]
  have hint_nn : 0 ≤ ∫ y in Ω, J (x.1 - y) * extendZero u y := by
    refine setIntegral_nonneg hΩ.measurableSet fun y hy ↦ ?_
    rw [extendZero_of_mem _ (subset_closure hy)]
    exact mul_nonneg (hJ.nonneg _) (hu _).1
  have hint_le : ∫ y in Ω, J (x.1 - y) * extendZero u y ≤ M * ∫ y in Ω, J (x.1 - y) := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on ?_ ((hJ.integrable_sub_left x.1).integrableOn.const_mul M)
      hΩ.measurableSet fun y hy ↦ ?_
    · refine ((hJ.integrable_sub_left x.1).integrableOn.const_mul M).mono'
        ((hJ.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul ?_) ?_
      · have hcont_dom : ContinuousOn (fun y : EuclideanSpace ℝ (Fin N) ↦ extendZero u y) Ω := by
          rw [continuousOn_iff_continuous_domRestrict]
          have hsub : Ω.domRestrict (extendZero u) = fun y : Ω ↦ u ⟨y.1, subset_closure y.2⟩ := by
            ext y; exact extendZero_of_mem u (subset_closure y.2)
          rw [hsub]
          exact u.continuous.comp (continuous_subtype_val.subtype_mk fun y : Ω ↦ subset_closure y.2)
        exact hcont_dom.aestronglyMeasurable hΩ.measurableSet
      · refine (ae_restrict_iff' hΩ.measurableSet).mpr (Eventually.of_forall fun y hy ↦ ?_)
        rw [extendZero_of_mem _ (subset_closure hy), Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (hJ.nonneg _), abs_of_nonneg (hu _).1, mul_comm]
        exact mul_le_mul_of_nonneg_right (hu _).2 (hJ.nonneg _)
    · rw [extendZero_of_mem _ (subset_closure hy), mul_comm]
      exact mul_le_mul_of_nonneg_right (hu _).2 (hJ.nonneg _)
  have hcomp_nn : 0 ≤ complementIntegral Ω J x.1 := complementIntegral_nonneg Ω hJ.nonneg x.1
  have hsum : (∫ y in Ω, J (x.1 - y)) + complementIntegral Ω J x.1 = 1 :=
    integral_domain_add_complementIntegral hΩ.measurableSet hJ x.1
  have htot_le : (∫ y in Ω, J (x.1 - y) * extendZero u y) + complementIntegral Ω J x.1 ≤ M := by
    calc (∫ y in Ω, J (x.1 - y) * extendZero u y) + complementIntegral Ω J x.1
        ≤ M * (∫ y in Ω, J (x.1 - y)) + 1 * complementIntegral Ω J x.1 := by linarith
      _ ≤ M * (∫ y in Ω, J (x.1 - y)) + M * complementIntegral Ω J x.1 := by
          linarith [mul_le_mul_of_nonneg_right hM hcomp_nn]
      _ = M * ((∫ y in Ω, J (x.1 - y)) + complementIntegral Ω J x.1) := by ring
      _ = M := by rw [hsum, mul_one]
  rw [abs_le]
  exact ⟨by linarith [(hu x).2], by linarith [(hu x).1]⟩

lemma strictMonoOn_primitivePsi_sim (a : ℝ) : StrictMonoOn (primitivePsi a) (Set.Ioi 0) := by
  intro x hx y hy hxy
  rcases lt_trichotomy a 1 with ha | rfl | ha
  · have hpos : 0 < 1 - a := sub_pos.mpr ha
    rw [primitivePsi_of_ne_one ha.ne, primitivePsi_of_ne_one ha.ne]
    exact div_lt_div_of_pos_right (Real.rpow_lt_rpow hx.le hxy hpos) hpos
  · rw [primitivePsi_one_of_pos hx, primitivePsi_one_of_pos hy]
    exact Real.log_lt_log hx hxy
  · have hneg : 1 - a < 0 := sub_neg.mpr ha
    rw [primitivePsi_of_ne_one ha.ne', primitivePsi_of_ne_one ha.ne']
    simpa [div_eq_mul_inv] using
      mul_lt_mul_of_neg_right (Real.rpow_lt_rpow_of_neg hx hxy hneg) (inv_lt_zero.mpr hneg)

lemma exists_primitivePsi_lt_of_ge_one_sim {a : ℝ} (ha : 1 ≤ a) (B : ℝ) :
    ∃ η > 0, ∀ g ∈ Set.Ioo 0 η, primitivePsi a g < B := by
  rcases eq_or_lt_of_le ha with rfl | hgt
  · refine ⟨Real.exp B, Real.exp_pos B, fun g hg ↦ ?_⟩
    rw [primitivePsi_one_of_pos hg.1]
    calc Real.log g < Real.log (Real.exp B) := Real.log_lt_log hg.1 hg.2
      _ = B := Real.log_exp B
  · let r : ℝ := a - 1
    have hr : 0 < r := sub_pos.mpr hgt
    let C : ℝ := max (-B * r) 0 + 1
    have hC : 0 < C := by positivity
    refine ⟨C ^ (-1 / r), Real.rpow_pos_of_pos hC _, fun g hg ↦ ?_⟩
    rw [primitivePsi_of_ne_one hgt.ne']
    have hsub : 1 - a = -r := by dsimp [r]; ring
    rw [hsub]
    have hpow_gt : C < g ^ (-r) := by
      have h1 := Real.rpow_lt_rpow_of_neg hg.1 hg.2 (neg_lt_zero.mpr hr)
      rw [← Real.rpow_mul hC.le] at h1
      have hexp : -1 / r * -r = 1 := by field_simp [hr.ne']
      rwa [hexp, Real.rpow_one] at h1
    have hmul : -B * r < g ^ (-r) := ((le_max_left _ _).trans_lt (by linarith)).trans hpow_gt
    have hdiv : g ^ (-r) / (-r) < B := by
      calc g ^ (-r) / (-r) = g ^ (-r) * (-r)⁻¹ := div_eq_mul_inv _ _
        _ < (-B * r) * (-r)⁻¹ :=
            mul_lt_mul_of_neg_right hmul (inv_lt_zero.mpr (neg_lt_zero.mpr hr))
        _ = B := by field_simp [hr.ne']
    exact hdiv

lemma lipschitzOnWith_spatialMin_u_sim {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) {J : EuclideanSpace ℝ (Fin N) → ℝ}
    {lam mu p q alpha beta : ℝ}
    {u₀ v₀ : C(closure Ω, ℝ)} {T : WithTop ℝ} {u v : ℝ → C(closure Ω, ℝ)}
    (hsol : IsClassicalSolution Ω hΩ.isBounded J lam mu p q alpha beta u₀ v₀ T u v)
    {a b : ℝ} (hab : a ≤ b) (hIcc : Set.Icc a b ⊆ timeInterval T) :
    ∃ K : ℝ≥0, LipschitzOnWith K (fun t ↦ spatialMin (u t)) (Set.Icc a b) := by
  let : CompactSpace (closure Ω) := hΩ.compactSpace_closure
  obtain ⟨K, hK⟩ : ∃ K : ℝ≥0, LipschitzOnWith K u (Set.Icc a b) := by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · refine ⟨0, fun x hx y hy ↦ ?_⟩
      have hxy : x = y := le_antisymm (hx.2.trans hy.1) (hy.2.trans hx.1)
      simp [hxy]
    · have hcd_all : ContDiffOn ℝ ∞ (fun t ↦ (u t, v t)) (timeInterval T) :=
        ((isClassicalSolution_iff Ω hΩ.isBounded J lam mu p q alpha beta u₀ v₀ T u v).mp hsol).2.1
      have hcd_u : ContDiffOn ℝ ∞ u (Set.Icc a b) :=
        (contDiff_fst.comp_contDiffOn hcd_all).mono hIcc
      have hudiff : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc hlt
      have hcont_fd : ContinuousOn (fun t ↦ ‖fderivWithin ℝ u (Set.Icc a b) t‖₊) (Set.Icc a b) :=
        (hcd_u.fderivWithin hudiff
          (m := (⊤ : ℕ∞)) (WithTop.coe_le_coe.mpr le_top)).continuousOn.nnNorm
      obtain ⟨t_max, _, ht_max⟩ :=
        isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hab) hcont_fd
      refine ⟨‖fderivWithin ℝ u (Set.Icc a b) t_max‖₊,
        (convex_Icc a b).lipschitzOnWith_of_nnNorm_fderivWithin_le
          (hcd_u.differentiableOn (by simp)) (fun t ht ↦ ht_max ht)⟩
  refine ⟨K, fun s hs t ht ↦ ?_⟩
  rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg K)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.dist_eq]
  exact (abs_spatialMin_sub_le hΩ.nonempty hΩ.isBounded (u s) (u t)).trans
    ((dist_eq_norm (u s) (u t)).symm.trans_le (hK.dist_le_mul s hs t ht))

/-- From `key_primitive_estimate` with $q - \alpha \ge 1$, if $u(x_u(t), t) \to 0$ as
$t \nearrow T$, then $v(x_u(t), t) \to 0$ as $t \nearrow T$. -/
lemma tendsto_v_at_spatialMinPt_u_of_ge_one {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsNonlocalKernel J)
    {lam mu p q alpha beta : ℝ} (hp : IsPosParams lam mu p q alpha beta)
    {u₀ v₀ : C(closure Ω, ℝ)} {T_fin : ℝ} {u v : ℝ → C(closure Ω, ℝ)}
    (hsol : IsClassicalSolution Ω hΩ.isBounded J lam mu p q alpha beta u₀ v₀
      (T_fin : WithTop ℝ) u v)
    (hq : Quenches T_fin u v)
    (hp_ge : 1 ≤ p - beta) (hq_ge : 1 ≤ q - alpha) :
    let x_u : ℝ → closure Ω := fun t ↦ spatialMinPt hΩ.nonempty hΩ.isBounded (u t)
    Tendsto (fun t ↦ v t (x_u t)) (nhdsWithin T_fin (Set.Iio T_fin)) (nhds 0) := by
  dsimp only
  have hsim := ((quenching_dichotomy_ge_one hΩ hJ hp hsol hq
    (hq_ge.trans (le_max_right _ _))).2.2 ⟨hp_ge, hq_ge⟩).1
  have hqu := ((isSimultaneousQuenching_iff T_fin u v).mp hsim).1
  have hlim_u := tendsto_spatialMin_of_quenchesComponent hΩ hJ hp hsol hqu
  obtain ⟨D, _, hest⟩ := key_primitive_estimate hΩ hJ hp hsol
  have hIco : Set.Ico 0 T_fin ∈ nhdsWithin T_fin (Set.Iio T_fin) := Ico_mem_nhdsLT hq.pos_time
  refine Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ ?_
  let B : ℝ := (D + lam * |primitivePsi (p - beta) ε|) / mu
  obtain ⟨η, hη, hη_spec⟩ := exists_primitivePsi_lt_of_ge_one_sim hq_ge (-B)
  have hev_small : ∀ᶠ t in nhdsWithin T_fin (Set.Iio T_fin), spatialMin (u t) < η :=
    hlim_u.eventually (gt_mem_nhds hη)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhdsWithin_iff.mp (hev_small.and hIco)
  refine ⟨r, hr_pos, fun t ht_lt ht_dist ↦ ?_⟩
  obtain ⟨hu_lt, ht_ico⟩ := hr_sub ⟨ht_dist, ht_lt⟩
  set x₀ := spatialMinPt hΩ.nonempty hΩ.isBounded (u t)
  have ht' : t ∈ timeInterval (T_fin : WithTop ℝ) := by rwa [timeInterval_coe]
  have hu_pos : 0 < u t x₀ := hsol.u_pos ht' x₀
  have hv_pos : 0 < v t x₀ := hsol.v_pos ht' x₀
  have hu_eq : u t x₀ = spatialMin (u t) := spatialMinPt_spec hΩ.nonempty hΩ.isBounded (u t)
  have hpsi_u : primitivePsi (q - alpha) (u t x₀) < -B :=
    hη_spec (u t x₀) ⟨hu_pos, by rwa [hu_eq]⟩
  have he := (abs_le.mp (hest t ht' x₀)).1
  have hv_lt : v t x₀ < ε := by
    by_contra hge
    push Not at hge
    have hmono : primitivePsi (p - beta) ε ≤ primitivePsi (p - beta) (v t x₀) := by
      rcases eq_or_lt_of_le hge with heq | hlt
      · rw [heq]
      · exact (strictMonoOn_primitivePsi_sim (p - beta) hε hv_pos hlt).le
    have hmul_u : mu * primitivePsi (q - alpha) (u t x₀) < -mu * B := by
      have := mul_lt_mul_of_pos_left hpsi_u hp.mu_pos; linarith
    have hmul_v : lam * primitivePsi (p - beta) ε ≤ lam * primitivePsi (p - beta) (v t x₀) :=
      mul_le_mul_of_nonneg_left hmono hp.lam_pos.le
    have hmuB : mu * B = D + lam * |primitivePsi (p - beta) ε| :=
      mul_div_cancel₀ _ hp.mu_pos.ne'
    have h3 := neg_abs_le (primitivePsi (p - beta) ε)
    have h4 : 0 ≤ lam * (primitivePsi (p - beta) ε + |primitivePsi (p - beta) ε|) :=
      mul_nonneg hp.lam_pos.le (by linarith)
    linarith
  simpa [Real.dist_eq, abs_of_pos hv_pos] using hv_lt

/-- Two-sided asymptotic bounds (equation (5.3)) for the PDE right-hand side of $u$ at
$(x_u(t), t)$ whenever $u(x_u(t), t) \to 0$ and $v(x_u(t), t) \to 0$ as $t \nearrow T$. -/
lemma rhs_u_asymp_at_spatialMinPt {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsNonlocalKernel J)
    {lam mu p q alpha beta : ℝ} (hp : IsPosParams lam mu p q alpha beta)
    {u₀ v₀ : C(closure Ω, ℝ)} {T_fin : ℝ} {u v : ℝ → C(closure Ω, ℝ)}
    (hsol : IsClassicalSolution Ω hΩ.isBounded J lam mu p q alpha beta u₀ v₀
      (T_fin : WithTop ℝ) u v)
    (hT : 0 < T_fin)
    (hlim_u : Tendsto (fun t ↦ spatialMin (u t)) (nhdsWithin T_fin (Set.Iio T_fin)) (nhds 0))
    (hlim_v : let x_u : ℝ → closure Ω := fun t ↦ spatialMinPt hΩ.nonempty hΩ.isBounded (u t)
      Tendsto (fun t ↦ v t (x_u t)) (nhdsWithin T_fin (Set.Iio T_fin)) (nhds 0)) :
    let x_u : ℝ → closure Ω := fun t ↦ spatialMinPt hΩ.nonempty hΩ.isBounded (u t)
    ∃ t₀ ∈ Set.Ico 0 T_fin, ∀ t ∈ Set.Ico t₀ T_fin,
      -(3 * lam / 2) * (v t (x_u t)) ^ (-p) * (u t (x_u t)) ^ (-alpha) ≤
        nonlocalDiff Ω J (u t) (x_u t) - lam * (v t (x_u t)) ^ (-p) * (u t (x_u t)) ^ (-alpha) ∧
      nonlocalDiff Ω J (u t) (x_u t) - lam * (v t (x_u t)) ^ (-p) * (u t (x_u t)) ^ (-alpha) ≤
        -(lam / 2) * (v t (x_u t)) ^ (-p) * (u t (x_u t)) ^ (-alpha) := by
  let : CompactSpace (closure Ω) := hΩ.compactSpace_closure
  dsimp only at hlim_v ⊢
  let M : ℝ := max 1 ‖u₀‖
  have hM : 1 ≤ M := le_max_left 1 _
  have hM_pos : 0 < M := zero_lt_one.trans_le hM
  have hMN := solution_le_const_bound hΩ hJ hp hsol
  dsimp only at hMN
  let η_u : ℝ := (1 : ℝ)
  let η_v : ℝ := (lam / (2 * M)) ^ ((1 : ℝ) / p)
  have hη_v : 0 < η_v := Real.rpow_pos_of_pos (div_pos hp.lam_pos (by linarith)) _
  have hIco : Set.Ico 0 T_fin ∈ nhdsWithin T_fin (Set.Iio T_fin) := Ico_mem_nhdsLT hT
  have hev_u : ∀ᶠ t in nhdsWithin T_fin (Set.Iio T_fin), spatialMin (u t) < η_u :=
    hlim_u.eventually (gt_mem_nhds zero_lt_one)
  have hev_v : ∀ᶠ t in nhdsWithin T_fin (Set.Iio T_fin),
      v t (spatialMinPt hΩ.nonempty hΩ.isBounded (u t)) < η_v :=
    hlim_v.eventually (gt_mem_nhds hη_v)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhdsWithin_iff.mp ((hev_u.and hev_v).and hIco)
  let t₀ : ℝ := max 0 (T_fin - r / 2)
  have ht₀ : t₀ ∈ Set.Ico 0 T_fin := ⟨le_max_left _ _, max_lt hT (by linarith)⟩
  refine ⟨t₀, ht₀, fun t ht ↦ ?_⟩
  have hmem : t ∈ Metric.ball T_fin r ∩ Set.Iio T_fin := by
    refine ⟨?_, ht.2⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr ht.2), neg_sub]
    have : T_fin - r / 2 ≤ t₀ := le_max_right _ _
    linarith [ht.1]
  obtain ⟨⟨hu_lt, hv_lt⟩, ht_ico⟩ := hr_sub hmem
  set x₀ := spatialMinPt hΩ.nonempty hΩ.isBounded (u t)
  have ht' : t ∈ timeInterval (T_fin : WithTop ℝ) := by rwa [timeInterval_coe]
  have hu_pos : 0 < u t x₀ := hsol.u_pos ht' x₀
  have hv_pos : 0 < v t x₀ := hsol.v_pos ht' x₀
  have hu_eq : u t x₀ = spatialMin (u t) := spatialMinPt_spec hΩ.nonempty hΩ.isBounded (u t)
  have hdiff_abs : |nonlocalDiff Ω J (u t) x₀| ≤ M :=
    abs_nonlocalDiff_le_of_bounds_sim hΩ hJ hM
      (fun y ↦ ⟨(hsol.u_pos ht' y).le, (hMN t ht' y).1⟩) x₀
  have hdiff_lo : -M ≤ nonlocalDiff Ω J (u t) x₀ := (abs_le.mp hdiff_abs).1
  have hdiff_hi : nonlocalDiff Ω J (u t) x₀ ≤ M := (abs_le.mp hdiff_abs).2
  have hvp_le : (v t x₀) ^ p ≤ lam / (2 * M) := by
    calc (v t x₀) ^ p ≤ η_v ^ p := Real.rpow_le_rpow hv_pos.le hv_lt.le hp.p_pos.le
      _ = lam / (2 * M) := by
          dsimp [η_v]
          rw [← Real.rpow_mul (div_pos hp.lam_pos (by linarith)).le,
            one_div_mul_cancel hp.p_pos.ne', Real.rpow_one]
  have hv_negp : (2 * M) / lam ≤ (v t x₀) ^ (-p) := by
    rw [Real.rpow_neg hv_pos.le, ← inv_div]
    exact inv_anti₀ (Real.rpow_pos_of_pos hv_pos _) hvp_le
  have hu_nega : 1 ≤ (u t x₀) ^ (-alpha) := by
    rw [Real.rpow_neg hu_pos.le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos hu_pos _)).mpr
      (Real.rpow_le_one hu_pos.le (hu_eq ▸ hu_lt.le) hp.alpha_pos.le)
  have h2M : 2 * M ≤ lam * (v t x₀) ^ (-p) := (div_le_iff₀' hp.lam_pos).mp hv_negp
  have h2M_prod : 2 * M ≤ lam * (v t x₀) ^ (-p) * (u t x₀) ^ (-alpha) := by
    calc 2 * M = (2 * M) * 1 := (mul_one _).symm
      _ ≤ (lam * (v t x₀) ^ (-p)) * (u t x₀) ^ (-alpha) :=
          mul_le_mul h2M hu_nega zero_le_one (by linarith)
  refine ⟨?_, ?_⟩
  · nlinarith [show -(3 * lam / 2) * (v t x₀) ^ (-p) * (u t x₀) ^ (-alpha) =
      -lam * (v t x₀) ^ (-p) * (u t x₀) ^ (-alpha) -
        (lam / 2) * (v t x₀) ^ (-p) * (u t x₀) ^ (-alpha) by ring]
  · nlinarith [show -(lam / 2) * (v t x₀) ^ (-p) * (u t x₀) ^ (-alpha) =
      (lam / 2) * (v t x₀) ^ (-p) * (u t x₀) ^ (-alpha) -
        lam * (v t x₀) ^ (-p) * (u t x₀) ^ (-alpha) by ring]

/-- Universal power-law ODE integration lemma: if $\gamma > 0$, $m_u(t) \to 0$ as
$t \nearrow T$, and $B_1 \le -\gamma m_u(t)^{\gamma - 1} \partial_t u(x_u(t), t) \le B_2$ on
$[t_0, T)$ with $0 < B_1 \le B_2$, then
$\min_{\overline{\Omega}} u(\cdot, t) \sim (T - t)^{1/\gamma}$. -/
lemma asympEquiv_spatialMin_rpow_of_rhs_bounds {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) {J : EuclideanSpace ℝ (Fin N) → ℝ}
    {lam mu p q alpha beta : ℝ}
    {u₀ v₀ : C(closure Ω, ℝ)} {T_fin : ℝ} {u v : ℝ → C(closure Ω, ℝ)}
    (hsol : IsClassicalSolution Ω hΩ.isBounded J lam mu p q alpha beta u₀ v₀
      (T_fin : WithTop ℝ) u v)
    (hlim_u : Tendsto (fun t ↦ spatialMin (u t)) (nhdsWithin T_fin (Set.Iio T_fin)) (nhds 0))
    {γ B₁ B₂ t₀ : ℝ} (hγ : 0 < γ) (hB₁ : 0 < B₁) (hB₂ : 0 < B₂) (ht₀ : t₀ ∈ Set.Ico 0 T_fin)
    (hrhs : ∀ t ∈ Set.Ico t₀ T_fin,
      let x_u := spatialMinPt hΩ.nonempty hΩ.isBounded (u t);
      -B₂ ≤ γ * (spatialMin (u t)) ^ (γ - 1) *
        (nonlocalDiff Ω J (u t) x_u - lam * (v t x_u) ^ (-p) * (u t x_u) ^ (-alpha)) ∧
      γ * (spatialMin (u t)) ^ (γ - 1) *
        (nonlocalDiff Ω J (u t) x_u - lam * (v t x_u) ^ (-p) * (u t x_u) ^ (-alpha)) ≤ -B₁) :
    AsympEquiv T_fin (fun t ↦ (T_fin - t) ^ ((1 : ℝ) / γ)) (fun t ↦ spatialMin (u t)) := by
  have hint_ts : ∀ t ∈ Set.Ico t₀ T_fin, ∀ s ∈ Set.Icc t T_fin, s < T_fin →
      -B₂ * (s - t) ≤ (spatialMin (u s)) ^ γ - (spatialMin (u t)) ^ γ ∧
      (spatialMin (u s)) ^ γ - (spatialMin (u t)) ^ γ ≤ -B₁ * (s - t) := by
    intro t ht s hs hs_lt
    have hIcc_ts : Set.Icc t s ⊆ timeInterval (T_fin : WithTop ℝ) := by
      intro τ hτ
      rw [timeInterval_coe]
      exact ⟨ht₀.1.trans (ht.1.trans hτ.1), hτ.2.trans_lt hs_lt⟩
    have hftc := spatialMin_rpow_sub_eq_integral hΩ hsol γ hs.1 hIcc_ts
    dsimp only at hftc
    rw [hftc]
    have hint_fn : IntervalIntegrable
        (fun τ ↦ γ * (spatialMin (u τ)) ^ (γ - 1) *
          (nonlocalDiff Ω J (u τ) (spatialMinPt hΩ.nonempty hΩ.isBounded (u τ)) -
            lam * (v τ (spatialMinPt hΩ.nonempty hΩ.isBounded (u τ))) ^ (-p) *
              (u τ (spatialMinPt hΩ.nonempty hΩ.isBounded (u τ))) ^ (-alpha)))
        volume t s := by
      obtain ⟨_, hae_diff, hdanskin⟩ := danskin_spatialMin_deriv_ae hΩ hsol hs.1 hIcc_ts
      obtain ⟨K_m, hK_m⟩ := lipschitzOnWith_spatialMin_u_sim hΩ hsol hs.1 hIcc_ts
      have hcont_m : ContinuousOn (fun τ ↦ spatialMin (u τ)) (Set.Icc t s) :=
        (continuous_spatialMin hΩ.nonempty hΩ.isBounded).comp_continuousOn
          (hsol.continuousOn_u.mono hIcc_ts)
      obtain ⟨t_min, ht_min_mem, ht_min⟩ :=
        isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hs.1) hcont_m
      obtain ⟨t_max, _, ht_max⟩ :=
        isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hs.1) hcont_m
      have hc0 : 0 < spatialMin (u t_min) :=
        spatialMin_pos_of_pos hΩ.nonempty hΩ.isBounded (u t_min)
          (hsol.u_pos (hIcc_ts ht_min_mem))
      let M0 : ℝ := |γ| * max ((spatialMin (u t_min)) ^ (γ - 1)) ((spatialMin (u t_max)) ^ (γ - 1))
      have hM0_nn : 0 ≤ M0 :=
        mul_nonneg (abs_nonneg _) (le_max_of_le_left (Real.rpow_nonneg hc0.le _))
      have hL0 : LipschitzOnWith ⟨M0, hM0_nn⟩ (fun y : ℝ ↦ y ^ γ)
          (Set.Icc (spatialMin (u t_min)) (spatialMin (u t_max))) := by
        refine Convex.lipschitzOnWith_of_nnNorm_deriv_le (𝕜 := ℝ)
          (fun y hy ↦ (Real.hasDerivAt_rpow_const
            (Or.inl (hc0.trans_le hy.1).ne')).differentiableAt)
          (fun y hy ↦ ?_) (convex_Icc _ _)
        have hy_pos : 0 < y := hc0.trans_le hy.1
        have hderiv : deriv (fun x : ℝ ↦ x ^ γ) y = γ * y ^ (γ - 1) :=
          (Real.hasDerivAt_rpow_const (Or.inl hy_pos.ne')).deriv
        change (‖deriv (fun x : ℝ ↦ x ^ γ) y‖₊ : ℝ) ≤ M0
        rw [hderiv, coe_nnNorm, Real.norm_eq_abs, abs_mul,
          abs_of_pos (Real.rpow_pos_of_pos hy_pos _)]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg γ)
        rcases le_total (γ - 1) 0 with hle | hge
        · exact (Real.rpow_le_rpow_of_nonpos hc0 hy.1 hle).trans (le_max_left _ _)
        · exact (Real.rpow_le_rpow hy_pos.le hy.2 hge).trans (le_max_right _ _)
      have hac0 : AbsolutelyContinuousOnInterval (fun τ ↦ (spatialMin (u τ)) ^ γ) t s := by
        have hcomp0 : LipschitzOnWith (⟨M0, hM0_nn⟩ * K_m)
            (fun τ ↦ (spatialMin (u τ)) ^ γ) (Set.uIcc t s) := by
          rw [Set.uIcc_of_le hs.1]
          exact hL0.comp hK_m fun τ hτ ↦ ⟨ht_min hτ, ht_max hτ⟩
        exact hcomp0.absolutelyContinuousOnInterval
      refine hac0.intervalIntegrable_deriv.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr ?_)
      have hne_a : ∀ᶠ τ in ae (volume : Measure ℝ), τ ≠ t := ae_iff.mpr (by simp)
      have hne_b : ∀ᶠ τ in ae (volume : Measure ℝ), τ ≠ s := ae_iff.mpr (by simp)
      filter_upwards [hae_diff, hne_a, hne_b] with τ hdiff hτa hτb hτ_mem
      rw [Set.uIoc_of_le hs.1] at hτ_mem
      have hτ_icc : τ ∈ Set.Icc t s := ⟨hτ_mem.1.le, hτ_mem.2⟩
      have hτ_oo : τ ∈ Set.Ioo t s :=
        ⟨lt_of_le_of_ne hτ_mem.1.le (Ne.symm hτa), lt_of_le_of_ne hτ_mem.2 hτb⟩
      have hm_diff := hdiff hτ_icc
      have hm_pos : 0 < spatialMin (u τ) := hc0.trans_le (ht_min hτ_icc)
      have hchain : HasDerivAt (fun r ↦ (spatialMin (u r)) ^ γ)
          (γ * (spatialMin (u τ)) ^ (γ - 1) * deriv (fun r ↦ spatialMin (u r)) τ) τ := by
        simpa [Function.comp_def] using
          (Real.hasDerivAt_rpow_const (Or.inl hm_pos.ne') (p := γ)).comp τ hm_diff.hasDerivAt
      rw [hchain.deriv, hdanskin τ hτ_oo hm_diff]
    have hlo_int := intervalIntegral.integral_mono_on hs.1 intervalIntegrable_const hint_fn
      fun τ hτ ↦ (hrhs τ ⟨ht.1.trans hτ.1, hτ.2.trans_lt hs_lt⟩).1
    have hhi_int := intervalIntegral.integral_mono_on hs.1 hint_fn intervalIntegrable_const
      fun τ hτ ↦ (hrhs τ ⟨ht.1.trans hτ.1, hτ.2.trans_lt hs_lt⟩).2
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hlo_int hhi_int
    exact ⟨hlo_int, hhi_int⟩
  have hlim_pow : Tendsto (fun s ↦ (spatialMin (u s)) ^ γ)
      (nhdsWithin T_fin (Set.Iio T_fin)) (nhds 0) := by
    simpa [Real.zero_rpow hγ.ne'] using hlim_u.rpow_const (Or.inr hγ.le)
  have hpow_bounds : ∀ t ∈ Set.Ico t₀ T_fin,
      B₁ * (T_fin - t) ≤ (spatialMin (u t)) ^ γ ∧
      (spatialMin (u t)) ^ γ ≤ B₂ * (T_fin - t) := by
    intro t ht
    have hnhds_ts : Set.Ico t T_fin ∈ nhdsWithin T_fin (Set.Iio T_fin) := Ico_mem_nhdsLT ht.2
    have hlim_lo : Tendsto (fun s ↦ -B₂ * (s - t))
        (nhdsWithin T_fin (Set.Iio T_fin)) (nhds (-B₂ * (T_fin - t))) :=
      tendsto_const_nhds.mul
        ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).sub tendsto_const_nhds)
    have hlim_hi : Tendsto (fun s ↦ -B₁ * (s - t))
        (nhdsWithin T_fin (Set.Iio T_fin)) (nhds (-B₁ * (T_fin - t))) :=
      tendsto_const_nhds.mul
        ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).sub tendsto_const_nhds)
    have hlim_diff : Tendsto
        (fun s ↦ (spatialMin (u s)) ^ γ - (spatialMin (u t)) ^ γ)
        (nhdsWithin T_fin (Set.Iio T_fin)) (nhds (0 - (spatialMin (u t)) ^ γ)) :=
      hlim_pow.sub tendsto_const_nhds
    have h1 : -B₂ * (T_fin - t) ≤ 0 - (spatialMin (u t)) ^ γ :=
      le_of_tendsto_of_tendsto hlim_lo hlim_diff
        (Filter.mem_of_superset hnhds_ts fun s hs ↦ (hint_ts t ht s ⟨hs.1, hs.2.le⟩ hs.2).1)
    have h2 : 0 - (spatialMin (u t)) ^ γ ≤ -B₁ * (T_fin - t) :=
      le_of_tendsto_of_tendsto hlim_diff hlim_hi
        (Filter.mem_of_superset hnhds_ts fun s hs ↦ (hint_ts t ht s ⟨hs.1, hs.2.le⟩ hs.2).2)
    exact ⟨by linarith, by linarith⟩
  have heq_pow : AsympEquiv T_fin (fun t ↦ T_fin - t) (fun t ↦ (spatialMin (u t)) ^ γ) :=
    AsympEquiv.of_eventually ⟨B₁, hB₁, B₂, hB₂, t₀, ht₀, hpow_bounds⟩
  have hγ_inv : 0 < (1 : ℝ) / γ := one_div_pos.mpr hγ
  have hroot := heq_pow.rpow_of_nonneg hγ_inv.le
    ⟨t₀, ht₀, fun t ht ↦ sub_nonneg.mpr ht.2.le⟩
    ⟨t₀, ht₀, fun t ht ↦ Real.rpow_nonneg
      (spatialMin_pos_of_pos hΩ.nonempty hΩ.isBounded (u t)
        (hsol.u_pos (by rw [timeInterval_coe]; exact ⟨ht₀.1.trans ht.1, ht.2⟩))).le _⟩
  refine hroot.congr_right ⟨t₀, ht₀, fun t ht ↦ ?_⟩
  have hm_nn : 0 ≤ spatialMin (u t) :=
    (spatialMin_pos_of_pos hΩ.nonempty hΩ.isBounded (u t)
      (hsol.u_pos (by rw [timeInterval_coe]; exact ⟨ht₀.1.trans ht.1, ht.2⟩))).le
  rw [← Real.rpow_mul hm_nn, mul_one_div_cancel hγ.ne', Real.rpow_one]

/-- Continuous-time power relation $f(t)^{1 - a} \sim g(t)^{1 - b}$ from
$|\mu \Psi_a(f(t)) - \lambda \Psi_b(g(t))| \le D$ when $a, b > 1$ and $f(t) \to 0$. -/
lemma asympEquiv_rpow_of_primitivePsi_bound {T_fin lam mu a b D : ℝ}
    {f g : ℝ → ℝ} (hT : 0 < T_fin) (hlam : 0 < lam) (hmu : 0 < mu) (ha : 1 < a) (hb : 1 < b)
    (hf_pos : ∀ t ∈ Set.Ico 0 T_fin, 0 < f t)
    (hf_lim : Tendsto f (nhdsWithin T_fin (Set.Iio T_fin)) (nhds 0))
    (hest : ∀ t ∈ Set.Ico 0 T_fin, |mu * primitivePsi a (f t) - lam * primitivePsi b (g t)| ≤ D) :
    AsympEquiv T_fin (fun t ↦ (f t) ^ (1 - a)) (fun t ↦ (g t) ^ (1 - b)) := by
  let ru : ℝ := a - 1
  let rv : ℝ := b - 1
  have hru : 0 < ru := sub_pos.mpr ha
  have hrv : 0 < rv := sub_pos.mpr hb
  have heu : 1 - a = -ru := by dsimp [ru]; ring
  have hev : 1 - b = -rv := by dsimp [rv]; ring
  have hIco : Set.Ico 0 T_fin ∈ nhdsWithin T_fin (Set.Iio T_fin) := Ico_mem_nhdsLT hT
  have hlim_u : Tendsto (fun t ↦ (f t) ^ (-ru))
      (nhdsWithin T_fin (Set.Iio T_fin)) atTop := by
    have hinv : Tendsto (fun t ↦ (f t)⁻¹) (nhdsWithin T_fin (Set.Iio T_fin)) atTop := by
      refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hf_lim, ?_⟩)
      filter_upwards [hIco] with t ht
      exact hf_pos t ht
    refine ((tendsto_rpow_atTop hru).comp hinv).congr' ?_
    filter_upwards [hIco] with t ht
    dsimp only [Function.comp_def]
    rw [Real.inv_rpow (hf_pos t ht).le, ← Real.rpow_neg (hf_pos t ht).le]
  have hev_large : ∀ᶠ t in nhdsWithin T_fin (Set.Iio T_fin),
      2 * D * ru / mu ≤ (f t) ^ (-ru) :=
    hlim_u.eventually (eventually_ge_atTop _)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhdsWithin_iff.mp (hev_large.and hIco)
  let t₀ : ℝ := max 0 (T_fin - r / 2)
  have ht₀ : t₀ ∈ Set.Ico 0 T_fin := ⟨le_max_left _ _, max_lt hT (by linarith)⟩
  refine AsympEquiv.of_eventually
    ⟨mu * rv / (2 * lam * ru), by positivity, 3 * mu * rv / (2 * lam * ru), by positivity,
      t₀, ht₀, fun t ht ↦ ?_⟩
  have hmem : t ∈ Metric.ball T_fin r ∩ Set.Iio T_fin := by
    refine ⟨?_, ht.2⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr ht.2), neg_sub]
    have : T_fin - r / 2 ≤ t₀ := le_max_right _ _
    linarith [ht.1]
  obtain ⟨hbound_f, ht_ico⟩ := hr_sub hmem
  rw [heu, hev]
  have he := abs_le.mp (hest t ht_ico)
  have hpsi_u : primitivePsi a (f t) = -((f t) ^ (-ru) / ru) := by
    rw [primitivePsi_of_ne_one (ne_of_gt ha), heu, div_neg]
  have hpsi_v : primitivePsi b (g t) = -((g t) ^ (-rv) / rv) := by
    rw [primitivePsi_of_ne_one (ne_of_gt hb), hev, div_neg]
  rw [hpsi_u, hpsi_v] at he
  have hD_le : 2 * D ≤ mu * (f t) ^ (-ru) / ru :=
    (le_div_iff₀ hru).mpr (by linarith [(div_le_iff₀' hmu).mp hbound_f])
  have hm1 : mu * -((f t) ^ (-ru) / ru) = -(mu * (f t) ^ (-ru) / ru) := by ring
  have hm2 : lam * -((g t) ^ (-rv) / rv) = -(lam * (g t) ^ (-rv) / rv) := by ring
  have hlo : mu * (f t) ^ (-ru) / (2 * ru) ≤ lam * (g t) ^ (-rv) / rv := by
    have h3 : mu * (f t) ^ (-ru) / (2 * ru) = (mu * (f t) ^ (-ru) / ru) / 2 := by ring_nf
    linarith
  have hhi : lam * (g t) ^ (-rv) / rv ≤ 3 * mu * (f t) ^ (-ru) / (2 * ru) := by
    have h3 : 3 * mu * (f t) ^ (-ru) / (2 * ru) = 3 * (mu * (f t) ^ (-ru) / ru) / 2 := by ring_nf
    linarith
  refine ⟨?_, ?_⟩
  · have hmul := mul_le_mul_of_nonneg_right hlo (div_nonneg hrv.le hlam.le)
    have hc1 : lam * (g t) ^ (-rv) / rv * (rv / lam) = (g t) ^ (-rv) := by
      field_simp [hlam.ne', hrv.ne']
    have hc2 : mu * (f t) ^ (-ru) / (2 * ru) * (rv / lam) =
        mu * rv / (2 * lam * ru) * (f t) ^ (-ru) := by field_simp [hlam.ne', hru.ne']
    rwa [hc1, hc2] at hmul
  · have hmul := mul_le_mul_of_nonneg_right hhi (div_nonneg hrv.le hlam.le)
    have hc1 : lam * (g t) ^ (-rv) / rv * (rv / lam) = (g t) ^ (-rv) := by
      field_simp [hlam.ne', hrv.ne']
    have hc2 : 3 * mu * (f t) ^ (-ru) / (2 * ru) * (rv / lam) =
        3 * mu * rv / (2 * lam * ru) * (f t) ^ (-ru) := by field_simp [hlam.ne', hru.ne']
    rwa [hc1, hc2] at hmul

end SimultaneousRateHelpers

/-! ### Theorem 1.4(i), (iv), (v): Power-Law Simultaneous Quenching Rates -/

section PowerLawSimultaneousRates

/-- Theorem 1.4(i) (`lema.qrate.sim`): for $p - \beta > 1$ and $q - \alpha > 1$, any quenching
solution $(u, v)$ satisfies
$$u(x_u(t), t) \sim (T - t)^{\frac{p - 1 - \beta}{pq - (1 + \alpha)(1 + \beta)}}, \qquad
  v(x_u(t), t) \sim (T - t)^{\frac{q - 1 - \alpha}{pq - (1 + \alpha)(1 + \beta)}},$$
and the identical asymptotic rates hold along $x_v(t)$. -/
theorem simultaneous_quenching_rate_case_i {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsNonlocalKernel J)
    {lam mu p q alpha beta : ℝ} (hp : IsPosParams lam mu p q alpha beta)
    {u₀ v₀ : C(closure Ω, ℝ)} {T_fin : ℝ} {u v : ℝ → C(closure Ω, ℝ)}
    (hsol : IsClassicalSolution Ω hΩ.isBounded J lam mu p q alpha beta u₀ v₀
      (T_fin : WithTop ℝ) u v)
    (hq : Quenches T_fin u v)
    (hp_gt : 1 < p - beta) (hq_gt : 1 < q - alpha) :
    let x_u : ℝ → closure Ω := fun t ↦ spatialMinPt hΩ.nonempty hΩ.isBounded (u t)
    let x_v : ℝ → closure Ω := fun t ↦ spatialMinPt hΩ.nonempty hΩ.isBounded (v t)
    let expU : ℝ := (p - 1 - beta) / (p * q - (1 + alpha) * (1 + beta))
    let expV : ℝ := (q - 1 - alpha) / (p * q - (1 + alpha) * (1 + beta))
    AsympEquiv T_fin (fun t ↦ (T_fin - t) ^ expU) (fun t ↦ u t (x_u t)) ∧
    AsympEquiv T_fin (fun t ↦ (T_fin - t) ^ expV) (fun t ↦ v t (x_u t)) ∧
    AsympEquiv T_fin (fun t ↦ (T_fin - t) ^ expU) (fun t ↦ u t (x_v t)) ∧
    AsympEquiv T_fin (fun t ↦ (T_fin - t) ^ expV) (fun t ↦ v t (x_v t)) := by
  dsimp only
  have hsim := ((quenching_dichotomy_ge_one hΩ hJ hp hsol hq
    (hq_gt.le.trans (le_max_right _ _))).2.2 ⟨hp_gt.le, hq_gt.le⟩).1
  have hsim' := (isSimultaneousQuenching_iff T_fin u v).mp hsim
  have hlim_u := tendsto_spatialMin_of_quenchesComponent hΩ hJ hp hsol hsim'.1
  have hlim_v_xu := tendsto_v_at_spatialMinPt_u_of_ge_one hΩ hJ hp hsol hq hp_gt.le hq_gt.le
  dsimp only at hlim_v_xu
  obtain ⟨D, _, hest⟩ := key_primitive_estimate hΩ hJ hp hsol
  let ru : ℝ := q - 1 - alpha
  let rv : ℝ := p - 1 - beta
  let Δ : ℝ := p * q - (1 + alpha) * (1 + beta)
  have hru : 0 < ru := by dsimp [ru]; linarith
  have hrv : 0 < rv := by dsimp [rv]; linarith
  have hΔ_id : Δ = ru * rv + ru * (1 + beta) + rv * (1 + alpha) := by
    dsimp [Δ, ru, rv]; ring
  have hΔ : 0 < Δ := by
    rw [hΔ_id]
    have ha1 : 0 < 1 + alpha := by linarith [hp.alpha_pos]
    have hb1 : 0 < 1 + beta := by linarith [hp.beta_pos]
    positivity
  have hpos_u : ∀ t ∈ Set.Ico 0 T_fin, 0 < u t (spatialMinPt hΩ.nonempty hΩ.isBounded (u t)) :=
    fun t ht ↦ hsol.u_pos (by rw [timeInterval_coe]; exact ht) _
  have hpos_v : ∀ t ∈ Set.Ico 0 T_fin, 0 < v t (spatialMinPt hΩ.nonempty hΩ.isBounded (u t)) :=
    fun t ht ↦ hsol.v_pos (by rw [timeInterval_coe]; exact ht) _
  have hlim_u_xu : Tendsto (fun t ↦ u t (spatialMinPt hΩ.nonempty hΩ.isBounded (u t)))
      (nhdsWithin T_fin (Set.Iio T_fin)) (nhds 0) :=
    hlim_u.congr fun t ↦ (spatialMinPt_spec hΩ.nonempty hΩ.isBounded (u t)).symm
  have heq_xu : AsympEquiv T_fin
      (fun t ↦ (u t (spatialMinPt hΩ.nonempty hΩ.isBounded (u t))) ^ (1 - (q - alpha)))
      (fun t ↦ (v t (spatialMinPt hΩ.nonempty hΩ.isBounded (u t))) ^ (1 - (p - beta))) :=
    asympEquiv_rpow_of_primitivePsi_bound hq.pos_time hp.lam_pos hp.mu_pos hq_gt hp_gt
      hpos_u hlim_u_xu (fun t ht ↦ hest t (by rwa [timeInterval_coe]) _)
  have he1 : 1 - (q - alpha) = -ru := by dsimp [ru]; ring
  have he2 : 1 - (p - beta) = -rv := by dsimp [rv]; ring
  have heq_xu' : AsympEquiv T_fin
      (fun t ↦ (u t (spatialMinPt hΩ.nonempty hΩ.isBounded (u t))) ^ (-ru))
      (fun t ↦ (v t (spatialMinPt hΩ.nonempty hΩ.isBounded (u t))) ^ (-rv)) := by
    simpa [he1, he2] using heq_xu
  have hvp_xu : AsympEquiv T_fin
      (fun t ↦ (spatialMin (u t)) ^ (-p * ru / rv))
      (fun t ↦ (v t (spatialMinPt hΩ.nonempty hΩ.isBounded (u t))) ^ (-p)) := by
    have hpow := heq_xu'.rpow_of_nonneg (div_nonneg hp.p_pos.le hrv.le)
      ⟨0, ⟨le_rfl, hq.pos_time⟩, fun t ht ↦ Real.rpow_nonneg (hpos_u t ht).le _⟩
      ⟨0, ⟨le_rfl, hq.pos_time⟩, fun t ht ↦ Real.rpow_nonneg (hpos_v t ht).le _⟩
    refine (hpow.congr_left ⟨0, ⟨le_rfl, hq.pos_time⟩, fun t ht ↦ ?_⟩).congr_right
      ⟨0, ⟨le_rfl, hq.pos_time⟩, fun t ht ↦ ?_⟩
    · rw [← Real.rpow_mul (hpos_u t ht).le, spatialMinPt_spec hΩ.nonempty hΩ.isBounded (u t)]
      congr 1; ring
    · rw [← Real.rpow_mul (hpos_v t ht).le]
      congr 1; field_simp [hrv.ne']
  obtain ⟨t₁, ht₁, hrhs_u⟩ := rhs_u_asymp_at_spatialMinPt hΩ hJ hp hsol hq.pos_time hlim_u hlim_v_xu
  dsimp only at hrhs_u
  rw [asympEquiv_iff] at hvp_xu
  rcases hvp_xu with ⟨C₁, hC₁, C₂, hC₂, t₂, ht₂, hvp_bd⟩
  let γ : ℝ := Δ / rv
  have hγ : 0 < γ := div_pos hΔ hrv
  have hγ_id : γ - 1 - p * ru / rv = alpha := by
    have hp_val : p = rv + 1 + beta := by dsimp [rv]; ring
    have hq_val : q = ru + 1 + alpha := by dsimp [ru]; ring
    dsimp [γ, Δ]
    rw [hp_val, hq_val]
    field_simp [hrv.ne']
    ring
  let t₀ : ℝ := max t₁ t₂
  have ht₀ : t₀ ∈ Set.Ico 0 T_fin := ⟨le_max_of_le_left ht₁.1, max_lt ht₁.2 ht₂.2⟩
  let B₁ : ℝ := γ * (lam / 2) * C₁
  let B₂ : ℝ := γ * (3 * lam / 2) * C₂
  have hB₁ : 0 < B₁ := by positivity [hp.lam_pos]
  have hB₂ : 0 < B₂ := by positivity [hp.lam_pos]
  have hrhs_pow : ∀ t ∈ Set.Ico t₀ T_fin,
      let x_u := spatialMinPt hΩ.nonempty hΩ.isBounded (u t);
      -B₂ ≤ γ * (spatialMin (u t)) ^ (γ - 1) *
        (nonlocalDiff Ω J (u t) x_u - lam * (v t x_u) ^ (-p) * (u t x_u) ^ (-alpha)) ∧
      γ * (spatialMin (u t)) ^ (γ - 1) *
        (nonlocalDiff Ω J (u t) x_u - lam * (v t x_u) ^ (-p) * (u t x_u) ^ (-alpha)) ≤ -B₁ := by
    intro t ht x_u
    have ht1 : t ∈ Set.Ico t₁ T_fin := ⟨(le_max_left _ _).trans ht.1, ht.2⟩
    have ht2 : t ∈ Set.Ico t₂ T_fin := ⟨(le_max_right _ _).trans ht.1, ht.2⟩
    have hm_pos : 0 < spatialMin (u t) :=
      spatialMin_pos_of_pos hΩ.nonempty hΩ.isBounded (u t)
        (hsol.u_pos (by rw [timeInterval_coe]; exact ⟨ht₀.1.trans ht.1, ht.2⟩))
    have hx_eq : u t x_u = spatialMin (u t) := spatialMinPt_spec hΩ.nonempty hΩ.isBounded (u t)
    have hpre_nn : 0 ≤ γ * (spatialMin (u t)) ^ (γ - 1) :=
      mul_nonneg hγ.le (Real.rpow_nonneg hm_pos.le _)
    have hmul_lo := mul_le_mul_of_nonneg_left (hrhs_u t ht1).1 hpre_nn
    have hmul_hi := mul_le_mul_of_nonneg_left (hrhs_u t ht1).2 hpre_nn
    have hcancel : (spatialMin (u t)) ^ (γ - 1) *
        ((spatialMin (u t)) ^ (-p * ru / rv) * (spatialMin (u t)) ^ (-alpha)) = 1 := by
      rw [← Real.rpow_add hm_pos, ← Real.rpow_add hm_pos]
      have hexp : γ - 1 + (-p * ru / rv + -alpha) = 0 := by
        calc γ - 1 + (-p * ru / rv + -alpha) = (γ - 1 - p * ru / rv) - alpha := by ring
          _ = alpha - alpha := by rw [hγ_id]
          _ = 0 := sub_self alpha
      rw [hexp, Real.rpow_zero]
    have hvp1 := (hvp_bd t ht2).1
    have hvp2 := (hvp_bd t ht2).2
    have hup_nn : 0 ≤ (spatialMin (u t)) ^ (-alpha) := Real.rpow_nonneg hm_pos.le _
    refine ⟨?_, ?_⟩
    · calc -B₂ = -B₂ * ((spatialMin (u t)) ^ (γ - 1) *
              ((spatialMin (u t)) ^ (-p * ru / rv) * (spatialMin (u t)) ^ (-alpha))) := by
            rw [hcancel, mul_one]
        _ = γ * (spatialMin (u t)) ^ (γ - 1) *
              (-(3 * lam / 2) * (C₂ * (spatialMin (u t)) ^ (-p * ru / rv)) *
                (spatialMin (u t)) ^ (-alpha)) := by
            dsimp [B₂]; ring
        _ ≤ γ * (spatialMin (u t)) ^ (γ - 1) *
              (-(3 * lam / 2) * (v t x_u) ^ (-p) * (u t x_u) ^ (-alpha)) := by
            refine mul_le_mul_of_nonneg_left ?_ hpre_nn
            rw [hx_eq]
            nlinarith [mul_le_mul_of_nonneg_right hvp2 hup_nn, hp.lam_pos]
        _ ≤ _ := hmul_lo
    · calc _ ≤ γ * (spatialMin (u t)) ^ (γ - 1) *
              (-(lam / 2) * (v t x_u) ^ (-p) * (u t x_u) ^ (-alpha)) := hmul_hi
        _ ≤ γ * (spatialMin (u t)) ^ (γ - 1) *
              (-(lam / 2) * (C₁ * (spatialMin (u t)) ^ (-p * ru / rv)) *
                (spatialMin (u t)) ^ (-alpha)) := by
            refine mul_le_mul_of_nonneg_left ?_ hpre_nn
            rw [hx_eq]
            nlinarith [mul_le_mul_of_nonneg_right hvp1 hup_nn, hp.lam_pos]
        _ = -B₁ * ((spatialMin (u t)) ^ (γ - 1) *
              ((spatialMin (u t)) ^ (-p * ru / rv) * (spatialMin (u t)) ^ (-alpha))) := by
            dsimp [B₁]; ring
        _ = -B₁ := by rw [hcancel, mul_one]
  have hu_min_rate := asympEquiv_spatialMin_rpow_of_rhs_bounds hΩ hsol hlim_u
    hγ hB₁ hB₂ ht₀ hrhs_pow
  have h1γ : (1 : ℝ) / γ = rv / Δ := by dsimp [γ]; rw [one_div_div]
  rw [h1γ] at hu_min_rate
  have hu_xu_rate : AsympEquiv T_fin (fun t ↦ (T_fin - t) ^ (rv / Δ))
      (fun t ↦ u t (spatialMinPt hΩ.nonempty hΩ.isBounded (u t))) :=
    hu_min_rate.congr_right ⟨0, ⟨le_rfl, hq.pos_time⟩, fun t _ ↦
      (spatialMinPt_spec hΩ.nonempty hΩ.isBounded (u t)).symm⟩
  have hv_xu_rate : AsympEquiv T_fin (fun t ↦ (T_fin - t) ^ (ru / Δ))
      (fun t ↦ v t (spatialMinPt hΩ.nonempty hΩ.isBounded (u t))) := by
    have hpow := heq_xu'.rpow_of_nonpos (neg_nonpos.mpr (one_div_nonneg.mpr hrv.le))
      ⟨0, ⟨le_rfl, hq.pos_time⟩, fun t ht ↦ Real.rpow_pos_of_pos (hpos_u t ht) _⟩
      ⟨0, ⟨le_rfl, hq.pos_time⟩, fun t ht ↦ Real.rpow_pos_of_pos (hpos_v t ht) _⟩
    have hpow' : AsympEquiv T_fin
        (fun t ↦ (u t (spatialMinPt hΩ.nonempty hΩ.isBounded (u t))) ^ (ru / rv))
        (fun t ↦ v t (spatialMinPt hΩ.nonempty hΩ.isBounded (u t))) := by
      refine (hpow.congr_left ⟨0, ⟨le_rfl, hq.pos_time⟩, fun t ht ↦ ?_⟩).congr_right
        ⟨0, ⟨le_rfl, hq.pos_time⟩, fun t ht ↦ ?_⟩
      · rw [← Real.rpow_mul (hpos_u t ht).le]; congr 1; field_simp [hrv.ne']
      · rw [← Real.rpow_mul (hpos_v t ht).le, neg_mul_neg, mul_one_div_cancel hrv.ne',
          Real.rpow_one]
    have hpow_T := hu_xu_rate.rpow_of_nonneg (div_nonneg hru.le hrv.le)
      ⟨0, ⟨le_rfl, hq.pos_time⟩, fun t ht ↦ Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _⟩
      ⟨0, ⟨le_rfl, hq.pos_time⟩, fun t ht ↦ (hpos_u t ht).le⟩
    refine (hpow_T.trans hpow').congr_left ⟨0, ⟨le_rfl, hq.pos_time⟩, fun t ht ↦ ?_⟩
    rw [← Real.rpow_mul (sub_nonneg.mpr ht.2.le)]
    congr 1; field_simp [hrv.ne', hΔ.ne']
  -- Obtain the rates along x_v(t) via sandwiching and key_primitive_estimate:
  have hlim_u_xv := tendsto_v_at_spatialMinPt_u_of_ge_one hΩ hJ
    (isPosParams_swap_sim hp) (isClassicalSolution_swap_sim hsol) (quenches_swap_sim hq)
    hq_gt.le hp_gt.le
  dsimp only at hlim_u_xv
  have hpos_u_xv : ∀ t ∈ Set.Ico 0 T_fin, 0 < u t (spatialMinPt hΩ.nonempty hΩ.isBounded (v t)) :=
    fun t ht ↦ hsol.u_pos (by rw [timeInterval_coe]; exact ht) _
  have hpos_v_xv : ∀ t ∈ Set.Ico 0 T_fin, 0 < v t (spatialMinPt hΩ.nonempty hΩ.isBounded (v t)) :=
    fun t ht ↦ hsol.v_pos (by rw [timeInterval_coe]; exact ht) _
  have heq_xv : AsympEquiv T_fin
      (fun t ↦ (u t (spatialMinPt hΩ.nonempty hΩ.isBounded (v t))) ^ (-ru))
      (fun t ↦ (v t (spatialMinPt hΩ.nonempty hΩ.isBounded (v t))) ^ (-rv)) := by
    simpa [he1, he2] using
      asympEquiv_rpow_of_primitivePsi_bound hq.pos_time hp.lam_pos hp.mu_pos hq_gt hp_gt
        hpos_u_xv hlim_u_xv (fun t ht ↦ hest t (by rwa [timeInterval_coe]) _)
  have hu_of_v_xv : AsympEquiv T_fin
      (fun t ↦ (v t (spatialMinPt hΩ.nonempty hΩ.isBounded (v t))) ^ (rv / ru))
      (fun t ↦ u t (spatialMinPt hΩ.nonempty hΩ.isBounded (v t))) := by
    have hpow := heq_xv.symm.rpow_of_nonpos (neg_nonpos.mpr (one_div_nonneg.mpr hru.le))
      ⟨0, ⟨le_rfl, hq.pos_time⟩, fun t ht ↦ Real.rpow_pos_of_pos (hpos_v_xv t ht) _⟩
      ⟨0, ⟨le_rfl, hq.pos_time⟩, fun t ht ↦ Real.rpow_pos_of_pos (hpos_u_xv t ht) _⟩
    refine (hpow.congr_left ⟨0, ⟨le_rfl, hq.pos_time⟩, fun t ht ↦ ?_⟩).congr_right
      ⟨0, ⟨le_rfl, hq.pos_time⟩, fun t ht ↦ ?_⟩
    · rw [← Real.rpow_mul (hpos_v_xv t ht).le]; congr 1; field_simp [hru.ne']
    · rw [← Real.rpow_mul (hpos_u_xv t ht).le, neg_mul_neg, mul_one_div_cancel hru.ne',
        Real.rpow_one]
  have hv_xv_rate : AsympEquiv T_fin (fun t ↦ (T_fin - t) ^ (ru / Δ))
      (fun t ↦ v t (spatialMinPt hΩ.nonempty hΩ.isBounded (v t))) := by
    rw [asympEquiv_iff] at hv_xu_rate hu_min_rate hu_of_v_xv ⊢
    rcases hv_xu_rate with ⟨D₁, hD₁, D₂, hD₂, s₁, hs₁, hv_xu_bd⟩
    rcases hu_min_rate with ⟨E₁, hE₁, E₂, hE₂, s₂, hs₂, hu_min_bd⟩
    rcases hu_of_v_xv with ⟨F₁, hF₁, F₂, hF₂, s₃, hs₃, huv_bd⟩
    let s₀ : ℝ := max s₁ (max s₂ s₃)
    have hs₀ : s₀ ∈ Set.Ico 0 T_fin :=
      ⟨le_max_of_le_left hs₁.1, max_lt hs₁.2 (max_lt hs₂.2 hs₃.2)⟩
    refine ⟨(E₁ / F₂) ^ (ru / rv), Real.rpow_pos_of_pos (div_pos hE₁ hF₂) _,
      D₂, hD₂, s₀, hs₀, fun t ht ↦ ?_⟩
    have ht1 : t ∈ Set.Ico s₁ T_fin := ⟨(le_max_left _ _).trans ht.1, ht.2⟩
    have ht2 : t ∈ Set.Ico s₂ T_fin :=
      ⟨((le_max_left _ _).trans (le_max_right _ _)).trans ht.1, ht.2⟩
    have ht3 : t ∈ Set.Ico s₃ T_fin :=
      ⟨((le_max_right _ _).trans (le_max_right _ _)).trans ht.1, ht.2⟩
    have ht_ico : t ∈ Set.Ico 0 T_fin := ⟨hs₀.1.trans ht.1, ht.2⟩
    refine ⟨?_, ?_⟩
    · have h_chain : E₁ * (T_fin - t) ^ (rv / Δ) ≤
          F₂ * (v t (spatialMinPt hΩ.nonempty hΩ.isBounded (v t))) ^ (rv / ru) := by
        calc E₁ * (T_fin - t) ^ (rv / Δ) ≤ spatialMin (u t) := (hu_min_bd t ht2).1
          _ ≤ u t (spatialMinPt hΩ.nonempty hΩ.isBounded (v t)) :=
              spatialMin_le hΩ.isBounded (u t) _
          _ ≤ F₂ * (v t (spatialMinPt hΩ.nonempty hΩ.isBounded (v t))) ^ (rv / ru) :=
              (huv_bd t ht3).2
      have hdiv : (E₁ / F₂) * (T_fin - t) ^ (rv / Δ) ≤
          (v t (spatialMinPt hΩ.nonempty hΩ.isBounded (v t))) ^ (rv / ru) := by
        rw [div_mul_eq_mul_div, div_le_iff₀' hF₂]
        exact h_chain
      have hpow_le := Real.rpow_le_rpow
        (mul_nonneg (div_nonneg hE₁.le hF₂.le) (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _))
        hdiv (div_nonneg hru.le hrv.le)
      rw [Real.mul_rpow (div_nonneg hE₁.le hF₂.le) (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _),
        ← Real.rpow_mul (sub_nonneg.mpr ht.2.le),
        ← Real.rpow_mul (hpos_v_xv t ht_ico).le] at hpow_le
      have he_lhs : rv / Δ * (ru / rv) = ru / Δ := by field_simp [hrv.ne', hΔ.ne']
      have he_rhs : rv / ru * (ru / rv) = 1 := by field_simp [hru.ne', hrv.ne']
      rwa [he_lhs, he_rhs, Real.rpow_one] at hpow_le
    · calc v t (spatialMinPt hΩ.nonempty hΩ.isBounded (v t)) = spatialMin (v t) :=
            spatialMinPt_spec hΩ.nonempty hΩ.isBounded (v t)
        _ ≤ v t (spatialMinPt hΩ.nonempty hΩ.isBounded (u t)) :=
            spatialMin_le hΩ.isBounded (v t) _
        _ ≤ D₂ * (T_fin - t) ^ (ru / Δ) := (hv_xu_bd t ht1).2
  have hu_xv_rate : AsympEquiv T_fin (fun t ↦ (T_fin - t) ^ (rv / Δ))
      (fun t ↦ u t (spatialMinPt hΩ.nonempty hΩ.isBounded (v t))) := by
    have hpow := hv_xv_rate.rpow_of_nonneg (div_nonneg hrv.le hru.le)
      ⟨0, ⟨le_rfl, hq.pos_time⟩, fun t ht ↦ Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _⟩
      ⟨0, ⟨le_rfl, hq.pos_time⟩, fun t ht ↦ (hpos_v_xv t ht).le⟩
    refine (hpow.trans hu_of_v_xv).congr_left ⟨0, ⟨le_rfl, hq.pos_time⟩, fun t ht ↦ ?_⟩
    rw [← Real.rpow_mul (sub_nonneg.mpr ht.2.le)]
    congr 1; field_simp [hru.ne', hΔ.ne']
  exact ⟨hu_xu_rate, hv_xu_rate, hu_xv_rate, hv_xv_rate⟩

/-- Theorem 1.4(iv) (`lema.qrate.sim`): for $p - \beta = 1 = q - \alpha$, any quenching
solution $(u, v)$ satisfies
$$u(x_u(t), t) \sim (T - t)^{\frac{\lambda}{(1 + \alpha)\lambda + (1 + \beta)\mu}}, \qquad
  v(x_u(t), t) \sim (T - t)^{\frac{\mu}{(1 + \alpha)\lambda + (1 + \beta)\mu}},$$
and the identical asymptotic rates hold along $x_v(t)$ (repairing the omitted $1 + \alpha$ and
$1 + \beta$ factors in the printed formula; see `Papers/arxiv_2512_13291/README.md`
(`## Formalization Notes`)). -/
theorem simultaneous_quenching_rate_case_iv {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsNonlocalKernel J)
    {lam mu p q alpha beta : ℝ} (hp : IsPosParams lam mu p q alpha beta)
    {u₀ v₀ : C(closure Ω, ℝ)} {T_fin : ℝ} {u v : ℝ → C(closure Ω, ℝ)}
    (hsol : IsClassicalSolution Ω hΩ.isBounded J lam mu p q alpha beta u₀ v₀
      (T_fin : WithTop ℝ) u v)
    (hq : Quenches T_fin u v)
    (hp_eq : p - beta = 1) (hq_eq : q - alpha = 1) :
    let x_u : ℝ → closure Ω := fun t ↦ spatialMinPt hΩ.nonempty hΩ.isBounded (u t)
    let x_v : ℝ → closure Ω := fun t ↦ spatialMinPt hΩ.nonempty hΩ.isBounded (v t)
    let expU : ℝ := lam / ((1 + alpha) * lam + (1 + beta) * mu)
    let expV : ℝ := mu / ((1 + alpha) * lam + (1 + beta) * mu)
    AsympEquiv T_fin (fun t ↦ (T_fin - t) ^ expU) (fun t ↦ u t (x_u t)) ∧
    AsympEquiv T_fin (fun t ↦ (T_fin - t) ^ expV) (fun t ↦ v t (x_u t)) ∧
    AsympEquiv T_fin (fun t ↦ (T_fin - t) ^ expU) (fun t ↦ u t (x_v t)) ∧
    AsympEquiv T_fin (fun t ↦ (T_fin - t) ^ expV) (fun t ↦ v t (x_v t)) := by
  dsimp only
  have hp_ge : 1 ≤ p - beta := hp_eq.ge
  have hq_ge : 1 ≤ q - alpha := hq_eq.ge
  have hsim := ((quenching_dichotomy_ge_one hΩ hJ hp hsol hq
    (hq_ge.trans (le_max_right _ _))).2.2 ⟨hp_ge, hq_ge⟩).1
  have hsim' := (isSimultaneousQuenching_iff T_fin u v).mp hsim
  have hlim_u := tendsto_spatialMin_of_quenchesComponent hΩ hJ hp hsol hsim'.1
  have hlim_v_xu := tendsto_v_at_spatialMinPt_u_of_ge_one hΩ hJ hp hsol hq hp_ge hq_ge
  dsimp only at hlim_v_xu
  obtain ⟨D, _, hest⟩ := key_primitive_estimate hΩ hJ hp hsol
  have hpos_u : ∀ t ∈ Set.Ico 0 T_fin, 0 < u t (spatialMinPt hΩ.nonempty hΩ.isBounded (u t)) :=
    fun t ht ↦ hsol.u_pos (by rw [timeInterval_coe]; exact ht) _
  have hpos_v : ∀ t ∈ Set.Ico 0 T_fin, 0 < v t (spatialMinPt hΩ.nonempty hΩ.isBounded (u t)) :=
    fun t ht ↦ hsol.v_pos (by rw [timeInterval_coe]; exact ht) _
  have heq_pow_xu : AsympEquiv T_fin
      (fun t ↦ (u t (spatialMinPt hΩ.nonempty hΩ.isBounded (u t))) ^ mu)
      (fun t ↦ (v t (spatialMinPt hΩ.nonempty hΩ.isBounded (u t))) ^ lam) := by
    rw [asympEquiv_iff]
    refine ⟨Real.exp (-D), Real.exp_pos _, Real.exp D, Real.exp_pos _, 0,
      ⟨le_rfl, hq.pos_time⟩, fun t ht ↦ ?_⟩
    have he := abs_le.mp (hest t (by rwa [timeInterval_coe])
      (spatialMinPt hΩ.nonempty hΩ.isBounded (u t)))
    rw [hq_eq, hp_eq, primitivePsi_one_of_pos (hpos_u t ht),
      primitivePsi_one_of_pos (hpos_v t ht)] at he
    refine ⟨?_, ?_⟩
    · rw [Real.rpow_def_of_pos (hpos_u t ht), Real.rpow_def_of_pos (hpos_v t ht), ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    · rw [Real.rpow_def_of_pos (hpos_u t ht), Real.rpow_def_of_pos (hpos_v t ht), ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
  have hvp_xu : AsympEquiv T_fin
      (fun t ↦ (spatialMin (u t)) ^ (-p * mu / lam))
      (fun t ↦ (v t (spatialMinPt hΩ.nonempty hΩ.isBounded (u t))) ^ (-p)) := by
    have hpow := heq_pow_xu.rpow_of_nonpos (neg_nonpos.mpr (div_nonneg hp.p_pos.le hp.lam_pos.le))
      ⟨0, ⟨le_rfl, hq.pos_time⟩, fun t ht ↦ Real.rpow_pos_of_pos (hpos_u t ht) _⟩
      ⟨0, ⟨le_rfl, hq.pos_time⟩, fun t ht ↦ Real.rpow_pos_of_pos (hpos_v t ht) _⟩
    refine (hpow.congr_left ⟨0, ⟨le_rfl, hq.pos_time⟩, fun t ht ↦ ?_⟩).congr_right
      ⟨0, ⟨le_rfl, hq.pos_time⟩, fun t ht ↦ ?_⟩
    · rw [← Real.rpow_mul (hpos_u t ht).le, spatialMinPt_spec hΩ.nonempty hΩ.isBounded (u t)]
      congr 1; ring
    · rw [← Real.rpow_mul (hpos_v t ht).le]
      congr 1; field_simp [hp.lam_pos.ne']
  obtain ⟨t₁, ht₁, hrhs_u⟩ := rhs_u_asymp_at_spatialMinPt hΩ hJ hp hsol hq.pos_time hlim_u hlim_v_xu
  dsimp only at hrhs_u
  rw [asympEquiv_iff] at hvp_xu
  rcases hvp_xu with ⟨C₁, hC₁, C₂, hC₂, t₂, ht₂, hvp_bd⟩
  let denom : ℝ := (1 + alpha) * lam + (1 + beta) * mu
  have hdenom : 0 < denom := by
    have ha1 : 0 < 1 + alpha := by linarith [hp.alpha_pos]
    have hb1 : 0 < 1 + beta := by linarith [hp.beta_pos]
    dsimp [denom]; positivity [hp.lam_pos, hp.mu_pos]
  let γ : ℝ := denom / lam
  have hγ : 0 < γ := div_pos hdenom hp.lam_pos
  have hp_id : p = 1 + beta := by linarith
  have hγ_id : γ - 1 - p * mu / lam = alpha := by
    dsimp [γ, denom]; rw [hp_id]; field_simp [hp.lam_pos.ne']; ring
  let t₀ : ℝ := max t₁ t₂
  have ht₀ : t₀ ∈ Set.Ico 0 T_fin := ⟨le_max_of_le_left ht₁.1, max_lt ht₁.2 ht₂.2⟩
  let B₁ : ℝ := γ * (lam / 2) * C₁
  let B₂ : ℝ := γ * (3 * lam / 2) * C₂
  have hB₁ : 0 < B₁ := by positivity [hp.lam_pos]
  have hB₂ : 0 < B₂ := by positivity [hp.lam_pos]
  have hrhs_pow : ∀ t ∈ Set.Ico t₀ T_fin,
      let x_u := spatialMinPt hΩ.nonempty hΩ.isBounded (u t);
      -B₂ ≤ γ * (spatialMin (u t)) ^ (γ - 1) *
        (nonlocalDiff Ω J (u t) x_u - lam * (v t x_u) ^ (-p) * (u t x_u) ^ (-alpha)) ∧
      γ * (spatialMin (u t)) ^ (γ - 1) *
        (nonlocalDiff Ω J (u t) x_u - lam * (v t x_u) ^ (-p) * (u t x_u) ^ (-alpha)) ≤ -B₁ := by
    intro t ht x_u
    have ht1 : t ∈ Set.Ico t₁ T_fin := ⟨(le_max_left _ _).trans ht.1, ht.2⟩
    have ht2 : t ∈ Set.Ico t₂ T_fin := ⟨(le_max_right _ _).trans ht.1, ht.2⟩
    have hm_pos : 0 < spatialMin (u t) :=
      spatialMin_pos_of_pos hΩ.nonempty hΩ.isBounded (u t)
        (hsol.u_pos (by rw [timeInterval_coe]; exact ⟨ht₀.1.trans ht.1, ht.2⟩))
    have hx_eq : u t x_u = spatialMin (u t) := spatialMinPt_spec hΩ.nonempty hΩ.isBounded (u t)
    have hpre_nn : 0 ≤ γ * (spatialMin (u t)) ^ (γ - 1) :=
      mul_nonneg hγ.le (Real.rpow_nonneg hm_pos.le _)
    have hmul_lo := mul_le_mul_of_nonneg_left (hrhs_u t ht1).1 hpre_nn
    have hmul_hi := mul_le_mul_of_nonneg_left (hrhs_u t ht1).2 hpre_nn
    have hcancel : (spatialMin (u t)) ^ (γ - 1) *
        ((spatialMin (u t)) ^ (-p * mu / lam) * (spatialMin (u t)) ^ (-alpha)) = 1 := by
      rw [← Real.rpow_add hm_pos, ← Real.rpow_add hm_pos]
      have hexp : γ - 1 + (-p * mu / lam + -alpha) = 0 := by
        calc γ - 1 + (-p * mu / lam + -alpha) = (γ - 1 - p * mu / lam) - alpha := by ring
          _ = alpha - alpha := by rw [hγ_id]
          _ = 0 := sub_self alpha
      rw [hexp, Real.rpow_zero]
    have hvp1 := (hvp_bd t ht2).1
    have hvp2 := (hvp_bd t ht2).2
    have hup_nn : 0 ≤ (spatialMin (u t)) ^ (-alpha) := Real.rpow_nonneg hm_pos.le _
    refine ⟨?_, ?_⟩
    · calc -B₂ = -B₂ * ((spatialMin (u t)) ^ (γ - 1) *
              ((spatialMin (u t)) ^ (-p * mu / lam) * (spatialMin (u t)) ^ (-alpha))) := by
            rw [hcancel, mul_one]
        _ = γ * (spatialMin (u t)) ^ (γ - 1) *
              (-(3 * lam / 2) * (C₂ * (spatialMin (u t)) ^ (-p * mu / lam)) *
                (spatialMin (u t)) ^ (-alpha)) := by
            dsimp [B₂]; ring
        _ ≤ γ * (spatialMin (u t)) ^ (γ - 1) *
              (-(3 * lam / 2) * (v t x_u) ^ (-p) * (u t x_u) ^ (-alpha)) := by
            refine mul_le_mul_of_nonneg_left ?_ hpre_nn
            rw [hx_eq]
            nlinarith [mul_le_mul_of_nonneg_right hvp2 hup_nn, hp.lam_pos]
        _ ≤ _ := hmul_lo
    · calc _ ≤ γ * (spatialMin (u t)) ^ (γ - 1) *
              (-(lam / 2) * (v t x_u) ^ (-p) * (u t x_u) ^ (-alpha)) := hmul_hi
        _ ≤ γ * (spatialMin (u t)) ^ (γ - 1) *
              (-(lam / 2) * (C₁ * (spatialMin (u t)) ^ (-p * mu / lam)) *
                (spatialMin (u t)) ^ (-alpha)) := by
            refine mul_le_mul_of_nonneg_left ?_ hpre_nn
            rw [hx_eq]
            nlinarith [mul_le_mul_of_nonneg_right hvp1 hup_nn, hp.lam_pos]
        _ = -B₁ * ((spatialMin (u t)) ^ (γ - 1) *
              ((spatialMin (u t)) ^ (-p * mu / lam) * (spatialMin (u t)) ^ (-alpha))) := by
            dsimp [B₁]; ring
        _ = -B₁ := by rw [hcancel, mul_one]
  have hu_min_rate := asympEquiv_spatialMin_rpow_of_rhs_bounds hΩ hsol hlim_u
    hγ hB₁ hB₂ ht₀ hrhs_pow
  have h1γ : (1 : ℝ) / γ = lam / denom := by dsimp [γ]; rw [one_div_div]
  rw [h1γ] at hu_min_rate
  have hu_xu_rate : AsympEquiv T_fin (fun t ↦ (T_fin - t) ^ (lam / denom))
      (fun t ↦ u t (spatialMinPt hΩ.nonempty hΩ.isBounded (u t))) :=
    hu_min_rate.congr_right ⟨0, ⟨le_rfl, hq.pos_time⟩, fun t _ ↦
      (spatialMinPt_spec hΩ.nonempty hΩ.isBounded (u t)).symm⟩
  have hv_xu_rate : AsympEquiv T_fin (fun t ↦ (T_fin - t) ^ (mu / denom))
      (fun t ↦ v t (spatialMinPt hΩ.nonempty hΩ.isBounded (u t))) := by
    have hpow := heq_pow_xu.rpow_of_nonneg (one_div_nonneg.mpr hp.lam_pos.le)
      ⟨0, ⟨le_rfl, hq.pos_time⟩, fun t ht ↦ Real.rpow_nonneg (hpos_u t ht).le _⟩
      ⟨0, ⟨le_rfl, hq.pos_time⟩, fun t ht ↦ Real.rpow_nonneg (hpos_v t ht).le _⟩
    have hpow' : AsympEquiv T_fin
        (fun t ↦ (u t (spatialMinPt hΩ.nonempty hΩ.isBounded (u t))) ^ (mu / lam))
        (fun t ↦ v t (spatialMinPt hΩ.nonempty hΩ.isBounded (u t))) := by
      refine (hpow.congr_left ⟨0, ⟨le_rfl, hq.pos_time⟩, fun t ht ↦ ?_⟩).congr_right
        ⟨0, ⟨le_rfl, hq.pos_time⟩, fun t ht ↦ ?_⟩
      · rw [← Real.rpow_mul (hpos_u t ht).le]; congr 1; field_simp [hp.lam_pos.ne']
      · rw [← Real.rpow_mul (hpos_v t ht).le, mul_one_div_cancel hp.lam_pos.ne', Real.rpow_one]
    have hpow_T := hu_xu_rate.rpow_of_nonneg (div_nonneg hp.mu_pos.le hp.lam_pos.le)
      ⟨0, ⟨le_rfl, hq.pos_time⟩, fun t ht ↦ Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _⟩
      ⟨0, ⟨le_rfl, hq.pos_time⟩, fun t ht ↦ (hpos_u t ht).le⟩
    refine (hpow_T.trans hpow').congr_left ⟨0, ⟨le_rfl, hq.pos_time⟩, fun t ht ↦ ?_⟩
    rw [← Real.rpow_mul (sub_nonneg.mpr ht.2.le)]
    congr 1; field_simp [hp.lam_pos.ne', hdenom.ne']
  -- Rates along x_v(t) via key_primitive_estimate and sandwiching:
  have hpos_u_xv : ∀ t ∈ Set.Ico 0 T_fin, 0 < u t (spatialMinPt hΩ.nonempty hΩ.isBounded (v t)) :=
    fun t ht ↦ hsol.u_pos (by rw [timeInterval_coe]; exact ht) _
  have hpos_v_xv : ∀ t ∈ Set.Ico 0 T_fin, 0 < v t (spatialMinPt hΩ.nonempty hΩ.isBounded (v t)) :=
    fun t ht ↦ hsol.v_pos (by rw [timeInterval_coe]; exact ht) _
  have heq_pow_xv : AsympEquiv T_fin
      (fun t ↦ (u t (spatialMinPt hΩ.nonempty hΩ.isBounded (v t))) ^ mu)
      (fun t ↦ (v t (spatialMinPt hΩ.nonempty hΩ.isBounded (v t))) ^ lam) := by
    rw [asympEquiv_iff]
    refine ⟨Real.exp (-D), Real.exp_pos _, Real.exp D, Real.exp_pos _, 0,
      ⟨le_rfl, hq.pos_time⟩, fun t ht ↦ ?_⟩
    have he := abs_le.mp (hest t (by rwa [timeInterval_coe])
      (spatialMinPt hΩ.nonempty hΩ.isBounded (v t)))
    rw [hq_eq, hp_eq, primitivePsi_one_of_pos (hpos_u_xv t ht),
      primitivePsi_one_of_pos (hpos_v_xv t ht)] at he
    refine ⟨?_, ?_⟩
    · rw [Real.rpow_def_of_pos (hpos_u_xv t ht), Real.rpow_def_of_pos (hpos_v_xv t ht),
        ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    · rw [Real.rpow_def_of_pos (hpos_u_xv t ht), Real.rpow_def_of_pos (hpos_v_xv t ht),
        ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
  have hu_of_v_xv : AsympEquiv T_fin
      (fun t ↦ (v t (spatialMinPt hΩ.nonempty hΩ.isBounded (v t))) ^ (lam / mu))
      (fun t ↦ u t (spatialMinPt hΩ.nonempty hΩ.isBounded (v t))) := by
    have hpow := heq_pow_xv.symm.rpow_of_nonneg (one_div_nonneg.mpr hp.mu_pos.le)
      ⟨0, ⟨le_rfl, hq.pos_time⟩, fun t ht ↦ Real.rpow_nonneg (hpos_v_xv t ht).le _⟩
      ⟨0, ⟨le_rfl, hq.pos_time⟩, fun t ht ↦ Real.rpow_nonneg (hpos_u_xv t ht).le _⟩
    refine (hpow.congr_left ⟨0, ⟨le_rfl, hq.pos_time⟩, fun t ht ↦ ?_⟩).congr_right
      ⟨0, ⟨le_rfl, hq.pos_time⟩, fun t ht ↦ ?_⟩
    · rw [← Real.rpow_mul (hpos_v_xv t ht).le]; congr 1; field_simp [hp.mu_pos.ne']
    · rw [← Real.rpow_mul (hpos_u_xv t ht).le, mul_one_div_cancel hp.mu_pos.ne', Real.rpow_one]
  have hv_xv_rate : AsympEquiv T_fin (fun t ↦ (T_fin - t) ^ (mu / denom))
      (fun t ↦ v t (spatialMinPt hΩ.nonempty hΩ.isBounded (v t))) := by
    rw [asympEquiv_iff] at hv_xu_rate hu_min_rate hu_of_v_xv ⊢
    rcases hv_xu_rate with ⟨D₁, hD₁, D₂, hD₂, s₁, hs₁, hv_xu_bd⟩
    rcases hu_min_rate with ⟨E₁, hE₁, E₂, hE₂, s₂, hs₂, hu_min_bd⟩
    rcases hu_of_v_xv with ⟨F₁, hF₁, F₂, hF₂, s₃, hs₃, huv_bd⟩
    let s₀ : ℝ := max s₁ (max s₂ s₃)
    have hs₀ : s₀ ∈ Set.Ico 0 T_fin :=
      ⟨le_max_of_le_left hs₁.1, max_lt hs₁.2 (max_lt hs₂.2 hs₃.2)⟩
    refine ⟨(E₁ / F₂) ^ (mu / lam), Real.rpow_pos_of_pos (div_pos hE₁ hF₂) _,
      D₂, hD₂, s₀, hs₀, fun t ht ↦ ?_⟩
    have ht1 : t ∈ Set.Ico s₁ T_fin := ⟨(le_max_left _ _).trans ht.1, ht.2⟩
    have ht2 : t ∈ Set.Ico s₂ T_fin :=
      ⟨((le_max_left _ _).trans (le_max_right _ _)).trans ht.1, ht.2⟩
    have ht3 : t ∈ Set.Ico s₃ T_fin :=
      ⟨((le_max_right _ _).trans (le_max_right _ _)).trans ht.1, ht.2⟩
    have ht_ico : t ∈ Set.Ico 0 T_fin := ⟨hs₀.1.trans ht.1, ht.2⟩
    refine ⟨?_, ?_⟩
    · have h_chain : E₁ * (T_fin - t) ^ (lam / denom) ≤
          F₂ * (v t (spatialMinPt hΩ.nonempty hΩ.isBounded (v t))) ^ (lam / mu) := by
        calc E₁ * (T_fin - t) ^ (lam / denom) ≤ spatialMin (u t) := (hu_min_bd t ht2).1
          _ ≤ u t (spatialMinPt hΩ.nonempty hΩ.isBounded (v t)) :=
              spatialMin_le hΩ.isBounded (u t) _
          _ ≤ F₂ * (v t (spatialMinPt hΩ.nonempty hΩ.isBounded (v t))) ^ (lam / mu) :=
              (huv_bd t ht3).2
      have hdiv : (E₁ / F₂) * (T_fin - t) ^ (lam / denom) ≤
          (v t (spatialMinPt hΩ.nonempty hΩ.isBounded (v t))) ^ (lam / mu) := by
        rw [div_mul_eq_mul_div, div_le_iff₀' hF₂]
        exact h_chain
      have hpow_le := Real.rpow_le_rpow
        (mul_nonneg (div_nonneg hE₁.le hF₂.le) (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _))
        hdiv (div_nonneg hp.mu_pos.le hp.lam_pos.le)
      rw [Real.mul_rpow (div_nonneg hE₁.le hF₂.le) (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _),
        ← Real.rpow_mul (sub_nonneg.mpr ht.2.le),
        ← Real.rpow_mul (hpos_v_xv t ht_ico).le] at hpow_le
      have he_lhs : lam / denom * (mu / lam) = mu / denom := by
        field_simp [hp.lam_pos.ne', hdenom.ne']
      have he_rhs : lam / mu * (mu / lam) = 1 := by field_simp [hp.mu_pos.ne', hp.lam_pos.ne']
      rwa [he_lhs, he_rhs, Real.rpow_one] at hpow_le
    · calc v t (spatialMinPt hΩ.nonempty hΩ.isBounded (v t)) = spatialMin (v t) :=
            spatialMinPt_spec hΩ.nonempty hΩ.isBounded (v t)
        _ ≤ v t (spatialMinPt hΩ.nonempty hΩ.isBounded (u t)) :=
            spatialMin_le hΩ.isBounded (v t) _
        _ ≤ D₂ * (T_fin - t) ^ (mu / denom) := (hv_xu_bd t ht1).2
  have hu_xv_rate : AsympEquiv T_fin (fun t ↦ (T_fin - t) ^ (lam / denom))
      (fun t ↦ u t (spatialMinPt hΩ.nonempty hΩ.isBounded (v t))) := by
    have hpow := hv_xv_rate.rpow_of_nonneg (div_nonneg hp.lam_pos.le hp.mu_pos.le)
      ⟨0, ⟨le_rfl, hq.pos_time⟩, fun t ht ↦ Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _⟩
      ⟨0, ⟨le_rfl, hq.pos_time⟩, fun t ht ↦ (hpos_v_xv t ht).le⟩
    refine (hpow.trans hu_of_v_xv).congr_left ⟨0, ⟨le_rfl, hq.pos_time⟩, fun t ht ↦ ?_⟩
    rw [← Real.rpow_mul (sub_nonneg.mpr ht.2.le)]
    congr 1; field_simp [hp.mu_pos.ne', hdenom.ne']
  exact ⟨hu_xu_rate, hv_xu_rate, hu_xv_rate, hv_xv_rate⟩

end PowerLawSimultaneousRates

/-! ### Unconditional Non-Vacuity Witnesses -/

section NonVacuityWitnesses

private lemma exists_quenches_const_quarter {p q : ℝ} (hp_pos : 0 < p) (hq_pos : 0 < q)
    (h4p : (1 / 4 : ℝ) ^ p ≤ 1 / 2) (h4q : (1 / 4 : ℝ) ^ q ≤ 1 / 2) :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin 2))) (J : EuclideanSpace ℝ (Fin 2) → ℝ)
      (u₀ : C(closure Ω, ℝ)) (T_fin : ℝ) (u v : ℝ → C(closure Ω, ℝ))
      (hΩ : IsNonlocalDomain Ω),
      IsNonlocalKernel J ∧
      IsPosParams 1 1 p q 1 1 ∧
      IsClassicalSolution Ω hΩ.isBounded J 1 1 p q 1 1 u₀ u₀
        (T_fin : WithTop ℝ) u v ∧
      Quenches T_fin u v := by
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
  have hΩ : IsNonlocalDomain Ω := isNonlocalDomain_ball (by norm_num) 0 zero_lt_one
  let : CompactSpace (closure Ω) := hΩ.compactSpace_closure
  let J : EuclideanSpace ℝ (Fin 2) → ℝ := gaussianKernel (N := 2) 1
  have hJ : IsNonlocalKernel J := isNonlocalKernel_gaussian zero_lt_one
  have hp : IsPosParams 1 1 p q 1 1 := (isPosParams_iff 1 1 p q 1 1).mpr
    ⟨zero_lt_one, zero_lt_one, hp_pos, hq_pos, zero_lt_one, zero_lt_one⟩
  let u₀ : C(closure Ω, ℝ) := ContinuousMap.const (closure Ω) (1 / 4 : ℝ)
  have hpos₀ : ∀ x : closure Ω, 0 < u₀ x ∧ 0 < u₀ x := fun _ ↦
    ⟨by dsimp [u₀]; norm_num, by dsimp [u₀]; norm_num⟩
  have hwp := (afjWellPosednessHypothesis_iff Ω J 1 1 p q 1 1).mp
    (afjWellPosedness Ω J 1 1 p q 1 1)
  obtain ⟨T, u, v, hsol, hdich, -⟩ := hwp hΩ hJ hp u₀ u₀ hpos₀
  let x₀ : closure Ω := ⟨0, subset_closure (Metric.mem_ball_self zero_lt_one)⟩
  have hu₀_norm : ‖u₀‖ ≤ 1 :=
    (ContinuousMap.norm_le u₀ zero_le_one).mpr fun _ ↦ by dsimp [u₀]; norm_num
  have hhalf : (1 : ℝ) / ((max 1 ‖u₀‖) ^ (1 + 1 : ℝ) + 1) = 1 / 2 := by
    rw [max_eq_left hu₀_norm, Real.one_rpow]
    norm_num
  have h_small_u : u₀ x₀ ≤ (1 / ((max 1 ‖u₀‖) ^ (1 + 1 : ℝ) + 1)) ^ (1 / q) := by
    rw [hhalf]
    have hpow := Real.rpow_le_rpow (by positivity) h4q (one_div_nonneg.mpr hq_pos.le)
    rw [← Real.rpow_mul (by norm_num), mul_one_div_cancel hq_pos.ne', Real.rpow_one] at hpow
    simpa [u₀] using hpow
  have h_small_v : u₀ x₀ ≤ (1 / ((max 1 ‖u₀‖) ^ (1 + 1 : ℝ) + 1)) ^ (1 / p) := by
    rw [hhalf]
    have hpow := Real.rpow_le_rpow (by positivity) h4p (one_div_nonneg.mpr hp_pos.le)
    rw [← Real.rpow_mul (by norm_num), mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hpow
    simpa [u₀] using hpow
  have hT_le := (finite_time_quenching_of_small_point hΩ hJ hp zero_lt_one x₀
    h_small_u h_small_v hsol).2.2
  rcases hdich with rfl | ⟨T_fin, rfl, hq⟩
  · exact absurd hT_le (not_le_of_gt (WithTop.coe_lt_top _))
  · exact ⟨Ω, J, u₀, T_fin, u, v, hΩ, hJ, hp, hsol, hq⟩

/-- Unconditional non-vacuity witness for `simultaneous_quenching_rate_case_i`, constructed on
the unit ball $B_1(0) \subset \mathbb{R}^2$ with the standard Gaussian kernel, parameters
$(\lambda, \mu, p, q, \alpha, \beta) = (1, 1, 3, 3, 1, 1)$, and constant initial data
$u_0 = v_0 \equiv 1/4$. -/
theorem simultaneous_quenching_rate_case_i_nonvacuous :
    ∃ (N : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin N))) (J : EuclideanSpace ℝ (Fin N) → ℝ)
      (lam mu p q alpha beta : ℝ) (u₀ v₀ : C(closure Ω, ℝ)) (T_fin : ℝ)
      (u v : ℝ → C(closure Ω, ℝ)),
      ∃ (hΩ : IsNonlocalDomain Ω),
        IsNonlocalKernel J ∧
        IsPosParams lam mu p q alpha beta ∧
        IsClassicalSolution Ω hΩ.isBounded J lam mu p q alpha beta u₀ v₀
          (T_fin : WithTop ℝ) u v ∧
        Quenches T_fin u v ∧
        1 < p - beta ∧
        1 < q - alpha := by
  have h4 : (1 / 4 : ℝ) ^ (3 : ℝ) ≤ 1 / 2 := by
    rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
    norm_num
  obtain ⟨Ω, J, u₀, T_fin, u, v, hΩ, hJ, hp, hsol, hq⟩ :=
    exists_quenches_const_quarter (by norm_num) (by norm_num) h4 h4
  exact ⟨2, Ω, J, 1, 1, 3, 3, 1, 1, u₀, u₀, T_fin, u, v, hΩ, hJ, hp, hsol, hq,
    by norm_num, by norm_num⟩

/-- Unconditional non-vacuity witness for `simultaneous_quenching_rate_case_iv`, constructed on
the unit ball $B_1(0) \subset \mathbb{R}^2$ with the standard Gaussian kernel, parameters
$(\lambda, \mu, p, q, \alpha, \beta) = (1, 1, 2, 2, 1, 1)$, and constant initial data
$u_0 = v_0 \equiv 1/4$. -/
theorem simultaneous_quenching_rate_case_iv_nonvacuous :
    ∃ (N : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin N))) (J : EuclideanSpace ℝ (Fin N) → ℝ)
      (lam mu p q alpha beta : ℝ) (u₀ v₀ : C(closure Ω, ℝ)) (T_fin : ℝ)
      (u v : ℝ → C(closure Ω, ℝ)),
      ∃ (hΩ : IsNonlocalDomain Ω),
        IsNonlocalKernel J ∧
        IsPosParams lam mu p q alpha beta ∧
        IsClassicalSolution Ω hΩ.isBounded J lam mu p q alpha beta u₀ v₀
          (T_fin : WithTop ℝ) u v ∧
        Quenches T_fin u v ∧
        p - beta = 1 ∧
        q - alpha = 1 := by
  have h4 : (1 / 4 : ℝ) ^ (2 : ℝ) ≤ 1 / 2 := by
    rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
    norm_num
  obtain ⟨Ω, J, u₀, T_fin, u, v, hΩ, hJ, hp, hsol, hq⟩ :=
    exists_quenches_const_quarter (by norm_num) (by norm_num) h4 h4
  exact ⟨2, Ω, J, 1, 1, 2, 2, 1, 1, u₀, u₀, T_fin, u, v, hΩ, hJ, hp, hsol, hq,
    by norm_num, by norm_num⟩

end NonVacuityWitnesses

end Papers.arxiv_2512_13291
