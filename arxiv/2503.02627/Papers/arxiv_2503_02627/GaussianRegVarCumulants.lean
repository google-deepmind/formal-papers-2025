module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Mastrilli, "Asymptotic fluctuations
   of smooth linear statistics of independently perturbed lattices", arXiv:2503.02627,
   https://arxiv.org/abs/2503.02627. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_02627.GaussianDimTwoL2
public import Papers.arxiv_2503_02627.GaussianDimThreeHeavyTail

import PaperLib.Probability.Moments.MultivariateCumulant.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Papers.arxiv_2503_02627.PartitionCombinatorics

/-!
# Higher Cumulant Bounds Under Regularly Varying Characteristic Functions

Formalizes the measurable slowly varying surrogate construction and the critical-exponent
($\alpha = d$) cumulant bound Eq. (25) (`|\kappa_m(T_r^0)| \le C_m L(1/r) +
O(r^{-1})`) from the regularly varying characteristic-function subsection
of Gabriel Mastrilli, *Asymptotic fluctuations of smooth linear statistics of independently
perturbed lattices*, `arXiv:2503.02627v1`, using standard Lean axioms.

## Main declarations

- `Papers.arxiv_2503_02627.exists_measurable_slowlyVarying_of_hasCharFunRadialAsymptotic`:
  extracts a Borel measurable slowly varying surrogate $L_1 \sim L$ at $0^+$ from
  `HasCharFunRadialAsymptotic`.
- `Papers.arxiv_2503_02627.tendsto_rpow_neg_div_slowlyVarying_inv`:
  for any $\varepsilon > 0$, $r^{-\varepsilon} / L(1/r) \to 0$ as $r \to \infty$ under
  `HasCharFunRadialAsymptotic`.
- `Papers.arxiv_2503_02627.diagCumulant_regVar_eq_dim_bound`:
  critical-exponent bound $|\kappa_m(T_r^0)| \le C_1 L(1/r) + C_2 r^{-1}$ for $m \ge 3$ and
  $\alpha = d$ (Eq. (25)).
- `Papers.arxiv_2503_02627.tendsto_diagCumulant_regVar_eq_dim_zero`:
  vanishing of rescaled cumulants $\kappa_m(L(1/r)^{-1/2}(T_r^0 - r^d \int f)) \to 0$ ($m \ge 3$)
  when $\alpha = d$ and $L(u) \to \infty$ as $u \to 0^+$.
-/

public section

namespace Papers.arxiv_2503_02627

open Asymptotics Complex Filter MeasureTheory ProbabilityTheory Set
open scoped Asymptotics ENNReal FourierTransform NNReal Real RealInnerProductSpace SchwartzMap
  Topology

private abbrev UnivPart (m : ℕ) := Finpartition (Finset.univ : Finset (Fin m))
private noncomputable def partWtC (n : ℕ) : ℂ := (-1 : ℂ) ^ (n - 1) * ((n - 1).factorial : ℂ)

private lemma tendsto_norm_nhdsNE_zero_euc (d : ℕ) :
    Tendsto (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖) (𝓝[≠] 0) (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_nhdsWithin_of_tendsto_nhds
    (by simpa using continuous_norm.tendsto (0 : EuclideanSpace ℝ (Fin d))),
    eventually_mem_nhdsWithin.mono fun _ hy ↦ norm_pos_iff.mpr hy⟩

/-! ### 1. Measurable Slowly Varying Surrogate -/

/-- Extracts a Borel measurable slowly varying function $L_1$ equivalent to $L$ at $0^+$ from
`HasCharFunRadialAsymptotic (perturbationCharFun X P) α L` by restricting $1 - \mathrm{Re}\,\varphi$
along a unit coordinate ray. -/
theorem exists_measurable_slowlyVarying_of_hasCharFunRadialAsymptotic {d : ℕ} (hd : 1 ≤ d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : AEMeasurable X P)
    {α : ℝ} {L : ℝ → ℝ} (hL : IsSlowlyVaryingAtZero L)
    (hφ : HasCharFunRadialAsymptotic (perturbationCharFun X P) α L) :
    ∃ L₁ : ℝ → ℝ, Measurable L₁ ∧ IsSlowlyVaryingAtZero L₁ ∧
      Tendsto (fun u : ℝ ↦ L₁ u / L u) (𝓝[>] 0) (𝓝 1) ∧
      HasCharFunRadialAsymptotic (perturbationCharFun X P) α L₁ := by
  let φ := perturbationCharFun X P
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_ne : e₀ ≠ 0 := by intro h; simp [h] at he₀_norm
  have hφ_cont := continuous_perturbationCharFun P hX
  let L₁ : ℝ → ℝ := fun u ↦ if 0 < u then (1 - (φ (u • e₀)).re) / u ^ α else 1
  have hL₁_meas : Measurable L₁ := by
    refine Measurable.ite measurableSet_Ioi ?_ measurable_const
    exact (continuous_const.sub (Complex.continuous_re.comp
      (hφ_cont.comp (continuous_id.smul continuous_const)))).measurable.div
        (measurable_id.pow_const α)
  have hray : Tendsto (fun u : ℝ ↦ u • e₀) (𝓝[>] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_nhdsWithin_of_tendsto_nhds (by
      simpa [zero_smul] using (by fun_prop : Continuous fun u : ℝ ↦ u • e₀).tendsto (0 : ℝ)),
      eventually_mem_nhdsWithin.mono fun u (hu : 0 < u) ↦ smul_ne_zero hu.ne' he₀_ne⟩
  have hratio : Tendsto (fun u : ℝ ↦ L₁ u / L u) (𝓝[>] 0) (𝓝 1) := by
    have hre := (Complex.continuous_re.tendsto 1).comp ((hasCharFunRadialAsymptotic_iff.mp hφ).comp
      hray)
    rw [Complex.one_re] at hre
    refine hre.congr' (eventually_mem_nhdsWithin.mono fun u (hu : 0 < u) ↦ ?_)
    dsimp only [Function.comp_apply, L₁, φ]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hu h, norm_smul, he₀_norm, mul_one,
      Real.norm_of_nonneg hu.le, Complex.div_ofReal_re, Complex.sub_re, Complex.one_re, div_div,
      mul_comm (u ^ α) (L u)]
  have hL₁_sv : IsSlowlyVaryingAtZero L₁ := by
    rw [isSlowlyVaryingAtZero_iff_isSlowlyVarying_inv]
    have hL_inv := isSlowlyVaryingAtZero_iff_isSlowlyVarying_inv.mp hL
    exact hL_inv.of_isEquivalent ((isEquivalent_iff_tendsto_one hL_inv.eventually_ne_zero).mpr
      (hratio.comp tendsto_inv_atTop_nhdsGT_zero))
  have hφ₁ : HasCharFunRadialAsymptotic φ α L₁ := by
    rw [hasCharFunRadialAsymptotic_iff]
    have hinv_ratio : Tendsto (fun k : EuclideanSpace ℝ (Fin d) ↦ ((L ‖k‖ / L₁ ‖k‖ : ℝ) : ℂ))
        (𝓝[≠] 0) (𝓝 1) := by
      have h := (hratio.comp (tendsto_norm_nhdsNE_zero_euc d)).inv₀ one_ne_zero
      rw [inv_one] at h
      have h2 := (Complex.continuous_ofReal.tendsto 1).comp
        (h.congr fun k ↦ inv_div (L₁ ‖k‖) (L ‖k‖))
      rwa [Complex.ofReal_one] at h2
    have hprod := (hasCharFunRadialAsymptotic_iff.mp hφ).mul hinv_ratio
    rw [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [(tendsto_norm_nhdsNE_zero_euc d).eventually hL.eventually_pos,
      (tendsto_norm_nhdsNE_zero_euc d).eventually hL₁_sv.eventually_pos,
      eventually_mem_nhdsWithin] with k hLk hL₁k hk
    have hka_ne : ((‖k‖ ^ α : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (norm_pos_iff.mpr hk) α).ne'
    have hLk_ne : (L ‖k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hLk.ne'
    have hL₁k_ne : (L₁ ‖k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL₁k.ne'
    dsimp only [φ]; push_cast; field_simp [hLk_ne, hL₁k_ne, hka_ne]
  exact ⟨L₁, hL₁_meas, hL₁_sv, hratio, hφ₁⟩

/-- For every $\varepsilon > 0$, $r^{-\varepsilon} / L(1/r) \to 0$ as $r \to \infty$ whenever $L$
is slowly varying at $0^+$ and satisfies `HasCharFunRadialAsymptotic`. -/
theorem tendsto_rpow_neg_div_slowlyVarying_inv {d : ℕ} (hd : 1 ≤ d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : AEMeasurable X P)
    {α : ℝ} {L : ℝ → ℝ} (hL : IsSlowlyVaryingAtZero L)
    (hφ : HasCharFunRadialAsymptotic (perturbationCharFun X P) α L)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun r : ℝ ↦ r ^ (-ε) / L r⁻¹) atTop (𝓝 0) := by
  obtain ⟨L₁, hL₁_meas, hL₁_sv, hratio, _⟩ :=
    exists_measurable_slowlyVarying_of_hasCharFunRadialAsymptotic hd hX hL hφ
  have h1 : Tendsto (fun r : ℝ ↦ r ^ (-ε) / L₁ r⁻¹) atTop (𝓝 0) :=
    ((isSlowlyVaryingAtZero_iff_isSlowlyVarying_inv.mp
      hL₁_sv).inv.tendsto_rpow_neg_mul_nhds_zero (hL₁_meas.comp measurable_inv).inv hε).congr
      fun r ↦ div_eq_mul_inv (r ^ (-ε)) (L₁ r⁻¹)
  have hprod := (hratio.comp tendsto_inv_atTop_nhdsGT_zero).mul h1
  rw [mul_zero] at hprod
  refine hprod.congr' ?_
  filter_upwards [tendsto_inv_atTop_nhdsGT_zero.eventually hL.eventually_pos,
    tendsto_inv_atTop_nhdsGT_zero.eventually hL₁_sv.eventually_pos] with r hLr hL₁r
  dsimp only [Function.comp_apply]; field_simp [hLr.ne', hL₁r.ne']

/-! ### 2. Single-Factor $L^1$ Bound and Critical-Exponent Cumulant Estimate -/

private lemma rpow_le_one_add_pow {t p : ℝ} {K : ℕ} (ht : 0 ≤ t) (hp0 : 0 ≤ p) (hpK : p ≤ (K : ℝ)) :
    t ^ p ≤ 1 + t ^ K := by
  rcases le_total t 1 with ht1 | ht1
  · exact (Real.rpow_le_one ht ht1 hp0).trans (le_add_of_nonneg_right (pow_nonneg ht K))
  · exact ((Real.rpow_le_rpow_of_exponent_le ht1 hpK).trans_eq (Real.rpow_natCast t K)).trans
      (le_add_of_nonneg_left zero_le_one)

private lemma exists_punctured_bound_regVar {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℂ} {α : ℝ}
    {L : ℝ → ℝ} (hL : IsSlowlyVaryingAtZero L) (hφ : HasCharFunRadialAsymptotic φ α L) :
    ∃ δ > 0, ∀ k : EuclideanSpace ℝ (Fin d), k ≠ 0 → ‖k‖ < δ →
      0 < L ‖k‖ ∧ ‖φ k - 1‖ ≤ 2 * L ‖k‖ * ‖k‖ ^ α := by
  have hnorm_lim : Tendsto (fun k : EuclideanSpace ℝ (Fin d) ↦
      ‖(1 - φ k) / ((L ‖k‖ * ‖k‖ ^ α : ℝ) : ℂ)‖) (𝓝[≠] 0) (𝓝 1) := by
    have h := (continuous_norm.tendsto (1 : ℂ)).comp (hasCharFunRadialAsymptotic_iff.mp hφ)
    rwa [norm_one] at h
  have hev := ((tendsto_norm_nhdsNE_zero_euc d).eventually hL.eventually_pos).and
    (hnorm_lim.eventually (gt_mem_nhds one_lt_two))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev)
  refine ⟨δ, hδ_pos, fun k hk hknorm ↦ ?_⟩
  obtain ⟨hLk, hdiv⟩ := hδ (by simpa [dist_zero_right] using hknorm) hk
  have hpos : 0 < L ‖k‖ * ‖k‖ ^ α := mul_pos hLk (Real.rpow_pos_of_pos (norm_pos_iff.mpr hk) α)
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le, div_lt_iff₀ hpos] at hdiv
  rw [norm_sub_rev]; exact ⟨hLk, by linarith⟩

private lemma integral_norm_fourier_mul_charFun_sub_one_le {d : ℕ} (hd : 1 ≤ d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : AEMeasurable X P)
    {L₁ : ℝ → ℝ} (hL₁_sv : IsSlowlyVaryingAtZero L₁) (hL₁_meas : Measurable L₁)
    (hφ₁ : HasCharFunRadialAsymptotic (perturbationCharFun X P) (d : ℝ) L₁)
    (g : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) :
    ∃ A ≥ 0, ∃ B ≥ 0, ∃ R ≥ (1 : ℝ), ∀ r ≥ R,
      ∫ y : EuclideanSpace ℝ (Fin d),
          ‖fourierPaperReal g y‖ * ‖perturbationCharFun X P (r⁻¹ • y) - 1‖ ≤
        A * (L₁ r⁻¹ / r ^ d) + B / r ^ (d + 1) := by
  let φ := perturbationCharFun X P
  have hφ_cont := continuous_perturbationCharFun P hX
  obtain ⟨b, hb_pos, C_L, hCL_pos, q, hq_pos, r₀, hr₀_pos, hslwy⟩ :=
    prop_slwy_max_euclidean d hL₁_sv hL₁_meas
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := exists_punctured_bound_regVar hL₁_sv hφ₁
  let δ : ℝ := min δ₀ b
  have hδ_pos : 0 < δ := lt_min hδ₀_pos hb_pos
  let K : ℕ := ⌈q⌉₊ + d + 1
  have hqK : q + (d : ℝ) ≤ (K : ℝ) := by
    have := Nat.le_ceil q; push_cast [K]; linarith
  have hd_half_nn : (0 : ℝ) ≤ (d : ℝ) - 1 / 2 := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hd_half_K : (d : ℝ) - 1 / 2 ≤ (K : ℝ) := by push_cast [K]; linarith
  let I₀ : ℝ := ∫ y : EuclideanSpace ℝ (Fin d), ‖fourierPaperReal g y‖
  let I_K : ℝ := ∫ y : EuclideanSpace ℝ (Fin d), ‖y‖ ^ K * ‖fourierPaperReal g y‖
  let I_d1 : ℝ := ∫ y : EuclideanSpace ℝ (Fin d), ‖y‖ ^ (d + 1) * ‖fourierPaperReal g y‖
  have hI₀_int : Integrable (fun y ↦ ‖fourierPaperReal g y‖) volume := by
    simpa using integrable_pow_mul_norm_fourierPaperReal_schwartz g 0
  have hIK_int := integrable_pow_mul_norm_fourierPaperReal_schwartz g K
  have hId1_int := integrable_pow_mul_norm_fourierPaperReal_schwartz g (d + 1)
  refine ⟨2 * C_L * (I₀ + I_K), by positivity, 2 / δ ^ (d + 1) * I_d1, by positivity,
    max r₀ 1, le_max_right _ _, fun r hr ↦ ?_⟩
  have hr_r₀ : r₀ ≤ r := (le_max_left _ _).trans hr
  have hr1 : 1 ≤ r := (le_max_right _ _).trans hr
  have hr_pos : 0 < r := zero_lt_one.trans_le hr1
  have hL₁r_pos : 0 < L₁ r⁻¹ := by simpa only [one_div] using (hslwy r hr_r₀).1
  let c₁ : ℝ := 2 * C_L * (L₁ r⁻¹ / r ^ d)
  let c₂ : ℝ := 2 / (δ ^ (d + 1) * r ^ (d + 1))
  have hc₁_nn : 0 ≤ c₁ := by positivity
  have hc₂_nn : 0 ≤ c₂ := by positivity
  let rhs : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
    c₁ * (‖fourierPaperReal g y‖ + ‖y‖ ^ K * ‖fourierPaperReal g y‖) +
      c₂ * (‖y‖ ^ (d + 1) * ‖fourierPaperReal g y‖)
  have hrhs_int : Integrable rhs volume :=
    ((hI₀_int.add hIK_int).const_mul c₁).add (hId1_int.const_mul c₂)
  have hpt : ∀ y : EuclideanSpace ℝ (Fin d),
      ‖fourierPaperReal g y‖ * ‖φ (r⁻¹ • y) - 1‖ ≤ rhs y := fun y ↦ by
    have hnorm_sub_le : ‖φ (r⁻¹ • y) - 1‖ ≤ 2 := by
      calc ‖φ (r⁻¹ • y) - 1‖ ≤ ‖φ (r⁻¹ • y)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := add_le_add (norm_perturbationCharFun_le X P _) (by simp)
        _ = 2 := by norm_num
    by_cases hy0 : y = 0
    · subst hy0
      have h0 : ‖φ (r⁻¹ • (0 : EuclideanSpace ℝ (Fin d))) - 1‖ = 0 := by
        simp [φ, perturbationCharFun_zero]
      rw [h0, mul_zero]; dsimp only [rhs]; positivity
    · by_cases hy_small : ‖y‖ < δ * r
      · have hry_ne : r⁻¹ • y ≠ 0 := smul_ne_zero (inv_ne_zero hr_pos.ne') hy0
        have hry_norm : ‖r⁻¹ • y‖ = ‖y‖ / r := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), div_eq_inv_mul]
        have hry_lt : ‖r⁻¹ • y‖ < δ₀ := by
          rw [hry_norm, div_lt_iff₀ hr_pos]
          exact hy_small.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) hr_pos.le)
        have hy_br : ‖y‖ ≤ b * r :=
          hy_small.le.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hr_pos.le)
        have hbd1 := (hδ₀ (r⁻¹ • y) hry_ne hry_lt).2
        rw [hry_norm, Real.rpow_natCast, div_pow] at hbd1
        have hbd2 := (hslwy r hr_r₀).2 y hy0 hy_br
        rw [show (1 : ℝ) / r = r⁻¹ from one_div r] at hbd2
        have hmax_le : max (‖y‖ ^ q) (‖y‖ ^ (-(1 / 2 : ℝ))) * ‖y‖ ^ d ≤ 1 + ‖y‖ ^ K := by
          have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
          rw [max_mul_of_nonneg _ _ (pow_nonneg (norm_nonneg y) d)]
          refine max_le ?_ ?_
          · rw [← Real.rpow_natCast ‖y‖ d, ← Real.rpow_add hy_pos]
            exact rpow_le_one_add_pow (norm_nonneg y) (by positivity) hqK
          · rw [← Real.rpow_natCast ‖y‖ d, ← Real.rpow_add hy_pos,
              show -(1 / 2 : ℝ) + (d : ℝ) = (d : ℝ) - 1 / 2 by ring]
            exact rpow_le_one_add_pow (norm_nonneg y) hd_half_nn hd_half_K
        have hphi_le : ‖φ (r⁻¹ • y) - 1‖ ≤ c₁ * (1 + ‖y‖ ^ K) := by
          calc ‖φ (r⁻¹ • y) - 1‖
              ≤ 2 * L₁ (‖y‖ / r) * (‖y‖ ^ d / r ^ d) := hbd1
            _ ≤ 2 * (C_L * max (‖y‖ ^ q) (‖y‖ ^ (-(1 / 2 : ℝ))) * L₁ r⁻¹) * (‖y‖ ^ d / r ^ d) := by
                gcongr
            _ = c₁ * (max (‖y‖ ^ q) (‖y‖ ^ (-(1 / 2 : ℝ))) * ‖y‖ ^ d) := by
                dsimp only [c₁]; ring
            _ ≤ c₁ * (1 + ‖y‖ ^ K) := mul_le_mul_of_nonneg_left hmax_le hc₁_nn
        have hmain := mul_le_mul_of_nonneg_left hphi_le (norm_nonneg (fourierPaperReal g y))
        have hrw : ‖fourierPaperReal g y‖ * (c₁ * (1 + ‖y‖ ^ K)) =
            c₁ * (‖fourierPaperReal g y‖ + ‖y‖ ^ K * ‖fourierPaperReal g y‖) := by ring
        rw [hrw] at hmain
        exact hmain.trans (le_add_of_nonneg_right (by positivity))
      · push Not at hy_small
        have h1_le : 1 ≤ ‖y‖ / (δ * r) := (one_le_div (mul_pos hδ_pos hr_pos)).mpr hy_small
        have hpow_le : 1 ≤ (‖y‖ / (δ * r)) ^ (d + 1) := one_le_pow₀ h1_le
        have hphi_le : ‖φ (r⁻¹ • y) - 1‖ ≤ c₂ * ‖y‖ ^ (d + 1) := by
          calc ‖φ (r⁻¹ • y) - 1‖ ≤ 2 := hnorm_sub_le
            _ = 2 * 1 := (mul_one 2).symm
            _ ≤ 2 * (‖y‖ / (δ * r)) ^ (d + 1) := mul_le_mul_of_nonneg_left hpow_le zero_le_two
            _ = c₂ * ‖y‖ ^ (d + 1) := by dsimp only [c₂]; rw [div_pow, mul_pow]; ring
        have hmain := mul_le_mul_of_nonneg_left hphi_le (norm_nonneg (fourierPaperReal g y))
        have hrw : ‖fourierPaperReal g y‖ * (c₂ * ‖y‖ ^ (d + 1)) =
            c₂ * (‖y‖ ^ (d + 1) * ‖fourierPaperReal g y‖) := by ring
        rw [hrw] at hmain
        exact hmain.trans (le_add_of_nonneg_left (by positivity))
  have hlhs_int : Integrable (fun y ↦ ‖fourierPaperReal g y‖ * ‖φ (r⁻¹ • y) - 1‖) volume :=
    (hI₀_int.mul_const 2).mono'
      (((continuous_fourierPaperReal_schwartz g).norm).mul
        (((hφ_cont.comp (continuous_const_smul r⁻¹)).sub
          continuous_const).norm)).aestronglyMeasurable
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        calc ‖φ (r⁻¹ • y) - 1‖ ≤ ‖φ (r⁻¹ • y)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ ≤ 1 + 1 := add_le_add (norm_perturbationCharFun_le X P _) (by simp)
          _ = 2 := by norm_num)
  have h1_int : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
      c₁ * (‖fourierPaperReal g y‖ + ‖y‖ ^ K * ‖fourierPaperReal g y‖)) volume :=
    (hI₀_int.add hIK_int).const_mul c₁
  calc ∫ y, ‖fourierPaperReal g y‖ * ‖φ (r⁻¹ • y) - 1‖
      ≤ ∫ y, rhs y := integral_mono hlhs_int hrhs_int hpt
    _ = c₁ * (I₀ + I_K) + c₂ * I_d1 := by
        dsimp only [rhs, I₀, I_K, I_d1]
        rw [integral_add h1_int (hId1_int.const_mul c₂),
          integral_const_mul, integral_add hI₀_int hIK_int, integral_const_mul]
    _ = 2 * C_L * (I₀ + I_K) * (L₁ r⁻¹ / r ^ d) + 2 / δ ^ (d + 1) * I_d1 / r ^ (d + 1) := by
        dsimp only [c₁, c₂]; ring

private lemma norm_iteratedConv_subset_regVar_le {d n : ℕ} (hd : 1 ≤ d) (hn : 2 ≤ n)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : AEMeasurable X P)
    {L₁ : ℝ → ℝ} (hL₁_sv : IsSlowlyVaryingAtZero L₁) (hL₁_meas : Measurable L₁)
    (hφ₁ : HasCharFunRadialAsymptotic (perturbationCharFun X P) (d : ℝ) L₁)
    (h : Fin n → 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    {S : Finset (Fin n)} (hS : S.Nonempty) :
    ∃ A ≥ 0, ∃ B ≥ 0, ∃ R ≥ (1 : ℝ), ∀ r ≥ R,
      r ^ d * ‖iteratedConv n (fun i y ↦ starRingEnd ℂ (fourierPaperReal (h i) y) *
          if i ∈ S then (perturbationCharFun X P (r⁻¹ • y) - 1) else 1) 0‖ ≤
        A * L₁ r⁻¹ + B * r⁻¹ := by
  let φ := perturbationCharFun X P
  have hφ_cont := continuous_perturbationCharFun P hX
  obtain ⟨iStar, hiStar⟩ := hS
  let j₀ : Fin n := ⟨if iStar.1 = 0 then 1 else 0, by split_ifs <;> omega⟩
  have hj₀_ne : j₀ ≠ iStar := fun heq ↦ by
    have := congrArg Fin.val heq; dsimp only [j₀] at this; split_ifs at this <;> omega
  obtain ⟨M₀, hM₀_nn, hM₀⟩ := exists_pow_mul_norm_fourierPaperReal_schwartz_le (h j₀) 0
  obtain ⟨A₀, hA₀_nn, B₀, hB₀_nn, R, hR1, hI⟩ :=
    integral_norm_fourier_mul_charFun_sub_one_le hd hX hL₁_sv hL₁_meas hφ₁ (h iStar)
  let P_rest : ℝ := ∏ i ∈ (Finset.univ.erase j₀).erase iStar,
    (2 * ∫ y : EuclideanSpace ℝ (Fin d), ‖fourierPaperReal (h i) y‖)
  have hP_rest_nn : 0 ≤ P_rest := Finset.prod_nonneg fun _ _ ↦
    mul_nonneg zero_le_two (integral_nonneg fun _ ↦ norm_nonneg _)
  let K_pref : ℝ := (2 * M₀) * P_rest
  have hK_nn : 0 ≤ K_pref := mul_nonneg (mul_nonneg zero_le_two hM₀_nn) hP_rest_nn
  refine ⟨K_pref * A₀, mul_nonneg hK_nn hA₀_nn, K_pref * B₀, mul_nonneg hK_nn hB₀_nn, R, hR1,
    fun r hr ↦ ?_⟩
  have hr_pos : 0 < r := zero_lt_one.trans_le (hR1.trans hr)
  let F : Fin n → EuclideanSpace ℝ (Fin d) → ℂ := fun i y ↦
    starRingEnd ℂ (fourierPaperReal (h i) y) * if i ∈ S then (φ (r⁻¹ • y) - 1) else 1
  have hmul_le (i : Fin n) (y : EuclideanSpace ℝ (Fin d)) :
      ‖F i y‖ ≤ 2 * ‖fourierPaperReal (h i) y‖ := by
    dsimp only [F]; rw [norm_mul, RCLike.norm_conj, mul_comm (2 : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    split_ifs
    · calc ‖φ (r⁻¹ • y) - 1‖ ≤ ‖φ (r⁻¹ • y)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := add_le_add (norm_perturbationCharFun_le X P _) (by simp)
        _ = 2 := by norm_num
    · norm_num
  have hF_int (i : Fin n) : Integrable (F i) volume := by
    have hhi : Integrable (fun y ↦ ‖fourierPaperReal (h i) y‖) volume := by
      simpa using integrable_pow_mul_norm_fourierPaperReal_schwartz (h i) 0
    refine (hhi.const_mul 2).mono' ?_ (Eventually.of_forall fun y ↦ hmul_le i y)
    dsimp only [F]
    split_ifs
    · exact ((continuous_conj_fourierPaperReal_schwartz (h i)).mul
        ((hφ_cont.comp (continuous_const_smul r⁻¹)).sub continuous_const)).aestronglyMeasurable
    · exact ((continuous_conj_fourierPaperReal_schwartz (h i)).mul
        continuous_const).aestronglyMeasurable
  have hF_j0 (y : EuclideanSpace ℝ (Fin d)) : ‖F j₀ y‖ ≤ 2 * M₀ :=
    (hmul_le j₀ y).trans (mul_le_mul_of_nonneg_left (by simpa using hM₀ y) zero_le_two)
  have hyoung := norm_iteratedConv_le_sup_mul_prod_integral (by omega : 1 ≤ n) j₀ hF_int
    (mul_nonneg zero_le_two hM₀_nn) hF_j0 0
  have hiStar_mem : iStar ∈ (Finset.univ : Finset (Fin n)).erase j₀ :=
    Finset.mem_erase.mpr ⟨hj₀_ne.symm, Finset.mem_univ _⟩
  rw [← Finset.mul_prod_erase _ _ hiStar_mem] at hyoung
  have hprod_rest_le : (∏ i ∈ (Finset.univ.erase j₀).erase iStar, ∫ y, ‖F i y‖) ≤ P_rest := by
    refine Finset.prod_le_prod₀ (fun _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun i _ ↦ ?_
    have hhi : Integrable (fun y ↦ ‖fourierPaperReal (h i) y‖) volume := by
      simpa using integrable_pow_mul_norm_fourierPaperReal_schwartz (h i) 0
    calc ∫ y, ‖F i y‖ ≤ ∫ y, 2 * ‖fourierPaperReal (h i) y‖ :=
          integral_mono (hF_int i).norm (hhi.const_mul 2) (hmul_le i)
      _ = 2 * ∫ y, ‖fourierPaperReal (h i) y‖ := integral_const_mul 2 _
  have hiStar_eq : (∫ y, ‖F iStar y‖) =
      ∫ y, ‖fourierPaperReal (h iStar) y‖ * ‖φ (r⁻¹ • y) - 1‖ :=
    integral_congr_ae (Eventually.of_forall fun y ↦ by
      dsimp only [F]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hiStar h, norm_mul, RCLike.norm_conj])
  have hI_star : (∫ y, ‖F iStar y‖) ≤ A₀ * (L₁ r⁻¹ / r ^ d) + B₀ / r ^ (d + 1) := by
    rw [hiStar_eq]; exact hI r hr
  have hI_star_nn : 0 ≤ A₀ * (L₁ r⁻¹ / r ^ d) + B₀ / r ^ (d + 1) :=
    (integral_nonneg fun _ ↦ norm_nonneg _).trans hI_star
  have hbound : ‖iteratedConv n F 0‖ ≤
      K_pref * (A₀ * (L₁ r⁻¹ / r ^ d) + B₀ / r ^ (d + 1)) := by
    calc ‖iteratedConv n F 0‖
        ≤ (2 * M₀) * ((∫ y, ‖F iStar y‖) *
            ∏ i ∈ (Finset.univ.erase j₀).erase iStar, ∫ y, ‖F i y‖) := hyoung
      _ ≤ (2 * M₀) * ((A₀ * (L₁ r⁻¹ / r ^ d) + B₀ / r ^ (d + 1)) * P_rest) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hI_star hprod_rest_le
            (Finset.prod_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hI_star_nn)
            (mul_nonneg zero_le_two hM₀_nn)
      _ = K_pref * (A₀ * (L₁ r⁻¹ / r ^ d) + B₀ / r ^ (d + 1)) := by dsimp only [K_pref]; ring
  calc r ^ d * ‖iteratedConv n F 0‖
      ≤ r ^ d * (K_pref * (A₀ * (L₁ r⁻¹ / r ^ d) + B₀ / r ^ (d + 1))) :=
        mul_le_mul_of_nonneg_left hbound (pow_nonneg hr_pos.le d)
    _ = K_pref * A₀ * L₁ r⁻¹ + K_pref * B₀ * r⁻¹ := by
        rw [pow_succ]; field_simp [hr_pos.ne']

private noncomputable def qPartRegVar {d m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) (ξ₀ : Ω → EuclideanSpace ℝ (Fin d)) (P : Measure Ω)
    (Q : UnivPart m) (r : ℝ) : ℂ :=
  iteratedConv Q.parts.card (fun i y ↦ starRingEnd ℂ
    (fourierPaperReal (fun z ↦ f (r⁻¹ • z) ^ (Q.parts.equivFin.symm i).1.card) y) *
    perturbationCharFun ξ₀ P y) 0

private noncomputable def partPowRegVar {d m : ℕ} (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    (Q : UnivPart m) (i : Fin Q.parts.card) : 𝓢(EuclideanSpace ℝ (Fin d), ℝ) :=
  powSchwartz f (Q.parts.equivFin.symm i).1.card
    (Finset.one_le_card.mpr (Q.nonempty_of_mem_parts (Q.parts.equivFin.symm i).2))

/-- Critical-exponent cumulant bound Eq. (25): for $d \ge 1$, $m \ge 3$,
$\alpha = d \in (0, 2]$, and `HasCharFunRadialAsymptotic (perturbationCharFun (ξ 0) P) α L`,
there exist $C_1, C_2 \ge 0$ such that $|\kappa_m(T_r^0)| \le C_1 L(1/r) + C_2 r^{-1}$ eventually
as $r \to \infty$. -/
theorem diagCumulant_regVar_eq_dim_bound {d m : ℕ} (hd : 1 ≤ d) (hm : 3 ≤ m)
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    (hξ_indep : iIndepFun ξ P) (hξ_id : ∀ x, IdentDistrib (ξ x) (ξ 0) P P)
    {α : ℝ} (hα : α ∈ Ioc 0 2) (hαd : α = (d : ℝ))
    {L : ℝ → ℝ} (hL : IsSlowlyVaryingAtZero L)
    (hφ : HasCharFunRadialAsymptotic (perturbationCharFun (ξ 0) P) α L) :
    ∃ C₁ ≥ 0, ∃ C₂ ≥ 0, ∀ᶠ r : ℝ in atTop,
      |diagCumulant m (nonStatLinearStat f ξ r) P| ≤ C₁ * L r⁻¹ + C₂ * r⁻¹ := by
  classical
  subst hαd
  have hξ₀_m := (hξ_id 0).aemeasurable_snd
  obtain ⟨L₁, hL₁_meas, hL₁_sv, hratio, hφ₁⟩ :=
    exists_measurable_slowlyVarying_of_hasCharFunRadialAsymptotic hd hξ₀_m hL hφ
  let φ := perturbationCharFun (ξ 0) P
  have hφ_cont := continuous_perturbationCharFun P hξ₀_m
  have hφ_bdd : BddAbove (range fun y ↦ ‖φ y‖) :=
    ⟨1, by rintro _ ⟨y, rfl⟩; exact norm_perturbationCharFun_le (ξ 0) P y⟩
  let partF : ℕ → Finset (UnivPart m) := fun n ↦ Finset.univ.filter fun Q ↦ Q.parts.card = n
  have htop_parts : (⊤ : UnivPart m).parts = {Finset.univ} := by
    have hne : (Finset.univ : Finset (Fin m)) ≠ ⊥ :=
      Finset.nonempty_iff_ne_empty.mp ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    exact (Finset.subset_singleton_iff.mp
      (Finpartition.parts_top_subset (Finset.univ : Finset (Fin m)))).resolve_left fun h0 ↦ by
        obtain ⟨B, hB⟩ := (⊤ : UnivPart m).parts_nonempty hne; simp [h0] at hB
  have hcard1_filter : partF 1 = {⊤} := by
    ext Q; simp only [partF, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun h1 ↦ ?_, fun h ↦ h ▸ by rw [htop_parts, Finset.card_singleton]⟩
    obtain ⟨B, hB⟩ := Finset.card_eq_one.mp h1
    have hsup := Q.sup_parts; rw [hB, Finset.sup_singleton, id_eq] at hsup
    exact Finpartition.ext (by rw [hB, htop_parts, hsup])
  have hIcc_split : Finset.Icc 1 m = insert 1 (Finset.Icc 2 m) := by ext n; simp; omega
  have hn1_eq {r : ℝ} (hr : 0 < r) : (partWtC 1 * ∑ Q ∈ partF 1, qPartRegVar f (ξ 0) P Q r) =
      (r : ℂ) ^ d * ((∫ x : EuclideanSpace ℝ (Fin d), f x ^ m : ℝ) : ℂ) := by
    rw [show partF 1 = {⊤} from hcard1_filter, Finset.sum_singleton]
    simp only [partWtC, Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul]
    have hcard_top : (⊤ : UnivPart m).parts.card = 1 := by rw [htop_parts, Finset.card_singleton]
    have hB_card : ((⊤ : UnivPart m).parts.equivFin.symm ⟨0, by omega⟩).1.card = m := by
      have h := ((⊤ : UnivPart m).parts.equivFin.symm ⟨0, by omega⟩).2
      simp only [htop_parts, Finset.mem_singleton] at h; rw [h, Finset.card_univ, Fintype.card_fin]
    have hit1 : ∀ {k : ℕ} (hk : k = 1) (g : Fin k → EuclideanSpace ℝ (Fin d) → ℂ),
        iteratedConv k g 0 = g ⟨0, hk ▸ Nat.zero_lt_one⟩ 0 := fun hk g ↦ by
      subst hk; rw [iteratedConv_one]; rfl
    dsimp only [qPartRegVar]; rw [hit1 hcard_top, hB_card, perturbationCharFun_zero, mul_one,
      fourierPaperReal_zero, integral_complex_ofReal, Complex.conj_ofReal]
    have hcov := Measure.integral_comp_smul (fun x : EuclideanSpace ℝ (Fin d) ↦ f x ^ m) r⁻¹
      (μ := volume)
    rw [finrank_euclideanSpace, Fintype.card_fin, inv_pow, inv_inv, abs_of_pos (pow_pos hr d),
      smul_eq_mul] at hcov
    rw [hcov, Complex.ofReal_mul, Complex.ofReal_pow]
  have hQ_bound : ∀ Q : UnivPart m, 2 ≤ Q.parts.card →
      ∃ AQ ≥ 0, ∃ BQ ≥ 0, ∀ᶠ r : ℝ in atTop,
        ‖qPartRegVar f (ξ 0) P Q r -
          (r : ℂ) ^ d * ((∫ x : EuclideanSpace ℝ (Fin d), f x ^ m : ℝ) : ℂ)‖ ≤
          AQ * L₁ r⁻¹ + BQ * r⁻¹ := fun Q hQ2 ↦ by
    let U := (Finset.univ : Finset (Fin Q.parts.card)).powerset.filter Finset.Nonempty
    let h := partPowRegVar f Q
    have hprod_eq (x : EuclideanSpace ℝ (Fin d)) : (∏ i : Fin Q.parts.card, h i x) = f x ^ m := by
      dsimp only [h, partPowRegVar]; simp_rw [powSchwartz_apply]
      rw [Finset.prod_pow_eq_pow_sum,
        Equiv.sum_comp Q.parts.equivFin.symm (fun B : ↥Q.parts ↦ B.1.card),
        Finset.sum_coe_sort Q.parts (fun B ↦ B.card)]
      have hsum := Q.sum_card_parts
      rw [Finset.card_univ, Fintype.card_fin] at hsum
      rw [hsum]
    have hsub_ex : ∀ S : U, ∃ AS ≥ 0, ∃ BS ≥ 0, ∀ᶠ r : ℝ in atTop,
        r ^ d * ‖iteratedConv Q.parts.card (fun i y ↦ starRingEnd ℂ (fourierPaperReal (h i) y) *
          if i ∈ S.1 then (φ (r⁻¹ • y) - 1) else 1) 0‖ ≤ AS * L₁ r⁻¹ + BS * r⁻¹ := fun S ↦ by
      obtain ⟨AS, hAS, BS, hBS, RS, _, hRS⟩ :=
        norm_iteratedConv_subset_regVar_le hd hQ2 hξ₀_m hL₁_sv hL₁_meas hφ₁ h
          (Finset.mem_filter.mp S.2).2
      exact ⟨AS, hAS, BS, hBS, (eventually_ge_atTop RS).mono hRS⟩
    choose AS hAS BS hBS hRS using hsub_ex
    refine ⟨∑ S : U, AS S, Finset.sum_nonneg fun S _ ↦ hAS S,
      ∑ S : U, BS S, Finset.sum_nonneg fun S _ ↦ hBS S, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      Filter.eventually_all.mpr hRS] with r hr hRS_all
    have hexp := iteratedConv_schwartz_mul_sub_one_expand (by omega : 1 ≤ Q.parts.card) hr h
      hφ_cont.aestronglyMeasurable hφ_bdd
    have hq_eq : qPartRegVar f (ξ 0) P Q r =
        iteratedConv Q.parts.card (fun i y ↦ starRingEnd ℂ
          (fourierPaperReal (dilateSchwartz (h i) hr.ne') y) * φ y) 0 := by
      dsimp only [qPartRegVar, h, partPowRegVar, φ]
      refine congrArg (fun g ↦ iteratedConv Q.parts.card g 0) (funext fun i ↦ funext fun y ↦ ?_)
      congr 3; funext z; rw [dilateSchwartz_apply, powSchwartz_apply]
    rw [hq_eq, hexp]
    simp_rw [hprod_eq]
    rw [mul_add, add_sub_cancel_left, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hr.le, ← Finset.sum_coe_sort U]
    calc r ^ d * ‖∑ S : U, iteratedConv Q.parts.card (fun i y ↦
            starRingEnd ℂ (fourierPaperReal (h i) y) *
              if i ∈ S.1 then (φ (r⁻¹ • y) - 1) else 1) 0‖
        ≤ r ^ d * ∑ S : U, ‖iteratedConv Q.parts.card (fun i y ↦
            starRingEnd ℂ (fourierPaperReal (h i) y) *
              if i ∈ S.1 then (φ (r⁻¹ • y) - 1) else 1) 0‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg hr.le d)
      _ = ∑ S : U, r ^ d * ‖iteratedConv Q.parts.card (fun i y ↦
            starRingEnd ℂ (fourierPaperReal (h i) y) *
              if i ∈ S.1 then (φ (r⁻¹ • y) - 1) else 1) 0‖ := Finset.mul_sum _ _ _
      _ ≤ ∑ S : U, (AS S * L₁ r⁻¹ + BS S * r⁻¹) :=
          Finset.sum_le_sum fun S _ ↦ hRS_all S
      _ = (∑ S : U, AS S) * L₁ r⁻¹ + (∑ S : U, BS S) * r⁻¹ := by
          rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_mul]
  let idx := (Finset.univ : Finset (UnivPart m)).filter fun Q ↦ 2 ≤ Q.parts.card
  choose AQ hAQ BQ hBQ hQ_ev using fun Q : idx ↦ hQ_bound Q.1 (Finset.mem_filter.mp Q.2).2
  rcases prop_kappa (by omega : 1 ≤ m) f hξ_indep hξ_id zero_lt_one with ⟨Ck, hCk_nn, hCk⟩
  let A_tot : ℝ := ∑ Q : idx, ((Q.1.parts.card - 1).factorial : ℝ) * AQ Q
  let B_tot : ℝ := ∑ Q : idx, ((Q.1.parts.card - 1).factorial : ℝ) * BQ Q
  have hAtot_nn : 0 ≤ A_tot :=
    Finset.sum_nonneg fun Q _ ↦ mul_nonneg (Nat.cast_nonneg _) (hAQ Q)
  have hBtot_nn : 0 ≤ B_tot :=
    Finset.sum_nonneg fun Q _ ↦ mul_nonneg (Nat.cast_nonneg _) (hBQ Q)
  refine ⟨2 * A_tot, by positivity, B_tot + Ck, add_nonneg hBtot_nn hCk_nn, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    tendsto_inv_atTop_nhdsGT_zero.eventually hL.eventually_pos,
    (hratio.comp tendsto_inv_atTop_nhdsGT_zero).eventually (gt_mem_nhds one_lt_two),
    Filter.eventually_all.mpr hQ_ev] with r hr hLr hrat hQ_all
  have hL₁_le : L₁ r⁻¹ ≤ 2 * L r⁻¹ := by
    dsimp only [Function.comp_apply] at hrat; exact ((div_lt_iff₀ hLr).mp hrat).le
  let mainSum : ℂ := ∑ n ∈ Finset.Icc 1 m, partWtC n * ∑ Q ∈ partF n, qPartRegVar f (ξ 0) P Q r
  have hmain_eq : mainSum = ∑ n ∈ Finset.Icc 2 m, partWtC n * ∑ Q ∈ partF n,
      (qPartRegVar f (ξ 0) P Q r -
        (r : ℂ) ^ d * ((∫ x : EuclideanSpace ℝ (Fin d), f x ^ m : ℝ) : ℂ)) := by
    dsimp only [mainSum]
    rw [hIcc_split, Finset.sum_insert (by simp), hn1_eq hr]
    have hconst : ∑ n ∈ Finset.Icc 2 m, partWtC n *
        ∑ Q ∈ partF n, ((r : ℂ) ^ d * ((∫ x : EuclideanSpace ℝ (Fin d), f x ^ m : ℝ) : ℂ)) =
        -((r : ℂ) ^ d * ((∫ x : EuclideanSpace ℝ (Fin d), f x ^ m : ℝ) : ℂ)) := by
      simp_rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, ← Finset.sum_mul]
      have hc := congrArg (fun x : ℝ ↦ (x : ℂ))
        (sum_Icc_two_finpartition_eq_neg_one (by omega : 2 ≤ m))
      dsimp only [partWtC, partF]; push_cast at hc ⊢; rw [hc]; ring
    simp_rw [Finset.sum_sub_distrib, mul_sub, Finset.sum_sub_distrib, hconst]; ring
  have hmain_le : ‖mainSum‖ ≤ A_tot * L₁ r⁻¹ + B_tot * r⁻¹ := by
    rw [hmain_eq]
    have h1 : ‖∑ n ∈ Finset.Icc 2 m, partWtC n * ∑ Q ∈ partF n,
        (qPartRegVar f (ξ 0) P Q r -
          (r : ℂ) ^ d * ((∫ x : EuclideanSpace ℝ (Fin d), f x ^ m : ℝ) : ℂ))‖ ≤
        ∑ n ∈ Finset.Icc 2 m, ((n - 1).factorial : ℝ) * ∑ Q ∈ partF n,
          ‖qPartRegVar f (ξ 0) P Q r -
            (r : ℂ) ^ d * ((∫ x : EuclideanSpace ℝ (Fin d), f x ^ m : ℝ) : ℂ)‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
      rw [norm_mul, show ‖partWtC n‖ = ((n - 1).factorial : ℝ) by
        dsimp only [partWtC]; rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
          Complex.norm_natCast]]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Nat.cast_nonneg _)
    have hfib : (∑ n ∈ Finset.Icc 2 m, ((n - 1).factorial : ℝ) * ∑ Q ∈ partF n,
          ‖qPartRegVar f (ξ 0) P Q r -
            (r : ℂ) ^ d * ((∫ x : EuclideanSpace ℝ (Fin d), f x ^ m : ℝ) : ℂ)‖) =
        ∑ Q : idx, ((Q.1.parts.card - 1).factorial : ℝ) *
          ‖qPartRegVar f (ξ 0) P Q.1 r -
            (r : ℂ) ^ d * ((∫ x : EuclideanSpace ℝ (Fin d), f x ^ m : ℝ) : ℂ)‖ := by
      rw [Finset.sum_coe_sort idx (fun Q ↦ ((Q.parts.card - 1).factorial : ℝ) *
        ‖qPartRegVar f (ξ 0) P Q r -
          (r : ℂ) ^ d * ((∫ x : EuclideanSpace ℝ (Fin d), f x ^ m : ℝ) : ℂ)‖)]
      have hmaps : ∀ Q ∈ idx, Q.parts.card ∈ Finset.Icc 2 m := fun Q hQ ↦ by
        rw [Finset.mem_Icc]; refine ⟨(Finset.mem_filter.mp hQ).2, ?_⟩
        have hsum := Q.sum_card_parts; rw [Finset.card_univ, Fintype.card_fin] at hsum
        calc Q.parts.card = ∑ _B ∈ Q.parts, 1 := by simp
          _ ≤ ∑ B ∈ Q.parts, B.card :=
              Finset.sum_le_sum fun B hB ↦ Finset.one_le_card.mpr (Q.nonempty_of_mem_parts hB)
          _ = m := hsum
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [Finset.mul_sum]
      have hfilt : idx.filter (fun Q ↦ Q.parts.card = n) = partF n := by
        ext Q; simp only [idx, partF, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h ▸ (Finset.mem_Icc.mp hn).1, h⟩⟩
      rw [hfilt]; exact Finset.sum_congr rfl fun Q hQ ↦ by rw [(Finset.mem_filter.mp hQ).2]
    refine h1.trans (hfib.trans_le ?_)
    calc ∑ Q : idx, ((Q.1.parts.card - 1).factorial : ℝ) *
            ‖qPartRegVar f (ξ 0) P Q.1 r -
              (r : ℂ) ^ d * ((∫ x : EuclideanSpace ℝ (Fin d), f x ^ m : ℝ) : ℂ)‖
        ≤ ∑ Q : idx, ((Q.1.parts.card - 1).factorial : ℝ) * (AQ Q * L₁ r⁻¹ + BQ Q * r⁻¹) :=
          Finset.sum_le_sum fun Q _ ↦ mul_le_mul_of_nonneg_left (hQ_all Q) (Nat.cast_nonneg _)
      _ = A_tot * L₁ r⁻¹ + B_tot * r⁻¹ := by
          dsimp only [A_tot, B_tot]
          simp_rw [mul_add, ← mul_assoc, Finset.sum_add_distrib, ← Finset.sum_mul]
  have hrem := hCk hr
  rw [Real.rpow_neg_one] at hrem
  have hkappa_norm : |diagCumulant m (nonStatLinearStat f ξ r) P| =
      ‖(diagCumulant m (nonStatLinearStat f ξ r) P : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hkappa_norm]
  calc ‖(diagCumulant m (nonStatLinearStat f ξ r) P : ℂ)‖
      = ‖mainSum + ((diagCumulant m (nonStatLinearStat f ξ r) P : ℂ) - mainSum)‖ := by
        congr 1; ring
    _ ≤ ‖mainSum‖ + ‖(diagCumulant m (nonStatLinearStat f ξ r) P : ℂ) - mainSum‖ :=
        norm_add_le _ _
    _ ≤ (A_tot * L₁ r⁻¹ + B_tot * r⁻¹) + Ck * r⁻¹ := add_le_add hmain_le hrem
    _ ≤ (A_tot * (2 * L r⁻¹) + B_tot * r⁻¹) + Ck * r⁻¹ := by gcongr
    _ = 2 * A_tot * L r⁻¹ + (B_tot + Ck) * r⁻¹ := by ring

/-- Vanishing of higher rescaled cumulants ($m \ge 3$) in the critical case $\alpha = d$ when
$L(u) \to \infty$ as $u \to 0^+$. -/
theorem tendsto_diagCumulant_regVar_eq_dim_zero {d m : ℕ} (hd : 1 ≤ d) (hm : 3 ≤ m)
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    (hξ_indep : iIndepFun ξ P) (hξ_id : ∀ x, IdentDistrib (ξ x) (ξ 0) P P)
    {α : ℝ} (hα : α ∈ Ioc 0 2) (hαd : α = (d : ℝ))
    {L : ℝ → ℝ} (hL : IsSlowlyVaryingAtZero L)
    (hφ : HasCharFunRadialAsymptotic (perturbationCharFun (ξ 0) P) α L)
    (hL_top : Tendsto L (𝓝[>] 0) atTop) :
    Tendsto (fun r : ℝ ↦ diagCumulant m
        (fun ω ↦ L r⁻¹ ^ (-(1 / 2 : ℝ)) * (nonStatLinearStat f ξ r ω - r ^ d * ∫ x, f x)) P)
      atTop (𝓝 0) := by
  obtain ⟨C₁, hC₁_nn, C₂, hC₂_nn, hbd⟩ :=
    diagCumulant_regVar_eq_dim_bound hd hm f hξ_indep hξ_id hα hαd hL hφ
  have hL_inv_top : Tendsto (fun r : ℝ ↦ L r⁻¹) atTop atTop :=
    hL_top.comp tendsto_inv_atTop_nhdsGT_zero
  have hm_real : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hexp1 : 0 < (m : ℝ) / 2 - 1 := by linarith
  have hexp2 : 0 < (m : ℝ) / 2 := by linarith
  have hterm1 : Tendsto (fun r : ℝ ↦ C₁ * (L r⁻¹) ^ (-( (m : ℝ) / 2 - 1))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hexp1).comp hL_inv_top).const_mul C₁
  have hterm2 : Tendsto (fun r : ℝ ↦ C₂ * ((L r⁻¹) ^ (-((m : ℝ) / 2)) * r⁻¹)) atTop (𝓝 0) := by
    have h1 := (tendsto_rpow_neg_atTop hexp2).comp hL_inv_top
    simpa using (h1.mul tendsto_inv_atTop_zero).const_mul C₂
  have hsum0 : Tendsto (fun r : ℝ ↦ C₁ * (L r⁻¹) ^ (-((m : ℝ) / 2 - 1)) +
      C₂ * ((L r⁻¹) ^ (-((m : ℝ) / 2)) * r⁻¹)) atTop (𝓝 0) := by
    simpa using hterm1.add hterm2
  refine squeeze_zero_norm' ?_ hsum0
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    tendsto_inv_atTop_nhdsGT_zero.eventually hL.eventually_pos, hbd] with r hr hLr hκ
  rw [PaperLib.ProbabilityTheory.diagCumulant_const_mul,
    diagCumulant_sub_const (by omega : 2 ≤ m)
      (fun k _ ↦ integrable_pow_nonStatLinearStat f hξ_indep hξ_id hr k),
    Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (Real.rpow_nonneg hLr.le _),
    ← Real.rpow_natCast, ← Real.rpow_mul hLr.le,
    show -(1 / 2 : ℝ) * (m : ℝ) = -((m : ℝ) / 2) by ring]
  calc (L r⁻¹) ^ (-((m : ℝ) / 2)) * |diagCumulant m (nonStatLinearStat f ξ r) P|
      ≤ (L r⁻¹) ^ (-((m : ℝ) / 2)) * (C₁ * L r⁻¹ + C₂ * r⁻¹) :=
        mul_le_mul_of_nonneg_left hκ (Real.rpow_nonneg hLr.le _)
    _ = C₁ * ((L r⁻¹) ^ (-((m : ℝ) / 2)) * (L r⁻¹) ^ (1 : ℝ)) +
          C₂ * ((L r⁻¹) ^ (-((m : ℝ) / 2)) * r⁻¹) := by rw [Real.rpow_one]; ring
    _ = C₁ * (L r⁻¹) ^ (-((m : ℝ) / 2 - 1)) + C₂ * ((L r⁻¹) ^ (-((m : ℝ) / 2)) * r⁻¹) := by
        rw [← Real.rpow_add hLr]; congr 3; ring

end Papers.arxiv_2503_02627
