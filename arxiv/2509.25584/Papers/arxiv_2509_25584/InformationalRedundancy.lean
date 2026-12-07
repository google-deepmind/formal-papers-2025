module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Hartman, Vidhata Jayaraman, Moulik
   Choraria, Akhil Bhimaraju, Lav R. Varshney, "Skip-It? Theoretical Conditions for Layer
   Skipping in Vision-Language Models", arXiv:2509.25584 (v2), https://arxiv.org/abs/2509.25584.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import Papers.arxiv_2509_25584.Definitions

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Informational Redundancy Bounds and Distance-Based Fano Inequalities

Formalization of the distance-based Fano inequalities and informational redundancy bounds from
Hartman, Jayaraman, Choraria, Bhimaraju, and Varshney, "Skip-It? Theoretical Conditions for Layer
Skipping in Vision-Language Models" (`arXiv:2509.25584v2`):

- Duchi–Wainwright continuum Fano inequality lower-bounding `I(X_ℓ; X_{ℓ-1})`
  for a uniformly distributed representation on `𝒳` via the ball-volume ratio `μ(𝒳) / M_t`, in
  unconditional `EReal`, `ℝ≥0∞`, supremum-over-`𝒳`, and finite-information `ℝ` forms.
- Braun–Pokutta mutual-information lower bound and conditional-entropy
  Fano inequality for symmetric proximity functions `ρ(x, x') ≤ t`
  (including unconditional `EReal` and `⨅`/`⨆` ball-mass forms), proving that proximal redundancy
  implies informational redundancy.

## Main declarations

- `Papers.arxiv_2509_25584.continuum_fano_ofReal_le`,
  `Papers.arxiv_2509_25584.continuum_fano_ereal_le`,
  `Papers.arxiv_2509_25584.continuum_fano_sSup_ereal_le`,
  `Papers.arxiv_2509_25584.continuum_fano_binEntropy_le`,
  `Papers.arxiv_2509_25584.continuum_fano_log_two_le`,
  `Papers.arxiv_2509_25584.continuum_fano_sSup_log_two_le`: continuum Fano's inequality for
  uniform random variables on measurable supports in `ℝ≥0∞`, `EReal`, and `ℝ`.
- `Papers.arxiv_2509_25584.braunPokutta_mutualInfo_ofReal_le`,
  `Papers.arxiv_2509_25584.braunPokutta_mutualInfo_ereal_le`,
  `Papers.arxiv_2509_25584.braunPokutta_mutualInfo_sInf_sSup_ereal_le`,
  `Papers.arxiv_2509_25584.braunPokutta_mutualInfo_le`,
  `Papers.arxiv_2509_25584.braunPokutta_mutualInfo_le_discrete`: Braun–Pokutta mutual
  information lower bounds under symmetric proximity ball-mass bounds `p_min` and `p_max`.
- `Papers.arxiv_2509_25584.braunPokutta_condEntropy_le`,
  `Papers.arxiv_2509_25584.braunPokutta_condEntropy_sInf_sSup_le`,
  `Papers.arxiv_2509_25584.isInformationalRedundant_of_isProximalRedundant`: conditional entropy
  upper bounds and proximal-to-informational redundancy implication.

## Source correspondence

- Theorem 3 (`example_paper.tex:753–758`, `arXiv:2509.25584v2`, citing Duchi and Wainwright 2013):
  `continuum_fano_ofReal_le`, `continuum_fano_ereal_le`, `continuum_fano_sSup_ereal_le`,
  `continuum_fano_binEntropy_le`, `continuum_fano_log_two_le`, `continuum_fano_sSup_log_two_le`.
- Theorem 4 (`example_paper.tex:772–778`, `arXiv:2509.25584v2`, citing Braun and Pokutta 2015,
  Proposition 2.2): `braunPokutta_mutualInfo_ofReal_le`, `braunPokutta_mutualInfo_ereal_le`,
  `braunPokutta_mutualInfo_sInf_sSup_ereal_le`, `braunPokutta_mutualInfo_le`,
  `braunPokutta_mutualInfo_le_discrete`.
- Corollary 4 (`example_paper.tex:780–788`, `arXiv:2509.25584v2`, citing Braun and Pokutta 2015,
  Corollary 2.3) and Section 3.2: `braunPokutta_condEntropy_le`,
  `braunPokutta_condEntropy_sInf_sSup_le`, `isInformationalRedundant_of_isProximalRedundant`.

## Formalization notes

None.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2509_25584

/-! ### Binary KL, convexity, and product-measure helper lemmas -/

section Helpers

private lemma ereal_coe_le_of_ofReal_le {r : ℝ} {m : ℝ≥0∞} (h : ENNReal.ofReal r ≤ m) :
    (r : EReal) ≤ (m : EReal) :=
  (EReal.coe_le_coe_iff.2 (le_max_left r 0)).trans
    ((EReal.coe_ennreal_ofReal (x := r)).symm ▸ EReal.coe_ennreal_le_coe_ennreal_iff.2 h)

private lemma prod_measureReal_apply_symm {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {S : Set (α × β)} (hS : MeasurableSet S) :
    (μ.prod ν).real S = ∫ y, μ.real {x : α | (x, y) ∈ S} ∂ν ∧
      Integrable (fun y ↦ μ.real {x : α | (x, y) ∈ S}) ν := by
  have hm : Measurable (fun y ↦ μ.real {x : α | (x, y) ∈ S}) :=
    (measurable_measure_prodMk_right hS).ennreal_toReal
  have hint : Integrable (fun y ↦ μ.real {x : α | (x, y) ∈ S}) ν :=
    Integrable.of_bound hm.stronglyMeasurable.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun _ ↦ by
        rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  refine ⟨?_, hint⟩
  rw [Measure.real, Measure.prod_apply_symm hS,
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg)
      hint.aestronglyMeasurable]
  exact congrArg ENNReal.toReal
    (lintegral_congr fun _ ↦ (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm)

private lemma measure_pos_and_ne_top_of_map_eq_smul_restrict {Ω H : Type*}
    [MeasurableSpace Ω] [MeasurableSpace H] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure H} {𝒳 : Set H} {Xcurr : Ω → H} (hXcurr : Measurable Xcurr)
    (hunif : P.map Xcurr = (μ 𝒳)⁻¹ • μ.restrict 𝒳) : 0 < μ.real 𝒳 ∧ μ 𝒳 ≠ ∞ := by
  have huniv : ((μ 𝒳)⁻¹ • μ.restrict 𝒳) Set.univ = 1 := by
    rw [← hunif, Measure.map_apply hXcurr MeasurableSet.univ, Set.preimage_univ, measure_univ]
  simp only [smul_apply, smul_eq_mul, Measure.restrict_apply_univ] at huniv
  have h0 : μ 𝒳 ≠ 0 := fun h ↦ by simp [h] at huniv
  have htop : μ 𝒳 ≠ ∞ := fun h ↦ by simp [h] at huniv
  exact ⟨ENNReal.toReal_pos h0 htop, htop⟩

private lemma binEntropy_eq_neg_mul_log_sub (p : ℝ) :
    Real.binEntropy p = -(p * Real.log p + (1 - p) * Real.log (1 - p)) := by
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]; ring

private lemma binaryKL_of_pos_of_lt_one_eq_sub_binEntropy (p q : unitInterval)
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) :
    binaryKL p q = ENNReal.ofReal ((p : ℝ) * Real.log (1 / (q : ℝ)) +
      (1 - (p : ℝ)) * Real.log (1 / (1 - (q : ℝ))) - Real.binEntropy (p : ℝ)) := by
  rw [binaryKL_of_pos_of_lt_one p hq0 hq1]
  congr 1
  have h1q : 0 < 1 - (q : ℝ) := sub_pos.mpr hq1
  have hterm1 : (p : ℝ) * Real.log ((p : ℝ) / (q : ℝ)) =
      (p : ℝ) * Real.log (p : ℝ) + (p : ℝ) * Real.log (1 / (q : ℝ)) := by
    rcases (unitInterval.nonneg p).eq_or_lt with h0 | hpos
    · simp [← h0]
    · rw [Real.log_div hpos.ne' hq0.ne', Real.log_div one_ne_zero hq0.ne', Real.log_one]; ring
  have hterm2 : (1 - (p : ℝ)) * Real.log ((1 - (p : ℝ)) / (1 - (q : ℝ))) =
      (1 - (p : ℝ)) * Real.log (1 - (p : ℝ)) + (1 - (p : ℝ)) * Real.log (1 / (1 - (q : ℝ))) := by
    rcases (sub_nonneg.mpr (unitInterval.le_one p)).eq_or_lt with h0 | hpos
    · simp [← h0]
    · rw [Real.log_div hpos.ne' h1q.ne', Real.log_div one_ne_zero h1q.ne', Real.log_one]; ring
  rw [hterm1, hterm2, binEntropy_eq_neg_mul_log_sub (p : ℝ)]; ring

private lemma ofReal_braunPokutta_le_binaryKL (p q : unitInterval) {p_min p_max : ℝ}
    (hp_min_nn : 0 ≤ p_min) (hp_min_lt : p_min < 1)
    (hp_max_pos : 0 < p_max) (hp_max_le : p_max ≤ 1)
    (hq_lo : p_min ≤ (q : ℝ)) (hq_hi : (q : ℝ) ≤ p_max) :
    ENNReal.ofReal ((p : ℝ) * Real.log (1 / p_max) -
      (1 - (p : ℝ)) * Real.log (1 - p_min) - Real.binEntropy (p : ℝ)) ≤ binaryKL p q := by
  rcases (unitInterval.nonneg q).eq_or_lt with hq0 | hq_pos
  · have hq_eq : q = 0 := Subtype.ext hq0.symm
    rw [hq_eq, binaryKL_zero_right]
    split_ifs with hp0
    · rw [hp0, le_antisymm (hq0 ▸ hq_lo) hp_min_nn]; simp
    · exact le_top
  · rcases (unitInterval.le_one q).eq_or_lt with hq1 | hq_lt_one
    · have hq_eq : q = 1 := Subtype.ext hq1
      rw [hq_eq, binaryKL_one_right]
      split_ifs with hp1
      · rw [hp1, le_antisymm hp_max_le (hq1 ▸ hq_hi)]; simp
      · exact le_top
    · rw [binaryKL_of_pos_of_lt_one_eq_sub_binEntropy p q hq_pos hq_lt_one]
      refine ENNReal.ofReal_le_ofReal ?_
      have hlog1 := Real.log_le_log (one_div_pos.mpr hp_max_pos)
        (one_div_le_one_div_of_le hq_pos hq_hi)
      have hterm1 := mul_le_mul_of_nonneg_left hlog1 (unitInterval.nonneg p)
      have hlog2 := Real.log_le_log (one_div_pos.mpr (sub_pos.mpr hp_min_lt))
        (one_div_le_one_div_of_le (sub_pos.mpr hq_lt_one) (sub_le_sub_left hq_lo 1))
      have hmul := mul_le_mul_of_nonneg_left hlog2 (sub_nonneg.mpr (unitInterval.le_one p))
      rw [one_div, Real.log_inv] at hmul
      linarith

private lemma ofReal_sub_binEntropy_le_binaryKL_of_le (p q : unitInterval) {r : ℝ}
    (hr_pos : 0 < r) (hr_lt_one : r < 1) (hqr : (q : ℝ) ≤ r) :
    ENNReal.ofReal ((p : ℝ) * Real.log (1 / r) - Real.binEntropy (p : ℝ)) ≤ binaryKL p q := by
  have h := ofReal_braunPokutta_le_binaryKL p q le_rfl zero_lt_one hr_pos hr_lt_one.le
    (unitInterval.nonneg q) hqr
  simpa using h

private lemma klFun_weighted_eq {p r : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hr0 : 0 < r) (hr1 : r < 1) :
    r * klFun (p / r) + (1 - r) * klFun ((1 - p) / (1 - r)) =
      -Real.log (1 - r) - (Real.binEntropy p + p * Real.log (r / (1 - r))) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have ht1 : r * klFun (p / r) = p * Real.log p - p * Real.log r + r - p := by
    rw [klFun_apply]
    rcases hp0.eq_or_lt with rfl | hpos
    · simp
    · rw [Real.log_div hpos.ne' hr0.ne']
      have hmul : r * (p / r) = p := mul_div_cancel₀ p hr0.ne'
      linear_combination (Real.log p - Real.log r - 1) * hmul
  have ht2 : (1 - r) * klFun ((1 - p) / (1 - r)) =
      (1 - p) * Real.log (1 - p) - (1 - p) * Real.log (1 - r) + (1 - r) - (1 - p) := by
    rw [klFun_apply]
    rcases (sub_nonneg.mpr hp1).eq_or_lt with h0 | hpos
    · have hp_one : p = 1 := by linarith
      subst hp_one; simp
    · rw [Real.log_div hpos.ne' h1r.ne']
      have hmul : (1 - r) * ((1 - p) / (1 - r)) = 1 - p := mul_div_cancel₀ (1 - p) h1r.ne'
      linear_combination (Real.log (1 - p) - Real.log (1 - r) - 1) * hmul
  rw [ht1, ht2, binEntropy_eq_neg_mul_log_sub, Real.log_div hr0.ne' h1r.ne']; ring

private lemma binEntropy_add_mul_log_mono_on {a b p₁ p₂ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hp₁ : 0 ≤ p₁) (hp₁₂ : p₁ ≤ p₂) (hp₂ : p₂ ≤ a / (a + b)) :
    Real.binEntropy p₁ + p₁ * Real.log (a / b) ≤ Real.binEntropy p₂ + p₂ * Real.log (a / b) := by
  let r : ℝ := a / (a + b)
  have hab : 0 < a + b := add_pos ha hb
  have hr0 : 0 < r := div_pos ha hab
  have h1r_eq : 1 - r = b / (a + b) := by dsimp [r]; field_simp [hab.ne']; ring
  have h1r0 : 0 < 1 - r := h1r_eq ▸ div_pos hb hab
  have hr1 : r < 1 := sub_pos.mp h1r0
  have hratio : r / (1 - r) = a / b := by rw [h1r_eq]; dsimp [r]; field_simp [hab.ne', hb.ne']
  rcases eq_or_lt_of_le (hp₁₂.trans hp₂) with hp₁r | hp₁_lt_r
  · rw [le_antisymm (hp₂.trans hp₁r.symm.le) hp₁₂]
  · let u : ℝ := (r - p₂) / (r - p₁)
    let v : ℝ := (p₂ - p₁) / (r - p₁)
    have hrp₁ : 0 < r - p₁ := sub_pos.mpr hp₁_lt_r
    have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.mpr hp₂) hrp₁.le
    have hv0 : 0 ≤ v := div_nonneg (sub_nonneg.mpr hp₁₂) hrp₁.le
    have huv : u + v = 1 := by dsimp [u, v]; rw [← add_div, sub_add_sub_cancel, div_self hrp₁.ne']
    have hu1 : u ≤ 1 := by linarith
    have hc1 : u * (p₁ / r) + v * 1 = p₂ / r := by
      dsimp [u, v]; field_simp [hrp₁.ne', hr0.ne']; ring
    have hc2 : u * ((1 - p₁) / (1 - r)) + v * 1 = (1 - p₂) / (1 - r) := by
      dsimp [u, v]; field_simp [hrp₁.ne', h1r0.ne']; ring
    have hp₁r_nn : 0 ≤ p₁ / r := div_nonneg hp₁ hr0.le
    have h1p₁_nn : 0 ≤ (1 - p₁) / (1 - r) :=
      div_nonneg (sub_nonneg.mpr (hp₁_lt_r.trans hr1).le) h1r0.le
    have hk1 : klFun (p₂ / r) ≤ klFun (p₁ / r) := by
      have hconv := convexOn_klFun.2 hp₁r_nn zero_le_one hu0 hv0 huv
      simp only [smul_eq_mul, hc1, klFun_one, mul_zero, add_zero] at hconv
      exact hconv.trans (mul_le_of_le_one_left (klFun_nonneg hp₁r_nn) hu1)
    have hk2 : klFun ((1 - p₂) / (1 - r)) ≤ klFun ((1 - p₁) / (1 - r)) := by
      have hconv := convexOn_klFun.2 h1p₁_nn zero_le_one hu0 hv0 huv
      simp only [smul_eq_mul, hc2, klFun_one, mul_zero, add_zero] at hconv
      exact hconv.trans (mul_le_of_le_one_left (klFun_nonneg h1p₁_nn) hu1)
    have hsum := add_le_add (mul_le_mul_of_nonneg_left hk1 hr0.le)
      (mul_le_mul_of_nonneg_left hk2 h1r0.le)
    rw [klFun_weighted_eq (hp₁.trans hp₁₂) (hp₂.trans hr1.le) hr0 hr1,
      klFun_weighted_eq hp₁ (hp₁_lt_r.trans hr1).le hr0 hr1, hratio] at hsum
    linarith

private lemma ball_prob_iInf_iSup_bounds {Ω 𝓧 : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Xprev : Ω → 𝓧) (ρ : 𝓧 → 𝓧 → ℝ) (t : ℝ) :
    0 ≤ (⨅ x : 𝓧, P.real {ω | ρ x (Xprev ω) ≤ t}) ∧
      (⨆ x : 𝓧, P.real {ω | ρ x (Xprev ω) ≤ t}) ≤ 1 ∧
      (∀ x : 𝓧, (⨅ y : 𝓧, P.real {ω | ρ y (Xprev ω) ≤ t}) ≤ P.real {ω | ρ x (Xprev ω) ≤ t}) ∧
      (∀ x : 𝓧, P.real {ω | ρ x (Xprev ω) ≤ t} ≤ ⨆ y : 𝓧, P.real {ω | ρ y (Xprev ω) ≤ t}) := by
  have : Nonempty Ω := Measure.nonempty_of_neZero P
  have : Nonempty 𝓧 := Nonempty.map Xprev inferInstance
  have hlo : BddBelow (Set.range fun x : 𝓧 ↦ P.real {ω | ρ x (Xprev ω) ≤ t}) :=
    ⟨0, by rintro _ ⟨_, rfl⟩; exact measureReal_nonneg⟩
  have hhi : BddAbove (Set.range fun x : 𝓧 ↦ P.real {ω | ρ x (Xprev ω) ≤ t}) :=
    ⟨1, by rintro _ ⟨_, rfl⟩; exact measureReal_le_one⟩
  exact ⟨le_ciInf fun _ ↦ measureReal_nonneg, ciSup_le fun _ ↦ measureReal_le_one,
    ciInf_le hlo, le_ciSup hhi⟩

end Helpers

/-! ### Continuum Fano's Inequality (Duchi & Wainwright 2013) -/

section ContinuumFano

/-- **Continuum Fano's Inequality (`ℝ≥0∞` binary-entropy form, Duchi & Wainwright 2013)**:
if `Xcurr` is uniformly distributed on a measurable set `𝒳`
(`P.map Xcurr = (μ 𝒳)⁻¹ • μ.restrict 𝒳`), `Xprev ∈ 𝒳` `P`-almost everywhere, and every `ρ`-ball
centered at `y ∈ 𝒳` intersects `𝒳` in `μ`-measure at most `M_t > 0`, then with
`P_t = P[ρ(Xcurr, Xprev) ≥ t]`,
`ENNReal.ofReal ((1 - P_t) * log (μ.real 𝒳 / M_t) - H_2(P_t)) ≤ I(Xcurr; Xprev)`. -/
theorem continuum_fano_ofReal_le {Ω H : Type*} [MeasurableSpace Ω] [MeasurableSpace H]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure H} {𝒳 : Set H} (h𝒳 : MeasurableSet 𝒳)
    {Xcurr Xprev : Ω → H} (hXcurr : Measurable Xcurr) (hXprev : Measurable Xprev)
    (hunif : P.map Xcurr = (μ 𝒳)⁻¹ • μ.restrict 𝒳) (hXprev_mem : ∀ᵐ ω ∂P, Xprev ω ∈ 𝒳)
    {ρ : H → H → ℝ} (hρ : Measurable (fun p : H × H ↦ ρ p.1 p.2)) {t M_t : ℝ} (hMt_pos : 0 < M_t)
    (hMt : ∀ y ∈ 𝒳, μ.real ({x : H | ρ x y ≤ t} ∩ 𝒳) ≤ M_t) :
    let P_t := P.real {ω | t ≤ ρ (Xcurr ω) (Xprev ω)}
    ENNReal.ofReal ((1 - P_t) * Real.log (μ.real 𝒳 / M_t) - Real.binEntropy P_t) ≤
      mutualInfoRV Xcurr Xprev P := by
  intro P_t
  obtain ⟨hμ_pos, hμ_top⟩ := measure_pos_and_ne_top_of_map_eq_smul_restrict hXcurr hunif
  let γ : Measure (H × H) := P.map (fun ω ↦ (Xcurr ω, Xprev ω))
  let π : Measure (H × H) := (P.map Xcurr).prod (P.map Xprev)
  have hγ_prob : IsProbabilityMeasure γ :=
    (Measure.isProbabilityMeasure_map_iff (hXcurr.prodMk hXprev).aemeasurable).2 inferInstance
  have hXcurr_prob : IsProbabilityMeasure (P.map Xcurr) :=
    (Measure.isProbabilityMeasure_map_iff hXcurr.aemeasurable).2 inferInstance
  have hXprev_prob : IsProbabilityMeasure (P.map Xprev) :=
    (Measure.isProbabilityMeasure_map_iff hXprev.aemeasurable).2 inferInstance
  have hπ_prob : IsProbabilityMeasure π := inferInstance
  have hmi_eq : mutualInfoRV Xcurr Xprev P = klDiv γ π := by
    rw [mutualInfoRV_def, mutualInfo_def, Measure.fst_map_prodMk hXcurr hXprev,
      Measure.snd_map_prodMk hXcurr hXprev]
  let S : Set (H × H) := {p : H × H | ρ p.1 p.2 < t}
  have hS : MeasurableSet S := hρ measurableSet_Iio
  have hγS : γ.real S = 1 - P_t := by
    have hpre : (fun ω ↦ (Xcurr ω, Xprev ω)) ⁻¹' S = {ω | t ≤ ρ (Xcurr ω) (Xprev ω)}ᶜ := by
      ext ω; simp [S, not_le]
    have hmeas_ge : MeasurableSet {ω | t ≤ ρ (Xcurr ω) (Xprev ω)} :=
      (hρ.comp (hXcurr.prodMk hXprev)) measurableSet_Ici
    rw [Measure.real, Measure.map_apply (hXcurr.prodMk hXprev) hS, hpre, ← Measure.real,
      probReal_compl_eq_one_sub₀ hmeas_ge.nullMeasurableSet]
  have hunif_real : ∀ A : Set H, (P.map Xcurr).real A = μ.real (A ∩ 𝒳) / μ.real 𝒳 := fun A ↦ by
    rw [hunif, Measure.real, smul_apply, smul_eq_mul, Measure.restrict_apply' h𝒳,
      ENNReal.toReal_mul, ENNReal.toReal_inv, Measure.real, Measure.real, div_eq_inv_mul]
  have hXprev_ae : ∀ᵐ y ∂(P.map Xprev), y ∈ 𝒳 := (ae_map_iff hXprev.aemeasurable h𝒳).2 hXprev_mem
  have hπS : π.real S ≤ M_t / μ.real 𝒳 := by
    rw [(prod_measureReal_apply_symm (P.map Xcurr) (P.map Xprev) hS).1]
    calc ∫ y, (P.map Xcurr).real {x : H | (x, y) ∈ S} ∂(P.map Xprev)
        ≤ ∫ _ : H, M_t / μ.real 𝒳 ∂(P.map Xprev) := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg)
            (integrable_const _) (hXprev_ae.mono fun y hy ↦ ?_)
          dsimp only
          rw [hunif_real]
          refine div_le_div_of_nonneg_right ?_ hμ_pos.le
          have hsub : {x : H | (x, y) ∈ S} ∩ 𝒳 ⊆ {x : H | ρ x y ≤ t} ∩ 𝒳 :=
            Set.inter_subset_inter_left 𝒳 fun _ (hx : ρ _ y < t) ↦ hx.le
          have hfin_inter : μ ({x : H | ρ x y ≤ t} ∩ 𝒳) ≠ ∞ :=
            ne_top_of_le_ne_top hμ_top (measure_mono Set.inter_subset_right)
          exact (measureReal_mono hsub hfin_inter).trans (hMt y hy)
      _ = M_t / μ.real 𝒳 := by simp
  by_cases hratio : 1 ≤ M_t / μ.real 𝒳
  · have hlog_le : Real.log (μ.real 𝒳 / M_t) ≤ 0 := by
      refine Real.log_nonpos (div_nonneg hμ_pos.le hMt_pos.le) ?_
      rw [div_le_one hMt_pos]
      linarith [(one_le_div hμ_pos).1 hratio]
    have hP_le_one : P_t ≤ 1 := measureReal_le_one
    have hnonpos : (1 - P_t) * Real.log (μ.real 𝒳 / M_t) - Real.binEntropy P_t ≤ 0 := by
      have h1 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hP_le_one) hlog_le
      have h2 := Real.binEntropy_nonneg (p := P_t) measureReal_nonneg hP_le_one
      linarith
    rw [ENNReal.ofReal_of_nonpos hnonpos]
    exact zero_le
  · push Not at hratio
    have hdp := hmi_eq ▸ binaryKL_measureReal_le_klDiv γ π hS
    let p : unitInterval := ⟨γ.real S, ⟨measureReal_nonneg, measureReal_le_one⟩⟩
    let q : unitInterval := ⟨π.real S, ⟨measureReal_nonneg, measureReal_le_one⟩⟩
    have hbin_le := ofReal_sub_binEntropy_le_binaryKL_of_le p q
      (div_pos hMt_pos hμ_pos) hratio hπS
    have hp_val : (p : ℝ) = 1 - P_t := hγS
    rw [hp_val, one_div_div M_t (μ.real 𝒳), Real.binEntropy_one_sub P_t] at hbin_le
    exact hbin_le.trans hdp

/-- **Continuum Fano's Inequality (`EReal` form, Duchi & Wainwright 2013)**:
without any finiteness assumption on `I(Xcurr; Xprev)`,
`((1 - P_t) * log (μ.real 𝒳 / M_t) - log 2 : EReal) ≤ (I(Xcurr; Xprev) : EReal)`. -/
theorem continuum_fano_ereal_le {Ω H : Type*} [MeasurableSpace Ω] [MeasurableSpace H]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure H} {𝒳 : Set H} (h𝒳 : MeasurableSet 𝒳)
    {Xcurr Xprev : Ω → H} (hXcurr : Measurable Xcurr) (hXprev : Measurable Xprev)
    (hunif : P.map Xcurr = (μ 𝒳)⁻¹ • μ.restrict 𝒳) (hXprev_mem : ∀ᵐ ω ∂P, Xprev ω ∈ 𝒳)
    {ρ : H → H → ℝ} (hρ : Measurable (fun p : H × H ↦ ρ p.1 p.2)) {t M_t : ℝ} (hMt_pos : 0 < M_t)
    (hMt : ∀ y ∈ 𝒳, μ.real ({x : H | ρ x y ≤ t} ∩ 𝒳) ≤ M_t) :
    let P_t := P.real {ω | t ≤ ρ (Xcurr ω) (Xprev ω)}
    (((1 - P_t) * Real.log (μ.real 𝒳 / M_t) - Real.log 2 : ℝ) : EReal) ≤
      (mutualInfoRV Xcurr Xprev P : EReal) := by
  intro P_t
  have hlog : (1 - P_t) * Real.log (μ.real 𝒳 / M_t) - Real.log 2 ≤
      (1 - P_t) * Real.log (μ.real 𝒳 / M_t) - Real.binEntropy P_t := by
    linarith [Real.binEntropy_le_log_two (p := P_t)]
  exact (EReal.coe_le_coe_iff.2 hlog).trans (ereal_coe_le_of_ofReal_le
    (continuum_fano_ofReal_le h𝒳 hXcurr hXprev hunif hXprev_mem hρ hMt_pos hMt))

/-- **Continuum Fano's Inequality (`EReal` supremum form, Duchi & Wainwright 2013)**:
with `M_t = sup_{y ∈ 𝒳} μ.real ({x | ρ x y ≤ t} ∩ 𝒳) > 0` and no finiteness assumption on
`I(Xcurr; Xprev)`,
`((1 - P_t) * log (μ.real 𝒳 / M_t) - log 2 : EReal) ≤ (I(Xcurr; Xprev) : EReal)`. -/
theorem continuum_fano_sSup_ereal_le {Ω H : Type*} [MeasurableSpace Ω] [MeasurableSpace H]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure H} {𝒳 : Set H} (h𝒳 : MeasurableSet 𝒳)
    {Xcurr Xprev : Ω → H} (hXcurr : Measurable Xcurr) (hXprev : Measurable Xprev)
    (hunif : P.map Xcurr = (μ 𝒳)⁻¹ • μ.restrict 𝒳) (hXprev_mem : ∀ᵐ ω ∂P, Xprev ω ∈ 𝒳)
    {ρ : H → H → ℝ} (hρ : Measurable (fun p : H × H ↦ ρ p.1 p.2)) {t : ℝ}
    (hMt_pos : 0 < sSup ((fun y ↦ μ.real ({x : H | ρ x y ≤ t} ∩ 𝒳)) '' 𝒳)) :
    let M_t := sSup ((fun y ↦ μ.real ({x : H | ρ x y ≤ t} ∩ 𝒳)) '' 𝒳)
    let P_t := P.real {ω | t ≤ ρ (Xcurr ω) (Xprev ω)}
    (((1 - P_t) * Real.log (μ.real 𝒳 / M_t) - Real.log 2 : ℝ) : EReal) ≤
      (mutualInfoRV Xcurr Xprev P : EReal) := by
  intro M_t P_t
  obtain ⟨_, hμ_top⟩ := measure_pos_and_ne_top_of_map_eq_smul_restrict hXcurr hunif
  have hbdd : BddAbove ((fun y ↦ μ.real ({x : H | ρ x y ≤ t} ∩ 𝒳)) '' 𝒳) :=
    ⟨μ.real 𝒳, by rintro _ ⟨_, _, rfl⟩; exact measureReal_mono Set.inter_subset_right hμ_top⟩
  exact continuum_fano_ereal_le h𝒳 hXcurr hXprev hunif hXprev_mem hρ hMt_pos
    fun y hy ↦ le_csSup hbdd (Set.mem_image_of_mem _ hy)

/-- **Continuum Fano's Inequality (real binary-entropy form)**: when `I(Xcurr; Xprev) < ∞`,
`(1 - P_t) * log (μ.real 𝒳 / M_t) - H_2(P_t) ≤ (I(Xcurr; Xprev)).toReal`. -/
theorem continuum_fano_binEntropy_le {Ω H : Type*} [MeasurableSpace Ω] [MeasurableSpace H]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure H} {𝒳 : Set H} (h𝒳 : MeasurableSet 𝒳)
    {Xcurr Xprev : Ω → H} (hXcurr : Measurable Xcurr) (hXprev : Measurable Xprev)
    (hunif : P.map Xcurr = (μ 𝒳)⁻¹ • μ.restrict 𝒳) (hXprev_mem : ∀ᵐ ω ∂P, Xprev ω ∈ 𝒳)
    {ρ : H → H → ℝ} (hρ : Measurable (fun p : H × H ↦ ρ p.1 p.2)) {t M_t : ℝ} (hMt_pos : 0 < M_t)
    (hMt : ∀ y ∈ 𝒳, μ.real ({x : H | ρ x y ≤ t} ∩ 𝒳) ≤ M_t)
    (hfin : mutualInfoRV Xcurr Xprev P ≠ ∞) :
    let P_t := P.real {ω | t ≤ ρ (Xcurr ω) (Xprev ω)}
    (1 - P_t) * Real.log (μ.real 𝒳 / M_t) - Real.binEntropy P_t ≤
      (mutualInfoRV Xcurr Xprev P).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal hfin).1
    (continuum_fano_ofReal_le h𝒳 hXcurr hXprev hunif hXprev_mem hρ hMt_pos hMt)

/-- **Continuum Fano's Inequality (real `- log 2` form, Duchi & Wainwright 2013)**:
when `I(Xcurr; Xprev) < ∞`,
`(1 - P_t) * log (μ.real 𝒳 / M_t) - log 2 ≤ (I(Xcurr; Xprev)).toReal`. -/
theorem continuum_fano_log_two_le {Ω H : Type*} [MeasurableSpace Ω] [MeasurableSpace H]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure H} {𝒳 : Set H} (h𝒳 : MeasurableSet 𝒳)
    {Xcurr Xprev : Ω → H} (hXcurr : Measurable Xcurr) (hXprev : Measurable Xprev)
    (hunif : P.map Xcurr = (μ 𝒳)⁻¹ • μ.restrict 𝒳) (hXprev_mem : ∀ᵐ ω ∂P, Xprev ω ∈ 𝒳)
    {ρ : H → H → ℝ} (hρ : Measurable (fun p : H × H ↦ ρ p.1 p.2)) {t M_t : ℝ} (hMt_pos : 0 < M_t)
    (hMt : ∀ y ∈ 𝒳, μ.real ({x : H | ρ x y ≤ t} ∩ 𝒳) ≤ M_t)
    (hfin : mutualInfoRV Xcurr Xprev P ≠ ∞) :
    let P_t := P.real {ω | t ≤ ρ (Xcurr ω) (Xprev ω)}
    (1 - P_t) * Real.log (μ.real 𝒳 / M_t) - Real.log 2 ≤
      (mutualInfoRV Xcurr Xprev P).toReal := by
  intro P_t
  have h1 := continuum_fano_binEntropy_le h𝒳 hXcurr hXprev hunif hXprev_mem hρ hMt_pos hMt hfin
  linarith [Real.binEntropy_le_log_two (p := P_t)]

/-- **Continuum Fano's Inequality (real supremum form)**: when `I(Xcurr; Xprev) < ∞` and
`M_t = sup_{y ∈ 𝒳} μ.real ({x | ρ x y ≤ t} ∩ 𝒳) > 0`,
`(1 - P_t) * log (μ.real 𝒳 / M_t) - log 2 ≤ (I(Xcurr; Xprev)).toReal`. -/
theorem continuum_fano_sSup_log_two_le {Ω H : Type*} [MeasurableSpace Ω] [MeasurableSpace H]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure H} {𝒳 : Set H} (h𝒳 : MeasurableSet 𝒳)
    {Xcurr Xprev : Ω → H} (hXcurr : Measurable Xcurr) (hXprev : Measurable Xprev)
    (hunif : P.map Xcurr = (μ 𝒳)⁻¹ • μ.restrict 𝒳) (hXprev_mem : ∀ᵐ ω ∂P, Xprev ω ∈ 𝒳)
    {ρ : H → H → ℝ} (hρ : Measurable (fun p : H × H ↦ ρ p.1 p.2)) {t : ℝ}
    (hMt_pos : 0 < sSup ((fun y ↦ μ.real ({x : H | ρ x y ≤ t} ∩ 𝒳)) '' 𝒳))
    (hfin : mutualInfoRV Xcurr Xprev P ≠ ∞) :
    let M_t := sSup ((fun y ↦ μ.real ({x : H | ρ x y ≤ t} ∩ 𝒳)) '' 𝒳)
    let P_t := P.real {ω | t ≤ ρ (Xcurr ω) (Xprev ω)}
    (1 - P_t) * Real.log (μ.real 𝒳 / M_t) - Real.log 2 ≤
      (mutualInfoRV Xcurr Xprev P).toReal := by
  intro M_t P_t
  have hereal := continuum_fano_sSup_ereal_le h𝒳 hXcurr hXprev hunif hXprev_mem hρ hMt_pos
  rw [← ENNReal.ofReal_toReal hfin, EReal.coe_ennreal_ofReal,
    max_eq_left ENNReal.toReal_nonneg] at hereal
  exact EReal.coe_le_coe_iff.1 hereal

end ContinuumFano

/-! ### Braun–Pokutta Mutual Information and Conditional Entropy Bounds -/

section BraunPokutta

/-- **Braun–Pokutta Mutual Information Lower Bound (`ℝ≥0∞` form, Braun & Pokutta 2015)**:
for measurable random variables `Xprev, Xcurr : Ω → 𝓧` and symmetric `ρ : 𝓧 → 𝓧 → ℝ` with
ball-probability bounds `p_min ≤ P[ρ(x, Xprev) ≤ t] ≤ p_max`, `0 ≤ p_min < 1`, and `0 < p_max ≤ 1`,
letting `P_t = P[ρ(Xprev, Xcurr) > t]`,
`ENNReal.ofReal ((1 - P_t) * log (1 / p_max) - P_t * log (1 - p_min) - H_2(P_t)) ≤
  I(Xprev; Xcurr)`. -/
theorem braunPokutta_mutualInfo_ofReal_le {Ω 𝓧 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓧]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Xprev Xcurr : Ω → 𝓧} (hXprev : Measurable Xprev) (hXcurr : Measurable Xcurr)
    {ρ : 𝓧 → 𝓧 → ℝ} (hρ : Measurable (fun p : 𝓧 × 𝓧 ↦ ρ p.1 p.2))
    (hsymm : ∀ x y, ρ x y = ρ y x) {t p_min p_max : ℝ}
    (hp_min_nn : 0 ≤ p_min) (hp_min_lt : p_min < 1) (hp_max_pos : 0 < p_max) (hp_max_le : p_max ≤ 1)
    (hp_lo : ∀ x : 𝓧, p_min ≤ P.real {ω | ρ x (Xprev ω) ≤ t})
    (hp_hi : ∀ x : 𝓧, P.real {ω | ρ x (Xprev ω) ≤ t} ≤ p_max) :
    let P_t := P.real {ω | t < ρ (Xprev ω) (Xcurr ω)}
    ENNReal.ofReal ((1 - P_t) * Real.log (1 / p_max) -
      P_t * Real.log (1 - p_min) - Real.binEntropy P_t) ≤ mutualInfoRV Xprev Xcurr P := by
  intro P_t
  let γ : Measure (𝓧 × 𝓧) := P.map (fun ω ↦ (Xprev ω, Xcurr ω))
  let π : Measure (𝓧 × 𝓧) := (P.map Xprev).prod (P.map Xcurr)
  have hγ_prob : IsProbabilityMeasure γ :=
    (Measure.isProbabilityMeasure_map_iff (hXprev.prodMk hXcurr).aemeasurable).2 inferInstance
  have hXprev_prob : IsProbabilityMeasure (P.map Xprev) :=
    (Measure.isProbabilityMeasure_map_iff hXprev.aemeasurable).2 inferInstance
  have hXcurr_prob : IsProbabilityMeasure (P.map Xcurr) :=
    (Measure.isProbabilityMeasure_map_iff hXcurr.aemeasurable).2 inferInstance
  have hπ_prob : IsProbabilityMeasure π := inferInstance
  have hmi_eq : mutualInfoRV Xprev Xcurr P = klDiv γ π := by
    rw [mutualInfoRV_def, mutualInfo_def, Measure.fst_map_prodMk hXprev hXcurr,
      Measure.snd_map_prodMk hXprev hXcurr]
  let S : Set (𝓧 × 𝓧) := {q : 𝓧 × 𝓧 | ρ q.2 q.1 ≤ t}
  have hS : MeasurableSet S := (hρ.comp measurable_swap) measurableSet_Iic
  have hγS : γ.real S = 1 - P_t := by
    have hpre : (fun ω ↦ (Xprev ω, Xcurr ω)) ⁻¹' S = {ω | t < ρ (Xprev ω) (Xcurr ω)}ᶜ := by
      ext ω; simp [S, hsymm (Xcurr ω) (Xprev ω), not_lt]
    have hmeas_gt : MeasurableSet {ω | t < ρ (Xprev ω) (Xcurr ω)} :=
      (hρ.comp (hXprev.prodMk hXcurr)) measurableSet_Ioi
    rw [Measure.real, Measure.map_apply (hXprev.prodMk hXcurr) hS, hpre, ← Measure.real,
      probReal_compl_eq_one_sub₀ hmeas_gt.nullMeasurableSet]
  have hfib : ∀ x : 𝓧, (P.map Xprev).real {x' : 𝓧 | (x', x) ∈ S} =
      P.real {ω | ρ x (Xprev ω) ≤ t} := fun x ↦ by
    have hx_set : MeasurableSet {x' : 𝓧 | (x', x) ∈ S} :=
      (hρ.comp (measurable_const.prodMk measurable_id)) measurableSet_Iic
    rw [Measure.real, Measure.map_apply hXprev hx_set, Measure.real]; rfl
  obtain ⟨hπS_eq, hπS_int⟩ := prod_measureReal_apply_symm (P.map Xprev) (P.map Xcurr) hS
  have hπS_lo : p_min ≤ π.real S := by
    rw [hπS_eq]
    calc p_min = ∫ _ : 𝓧, p_min ∂(P.map Xcurr) := by simp
      _ ≤ ∫ x, (P.map Xprev).real {x' : 𝓧 | (x', x) ∈ S} ∂(P.map Xcurr) :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ hp_min_nn) hπS_int
            (Filter.Eventually.of_forall fun x ↦ by dsimp only; rw [hfib x]; exact hp_lo x)
  have hπS_hi : π.real S ≤ p_max := by
    rw [hπS_eq]
    calc ∫ x, (P.map Xprev).real {x' : 𝓧 | (x', x) ∈ S} ∂(P.map Xcurr)
        ≤ ∫ _ : 𝓧, p_max ∂(P.map Xcurr) :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg)
            (integrable_const _)
            (Filter.Eventually.of_forall fun x ↦ by dsimp only; rw [hfib x]; exact hp_hi x)
      _ = p_max := by simp
  have hdp := hmi_eq ▸ binaryKL_measureReal_le_klDiv γ π hS
  let p : unitInterval := ⟨γ.real S, ⟨measureReal_nonneg, measureReal_le_one⟩⟩
  let q : unitInterval := ⟨π.real S, ⟨measureReal_nonneg, measureReal_le_one⟩⟩
  have hbin_le := ofReal_braunPokutta_le_binaryKL p q hp_min_nn hp_min_lt hp_max_pos hp_max_le
    hπS_lo hπS_hi
  have hp_val : (p : ℝ) = 1 - P_t := hγS
  rw [hp_val, sub_sub_cancel, Real.binEntropy_one_sub P_t] at hbin_le
  exact hbin_le.trans hdp

/-- **Braun–Pokutta Mutual Information Lower Bound (`EReal` form, Braun & Pokutta 2015)**:
without any finiteness assumption on `I(Xprev; Xcurr)`,
`((1 - P_t) * log (1 / p_max) - P_t * log (1 - p_min) - H_2(P_t) : EReal) ≤
  (I(Xprev; Xcurr) : EReal)`. -/
theorem braunPokutta_mutualInfo_ereal_le {Ω 𝓧 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓧]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Xprev Xcurr : Ω → 𝓧} (hXprev : Measurable Xprev) (hXcurr : Measurable Xcurr)
    {ρ : 𝓧 → 𝓧 → ℝ} (hρ : Measurable (fun p : 𝓧 × 𝓧 ↦ ρ p.1 p.2))
    (hsymm : ∀ x y, ρ x y = ρ y x) {t p_min p_max : ℝ}
    (hp_min_nn : 0 ≤ p_min) (hp_min_lt : p_min < 1) (hp_max_pos : 0 < p_max) (hp_max_le : p_max ≤ 1)
    (hp_lo : ∀ x : 𝓧, p_min ≤ P.real {ω | ρ x (Xprev ω) ≤ t})
    (hp_hi : ∀ x : 𝓧, P.real {ω | ρ x (Xprev ω) ≤ t} ≤ p_max) :
    let P_t := P.real {ω | t < ρ (Xprev ω) (Xcurr ω)}
    (((1 - P_t) * Real.log (1 / p_max) -
      P_t * Real.log (1 - p_min) - Real.binEntropy P_t : ℝ) : EReal) ≤
      (mutualInfoRV Xprev Xcurr P : EReal) :=
  ereal_coe_le_of_ofReal_le (braunPokutta_mutualInfo_ofReal_le hXprev hXcurr hρ hsymm
    hp_min_nn hp_min_lt hp_max_pos hp_max_le hp_lo hp_hi)

/-- **Braun–Pokutta Mutual Information Lower Bound (`EReal` infimum/supremum form)**:
with `p_min = ⨅ x, P[ρ(x, Xprev) ≤ t] < 1` and `p_max = ⨆ x, P[ρ(x, Xprev) ≤ t] > 0`,
`((1 - P_t) * log (1 / p_max) - P_t * log (1 - p_min) - H_2(P_t) : EReal) ≤
  (I(Xprev; Xcurr) : EReal)`. -/
theorem braunPokutta_mutualInfo_sInf_sSup_ereal_le {Ω 𝓧 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝓧] {P : Measure Ω} [IsProbabilityMeasure P]
    {Xprev Xcurr : Ω → 𝓧} (hXprev : Measurable Xprev) (hXcurr : Measurable Xcurr)
    {ρ : 𝓧 → 𝓧 → ℝ} (hρ : Measurable (fun p : 𝓧 × 𝓧 ↦ ρ p.1 p.2))
    (hsymm : ∀ x y, ρ x y = ρ y x) {t : ℝ}
    (hp_min_lt : (⨅ x : 𝓧, P.real {ω | ρ x (Xprev ω) ≤ t}) < 1)
    (hp_max_pos : 0 < ⨆ x : 𝓧, P.real {ω | ρ x (Xprev ω) ≤ t}) :
    let p_min := ⨅ x : 𝓧, P.real {ω | ρ x (Xprev ω) ≤ t}
    let p_max := ⨆ x : 𝓧, P.real {ω | ρ x (Xprev ω) ≤ t}
    let P_t := P.real {ω | t < ρ (Xprev ω) (Xcurr ω)}
    (((1 - P_t) * Real.log (1 / p_max) -
      P_t * Real.log (1 - p_min) - Real.binEntropy P_t : ℝ) : EReal) ≤
      (mutualInfoRV Xprev Xcurr P : EReal) := by
  obtain ⟨hnn, hle, hlo, hhi⟩ := ball_prob_iInf_iSup_bounds P Xprev ρ t
  exact braunPokutta_mutualInfo_ereal_le hXprev hXcurr hρ hsymm hnn hp_min_lt hp_max_pos hle hlo hhi

/-- **Braun–Pokutta Mutual Information Lower Bound (real form, Braun & Pokutta 2015)**:
when `I(Xprev; Xcurr) < ∞`,
`(1 - P_t) * log (1 / p_max) - P_t * log (1 - p_min) - H_2(P_t) ≤ (I(Xprev; Xcurr)).toReal`. -/
theorem braunPokutta_mutualInfo_le {Ω 𝓧 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓧]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Xprev Xcurr : Ω → 𝓧} (hXprev : Measurable Xprev) (hXcurr : Measurable Xcurr)
    {ρ : 𝓧 → 𝓧 → ℝ} (hρ : Measurable (fun p : 𝓧 × 𝓧 ↦ ρ p.1 p.2))
    (hsymm : ∀ x y, ρ x y = ρ y x) {t p_min p_max : ℝ}
    (hp_min_nn : 0 ≤ p_min) (hp_min_lt : p_min < 1) (hp_max_pos : 0 < p_max) (hp_max_le : p_max ≤ 1)
    (hp_lo : ∀ x : 𝓧, p_min ≤ P.real {ω | ρ x (Xprev ω) ≤ t})
    (hp_hi : ∀ x : 𝓧, P.real {ω | ρ x (Xprev ω) ≤ t} ≤ p_max)
    (hfin : mutualInfoRV Xprev Xcurr P ≠ ∞) :
    let P_t := P.real {ω | t < ρ (Xprev ω) (Xcurr ω)}
    (1 - P_t) * Real.log (1 / p_max) -
      P_t * Real.log (1 - p_min) - Real.binEntropy P_t ≤
      (mutualInfoRV Xprev Xcurr P).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal hfin).1
    (braunPokutta_mutualInfo_ofReal_le hXprev hXcurr hρ hsymm hp_min_nn hp_min_lt
      hp_max_pos hp_max_le hp_lo hp_hi)

/-- Discrete finite-alphabet specialization of `braunPokutta_mutualInfo_le`, where measurability of
`ρ` and finiteness of mutual information are discharged automatically. -/
theorem braunPokutta_mutualInfo_le_discrete {Ω 𝓧 : Type*} [MeasurableSpace Ω]
    [Finite 𝓧] [MeasurableSpace 𝓧] [MeasurableSingletonClass 𝓧]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Xprev Xcurr : Ω → 𝓧} (hXprev : Measurable Xprev) (hXcurr : Measurable Xcurr)
    (ρ : 𝓧 → 𝓧 → ℝ) (hsymm : ∀ x y, ρ x y = ρ y x) {t p_min p_max : ℝ}
    (hp_min_nn : 0 ≤ p_min) (hp_min_lt : p_min < 1) (hp_max_pos : 0 < p_max) (hp_max_le : p_max ≤ 1)
    (hp_lo : ∀ x : 𝓧, p_min ≤ P.real {ω | ρ x (Xprev ω) ≤ t})
    (hp_hi : ∀ x : 𝓧, P.real {ω | ρ x (Xprev ω) ≤ t} ≤ p_max) :
    let P_t := P.real {ω | t < ρ (Xprev ω) (Xcurr ω)}
    (1 - P_t) * Real.log (1 / p_max) -
      P_t * Real.log (1 - p_min) - Real.binEntropy P_t ≤
      (mutualInfoRV Xprev Xcurr P).toReal :=
  braunPokutta_mutualInfo_le hXprev hXcurr Measurable.of_discrete hsymm hp_min_nn hp_min_lt
    hp_max_pos hp_max_le hp_lo hp_hi (mutualInfoRV_ne_top_of_fintype Xprev Xcurr P)

/-- **Conditional Entropy Fano's Inequality (Braun & Pokutta 2015)**: for discrete finite-alphabet
random variables `Xprev, Xcurr : Ω → 𝓧` and symmetric `ρ`,
`H(Xcurr | Xprev) ≤ H(Xcurr) + log p_max + H_2(P_t) + P_t * log ((1 - p_min) / p_max)`. -/
theorem braunPokutta_condEntropy_le {Ω 𝓧 : Type*} [MeasurableSpace Ω]
    [Fintype 𝓧] [MeasurableSpace 𝓧] [MeasurableSingletonClass 𝓧]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Xprev Xcurr : Ω → 𝓧} (hXprev : Measurable Xprev) (hXcurr : Measurable Xcurr)
    (ρ : 𝓧 → 𝓧 → ℝ) (hsymm : ∀ x y, ρ x y = ρ y x) {t p_min p_max : ℝ}
    (hp_min_nn : 0 ≤ p_min) (hp_min_lt : p_min < 1) (hp_max_pos : 0 < p_max) (hp_max_le : p_max ≤ 1)
    (hp_lo : ∀ x : 𝓧, p_min ≤ P.real {ω | ρ x (Xprev ω) ≤ t})
    (hp_hi : ∀ x : 𝓧, P.real {ω | ρ x (Xprev ω) ≤ t} ≤ p_max) :
    let P_t := P.real {ω | t < ρ (Xprev ω) (Xcurr ω)}
    condEntropyRVReal Xcurr Xprev P ≤
      shannonEntropyRVReal Xcurr P + Real.log p_max +
        Real.binEntropy P_t + P_t * Real.log ((1 - p_min) / p_max) := by
  intro P_t
  have hmi := braunPokutta_mutualInfo_le_discrete hXprev hXcurr ρ hsymm hp_min_nn hp_min_lt
    hp_max_pos hp_max_le hp_lo hp_hi
  rw [mutualInfoRV_comm hXprev.aemeasurable hXcurr.aemeasurable,
    toReal_mutualInfoRV_eq_sub_condEntropyRVReal hXcurr.aemeasurable hXprev.aemeasurable] at hmi
  have hlog1 : Real.log (1 / p_max) = -Real.log p_max := by rw [one_div, Real.log_inv]
  have hlog2 : Real.log ((1 - p_min) / p_max) = Real.log (1 - p_min) - Real.log p_max :=
    Real.log_div (sub_pos.mpr hp_min_lt).ne' hp_max_pos.ne'
  rw [hlog1] at hmi
  rw [hlog2]
  linarith

/-- **Conditional Entropy Fano's Inequality (infimum/supremum form)**: with
`p_min = ⨅ x, P[ρ(x, Xprev) ≤ t] < 1` and `p_max = ⨆ x, P[ρ(x, Xprev) ≤ t] > 0`,
`H(Xcurr | Xprev) ≤ H(Xcurr) + log p_max + H_2(P_t) + P_t * log ((1 - p_min) / p_max)`. -/
theorem braunPokutta_condEntropy_sInf_sSup_le {Ω 𝓧 : Type*} [MeasurableSpace Ω]
    [Fintype 𝓧] [MeasurableSpace 𝓧] [MeasurableSingletonClass 𝓧]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Xprev Xcurr : Ω → 𝓧} (hXprev : Measurable Xprev) (hXcurr : Measurable Xcurr)
    (ρ : 𝓧 → 𝓧 → ℝ) (hsymm : ∀ x y, ρ x y = ρ y x) {t : ℝ}
    (hp_min_lt : (⨅ x : 𝓧, P.real {ω | ρ x (Xprev ω) ≤ t}) < 1)
    (hp_max_pos : 0 < ⨆ x : 𝓧, P.real {ω | ρ x (Xprev ω) ≤ t}) :
    let p_min := ⨅ x : 𝓧, P.real {ω | ρ x (Xprev ω) ≤ t}
    let p_max := ⨆ x : 𝓧, P.real {ω | ρ x (Xprev ω) ≤ t}
    let P_t := P.real {ω | t < ρ (Xprev ω) (Xcurr ω)}
    condEntropyRVReal Xcurr Xprev P ≤
      shannonEntropyRVReal Xcurr P + Real.log p_max +
        Real.binEntropy P_t + P_t * Real.log ((1 - p_min) / p_max) := by
  obtain ⟨hnn, hle, hlo, hhi⟩ := ball_prob_iInf_iSup_bounds P Xprev ρ t
  exact braunPokutta_condEntropy_le hXprev hXcurr ρ hsymm hnn hp_min_lt hp_max_pos hle hlo hhi

/-- **Proximal redundancy implies informational redundancy**: if `Xprev` and `Xcurr` are `(t, δ)`-
proximally redundant with `δ ≤ (1 - p_min) / (1 - p_min + p_max)` and the Braun–Pokutta
conditional-entropy bound evaluated at `δ` is strictly below `ε`, then `Xprev` and `Xcurr` are
`ε`-informationally redundant (`H(Xcurr | Xprev) < ε`). -/
theorem isInformationalRedundant_of_isProximalRedundant {Ω 𝓧 : Type*} [MeasurableSpace Ω]
    [Fintype 𝓧] [MeasurableSpace 𝓧] [MeasurableSingletonClass 𝓧]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Xprev Xcurr : Ω → 𝓧} (hXprev : Measurable Xprev) (hXcurr : Measurable Xcurr)
    (ρ : 𝓧 → 𝓧 → ℝ) (hsymm : ∀ x y, ρ x y = ρ y x) {t δ ε p_min p_max : ℝ}
    (hp_min_nn : 0 ≤ p_min) (hp_min_lt : p_min < 1) (hp_max_pos : 0 < p_max) (hp_max_le : p_max ≤ 1)
    (hp_lo : ∀ x : 𝓧, p_min ≤ P.real {ω | ρ x (Xprev ω) ≤ t})
    (hp_hi : ∀ x : 𝓧, P.real {ω | ρ x (Xprev ω) ≤ t} ≤ p_max)
    (hprox : IsProximalRedundant ρ Xprev Xcurr P t δ)
    (hδ_le : δ ≤ (1 - p_min) / (1 - p_min + p_max))
    (h_bound : shannonEntropyRVReal Xcurr P + Real.log p_max +
      Real.binEntropy δ + δ * Real.log ((1 - p_min) / p_max) < ε) :
    IsInformationalRedundant Xprev Xcurr P ε := by
  rw [isInformationalRedundant_iff]
  let P_t := P.real {ω | t < ρ (Xprev ω) (Xcurr ω)}
  have hcond := braunPokutta_condEntropy_le hXprev hXcurr ρ hsymm hp_min_nn hp_min_lt
    hp_max_pos hp_max_le hp_lo hp_hi
  have hPt_le_δ : P_t ≤ δ := by
    rw [isProximalRedundant_iff] at hprox
    have hsub : {ω | ρ (Xcurr ω) (Xprev ω) < t} ⊆ {ω | t < ρ (Xprev ω) (Xcurr ω)}ᶜ := by
      intro ω hω
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
      rw [hsymm (Xprev ω) (Xcurr ω)]
      exact hω.le
    have hρ_meas : Measurable (fun p : 𝓧 × 𝓧 ↦ ρ p.1 p.2) := Measurable.of_discrete
    have hmeas : MeasurableSet {ω | t < ρ (Xprev ω) (Xcurr ω)} :=
      (hρ_meas.comp (hXprev.prodMk hXcurr)) measurableSet_Ioi
    have hcompl : P.real {ω | t < ρ (Xprev ω) (Xcurr ω)}ᶜ = 1 - P_t :=
      probReal_compl_eq_one_sub₀ hmeas.nullMeasurableSet
    have hmono : P.real {ω | ρ (Xcurr ω) (Xprev ω) < t} ≤ 1 - P_t :=
      hcompl ▸ measureReal_mono hsub (measure_ne_top P _)
    linarith
  have hmono_f := binEntropy_add_mul_log_mono_on (sub_pos.mpr hp_min_lt) hp_max_pos
    measureReal_nonneg hPt_le_δ hδ_le
  linarith

end BraunPokutta

end Papers.arxiv_2509_25584
