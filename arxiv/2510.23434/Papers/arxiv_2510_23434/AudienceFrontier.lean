module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aristotelis Epanomeritakis, Davide Viviano,
   "Learning What to Learn: Experimental Design when Combining Experimental with Observational
   Evidence", arXiv:2510.23434 (v6), https://arxiv.org/abs/2510.23434v6. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2510_23434.Setup
public import Papers.arxiv_2510_23434.GaussianAudience
public import Papers.arxiv_2510_23434.FrontierGeometry

import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Audience Proportional Regret, Pareto Frontiers, and Finite Grid Approximation

Formalization of `arXiv:2510.23434v6`, Section 4:
1. Audience proportional regret (`oracleAudienceRisk`, `audienceRegret`) and Pareto frontiers
   (`designFrontier`, `oracleFrontier`, `designUpperSet`) re-exported from `FrontierGeometry`.
2. Pareto frontier domination characterization (`audienceRegret_le_iff_frontier_domination`,
   `audienceRegret_eq_frontier_domination`).
3. Finite-grid scalarization approximation (`scalarizedDesignRisk`, `scalarizedOracleRisk`,
   `gridProgramMinRisk`, `exists_lipschitz_scalarizedDesignRisk`,
   `audienceRegret_eq_iSup_scalarized`, `finite_frontier_approximation`,
   `finite_frontier_approximation_of_min`).

## Source correspondence

* `paper_v3.tex` (`arXiv:2510.23434v6`):
  - Definitions `\ref{defn:audience_regret}`, `\ref{defn:pareto}`: `oracleAudienceRisk`,
    `audienceRegret`, `designFrontier`, `oracleFrontier`.
  - Theorem `\ref{thm:audience_frontier}` (`\eqref{eq:frontier_domination}`):
    `audienceRegret_le_iff_frontier_domination`, `audienceRegret_eq_frontier_domination`.
  - Corollary `\ref{cor:finite_frontier_approximation}` (`\eqref{eq:finite_lambda_program}`):
    `scalarizedDesignRisk`, `scalarizedOracleRisk`, `gridProgramMinRisk`,
    `exists_lipschitz_scalarizedDesignRisk`, `audienceRegret_eq_iSup_scalarized`,
    `finite_frontier_approximation`, `finite_frontier_approximation_of_min`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Matrix Set Filter
open scoped RealInnerProductSpace ENNReal Pointwise Topology

namespace Papers.arxiv_2510_23434

/-! ### Pareto frontier domination characterization of audience regret -/

section FrontierDominationTheorem

variable {p_o p p_e : ℕ}

private lemma worstCaseAudienceRisk_le_of_audienceRegret_le
    {Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ}
    {D : Set (ExperimentDesign p_o p_e)} (hD : IsFeasibleDesignSet Λ D)
    (C : UncertaintySet p_o) (τ : EuclideanSpace ℝ (Fin p) → ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin p)) (hω : gradient τ θ₀ ≠ 0)
    {d : ExperimentDesign p_o p_e} {R : ℝ} (hR : 0 ≤ R)
    (hreg : audienceRegret Λ D C τ θ₀ d ≤ ENNReal.ofReal R) {B : ℝ} (hB : 0 ≤ B) :
    worstCaseAudienceRisk Λ d C B τ θ₀ ≤ R * oracleAudienceRisk Λ D C τ θ₀ B := by
  have hpos := oracleAudienceRisk_pos hD C τ θ₀ hω B
  have hratio := (le_audienceRegret Λ D C τ θ₀ d hB).trans hreg
  rwa [regretRatio_eq_of_pos hpos, ENNReal.ofReal_le_ofReal_iff hR, div_le_iff₀ hpos] at hratio

private lemma add_mul_le_of_scalarized_le {t α₁ β₁ α₂ β₂ : ℝ} (ht : 0 ≤ t)
    (hle : (1 - t / (1 + t)) * α₁ + (t / (1 + t)) * β₁ ≤
      (1 - t / (1 + t)) * α₂ + (t / (1 + t)) * β₂) : α₁ + t * β₁ ≤ α₂ + t * β₂ := by
  have h1 : 1 - t / (1 + t) = 1 / (1 + t) := by field_simp; ring
  rw [h1] at hle; have hmul := mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ 1 + t)
  have hL : (1 / (1 + t) * α₁ + t / (1 + t) * β₁) * (1 + t) = α₁ + t * β₁ := by field_simp
  have hR : (1 / (1 + t) * α₂ + t / (1 + t) * β₂) * (1 + t) = α₂ + t * β₂ := by field_simp
  linarith

/-- Threshold characterization of audience proportional regret: for `R \ge 1`,
`\mathcal{R}^{\mathrm{Bayes}}(d) \le R` iff every point of `\mathcal{F}^\star` is coordinatewise
dominated by some point of `\mathcal{F}(d)` scaled by `1 / R`. -/
theorem audienceRegret_le_iff_frontier_domination
    {Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ}
    {D : Set (ExperimentDesign p_o p_e)} (hD : IsFeasibleDesignSet Λ D)
    (C : UncertaintySet p_o) (τ : EuclideanSpace ℝ (Fin p) → ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin p)) (hω : gradient τ θ₀ ≠ 0)
    (horacle : ∀ lam ∈ Set.Icc (0 : ℝ) 1,
      ∃ d' ∈ D, ∃ a' : EuclideanSpace ℝ (Fin p_o ⊕ d'.experiments),
        (Λ d'.experiments)ᵀ *ᵥ a'.ofLp = (gradient τ θ₀).ofLp ∧
        ∀ d'' ∈ D, ∀ a'' : EuclideanSpace ℝ (Fin p_o ⊕ d''.experiments),
          (Λ d''.experiments)ᵀ *ᵥ a''.ofLp = (gradient τ θ₀).ofLp →
          (1 - lam) * alphaVar d'.cov a' + lam * betaSens C a' ≤
            (1 - lam) * alphaVar d''.cov a'' + lam * betaSens C a'')
    {d : ExperimentDesign p_o p_e} (hd : d ∈ D) {R : ℝ} (hR : 1 ≤ R) :
    audienceRegret Λ D C τ θ₀ d ≤ ENNReal.ofReal R ↔ ∀ q ∈ oracleFrontier Λ D C τ θ₀,
      ∃ pPt ∈ designFrontier Λ C τ θ₀ d, pPt.1 ≤ R * q.1 ∧ pPt.2 ≤ R * q.2 := by
  have hR_nn : 0 ≤ R := zero_le_one.trans hR; obtain ⟨_, _, _, _, _, _, _, hprop⟩ := id hD
  have hcov : d.cov.PosDef := hD.cov_posDef hd
  have hΛ : Function.Injective (Λ d.experiments).mulVecLin := (hprop d hd).2.2.2.1
  constructor
  · intro hreg q hq
    suffices hmem : (R * q.1, R * q.2) ∈
        designFrontier Λ C τ θ₀ d + (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) by
      rw [Set.mem_add] at hmem; rcases hmem with ⟨pPt, hpPt, ⟨r₁, r₂⟩, ⟨hr₁, hr₂⟩, hsum⟩
      have h1 : 0 ≤ r₁ := hr₁; have h2 : 0 ≤ r₂ := hr₂
      have hf1 : pPt.1 + r₁ = R * q.1 := congrArg Prod.fst hsum
      have hf2 : pPt.2 + r₂ = R * q.2 := congrArg Prod.snd hsum
      exact ⟨pPt, hpPt, by linarith, by linarith⟩
    rw [designFrontier_add_nonneg_eq hcov C τ θ₀]; by_contra hnot_mem
    obtain ⟨f, u, hfu, hfG⟩ := geometric_hahn_banach_point_closed
      (convex_designUpperSet hcov.posSemidef C τ θ₀) (isClosed_designUpperSet hcov C τ θ₀) hnot_mem
    let q₁ : ℝ := f (1, 0); let q₂ : ℝ := f (0, 1)
    have hf_eval : ∀ z : ℝ × ℝ, f z = q₁ * z.1 + q₂ * z.2 := strongDual_prod_apply f
    obtain ⟨p₀, hp₀⟩ := designFrontier_nonempty hcov hΛ C τ θ₀
    have hp₀_G : p₀ ∈ designUpperSet Λ C τ θ₀ d := by
      rw [← designFrontier_add_nonneg_eq hcov C τ θ₀]
      exact ⟨p₀, hp₀, (0, 0), ⟨le_rfl, le_rfl⟩, by simp⟩
    obtain ⟨_, _, a₀, ha₀, _, _⟩ := id hp₀_G
    have hq₁_nn : 0 ≤ q₁ := strongDual_nonneg_of_ray hfG p₀ (1, 0) fun r hr ↦
      (mem_designUpperSet_iff Λ C τ θ₀ d (p₀ + r • (1, 0))).2
        ⟨by change 0 ≤ p₀.1 + r * 1; linarith, by change 0 ≤ p₀.2 + r * 0; linarith, a₀, ha₀,
          by change alphaVar d.cov a₀ ≤ p₀.1 + r * 1; linarith,
          by change betaSens C a₀ ≤ p₀.2 + r * 0; linarith⟩
    have hq₂_nn : 0 ≤ q₂ := strongDual_nonneg_of_ray hfG p₀ (0, 1) fun r hr ↦
      (mem_designUpperSet_iff Λ C τ θ₀ d (p₀ + r • (0, 1))).2
        ⟨by change 0 ≤ p₀.1 + r * 0; linarith, by change 0 ≤ p₀.2 + r * 1; linarith, a₀, ha₀,
          by change alphaVar d.cov a₀ ≤ p₀.1 + r * 0; linarith,
          by change betaSens C a₀ ≤ p₀.2 + r * 1; linarith⟩
    rcases hq with ⟨_, _, d', hd', a', ha', _, rfl⟩
    by_cases hq₁_pos : 0 < q₁
    · let t : ℝ := q₂ / q₁; have ht_nn : 0 ≤ t := div_nonneg hq₂_nn hq₁_pos.le
      let B : ℝ := √t; have hB_sq : B ^ 2 = t := Real.sq_sqrt ht_nn
      have hlam_mem : t / (1 + t) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg ht_nn (by positivity), (div_le_one (by positivity)).2 (by linarith)⟩
      obtain ⟨a, ha, hmin⟩ := exists_isMinOn_scalarized_risk hcov hΛ C (gradient τ θ₀) hlam_mem
      have hu_lt : u < q₁ * riskCurve C d.cov a B := by
        have h1 := hfG _ ((mem_designUpperSet_iff Λ C τ θ₀ d (alphaVar d.cov a, betaSens C a)).2
          ⟨alphaVar_nonneg hcov.posSemidef a, betaSens_nonneg C a, a, ha, le_rfl, le_rfl⟩)
        rw [hf_eval] at h1
        have h2 : q₁ * alphaVar d.cov a + q₂ * betaSens C a = q₁ * riskCurve C d.cov a B := by
          rw [riskCurve_def, hB_sq]; dsimp only [t]; field_simp
        linarith
      have hmin_risk : riskCurve C d.cov a B ≤ worstCaseAudienceRisk Λ d C B τ θ₀ := by
        rw [worstCaseAudienceRisk_eq_min_riskCurve Λ hcov hΛ C B τ θ₀]
        refine le_csInf ⟨riskCurve C d.cov a B, ⟨a, ha, rfl⟩⟩ fun _ ⟨a'', ha'', h⟩ ↦ ?_
        dsimp only at h; rw [← h]
        change alphaVar d.cov a + B ^ 2 * betaSens C a ≤ alphaVar d.cov a'' + B ^ 2 * betaSens C a''
        rw [hB_sq]; exact add_mul_le_of_scalarized_le ht_nn (hmin a'' ha'')
      have h1 : q₁ * riskCurve C d.cov a B ≤ q₁ * (R * riskCurve C d'.cov a' B) := by
        gcongr; exact hmin_risk.trans
          ((worstCaseAudienceRisk_le_of_audienceRegret_le hD C τ θ₀ hω hR_nn hreg
            (Real.sqrt_nonneg t)).trans
            (mul_le_mul_of_nonneg_left (oracleAudienceRisk_le_riskCurve hD C τ θ₀ B hd' ha') hR_nn))
      have h2 :
          q₁ * (R * riskCurve C d'.cov a' B) = f (R * alphaVar d'.cov a', R * betaSens C a') := by
        rw [hf_eval, riskCurve_def, hB_sq]; dsimp only [t]; field_simp
      linarith
    · have hq₁_eq0 : q₁ = 0 := le_antisymm (not_lt.1 hq₁_pos) hq₁_nn
      have hq₂_pos : 0 < q₂ := lt_of_le_of_ne hq₂_nn fun hq₂_eq0 ↦ by
        have h1 : f (R * alphaVar d'.cov a', R * betaSens C a') = 0 := by
          rw [hf_eval, hq₁_eq0, ← hq₂_eq0]; ring
        have h2 : f p₀ = 0 := by rw [hf_eval, hq₁_eq0, ← hq₂_eq0]; ring
        linarith [hfG _ hp₀_G]
      obtain ⟨a₁, ha₁, hmin₁⟩ :=
        exists_isMinOn_scalarized_risk hcov hΛ C (gradient τ θ₀) (right_mem_Icc.2 zero_le_one)
      have hu_lt : u < q₂ * betaSens C a₁ := by
        have h1 := hfG _ ((mem_designUpperSet_iff Λ C τ θ₀ d (alphaVar d.cov a₁, betaSens C a₁)).2
          ⟨alphaVar_nonneg hcov.posSemidef a₁, betaSens_nonneg C a₁, a₁, ha₁, le_rfl, le_rfl⟩)
        rwa [hf_eval, hq₁_eq0, zero_mul, zero_add] at h1
      have hlt_u : q₂ * (R * betaSens C a') < u := by
        rwa [hf_eval, hq₁_eq0, zero_mul, zero_add] at hfu
      have hgap : 0 < betaSens C a₁ - R * betaSens C a' := by
        linarith [lt_of_mul_lt_mul_left (hlt_u.trans hu_lt) hq₂_nn]
      have hRα_nn : 0 ≤ R * alphaVar d'.cov a' :=
        mul_nonneg hR_nn (alphaVar_nonneg (hD.cov_posSemidef hd') a')
      let t : ℝ := (R * alphaVar d'.cov a' + 1) / (betaSens C a₁ - R * betaSens C a')
      have ht_pos : 0 < t := div_pos (by linarith) hgap
      let B : ℝ := √t; have hB_sq : B ^ 2 = t := Real.sq_sqrt ht_pos.le
      have hlower_B : t * betaSens C a₁ ≤ worstCaseAudienceRisk Λ d C B τ θ₀ := by
        rw [worstCaseAudienceRisk_eq_min_riskCurve Λ hcov hΛ C B τ θ₀]
        refine le_csInf ⟨riskCurve C d.cov a₁ B, ⟨a₁, ha₁, rfl⟩⟩ fun _ ⟨a'', ha'', h⟩ ↦ ?_
        dsimp only at h; rw [← h, riskCurve_def, hB_sq]
        have hα_nn := alphaVar_nonneg hcov.posSemidef a''
        have hβ_le := mul_le_mul_of_nonneg_left (by simpa using hmin₁ a'' ha'') ht_pos.le; linarith
      have hupper_B : oracleAudienceRisk Λ D C τ θ₀ B ≤ alphaVar d'.cov a' + t * betaSens C a' := by
        have h := oracleAudienceRisk_le_riskCurve hD C τ θ₀ B hd' ha'
        rwa [riskCurve_def, hB_sq] at h
      have hreg_le :=
        worstCaseAudienceRisk_le_of_audienceRegret_le hD C τ θ₀ hω hR_nn hreg (Real.sqrt_nonneg t)
      have hcomb : t * (betaSens C a₁ - R * betaSens C a') ≤ R * alphaVar d'.cov a' := by nlinarith
      have hcalc : t * (betaSens C a₁ - R * betaSens C a') = R * alphaVar d'.cov a' + 1 := by
        dsimp only [t]; field_simp
      linarith
  · intro hdom; refine audienceRegret_le fun B hB ↦ ?_
    let t : ℝ := B ^ 2; have ht_nn : 0 ≤ t := sq_nonneg B; let lam : ℝ := t / (1 + t)
    have hlam_mem : lam ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg ht_nn (by positivity), (div_le_one (by positivity)).2 (by linarith)⟩
    obtain ⟨d', hd', a', ha', hmin'⟩ := horacle lam hlam_mem
    obtain ⟨pPt, ⟨_, _, a_p, ha_p, _, rfl⟩, hp1, hp2⟩ :=
      hdom _ ⟨lam, hlam_mem, d', hd', a', ha', hmin', rfl⟩
    have horacle_ge : alphaVar d'.cov a' + t * betaSens C a' ≤ oracleAudienceRisk Λ D C τ θ₀ B := by
      obtain ⟨d₀, hd₀⟩ := hD.1
      refine le_csInf ⟨worstCaseAudienceRisk Λ d₀ C B τ θ₀, ⟨d₀, hd₀, rfl⟩⟩ fun _ ⟨d'', hd'', h⟩ ↦
        ?_
      dsimp only at h; rw [← h, worstCaseAudienceRisk_eq_min_riskCurve_of_feasible hD hd'' C B τ θ₀]
      obtain ⟨a₀'', ha₀''⟩ := exists_feasible_weight (hprop d'' hd'').2.2.2.1 (gradient τ θ₀)
      refine le_csInf ⟨riskCurve C d''.cov a₀'' B, ⟨a₀'', ha₀'', rfl⟩⟩ fun _ ⟨a'', ha'', h'⟩ ↦ ?_
      dsimp only at h'; rw [← h', riskCurve_def]
      exact add_mul_le_of_scalarized_le ht_nn (hmin' d'' hd'' a'' ha'')
    have hdesign_le :
        worstCaseAudienceRisk Λ d C B τ θ₀ ≤ alphaVar d.cov a_p + t * betaSens C a_p := by
      rw [worstCaseAudienceRisk_eq_min_riskCurve Λ hcov hΛ C B τ θ₀]
      exact csInf_le ⟨0, fun _ ⟨a'', _, h⟩ ↦ h ▸ riskCurve_nonneg C hcov.posSemidef a'' B⟩
        ⟨a_p, ha_p, rfl⟩
    have hpos := oracleAudienceRisk_pos hD C τ θ₀ hω B
    rw [regretRatio_eq_of_pos hpos]; refine ENNReal.ofReal_le_ofReal ((div_le_iff₀ hpos).2 ?_)
    calc worstCaseAudienceRisk Λ d C B τ θ₀ ≤ alphaVar d.cov a_p + t * betaSens C a_p := hdesign_le
      _ ≤ R * alphaVar d'.cov a' + t * (R * betaSens C a') := by gcongr
      _ = R * (alphaVar d'.cov a' + t * betaSens C a') := by ring
      _ ≤ R * oracleAudienceRisk Λ D C τ θ₀ B := mul_le_mul_of_nonneg_left horacle_ge hR_nn

/-- Pareto frontier domination characterization of audience proportional regret:
`\mathcal{R}^{\mathrm{Bayes}}(d)` equals the infimum of dilation factors `R \ge 1` for which
every point in `\mathcal{F}^\star` is dominated by `R^{-1} \mathcal{F}(d)`. -/
theorem audienceRegret_eq_frontier_domination
    {Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ}
    {D : Set (ExperimentDesign p_o p_e)} (hD : IsFeasibleDesignSet Λ D)
    (C : UncertaintySet p_o) (τ : EuclideanSpace ℝ (Fin p) → ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin p)) (hω : gradient τ θ₀ ≠ 0)
    (horacle : ∀ lam ∈ Set.Icc (0 : ℝ) 1,
      ∃ d' ∈ D, ∃ a' : EuclideanSpace ℝ (Fin p_o ⊕ d'.experiments),
        (Λ d'.experiments)ᵀ *ᵥ a'.ofLp = (gradient τ θ₀).ofLp ∧
        ∀ d'' ∈ D, ∀ a'' : EuclideanSpace ℝ (Fin p_o ⊕ d''.experiments),
          (Λ d''.experiments)ᵀ *ᵥ a''.ofLp = (gradient τ θ₀).ofLp →
          (1 - lam) * alphaVar d'.cov a' + lam * betaSens C a' ≤
            (1 - lam) * alphaVar d''.cov a'' + lam * betaSens C a'')
    {d : ExperimentDesign p_o p_e} (hd : d ∈ D) :
    audienceRegret Λ D C τ θ₀ d =
      ⨅ (R : ℝ) (_ : 1 ≤ R)
        (_ : ∀ q ∈ oracleFrontier Λ D C τ θ₀,
          ∃ pPt ∈ designFrontier Λ C τ θ₀ d, pPt.1 ≤ R * q.1 ∧ pPt.2 ≤ R * q.2),
        ENNReal.ofReal R := by
  refine le_antisymm (le_iInf fun R ↦ le_iInf fun hR ↦ le_iInf fun hdom ↦
    (audienceRegret_le_iff_frontier_domination hD C τ θ₀ hω horacle hd hR).2 hdom) ?_
  by_cases htop : audienceRegret Λ D C τ θ₀ d = ⊤
  · rw [htop]; exact le_top
  · let R : ℝ := (audienceRegret Λ D C τ θ₀ d).toReal
    have hR_ge : 1 ≤ R := by
      simpa [R] using ENNReal.toReal_mono htop (one_le_audienceRegret hD C τ θ₀ hω hd)
    have hR_eq : ENNReal.ofReal R = audienceRegret Λ D C τ θ₀ d := ENNReal.ofReal_toReal htop
    have hdom :=
      (audienceRegret_le_iff_frontier_domination hD C τ θ₀ hω horacle hd hR_ge).1 hR_eq.ge
    exact (iInf_le_of_le R (iInf_le_of_le hR_ge (iInf_le _ hdom))).trans_eq hR_eq

end FrontierDominationTheorem

/-! ### Scalarization, uniform Lipschitz continuity, and finite grid approximation -/

section FiniteGridApproximation

variable {p_o p p_e : ℕ}

/-- Scalarized design risk `F(d; \lambda) = \inf_{a : \Lambda_{\mathcal{E}}^\top a = \omega}
\{(1 - \lambda) \alpha(d, a) + \lambda \beta(C, a)\}`. -/
noncomputable def scalarizedDesignRisk
    (Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ) (C : UncertaintySet p_o)
    (τ : EuclideanSpace ℝ (Fin p) → ℝ) (θ₀ : EuclideanSpace ℝ (Fin p))
    (d : ExperimentDesign p_o p_e) (lam : ℝ) : ℝ :=
  sInf ((fun a : EuclideanSpace ℝ (Fin p_o ⊕ d.experiments) ↦
    (1 - lam) * alphaVar d.cov a + lam * betaSens C a) ''
    { a | (Λ d.experiments)ᵀ *ᵥ a.ofLp = (gradient τ θ₀).ofLp })

lemma scalarizedDesignRisk_def
    (Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ) (C : UncertaintySet p_o)
    (τ : EuclideanSpace ℝ (Fin p) → ℝ) (θ₀ : EuclideanSpace ℝ (Fin p))
    (d : ExperimentDesign p_o p_e) (lam : ℝ) :
    scalarizedDesignRisk Λ C τ θ₀ d lam =
      sInf ((fun a : EuclideanSpace ℝ (Fin p_o ⊕ d.experiments) ↦
        (1 - lam) * alphaVar d.cov a + lam * betaSens C a) ''
        { a | (Λ d.experiments)ᵀ *ᵥ a.ofLp = (gradient τ θ₀).ofLp }) :=
  rfl

private lemma scalarizedDesignRisk_nonneg
    {Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ}
    {d : ExperimentDesign p_o p_e} (hcov : d.cov.PosSemidef)
    (hΛ : Function.Injective (Λ d.experiments).mulVecLin) (C : UncertaintySet p_o)
    (τ : EuclideanSpace ℝ (Fin p) → ℝ) (θ₀ : EuclideanSpace ℝ (Fin p))
    {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ scalarizedDesignRisk Λ C τ θ₀ d lam := by
  obtain ⟨a₀, ha₀⟩ := exists_feasible_weight hΛ (gradient τ θ₀)
  refine le_csInf ⟨_, ⟨a₀, ha₀, rfl⟩⟩ fun _ ⟨a, _, h⟩ ↦ h ▸
    add_nonneg (mul_nonneg (sub_nonneg.2 hlam.2) (alphaVar_nonneg hcov a))
      (mul_nonneg hlam.1 (betaSens_nonneg C a))

private lemma scalarizedDesignRisk_le
    {Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ}
    {d : ExperimentDesign p_o p_e} (hcov : d.cov.PosSemidef) (C : UncertaintySet p_o)
    (τ : EuclideanSpace ℝ (Fin p) → ℝ) (θ₀ : EuclideanSpace ℝ (Fin p))
    {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    {a : EuclideanSpace ℝ (Fin p_o ⊕ d.experiments)}
    (ha : (Λ d.experiments)ᵀ *ᵥ a.ofLp = (gradient τ θ₀).ofLp) :
    scalarizedDesignRisk Λ C τ θ₀ d lam ≤ (1 - lam) * alphaVar d.cov a + lam * betaSens C a :=
  csInf_le ⟨0, fun _ ⟨a', _, h⟩ ↦ h ▸ add_nonneg (mul_nonneg (sub_nonneg.2 hlam.2)
    (alphaVar_nonneg hcov a')) (mul_nonneg hlam.1 (betaSens_nonneg C a'))⟩ ⟨a, ha, rfl⟩

/-- Scalarized oracle risk `F^\star(\lambda) = \inf_{d \in \mathcal{D}} F(d; \lambda)`. -/
noncomputable def scalarizedOracleRisk
    (Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ)
    (D : Set (ExperimentDesign p_o p_e)) (C : UncertaintySet p_o)
    (τ : EuclideanSpace ℝ (Fin p) → ℝ) (θ₀ : EuclideanSpace ℝ (Fin p)) (lam : ℝ) : ℝ :=
  sInf ((fun d : ExperimentDesign p_o p_e ↦ scalarizedDesignRisk Λ C τ θ₀ d lam) '' D)

lemma scalarizedOracleRisk_def
    (Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ)
    (D : Set (ExperimentDesign p_o p_e)) (C : UncertaintySet p_o)
    (τ : EuclideanSpace ℝ (Fin p) → ℝ) (θ₀ : EuclideanSpace ℝ (Fin p)) (lam : ℝ) :
    scalarizedOracleRisk Λ D C τ θ₀ lam =
      sInf ((fun d : ExperimentDesign p_o p_e ↦ scalarizedDesignRisk Λ C τ θ₀ d lam) '' D) :=
  rfl

private lemma scalarizedOracleRisk_nonneg
    {Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ}
    {D : Set (ExperimentDesign p_o p_e)} (hD : IsFeasibleDesignSet Λ D)
    (C : UncertaintySet p_o) (τ : EuclideanSpace ℝ (Fin p) → ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin p)) {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ scalarizedOracleRisk Λ D C τ θ₀ lam := by
  obtain ⟨d₀, hd₀⟩ := hD.1; obtain ⟨_, _, _, _, _, _, _, hprop⟩ := id hD
  exact le_csInf ⟨scalarizedDesignRisk Λ C τ θ₀ d₀ lam, ⟨d₀, hd₀, rfl⟩⟩ fun _ ⟨d, hd, h⟩ ↦
    h ▸ scalarizedDesignRisk_nonneg (hD.cov_posSemidef hd) (hprop d hd).2.2.2.1 C τ θ₀ hlam

lemma scalarizedOracleRisk_le
    {Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ}
    {D : Set (ExperimentDesign p_o p_e)} (hD : IsFeasibleDesignSet Λ D)
    (C : UncertaintySet p_o) (τ : EuclideanSpace ℝ (Fin p) → ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin p)) {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    {d : ExperimentDesign p_o p_e} (hd : d ∈ D) :
    scalarizedOracleRisk Λ D C τ θ₀ lam ≤ scalarizedDesignRisk Λ C τ θ₀ d lam := by
  obtain ⟨_, _, _, _, _, _, _, hprop⟩ := id hD
  exact csInf_le ⟨0, fun _ ⟨d', hd', h⟩ ↦ h ▸
    scalarizedDesignRisk_nonneg (hD.cov_posSemidef hd') (hprop d' hd').2.2.2.1 C τ θ₀ hlam⟩
    ⟨d, hd, rfl⟩

lemma scalarizedOracleRisk_eq_sInf
    {Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ}
    {D : Set (ExperimentDesign p_o p_e)} (hD : IsFeasibleDesignSet Λ D)
    (C : UncertaintySet p_o) (τ : EuclideanSpace ℝ (Fin p) → ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin p)) {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    scalarizedOracleRisk Λ D C τ θ₀ lam =
      sInf { r : ℝ | ∃ d ∈ D, ∃ a : EuclideanSpace ℝ (Fin p_o ⊕ d.experiments),
        (Λ d.experiments)ᵀ *ᵥ a.ofLp = (gradient τ θ₀).ofLp ∧
        r = (1 - lam) * alphaVar d.cov a + lam * betaSens C a } := by
  obtain ⟨d₀, hd₀⟩ := hD.1; obtain ⟨_, _, _, _, _, _, _, hprop⟩ := id hD
  obtain ⟨a₀, ha₀⟩ := exists_feasible_weight (hprop d₀ hd₀).2.2.2.1 (gradient τ θ₀)
  refine le_antisymm (le_csInf ⟨_, ⟨d₀, hd₀, a₀, ha₀, rfl⟩⟩ fun _ ⟨d, hd, a, ha, h⟩ ↦ h ▸
    (scalarizedOracleRisk_le hD C τ θ₀ hlam hd).trans
      (scalarizedDesignRisk_le (hD.cov_posSemidef hd) C τ θ₀ hlam ha)) ?_
  refine le_csInf ⟨scalarizedDesignRisk Λ C τ θ₀ d₀ lam, ⟨d₀, hd₀, rfl⟩⟩ ?_
  rintro _ ⟨d, hd, rfl⟩; dsimp only
  obtain ⟨aStar, haStar, hmin⟩ :=
    exists_isMinOn_scalarized_risk (hD.cov_posDef hd) (hprop d hd).2.2.2.1 C (gradient τ θ₀) hlam
  have hF_eq : scalarizedDesignRisk Λ C τ θ₀ d lam =
      (1 - lam) * alphaVar d.cov aStar + lam * betaSens C aStar :=
    le_antisymm (scalarizedDesignRisk_le (hD.cov_posSemidef hd) C τ θ₀ hlam haStar)
      (le_csInf ⟨_, ⟨aStar, haStar, rfl⟩⟩ fun _ ⟨a', ha', h⟩ ↦ h ▸ hmin a' ha')
  rw [hF_eq]
  exact csInf_le ⟨0, fun _ ⟨d', hd', a', _, h⟩ ↦ h ▸ add_nonneg (mul_nonneg (sub_nonneg.2 hlam.2)
    (alphaVar_nonneg (hD.cov_posSemidef hd') a')) (mul_nonneg hlam.1 (betaSens_nonneg C a'))⟩
    ⟨d, hd, aStar, haStar, rfl⟩

/-- Finite-grid linear program minimum risk `\underline{R}_K` approximating the audience
proportional regret problem over a grid `\lambda_0, \dots, \lambda_K \in [0, 1]`. -/
noncomputable def gridProgramMinRisk {K : ℕ}
    (Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ)
    (D : Set (ExperimentDesign p_o p_e)) (C : UncertaintySet p_o)
    (τ : EuclideanSpace ℝ (Fin p) → ℝ) (θ₀ : EuclideanSpace ℝ (Fin p))
    (lamGrid : Fin (K + 1) → ℝ) : ℝ≥0∞ :=
  ⨅ (d : ExperimentDesign p_o p_e) (_ : d ∈ D) (R : ℝ) (_ : 1 ≤ R)
    (_ : ∃ a : Fin (K + 1) → EuclideanSpace ℝ (Fin p_o ⊕ d.experiments),
      ∀ k : Fin (K + 1), (Λ d.experiments)ᵀ *ᵥ (a k).ofLp = (gradient τ θ₀).ofLp ∧
        (1 - lamGrid k) * alphaVar d.cov (a k) + lamGrid k * betaSens C (a k) ≤
          R * scalarizedOracleRisk Λ D C τ θ₀ (lamGrid k)),
    ENNReal.ofReal R

lemma gridProgramMinRisk_def {K : ℕ}
    (Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ)
    (D : Set (ExperimentDesign p_o p_e)) (C : UncertaintySet p_o)
    (τ : EuclideanSpace ℝ (Fin p) → ℝ) (θ₀ : EuclideanSpace ℝ (Fin p))
    (lamGrid : Fin (K + 1) → ℝ) :
    gridProgramMinRisk Λ D C τ θ₀ lamGrid =
      ⨅ (d : ExperimentDesign p_o p_e) (_ : d ∈ D) (R : ℝ) (_ : 1 ≤ R)
        (_ : ∃ a : Fin (K + 1) → EuclideanSpace ℝ (Fin p_o ⊕ d.experiments),
          ∀ k : Fin (K + 1), (Λ d.experiments)ᵀ *ᵥ (a k).ofLp = (gradient τ θ₀).ofLp ∧
            (1 - lamGrid k) * alphaVar d.cov (a k) + lamGrid k * betaSens C (a k) ≤
              R * scalarizedOracleRisk Λ D C τ θ₀ (lamGrid k)),
        ENNReal.ofReal R :=
  rfl

private lemma exists_minBetaWeight
    {Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ}
    {D : Set (ExperimentDesign p_o p_e)} (hD : IsFeasibleDesignSet Λ D)
    (C : UncertaintySet p_o) (ω : EuclideanSpace ℝ (Fin p))
    (E : Finset (Fin p_e)) (h : ∃ d ∈ D, d.experiments = E) :
    ∃ a : EuclideanSpace ℝ (Fin p_o ⊕ E), (Λ E)ᵀ *ᵥ a.ofLp = ω.ofLp ∧
      ∀ a' : EuclideanSpace ℝ (Fin p_o ⊕ E), (Λ E)ᵀ *ᵥ a'.ofLp = ω.ofLp →
        betaSens C a ≤ betaSens C a' := by
  obtain ⟨d, hd, hdE⟩ := h; obtain ⟨_, _, _, _, _, _, _, hprop⟩ := id hD
  exact exists_isMinOn_betaSens (hdE ▸ (hprop d hd).2.2.2.1) C ω

private noncomputable def minBetaWeight
    {Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ}
    {D : Set (ExperimentDesign p_o p_e)} (hD : IsFeasibleDesignSet Λ D)
    (C : UncertaintySet p_o) (ω : EuclideanSpace ℝ (Fin p))
    (E : Finset (Fin p_e)) : EuclideanSpace ℝ (Fin p_o ⊕ E) :=
  let _ := Classical.propDecidable
  if h : ∃ d ∈ D, d.experiments = E then Classical.choose (exists_minBetaWeight hD C ω E h) else 0

private lemma minBetaWeight_spec
    {Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ}
    {D : Set (ExperimentDesign p_o p_e)} (hD : IsFeasibleDesignSet Λ D)
    (C : UncertaintySet p_o) (ω : EuclideanSpace ℝ (Fin p))
    {d : ExperimentDesign p_o p_e} (hd : d ∈ D) :
    (Λ d.experiments)ᵀ *ᵥ (minBetaWeight hD C ω d.experiments).ofLp = ω.ofLp ∧
      ∀ a' : EuclideanSpace ℝ (Fin p_o ⊕ d.experiments),
        (Λ d.experiments)ᵀ *ᵥ a'.ofLp = ω.ofLp →
        betaSens C (minBetaWeight hD C ω d.experiments) ≤ betaSens C a' := by
  classical
  have h : ∃ d' ∈ D, d'.experiments = d.experiments := ⟨d, hd, rfl⟩
  dsimp only [minBetaWeight]; rw [dite_eq_left h]
  exact Classical.choose_spec (exists_minBetaWeight hD C ω d.experiments h)

private lemma scalarized_minimizer_bounds {α β α₀ β₀ α₁ β₁ lam M : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hmin₀ : (1 - lam) * α + lam * β ≤ (1 - lam) * α₀ + lam * β₀)
    (hmin₁ : (1 - lam) * α + lam * β ≤ (1 - lam) * α₁ + lam * β₁)
    (hα_min : α₀ ≤ α) (hβ_min : β₁ ≤ β) (hα₀ : 0 ≤ α₀) (hβ₀ : 0 ≤ β₀)
    (hα₁ : 0 ≤ α₁) (hβ₁ : 0 ≤ β₁) (hM₀ : α₀ + β₀ ≤ M) (hM₁ : α₁ + β₁ ≤ M) :
    α ≤ M ∧ β ≤ M := by
  have h1lam : 0 < 1 - lam := sub_pos.2 hlam1
  by_cases hhalf : lam ≤ 1 / 2
  · exact ⟨(le_of_mul_le_mul_left (by nlinarith : (1 - lam) * α ≤ (1 - lam) * (α₀ + β₀))
      h1lam).trans hM₀,
      (le_of_mul_le_mul_left (by nlinarith : lam * β ≤ lam * β₀) hlam0).trans (by linarith)⟩
  · have hhalf' : 1 / 2 < lam := not_le.1 hhalf
    exact ⟨(le_of_mul_le_mul_left (by nlinarith : (1 - lam) * α ≤ (1 - lam) * α₁) h1lam).trans
      (by linarith),
      (le_of_mul_le_mul_left (by nlinarith : lam * β ≤ lam * (α₁ + β₁)) hlam0).trans hM₁⟩

private lemma exists_uniform_bounded_scalarized_minimizer
    {Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ}
    {D : Set (ExperimentDesign p_o p_e)} (hD : IsFeasibleDesignSet Λ D)
    (C : UncertaintySet p_o) (τ : EuclideanSpace ℝ (Fin p) → ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin p)) :
    ∃ M ≥ 0, ∀ d ∈ D, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
      ∃ a : EuclideanSpace ℝ (Fin p_o ⊕ d.experiments),
        (Λ d.experiments)ᵀ *ᵥ a.ofLp = (gradient τ θ₀).ofLp ∧
        scalarizedDesignRisk Λ C τ θ₀ d lam = (1 - lam) * alphaVar d.cov a + lam * betaSens C a ∧
        alphaVar d.cov a ≤ M ∧ betaSens C a ≤ M := by
  classical
  obtain ⟨_, lamMin, lamMax, U, hlamMin, hlamMax, _, hprop⟩ := id hD
  obtain ⟨R_C, hR_C⟩ := C.isCompact.isBounded.subset_closedBall 0
  let c_C : ℝ := (max R_C 0) ^ 2; have hc_C_nn : 0 ≤ c_C := sq_nonneg _
  have hbeta_bound : ∀ {E : Finset (Fin p_e)} (a : EuclideanSpace ℝ (Fin p_o ⊕ E)),
      betaSens C a ≤ c_C * ‖a‖ ^ 2 := fun {E} a ↦
    (dualSeminormSq_le_bound C (fun u hu ↦ pow_le_pow_left₀ (norm_nonneg u)
      ((mem_closedBall_zero_iff.1 (hR_C hu)).trans (le_max_left R_C 0)) 2) (obsPart a)).trans
      (mul_le_mul_of_nonneg_left (by
        rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
        simp only [obsPart_apply]
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) hc_C_nn)
  let ω := gradient τ θ₀; let A : ℝ := ∑ E : Finset (Fin p_e), ‖minBetaWeight hD C ω E‖ ^ 2
  have hA_nn : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  let M : ℝ := (lamMax + c_C * (lamMax / lamMin) + c_C) * A
  refine ⟨M, by positivity, fun d hd lam hlam ↦ ?_⟩
  have hcov : d.cov.PosDef := hD.cov_posDef hd; obtain ⟨_, hlo, hup, hΛ, _⟩ := hprop d hd
  let s_E := minBetaWeight hD C ω d.experiments
  obtain ⟨hs_feas, hs_min⟩ := minBetaWeight_spec hD C ω hd
  have hs_norm_sq : ‖s_E‖ ^ 2 ≤ A := Finset.single_le_sum
    (f := fun E : Finset (Fin p_e) ↦ ‖minBetaWeight hD C ω E‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
    (Finset.mem_univ d.experiments)
  have hs_alpha : alphaVar d.cov s_E ≤ lamMax * A :=
    (hup s_E).trans (mul_le_mul_of_nonneg_left hs_norm_sq hlamMax.le)
  have hs_beta : betaSens C s_E ≤ c_C * A :=
    (hbeta_bound s_E).trans (mul_le_mul_of_nonneg_left hs_norm_sq hc_C_nn)
  obtain ⟨a_v, ha_v_feas, ha_v_min⟩ :=
    exists_isMinOn_scalarized_risk hcov hΛ C ω (left_mem_Icc.2 zero_le_one)
  have ha_v_alpha : alphaVar d.cov a_v ≤ lamMax * A := by
    have h1 := ha_v_min s_E hs_feas; simp only [sub_zero, one_mul, zero_mul, add_zero] at h1
    exact h1.trans hs_alpha
  have ha_v_norm : ‖a_v‖ ^ 2 ≤ (lamMax * A) / lamMin :=
    (le_div_iff₀' hlamMin).2 ((hlo a_v).trans ha_v_alpha)
  have ha_v_beta : betaSens C a_v ≤ c_C * (lamMax / lamMin) * A := by
    have hdiv : (lamMax * A) / lamMin = (lamMax / lamMin) * A := by ring
    exact (hbeta_bound a_v).trans
      ((mul_le_mul_of_nonneg_left (hdiv ▸ ha_v_norm) hc_C_nn).trans_eq (by ring))
  have hM₀ : alphaVar d.cov a_v + betaSens C a_v ≤ M := by
    dsimp only [M]; linarith [mul_nonneg hc_C_nn hA_nn]
  have hM₁ : alphaVar d.cov s_E + betaSens C s_E ≤ M := by
    dsimp only [M]
    linarith [mul_nonneg (mul_nonneg hc_C_nn (div_nonneg hlamMax.le hlamMin.le)) hA_nn]
  have hF_eq : ∀ a : EuclideanSpace ℝ (Fin p_o ⊕ d.experiments),
      (Λ d.experiments)ᵀ *ᵥ a.ofLp = ω.ofLp →
      (∀ a' : EuclideanSpace ℝ (Fin p_o ⊕ d.experiments), (Λ d.experiments)ᵀ *ᵥ a'.ofLp = ω.ofLp →
        (1 - lam) * alphaVar d.cov a + lam * betaSens C a ≤
          (1 - lam) * alphaVar d.cov a' + lam * betaSens C a') →
      scalarizedDesignRisk Λ C τ θ₀ d lam = (1 - lam) * alphaVar d.cov a + lam * betaSens C a :=
    fun a ha hmin ↦ le_antisymm (scalarizedDesignRisk_le hcov.posSemidef C τ θ₀ hlam ha)
      (le_csInf ⟨_, ⟨a, ha, rfl⟩⟩ fun _ ⟨a', ha', h⟩ ↦ h ▸ hmin a' ha')
  rcases eq_or_lt_of_le hlam.1 with rfl | hlam_pos
  · exact ⟨a_v, ha_v_feas, hF_eq a_v ha_v_feas ha_v_min,
      by linarith [betaSens_nonneg C a_v], by linarith [alphaVar_nonneg hcov.posSemidef a_v]⟩
  · rcases eq_or_lt_of_le hlam.2 with rfl | hlam_lt1
    · exact ⟨s_E, hs_feas, hF_eq s_E hs_feas (fun a' ha' ↦ by simpa using hs_min a' ha'),
        by linarith [betaSens_nonneg C s_E], by linarith [alphaVar_nonneg hcov.posSemidef s_E]⟩
    · obtain ⟨a, ha, hmin⟩ := exists_isMinOn_scalarized_risk hcov hΛ C ω hlam
      obtain ⟨hα, hβ⟩ := scalarized_minimizer_bounds hlam_pos hlam_lt1 (hmin a_v ha_v_feas)
        (hmin s_E hs_feas) (by simpa using ha_v_min a ha) (hs_min a ha)
        (alphaVar_nonneg hcov.posSemidef a_v) (betaSens_nonneg C a_v)
        (alphaVar_nonneg hcov.posSemidef s_E) (betaSens_nonneg C s_E) hM₀ hM₁
      exact ⟨a, ha, hF_eq a ha hmin, hα, hβ⟩

/-- Uniform Lipschitz continuity of `\lambda \mapsto F(d; \lambda)` across `d \in \mathcal{D}`
and of `\lambda \mapsto F^\star(\lambda)` on `[0, 1]`. -/
theorem exists_lipschitz_scalarizedDesignRisk
    {Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ}
    {D : Set (ExperimentDesign p_o p_e)} (hD : IsFeasibleDesignSet Λ D)
    (C : UncertaintySet p_o) (τ : EuclideanSpace ℝ (Fin p) → ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin p)) :
    ∃ M ≥ 0,
      (∀ d ∈ D, ∀ lam₁ ∈ Set.Icc (0 : ℝ) 1, ∀ lam₂ ∈ Set.Icc (0 : ℝ) 1,
        |scalarizedDesignRisk Λ C τ θ₀ d lam₁ - scalarizedDesignRisk Λ C τ θ₀ d lam₂| ≤
          M * |lam₁ - lam₂|) ∧
      (∀ lam₁ ∈ Set.Icc (0 : ℝ) 1, ∀ lam₂ ∈ Set.Icc (0 : ℝ) 1,
        |scalarizedOracleRisk Λ D C τ θ₀ lam₁ - scalarizedOracleRisk Λ D C τ θ₀ lam₂| ≤
          M * |lam₁ - lam₂|) := by
  obtain ⟨M, hM_nn, hbound⟩ := exists_uniform_bounded_scalarized_minimizer hD C τ θ₀
  have hF_one : ∀ d ∈ D, ∀ lam₁ ∈ Set.Icc (0 : ℝ) 1, ∀ lam₂ ∈ Set.Icc (0 : ℝ) 1,
      scalarizedDesignRisk Λ C τ θ₀ d lam₂ - scalarizedDesignRisk Λ C τ θ₀ d lam₁ ≤
        M * |lam₁ - lam₂| := fun d hd lam₁ hlam₁ lam₂ hlam₂ ↦ by
    obtain ⟨a₁, ha₁, hF₁, hα₁, hβ₁⟩ := hbound d hd lam₁ hlam₁
    have hle := scalarizedDesignRisk_le (hD.cov_posSemidef hd) C τ θ₀ hlam₂ ha₁
    have habs : |alphaVar d.cov a₁ - betaSens C a₁| ≤ M := abs_sub_le_iff.2
      ⟨by linarith [betaSens_nonneg C a₁], by linarith [alphaVar_nonneg (hD.cov_posSemidef hd) a₁]⟩
    have hprod : (lam₁ - lam₂) * (alphaVar d.cov a₁ - betaSens C a₁) ≤ M * |lam₁ - lam₂| :=
      (le_abs_self _).trans <| (abs_mul _ _).trans_le <|
        (mul_le_mul_of_nonneg_left habs (abs_nonneg _)).trans_eq (mul_comm _ _)
    linarith
  have hO_one : ∀ lam₁ ∈ Set.Icc (0 : ℝ) 1, ∀ lam₂ ∈ Set.Icc (0 : ℝ) 1,
      scalarizedOracleRisk Λ D C τ θ₀ lam₂ - scalarizedOracleRisk Λ D C τ θ₀ lam₁ ≤
        M * |lam₁ - lam₂| := fun lam₁ hlam₁ lam₂ hlam₂ ↦ by
    rw [sub_le_comm]; obtain ⟨d₀, hd₀⟩ := hD.1
    refine le_csInf ⟨scalarizedDesignRisk Λ C τ θ₀ d₀ lam₁, ⟨d₀, hd₀, rfl⟩⟩ fun _ ⟨d, hd, h⟩ ↦ ?_
    dsimp only at h
    linarith [scalarizedOracleRisk_le hD C τ θ₀ hlam₂ hd, hF_one d hd lam₁ hlam₁ lam₂ hlam₂]
  exact ⟨M, hM_nn, fun d hd lam₁ h₁ lam₂ h₂ ↦ abs_sub_le_iff.2
    ⟨by rw [abs_sub_comm]; exact hF_one d hd lam₂ h₂ lam₁ h₁, hF_one d hd lam₁ h₁ lam₂ h₂⟩,
    fun lam₁ h₁ lam₂ h₂ ↦ abs_sub_le_iff.2
    ⟨by rw [abs_sub_comm]; exact hO_one lam₂ h₂ lam₁ h₁, hO_one lam₁ h₁ lam₂ h₂⟩⟩

private lemma scalarizedDesignRisk_eq_mul_worstCaseAudienceRisk
    {Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ}
    {d : ExperimentDesign p_o p_e} (hcov : d.cov.PosDef)
    (hΛ : Function.Injective (Λ d.experiments).mulVecLin) (C : UncertaintySet p_o)
    (τ : EuclideanSpace ℝ (Fin p) → ℝ) (θ₀ : EuclideanSpace ℝ (Fin p))
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    scalarizedDesignRisk Λ C τ θ₀ d lam =
      (1 - lam) * worstCaseAudienceRisk Λ d C √(lam / (1 - lam)) τ θ₀ := by
  have h1lam : 0 < 1 - lam := sub_pos.2 hlam1; let B : ℝ := √(lam / (1 - lam))
  have hB_sq : B ^ 2 = lam / (1 - lam) := Real.sq_sqrt (div_nonneg hlam0 h1lam.le)
  rw [worstCaseAudienceRisk_eq_min_riskCurve Λ hcov hΛ C B τ θ₀]
  obtain ⟨a₀, ha₀⟩ := exists_feasible_weight hΛ (gradient τ θ₀)
  let A : Set (EuclideanSpace ℝ (Fin p_o ⊕ d.experiments)) :=
    { a | (Λ d.experiments)ᵀ *ᵥ a.ofLp = (gradient τ θ₀).ofLp }
  have hrisk_bdd : BddBelow (Set.image (fun a ↦ riskCurve C d.cov a B) A) :=
    ⟨0, fun _ ⟨a', _, h'⟩ ↦ h' ▸ riskCurve_nonneg C hcov.posSemidef a' B⟩
  refine le_antisymm ?_ ?_
  · rw [← div_le_iff₀' h1lam]
    refine le_csInf ⟨riskCurve C d.cov a₀ B, ⟨a₀, ha₀, rfl⟩⟩ fun _ ⟨a, ha, h⟩ ↦ ?_
    dsimp only at h; rw [← h, div_le_iff₀' h1lam]
    exact (scalarizedDesignRisk_le hcov.posSemidef C τ θ₀ ⟨hlam0, hlam1.le⟩ ha).trans_eq
      (by rw [riskCurve_def, hB_sq]; field_simp)
  · refine le_csInf ⟨_, ⟨a₀, ha₀, rfl⟩⟩ fun _ ⟨a, ha, h⟩ ↦ h ▸
      (mul_le_mul_of_nonneg_left (csInf_le hrisk_bdd ⟨a, ha, rfl⟩) h1lam.le).trans_eq ?_
    change (1 - lam) * riskCurve C d.cov a B = (1 - lam) * alphaVar d.cov a + lam * betaSens C a
    rw [riskCurve_def, hB_sq]; field_simp

private lemma scalarizedOracleRisk_eq_mul_oracleAudienceRisk
    {Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ}
    {D : Set (ExperimentDesign p_o p_e)} (hD : IsFeasibleDesignSet Λ D)
    (C : UncertaintySet p_o) (τ : EuclideanSpace ℝ (Fin p) → ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin p)) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    scalarizedOracleRisk Λ D C τ θ₀ lam =
      (1 - lam) * oracleAudienceRisk Λ D C τ θ₀ √(lam / (1 - lam)) := by
  have h1lam : 0 < 1 - lam := sub_pos.2 hlam1; let B : ℝ := √(lam / (1 - lam))
  obtain ⟨d₀, hd₀⟩ := hD.1; obtain ⟨_, _, _, _, _, _, _, hprop⟩ := id hD; refine le_antisymm ?_ ?_
  · rw [← div_le_iff₀' h1lam]
    refine le_csInf ⟨worstCaseAudienceRisk Λ d₀ C B τ θ₀, ⟨d₀, hd₀, rfl⟩⟩ fun _ ⟨d, hd, h⟩ ↦ ?_
    dsimp only at h; rw [← h, div_le_iff₀' h1lam,
      ← scalarizedDesignRisk_eq_mul_worstCaseAudienceRisk (hD.cov_posDef hd) (hprop d hd).2.2.2.1 C
        τ θ₀ hlam0 hlam1]
    exact scalarizedOracleRisk_le hD C τ θ₀ ⟨hlam0, hlam1.le⟩ hd
  · refine le_csInf ⟨scalarizedDesignRisk Λ C τ θ₀ d₀ lam, ⟨d₀, hd₀, rfl⟩⟩ fun _ ⟨d, hd, h⟩ ↦ ?_
    dsimp only at h; rw [← h,
      scalarizedDesignRisk_eq_mul_worstCaseAudienceRisk (hD.cov_posDef hd) (hprop d hd).2.2.2.1 C
        τ θ₀ hlam0 hlam1]
    exact mul_le_mul_of_nonneg_left (oracleAudienceRisk_le hD C τ θ₀ B hd) h1lam.le

/-- Scalarization identity for audience proportional regret:
`\mathcal{R}^{\mathrm{Bayes}}(d) = \sup_{\lambda \in [0, 1]}
\mathrm{regretRatio}(F(d; \lambda), F^\star(\lambda))`. -/
theorem audienceRegret_eq_iSup_scalarized
    {Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ}
    {D : Set (ExperimentDesign p_o p_e)} (hD : IsFeasibleDesignSet Λ D)
    (C : UncertaintySet p_o) (τ : EuclideanSpace ℝ (Fin p) → ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin p)) (hω : gradient τ θ₀ ≠ 0)
    {d : ExperimentDesign p_o p_e} (hd : d ∈ D) :
    audienceRegret Λ D C τ θ₀ d = ⨆ (lam : ℝ) (_ : lam ∈ Set.Icc (0 : ℝ) 1),
      regretRatio (scalarizedDesignRisk Λ C τ θ₀ d lam) (scalarizedOracleRisk Λ D C τ θ₀ lam) := by
  obtain ⟨_, _, _, _, _, _, _, hprop⟩ := id hD; have hcov : d.cov.PosDef := hD.cov_posDef hd
  have hΛ : Function.Injective (Λ d.experiments).mulVecLin := (hprop d hd).2.2.2.1
  have hico : ∀ lam : ℝ, 0 ≤ lam → lam < 1 →
      regretRatio (scalarizedDesignRisk Λ C τ θ₀ d lam) (scalarizedOracleRisk Λ D C τ θ₀ lam) =
        regretRatio (worstCaseAudienceRisk Λ d C √(lam / (1 - lam)) τ θ₀)
          (oracleAudienceRisk Λ D C τ θ₀ √(lam / (1 - lam))) := fun lam hlam0 hlam1 ↦ by
    let B : ℝ := √(lam / (1 - lam)); have h1lam : 0 < 1 - lam := sub_pos.2 hlam1
    have hpos_O := oracleAudienceRisk_pos hD C τ θ₀ hω B
    have hpos_S : 0 < scalarizedOracleRisk Λ D C τ θ₀ lam :=
      (scalarizedOracleRisk_eq_mul_oracleAudienceRisk hD C τ θ₀ hlam0 hlam1).symm ▸
        mul_pos h1lam hpos_O
    rw [regretRatio_eq_of_pos hpos_S, regretRatio_eq_of_pos hpos_O,
      scalarizedDesignRisk_eq_mul_worstCaseAudienceRisk hcov hΛ C τ θ₀ hlam0 hlam1,
      scalarizedOracleRisk_eq_mul_oracleAudienceRisk hD C τ θ₀ hlam0 hlam1,
      mul_div_mul_left _ _ h1lam.ne']
  refine le_antisymm ?_ (iSup₂_le fun lam hlam ↦ ?_)
  · refine audienceRegret_le fun B hB ↦ ?_
    let lam : ℝ := B ^ 2 / (1 + B ^ 2); have hlam0 : 0 ≤ lam := by positivity
    have hlam1 : lam < 1 := (div_lt_one (by positivity)).2 (by linarith)
    have hB_eq : √(lam / (1 - lam)) = B := by
      rw [(by dsimp only [lam]; field_simp; ring : lam / (1 - lam) = B ^ 2), Real.sqrt_sq hB]
    have hle := le_iSup₂ (f := fun lam' (_ : lam' ∈ Set.Icc (0 : ℝ) 1) ↦
      regretRatio (scalarizedDesignRisk Λ C τ θ₀ d lam') (scalarizedOracleRisk Λ D C τ θ₀ lam'))
      lam ⟨hlam0, hlam1.le⟩
    rwa [hico lam hlam0 hlam1, hB_eq] at hle
  · rcases eq_or_lt_of_le hlam.2 with rfl | hlam1
    · by_contra! hlt; have htop : audienceRegret Λ D C τ θ₀ d ≠ ⊤ := hlt.ne_top
      let β_d := scalarizedDesignRisk Λ C τ θ₀ d 1; let β_star := scalarizedOracleRisk Λ D C τ θ₀ 1
      have hβ_star_nn := scalarizedOracleRisk_nonneg hD C τ θ₀ hlam
      have hβ_d_nn := scalarizedDesignRisk_nonneg hcov.posSemidef hΛ C τ θ₀ hlam
      have hβ_d_pos : 0 < β_d := lt_of_le_of_ne hβ_d_nn fun h0 ↦ by
        have hβ_star_0 : β_star = 0 :=
          le_antisymm ((scalarizedOracleRisk_le hD C τ θ₀ hlam hd).trans_eq h0.symm) hβ_star_nn
        have hrr1 : regretRatio β_d β_star = 1 :=
          regretRatio_zero_zero ▸ congrArg₂ regretRatio h0.symm hβ_star_0
        exact absurd ((one_le_audienceRegret hD C τ θ₀ hω hd).trans_lt (hlt.trans_eq hrr1))
          (lt_irrefl _)
      obtain ⟨r, hr_pos, hr_gt, hr_lt⟩ :
          ∃ r : ℝ, 0 < r ∧ audienceRegret Λ D C τ θ₀ d < ENNReal.ofReal r ∧ r * β_star < β_d := by
        rcases eq_or_lt_of_le hβ_star_nn with hβ0 | hβ_pos
        · let r : ℝ := (audienceRegret Λ D C τ θ₀ d).toReal + 1
          have hr_pos : 0 < r := by
            linarith [ENNReal.toReal_nonneg (a := audienceRegret Λ D C τ θ₀ d)]
          exact ⟨r, hr_pos, (ENNReal.ofReal_toReal htop) ▸ (ENNReal.ofReal_lt_ofReal_iff hr_pos).2
            (lt_add_one _), by dsimp only [β_star]; rw [← hβ0, mul_zero]; exact hβ_d_pos⟩
        · have hlt_real : (audienceRegret Λ D C τ θ₀ d).toReal < β_d / β_star := by
            have hlt' := hlt
            rwa [regretRatio_eq_of_pos hβ_pos, ← ENNReal.ofReal_toReal htop,
              ENNReal.ofReal_lt_ofReal_iff (div_pos hβ_d_pos hβ_pos)] at hlt'
          let r : ℝ := ((audienceRegret Λ D C τ θ₀ d).toReal + β_d / β_star) / 2
          have hr_pos : 0 < r := by
            have h1 := ENNReal.toReal_nonneg (a := audienceRegret Λ D C τ θ₀ d)
            have h2 := div_pos hβ_d_pos hβ_pos; dsimp only [r]; linarith
          exact ⟨r, hr_pos, (ENNReal.ofReal_toReal htop) ▸ (ENNReal.ofReal_lt_ofReal_iff hr_pos).2
            (by dsimp only [r]; linarith), by rw [← lt_div_iff₀ hβ_pos]; dsimp only [r]; linarith⟩
      obtain ⟨d₀, hd₀⟩ := hD.1
      obtain ⟨a₀, ha₀⟩ := exists_feasible_weight (hprop d₀ hd₀).2.2.2.1 (gradient τ θ₀)
      let S_oracle : Set ℝ :=
        { y : ℝ | ∃ d' ∈ D, ∃ a' : EuclideanSpace ℝ (Fin p_o ⊕ d'.experiments),
          (Λ d'.experiments)ᵀ *ᵥ a'.ofLp = (gradient τ θ₀).ofLp ∧
          y = (1 - (1 : ℝ)) * alphaVar d'.cov a' + (1 : ℝ) * betaSens C a' }
      have hmem₀ : (1 - (1 : ℝ)) * alphaVar d₀.cov a₀ + (1 : ℝ) * betaSens C a₀ ∈ S_oracle :=
        ⟨d₀, hd₀, a₀, ha₀, rfl⟩
      have hlt_inf : sInf S_oracle < β_d / r := by
        dsimp only [S_oracle]
        rw [← scalarizedOracleRisk_eq_sInf hD C τ θ₀ hlam, lt_div_iff₀ hr_pos]
        dsimp only [β_star, β_d] at hr_lt; linarith
      obtain ⟨_, ⟨d', hd', a', ha', rfl⟩, hy_lt⟩ := (csInf_lt_iff ⟨0, by
        rintro _ ⟨d'', hd'', a'', _, rfl⟩; simpa using betaSens_nonneg C a''⟩ ⟨_, hmem₀⟩).1 hlt_inf
      simp only [sub_self, zero_mul, one_mul, zero_add] at hy_lt
      have hrβ' : r * betaSens C a' < β_d := by rw [lt_div_iff₀ hr_pos] at hy_lt; linarith
      have hα'_nn := alphaVar_nonneg (hD.cov_posSemidef hd') a'
      let B : ℝ := √((r * alphaVar d'.cov a' + 1) / (β_d - r * betaSens C a'))
      have hB_sq : B ^ 2 = (r * alphaVar d'.cov a' + 1) / (β_d - r * betaSens C a') :=
        Real.sq_sqrt (by positivity)
      have hlower_B : B ^ 2 * β_d ≤ worstCaseAudienceRisk Λ d C B τ θ₀ := by
        rw [worstCaseAudienceRisk_eq_min_riskCurve Λ hcov hΛ C B τ θ₀]
        obtain ⟨a₀d, ha₀d⟩ := exists_feasible_weight hΛ (gradient τ θ₀)
        refine le_csInf ⟨riskCurve C d.cov a₀d B, ⟨a₀d, ha₀d, rfl⟩⟩ fun _ ⟨a'', ha'', h⟩ ↦ ?_
        dsimp only at h; rw [← h, riskCurve_def]; have hα'' := alphaVar_nonneg hcov.posSemidef a''
        have hβ_le : β_d ≤ betaSens C a'' := by
          simpa [β_d] using scalarizedDesignRisk_le hcov.posSemidef C τ θ₀ hlam ha''
        linarith [mul_le_mul_of_nonneg_left hβ_le (sq_nonneg B)]
      have hupper_B :
          oracleAudienceRisk Λ D C τ θ₀ B ≤ alphaVar d'.cov a' + B ^ 2 * betaSens C a' := by
        simpa [riskCurve_def] using oracleAudienceRisk_le_riskCurve hD C τ θ₀ B hd' ha'
      have hgap_pos : 0 < β_d - r * betaSens C a' := sub_pos.2 hrβ'
      have hstrict : r * oracleAudienceRisk Λ D C τ θ₀ B < worstCaseAudienceRisk Λ d C B τ θ₀ := by
        have hcalc : B ^ 2 * (β_d - r * betaSens C a') = r * alphaVar d'.cov a' + 1 := by
          rw [hB_sq]; field_simp
        exact (mul_le_mul_of_nonneg_left hupper_B hr_pos.le).trans_lt
          ((by linarith : r * (alphaVar d'.cov a' + B ^ 2 * betaSens C a') < B ^ 2 * β_d).trans_le
            hlower_B)
      have hpos_O := oracleAudienceRisk_pos hD C τ θ₀ hω B
      have hratio_gt : ENNReal.ofReal r <
          regretRatio (worstCaseAudienceRisk Λ d C B τ θ₀) (oracleAudienceRisk Λ D C τ θ₀ B) := by
        rw [regretRatio_eq_of_pos hpos_O,
          ENNReal.ofReal_lt_ofReal_iff (div_pos (lt_trans (mul_pos hr_pos hpos_O) hstrict) hpos_O),
          lt_div_iff₀ hpos_O]
        exact hstrict
      exact absurd (hr_gt.trans (hratio_gt.trans_le
        (le_audienceRegret Λ D C τ θ₀ d (Real.sqrt_nonneg _)))) (lt_irrefl _)
    · rw [hico lam hlam.1 hlam1]; exact le_audienceRegret Λ D C τ θ₀ d (Real.sqrt_nonneg _)

private lemma exists_grid_interval_of_mem_Icc : ∀ {K : ℕ} (g : Fin (K + 2) → ℝ) {x : ℝ},
    g 0 ≤ x → x ≤ g (Fin.last (K + 1)) → ∃ j : Fin (K + 1), g j.castSucc ≤ x ∧ x ≤ g j.succ
  | 0, _, _, hx0, hx1 => ⟨0, hx0, hx1⟩
  | _ + 1, g, x, hx0, hxK => by
    by_cases hle : x ≤ g (Fin.last _).castSucc
    · obtain ⟨j, hj1, hj2⟩ :=
        exists_grid_interval_of_mem_Icc (fun i : Fin (_ + 2) ↦ g i.castSucc) hx0 hle
      exact ⟨j.castSucc, hj1, hj2⟩
    · exact ⟨Fin.last _, (not_le.1 hle).le, hxK⟩

/-- Finite-grid approximation guarantee for audience proportional regret (infimum formulation):
there exists a grid-independent constant `M \ge 0` such that for every finite grid
`0 = \lambda_0 < \dots < \lambda_K = 1` and `\varepsilon > 0` satisfying the mesh bound,
`\underline{R}_K \le \inf_{d \in \mathcal{D}} \mathcal{R}^{\mathrm{Bayes}}(d) \le
(1 + \varepsilon M) \underline{R}_K`. -/
theorem finite_frontier_approximation
    {Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ}
    {D : Set (ExperimentDesign p_o p_e)} (hD : IsFeasibleDesignSet Λ D)
    (C : UncertaintySet p_o) (τ : EuclideanSpace ℝ (Fin p) → ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin p)) (hω : gradient τ θ₀ ≠ 0)
    (hF0 : 0 < scalarizedOracleRisk Λ D C τ θ₀ 0)
    (hF1 : 0 < scalarizedOracleRisk Λ D C τ θ₀ 1) :
    ∃ M ≥ 0, ∀ {K : ℕ} {lamGrid : Fin (K + 1) → ℝ},
      lamGrid 0 = 0 → lamGrid (Fin.last K) = 1 → StrictMono lamGrid →
      ∀ {ε : ℝ}, 0 < ε →
        (∀ k : Fin K, lamGrid k.succ - lamGrid k.castSucc ≤
          ε * min (scalarizedOracleRisk Λ D C τ θ₀ 1) (scalarizedOracleRisk Λ D C τ θ₀ 0)) →
        gridProgramMinRisk Λ D C τ θ₀ lamGrid ≤
          (⨅ (d : ExperimentDesign p_o p_e) (_ : d ∈ D), audienceRegret Λ D C τ θ₀ d) ∧
        (⨅ (d : ExperimentDesign p_o p_e) (_ : d ∈ D), audienceRegret Λ D C τ θ₀ d) ≤
          ENNReal.ofReal (1 + ε * M) * gridProgramMinRisk Λ D C τ θ₀ lamGrid := by
  obtain ⟨_, _, _, _, _, _, _, hprop⟩ := id hD
  obtain ⟨M, hM_nn, hF_lip, hO_lip⟩ := exists_lipschitz_scalarizedDesignRisk hD C τ θ₀
  let mStar : ℝ := min (scalarizedOracleRisk Λ D C τ θ₀ 1) (scalarizedOracleRisk Λ D C τ θ₀ 0)
  have hmStar_pos : 0 < mStar := lt_min hF1 hF0
  have hF_star_lb : ∀ lam ∈ Set.Icc (0 : ℝ) 1, mStar ≤ scalarizedOracleRisk Λ D C τ θ₀ lam := by
    intro lam hlam; have h0m : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    have h1m : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
    have hconv : (1 - lam) * scalarizedOracleRisk Λ D C τ θ₀ 0 +
        lam * scalarizedOracleRisk Λ D C τ θ₀ 1 ≤ scalarizedOracleRisk Λ D C τ θ₀ lam := by
      obtain ⟨d₀, hd₀⟩ := hD.1
      refine le_csInf ⟨scalarizedDesignRisk Λ C τ θ₀ d₀ lam, ⟨d₀, hd₀, rfl⟩⟩ fun _ ⟨d, hd, h⟩ ↦ ?_
      dsimp only at h; rw [← h]
      obtain ⟨a₀, ha₀⟩ := exists_feasible_weight (hprop d hd).2.2.2.1 (gradient τ θ₀)
      refine le_csInf ⟨_, ⟨a₀, ha₀, rfl⟩⟩ fun _ ⟨a, ha, h'⟩ ↦ ?_; dsimp only at h'; rw [← h']
      have hα_ge : scalarizedOracleRisk Λ D C τ θ₀ 0 ≤ alphaVar d.cov a :=
        (scalarizedOracleRisk_le hD C τ θ₀ h0m hd).trans
          (by simpa using scalarizedDesignRisk_le (hD.cov_posSemidef hd) C τ θ₀ h0m ha)
      have hβ_ge : scalarizedOracleRisk Λ D C τ θ₀ 1 ≤ betaSens C a :=
        (scalarizedOracleRisk_le hD C τ θ₀ h1m hd).trans
          (by simpa using scalarizedDesignRisk_le (hD.cov_posSemidef hd) C τ θ₀ h1m ha)
      nlinarith [sub_nonneg.2 hlam.2, hlam.1]
    nlinarith [min_le_right (scalarizedOracleRisk Λ D C τ θ₀ 1) (scalarizedOracleRisk Λ D C τ θ₀ 0),
      min_le_left (scalarizedOracleRisk Λ D C τ θ₀ 1) (scalarizedOracleRisk Λ D C τ θ₀ 0),
      sub_nonneg.2 hlam.2, hlam.1]
  refine ⟨M, hM_nn, fun {K} {lamGrid} h0 hK hmono {ε} hε hstep ↦ ?_⟩
  rcases K with _ | K
  · exact absurd ((h0.symm.trans (congrArg lamGrid (rfl : (0 : Fin 1) = Fin.last 0))).trans hK)
      zero_ne_one
  have hgrid_mem : ∀ k : Fin (K + 2), lamGrid k ∈ Set.Icc (0 : ℝ) 1 := fun k ↦
    ⟨h0 ▸ hmono.monotone (Fin.zero_le k), hK ▸ hmono.monotone (Fin.le_last k)⟩
  have hlower : gridProgramMinRisk Λ D C τ θ₀ lamGrid ≤
      ⨅ (d : ExperimentDesign p_o p_e) (_ : d ∈ D), audienceRegret Λ D C τ θ₀ d := by
    refine le_iInf₂ fun d hd ↦ ?_
    by_cases htop : audienceRegret Λ D C τ θ₀ d = ⊤
    · rw [htop]; exact le_top
    · let R : ℝ := (audienceRegret Λ D C τ θ₀ d).toReal
      have hR_ge : 1 ≤ R := by
        simpa [R] using ENNReal.toReal_mono htop (one_le_audienceRegret hD C τ θ₀ hω hd)
      have hR_eq : ENNReal.ofReal R = audienceRegret Λ D C τ θ₀ d := ENNReal.ofReal_toReal htop
      have hcov : d.cov.PosDef := hD.cov_posDef hd
      have hΛ : Function.Injective (Λ d.experiments).mulVecLin := (hprop d hd).2.2.2.1
      have hchoose : ∀ k : Fin (K + 2), ∃ a : EuclideanSpace ℝ (Fin p_o ⊕ d.experiments),
          (Λ d.experiments)ᵀ *ᵥ a.ofLp = (gradient τ θ₀).ofLp ∧
          (1 - lamGrid k) * alphaVar d.cov a + lamGrid k * betaSens C a ≤
            R * scalarizedOracleRisk Λ D C τ θ₀ (lamGrid k) := fun k ↦ by
        obtain ⟨a, ha, hmin⟩ :=
          exists_isMinOn_scalarized_risk hcov hΛ C (gradient τ θ₀) (hgrid_mem k)
        have hF_eq : (1 - lamGrid k) * alphaVar d.cov a + lamGrid k * betaSens C a =
            scalarizedDesignRisk Λ C τ θ₀ d (lamGrid k) :=
          le_antisymm (le_csInf ⟨_, ⟨a, ha, rfl⟩⟩ fun _ ⟨a', ha', h⟩ ↦ h ▸ hmin a' ha')
            (scalarizedDesignRisk_le hcov.posSemidef C τ θ₀ (hgrid_mem k) ha)
        have hratio : regretRatio (scalarizedDesignRisk Λ C τ θ₀ d (lamGrid k))
            (scalarizedOracleRisk Λ D C τ θ₀ (lamGrid k)) ≤ ENNReal.ofReal R := by
          rw [hR_eq, audienceRegret_eq_iSup_scalarized hD C τ θ₀ hω hd]
          exact le_iSup₂ (f := fun lam (_ : lam ∈ Set.Icc (0 : ℝ) 1) ↦
            regretRatio (scalarizedDesignRisk Λ C τ θ₀ d lam) (scalarizedOracleRisk Λ D C τ θ₀ lam))
            (lamGrid k) (hgrid_mem k)
        have hpos_k := lt_of_lt_of_le hmStar_pos (hF_star_lb (lamGrid k) (hgrid_mem k))
        rw [regretRatio_eq_of_pos hpos_k, ENNReal.ofReal_le_ofReal_iff (zero_le_one.trans hR_ge),
          div_le_iff₀ hpos_k] at hratio
        exact ⟨a, ha, hF_eq.trans_le hratio⟩
      choose a ha_spec using hchoose
      exact (iInf₂_le_of_le d hd (iInf₂_le_of_le R hR_ge (iInf_le _ ⟨a, ha_spec⟩))).trans_eq hR_eq
  refine ⟨hlower, ?_⟩
  let c : ℝ≥0∞ := ENNReal.ofReal (1 + ε * M)
  have hc_pos : 0 < c := ENNReal.ofReal_pos.2 (by positivity)
  rw [mul_comm c, ← ENNReal.div_le_iff_le_mul (Or.inl hc_pos.ne') (Or.inl ENNReal.ofReal_ne_top)]
  refine le_iInf₂ fun d hd ↦ le_iInf₂ fun R hR ↦ le_iInf fun ⟨a, ha⟩ ↦ ?_
  rw [ENNReal.div_le_iff_le_mul (Or.inl hc_pos.ne') (Or.inl ENNReal.ofReal_ne_top)]
  refine (iInf₂_le d hd).trans ?_; rw [audienceRegret_eq_iSup_scalarized hD C τ θ₀ hω hd]
  refine iSup₂_le fun lam hlam ↦ ?_
  obtain ⟨j, hj1, hj2⟩ := exists_grid_interval_of_mem_Icc lamGrid (h0 ▸ hlam.1) (hK ▸ hlam.2)
  obtain ⟨k, hk_dist⟩ : ∃ k : Fin (K + 2), |lam - lamGrid k| ≤ (ε * mStar) / 2 := by
    by_cases hmid : lam ≤ (lamGrid j.castSucc + lamGrid j.succ) / 2
    · exact ⟨j.castSucc, by rw [abs_of_nonneg (sub_nonneg.2 hj1)]; linarith [hstep j]⟩
    · exact ⟨j.succ, by rw [abs_of_nonpos (sub_nonpos.2 hj2), neg_sub]; linarith [hstep j]⟩
  have hF_k := (scalarizedDesignRisk_le (hD.cov_posSemidef hd) C τ θ₀ (hgrid_mem k) (ha k).1).trans
    (ha k).2
  have h1 := (abs_sub_le_iff.1 (hF_lip d hd lam hlam (lamGrid k) (hgrid_mem k))).1
  have hO := (abs_sub_le_iff.1 (hO_lip lam hlam (lamGrid k) (hgrid_mem k))).2
  have hR_nn : 0 ≤ R := zero_le_one.trans hR
  have hO' : scalarizedOracleRisk Λ D C τ θ₀ (lamGrid k) ≤
      scalarizedOracleRisk Λ D C τ θ₀ lam + M * |lam - lamGrid k| := by linarith
  have h2 : R * scalarizedOracleRisk Λ D C τ θ₀ (lamGrid k) ≤
      R * scalarizedOracleRisk Λ D C τ θ₀ lam + R * (M * |lam - lamGrid k|) := by nlinarith
  have h4 : (R + 1) * (M * |lam - lamGrid k|) ≤ ε * R * M * mStar := by
    calc (R + 1) * (M * |lam - lamGrid k|)
        ≤ (2 * R) * (M * |lam - lamGrid k|) :=
          mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hM_nn (abs_nonneg _))
      _ ≤ (2 * R) * (M * ((ε * mStar) / 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hk_dist hM_nn) (by positivity)
      _ = ε * R * M * mStar := by ring
  have h5 := mul_le_mul_of_nonneg_left (hF_star_lb lam hlam) (by positivity : 0 ≤ ε * R * M)
  have hF_lam : scalarizedDesignRisk Λ C τ θ₀ d lam ≤
      (1 + ε * M) * R * scalarizedOracleRisk Λ D C τ θ₀ lam := by linarith
  have hpos_lam := lt_of_lt_of_le hmStar_pos (hF_star_lb lam hlam)
  rw [regretRatio_eq_of_pos hpos_lam, mul_comm (ENNReal.ofReal R),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 + ε * M)]
  exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hpos_lam).2 hF_lam)

/-- Finite-grid approximation guarantee when the minimum audience proportional regret over
`\mathcal{D}` is attained at `d^\star \in \mathcal{D}`: there exists a grid-independent constant
`M \ge 0` such that for every finite grid `0 = \lambda_0 < \dots < \lambda_K = 1` and
`\varepsilon > 0` satisfying the mesh bound,
`\underline{R}_K \le \mathcal{R}^{\mathrm{Bayes}}(d^\star) \le
(1 + \varepsilon M) \underline{R}_K`. -/
theorem finite_frontier_approximation_of_min
    {Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ}
    {D : Set (ExperimentDesign p_o p_e)} (hD : IsFeasibleDesignSet Λ D)
    (C : UncertaintySet p_o) (τ : EuclideanSpace ℝ (Fin p) → ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin p)) (hω : gradient τ θ₀ ≠ 0)
    (hF0 : 0 < scalarizedOracleRisk Λ D C τ θ₀ 0)
    (hF1 : 0 < scalarizedOracleRisk Λ D C τ θ₀ 1)
    {dStar : ExperimentDesign p_o p_e} (hdStar : dStar ∈ D)
    (hmin : ∀ d ∈ D, audienceRegret Λ D C τ θ₀ dStar ≤ audienceRegret Λ D C τ θ₀ d) :
    ∃ M ≥ 0, ∀ {K : ℕ} {lamGrid : Fin (K + 1) → ℝ},
      lamGrid 0 = 0 → lamGrid (Fin.last K) = 1 → StrictMono lamGrid →
      ∀ {ε : ℝ}, 0 < ε →
        (∀ k : Fin K, lamGrid k.succ - lamGrid k.castSucc ≤
          ε * min (scalarizedOracleRisk Λ D C τ θ₀ 1) (scalarizedOracleRisk Λ D C τ θ₀ 0)) →
        gridProgramMinRisk Λ D C τ θ₀ lamGrid ≤ audienceRegret Λ D C τ θ₀ dStar ∧
        audienceRegret Λ D C τ θ₀ dStar ≤
          ENNReal.ofReal (1 + ε * M) * gridProgramMinRisk Λ D C τ θ₀ lamGrid := by
  have hinf_eq : (⨅ (d : ExperimentDesign p_o p_e) (_ : d ∈ D), audienceRegret Λ D C τ θ₀ d) =
      audienceRegret Λ D C τ θ₀ dStar := le_antisymm (iInf₂_le dStar hdStar) (le_iInf₂ hmin)
  obtain ⟨M, hM, happrox⟩ := finite_frontier_approximation hD C τ θ₀ hω hF0 hF1
  refine ⟨M, hM, fun {K} {lamGrid} h0 hK hmono {ε} hε hstep ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := happrox h0 hK hmono hε hstep
  rw [hinf_eq] at hlo hhi; exact ⟨hlo, hhi⟩

end FiniteGridApproximation

end Papers.arxiv_2510_23434
