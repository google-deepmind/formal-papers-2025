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

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Audience Proportional Regret, Scalarized Attainment, and Pareto Upper Sets

Foundational Pareto frontier geometry for `arXiv:2510.23434v6`, Section 4:
1. Oracle worst-case audience risk `oracleAudienceRisk` and audience proportional regret
   `audienceRegret`, with strict positivity `oracleAudienceRisk_pos` and `1 ≤ audienceRegret`.
2. Supported bias-variance Pareto frontiers `designFrontier` and `oracleFrontier`, and compact/
   orthogonal-projection attainment `exists_isMinOn_scalarized_risk` for all `\lambda \in [0, 1]`.
3. Upper-comprehensive epigraph `designUpperSet`, convexity (`convex_designUpperSet`), closedness
   (`isClosed_designUpperSet`), Minkowski sum identity `designFrontier_add_nonneg_eq`, and support
   function identity `sInf_designUpperSet_eq`.

## Source correspondence

* `paper_v3.tex` (`arXiv:2510.23434v6`), Section 4:
  - Definitions `\ref{defn:audience_regret}`, `\ref{defn:pareto}`: `oracleAudienceRisk`,
    `audienceRegret`, `designFrontier`, `oracleFrontier`.
  - Supporting frontier geometry for Theorem `\ref{thm:audience_frontier}` and Corollary
    `\ref{cor:finite_frontier_approximation}`: `exists_isMinOn_scalarized_risk`,
    `designUpperSet`, `designFrontier_add_nonneg_eq`, `isClosed_designUpperSet`,
    `sInf_designUpperSet_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Matrix Set Filter
open scoped RealInnerProductSpace ENNReal Pointwise Topology

namespace Papers.arxiv_2510_23434

/-! ### Audience proportional regret and Pareto frontiers -/

section AudienceRegretAndFrontiers

variable {p_o p p_e : ℕ}

lemma exists_feasible_weight {E : Finset (Fin p_e)}
    {Λ_E : Matrix (Fin p_o ⊕ E) (Fin p) ℝ} (hΛ : Function.Injective Λ_E.mulVecLin)
    (ω : EuclideanSpace ℝ (Fin p)) :
    ∃ a : EuclideanSpace ℝ (Fin p_o ⊕ E), Λ_Eᵀ *ᵥ a.ofLp = ω.ofLp := by
  classical
  obtain ⟨hfeas, _, _⟩ := min_quadForm_witness
    (Matrix.PosDef.one : (1 : Matrix (Fin p_o ⊕ E) (Fin p_o ⊕ E) ℝ).PosDef) hΛ ω.ofLp
  exact ⟨WithLp.toLp 2 (((1 : Matrix (Fin p_o ⊕ E) (Fin p_o ⊕ E) ℝ)⁻¹ * Λ_E *
    (Λ_Eᵀ * (1 : Matrix (Fin p_o ⊕ E) (Fin p_o ⊕ E) ℝ)⁻¹ * Λ_E)⁻¹) *ᵥ ω.ofLp), hfeas⟩

/-- Oracle worst-case audience Bayes risk `\inf_{d' \in \mathcal{D}} \bar{L}_B(d')`. -/
noncomputable def oracleAudienceRisk
    (Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ)
    (D : Set (ExperimentDesign p_o p_e)) (C : UncertaintySet p_o)
    (τ : EuclideanSpace ℝ (Fin p) → ℝ) (θ₀ : EuclideanSpace ℝ (Fin p)) (B : ℝ) : ℝ :=
  sInf ((fun d' : ExperimentDesign p_o p_e ↦ worstCaseAudienceRisk Λ d' C B τ θ₀) '' D)

lemma oracleAudienceRisk_def
    (Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ)
    (D : Set (ExperimentDesign p_o p_e)) (C : UncertaintySet p_o)
    (τ : EuclideanSpace ℝ (Fin p) → ℝ) (θ₀ : EuclideanSpace ℝ (Fin p)) (B : ℝ) :
    oracleAudienceRisk Λ D C τ θ₀ B =
      sInf ((fun d' : ExperimentDesign p_o p_e ↦ worstCaseAudienceRisk Λ d' C B τ θ₀) '' D) :=
  rfl

private lemma worstCaseAudienceRisk_nonneg_of_feasible
    {Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ}
    {D : Set (ExperimentDesign p_o p_e)} (hD : IsFeasibleDesignSet Λ D)
    {d : ExperimentDesign p_o p_e} (hd : d ∈ D) (C : UncertaintySet p_o) (B : ℝ)
    (τ : EuclideanSpace ℝ (Fin p) → ℝ) (θ₀ : EuclideanSpace ℝ (Fin p)) :
    0 ≤ worstCaseAudienceRisk Λ d C B τ θ₀ := by
  rw [worstCaseAudienceRisk_eq_min_riskCurve_of_feasible hD hd C B τ θ₀]
  obtain ⟨_, _, _, _, _, _, _, hprop⟩ := id hD
  obtain ⟨a₀, ha₀⟩ := exists_feasible_weight (hprop d hd).2.2.2.1 (gradient τ θ₀)
  exact le_csInf ⟨riskCurve C d.cov a₀ B, ⟨a₀, ha₀, rfl⟩⟩ fun _ ⟨a, _, h⟩ ↦
    h ▸ riskCurve_nonneg C (hD.cov_posSemidef hd) a B

lemma oracleAudienceRisk_nonneg
    {Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ}
    {D : Set (ExperimentDesign p_o p_e)} (hD : IsFeasibleDesignSet Λ D)
    (C : UncertaintySet p_o) (τ : EuclideanSpace ℝ (Fin p) → ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin p)) (B : ℝ) : 0 ≤ oracleAudienceRisk Λ D C τ θ₀ B := by
  obtain ⟨d₀, hd₀⟩ := hD.1
  exact le_csInf ⟨worstCaseAudienceRisk Λ d₀ C B τ θ₀, ⟨d₀, hd₀, rfl⟩⟩ fun _ ⟨d, hd, h⟩ ↦
    h ▸ worstCaseAudienceRisk_nonneg_of_feasible hD hd C B τ θ₀

lemma oracleAudienceRisk_le
    {Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ}
    {D : Set (ExperimentDesign p_o p_e)} (hD : IsFeasibleDesignSet Λ D)
    (C : UncertaintySet p_o) (τ : EuclideanSpace ℝ (Fin p) → ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin p)) (B : ℝ) {d : ExperimentDesign p_o p_e} (hd : d ∈ D) :
    oracleAudienceRisk Λ D C τ θ₀ B ≤ worstCaseAudienceRisk Λ d C B τ θ₀ :=
  csInf_le ⟨0, fun _ ⟨_, hd', h⟩ ↦ h ▸ worstCaseAudienceRisk_nonneg_of_feasible hD hd' C B τ θ₀⟩
    ⟨d, hd, rfl⟩

lemma oracleAudienceRisk_le_riskCurve
    {Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ}
    {D : Set (ExperimentDesign p_o p_e)} (hD : IsFeasibleDesignSet Λ D)
    (C : UncertaintySet p_o) (τ : EuclideanSpace ℝ (Fin p) → ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin p)) (B : ℝ) {d : ExperimentDesign p_o p_e} (hd : d ∈ D)
    {a : EuclideanSpace ℝ (Fin p_o ⊕ d.experiments)}
    (ha : (Λ d.experiments)ᵀ *ᵥ a.ofLp = (gradient τ θ₀).ofLp) :
    oracleAudienceRisk Λ D C τ θ₀ B ≤ riskCurve C d.cov a B :=
  (oracleAudienceRisk_le hD C τ θ₀ B hd).trans <| by
    rw [worstCaseAudienceRisk_eq_min_riskCurve_of_feasible hD hd C B τ θ₀]
    exact csInf_le ⟨0, fun _ ⟨a', _, h⟩ ↦ h ▸ riskCurve_nonneg C (hD.cov_posSemidef hd) a' B⟩
      ⟨a, ha, rfl⟩

/-- Strict positivity of `\inf_{d' \in \mathcal{D}} \bar{L}_B(d')` when `\mathcal{D}` is
feasible and `\nabla \tau(\theta_0) \neq 0`. -/
lemma oracleAudienceRisk_pos
    {Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ}
    {D : Set (ExperimentDesign p_o p_e)} (hD : IsFeasibleDesignSet Λ D)
    (C : UncertaintySet p_o) (τ : EuclideanSpace ℝ (Fin p) → ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin p)) (hω : gradient τ θ₀ ≠ 0) (B : ℝ) :
    0 < oracleAudienceRisk Λ D C τ θ₀ B := by
  obtain ⟨c, hc_pos, hc⟩ := hD.exists_uniform_alpha_lower_bound
  obtain ⟨d₀, hd₀⟩ := hD.1; obtain ⟨_, _, _, _, _, _, _, hprop⟩ := id hD
  refine lt_of_lt_of_le (mul_pos hc_pos (sq_pos_of_pos (norm_pos_iff.2 hω)))
    (le_csInf ⟨worstCaseAudienceRisk Λ d₀ C B τ θ₀, ⟨d₀, hd₀, rfl⟩⟩ fun _ ⟨d, hd, h⟩ ↦ ?_)
  dsimp only at h; rw [← h, worstCaseAudienceRisk_eq_min_riskCurve_of_feasible hD hd C B τ θ₀]
  obtain ⟨a₀, ha₀⟩ := exists_feasible_weight (hprop d hd).2.2.2.1 (gradient τ θ₀)
  refine le_csInf ⟨riskCurve C d.cov a₀ B, ⟨a₀, ha₀, rfl⟩⟩ fun _ ⟨a, ha, h'⟩ ↦ ?_
  dsimp only at h'; rw [← h', riskCurve_def]
  linarith [hc d hd a (gradient τ θ₀) ha, mul_nonneg (sq_nonneg B) (betaSens_nonneg C a)]

/-- Audience proportional regret `\mathcal{R}^{\mathrm{Bayes}}(d)` in `ℝ≥0∞`. -/
noncomputable def audienceRegret
    (Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ)
    (D : Set (ExperimentDesign p_o p_e)) (C : UncertaintySet p_o)
    (τ : EuclideanSpace ℝ (Fin p) → ℝ) (θ₀ : EuclideanSpace ℝ (Fin p))
    (d : ExperimentDesign p_o p_e) : ℝ≥0∞ :=
  ⨆ B : { B : ℝ // 0 ≤ B },
    regretRatio (worstCaseAudienceRisk Λ d C B.1 τ θ₀) (oracleAudienceRisk Λ D C τ θ₀ B.1)

lemma audienceRegret_def
    (Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ)
    (D : Set (ExperimentDesign p_o p_e)) (C : UncertaintySet p_o)
    (τ : EuclideanSpace ℝ (Fin p) → ℝ) (θ₀ : EuclideanSpace ℝ (Fin p))
    (d : ExperimentDesign p_o p_e) :
    audienceRegret Λ D C τ θ₀ d = ⨆ B : { B : ℝ // 0 ≤ B },
      regretRatio (worstCaseAudienceRisk Λ d C B.1 τ θ₀) (oracleAudienceRisk Λ D C τ θ₀ B.1) :=
  rfl

lemma audienceRegret_eq_iSup
    (Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ)
    (D : Set (ExperimentDesign p_o p_e)) (C : UncertaintySet p_o)
    (τ : EuclideanSpace ℝ (Fin p) → ℝ) (θ₀ : EuclideanSpace ℝ (Fin p))
    (d : ExperimentDesign p_o p_e) :
    audienceRegret Λ D C τ θ₀ d = ⨆ (B : ℝ) (_ : 0 ≤ B),
      regretRatio (worstCaseAudienceRisk Λ d C B τ θ₀) (oracleAudienceRisk Λ D C τ θ₀ B) := by
  rw [audienceRegret_def, iSup_subtype']

lemma le_audienceRegret
    (Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ)
    (D : Set (ExperimentDesign p_o p_e)) (C : UncertaintySet p_o)
    (τ : EuclideanSpace ℝ (Fin p) → ℝ) (θ₀ : EuclideanSpace ℝ (Fin p))
    (d : ExperimentDesign p_o p_e) {B : ℝ} (hB : 0 ≤ B) :
    regretRatio (worstCaseAudienceRisk Λ d C B τ θ₀) (oracleAudienceRisk Λ D C τ θ₀ B) ≤
      audienceRegret Λ D C τ θ₀ d :=
  le_iSup (fun B' : { B : ℝ // 0 ≤ B } ↦
    regretRatio (worstCaseAudienceRisk Λ d C B'.1 τ θ₀) (oracleAudienceRisk Λ D C τ θ₀ B'.1))
    ⟨B, hB⟩

lemma audienceRegret_le
    {Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ}
    {D : Set (ExperimentDesign p_o p_e)} {C : UncertaintySet p_o}
    {τ : EuclideanSpace ℝ (Fin p) → ℝ} {θ₀ : EuclideanSpace ℝ (Fin p)}
    {d : ExperimentDesign p_o p_e} {R : ℝ≥0∞}
    (h : ∀ B : ℝ, 0 ≤ B →
      regretRatio (worstCaseAudienceRisk Λ d C B τ θ₀) (oracleAudienceRisk Λ D C τ θ₀ B) ≤ R) :
    audienceRegret Λ D C τ θ₀ d ≤ R :=
  iSup_le fun B ↦ h B.1 B.2

lemma one_le_audienceRegret
    {Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ}
    {D : Set (ExperimentDesign p_o p_e)} (hD : IsFeasibleDesignSet Λ D)
    (C : UncertaintySet p_o) (τ : EuclideanSpace ℝ (Fin p) → ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin p)) (hω : gradient τ θ₀ ≠ 0)
    {d : ExperimentDesign p_o p_e} (hd : d ∈ D) : 1 ≤ audienceRegret Λ D C τ θ₀ d := by
  have hpos := oracleAudienceRisk_pos hD C τ θ₀ hω 0
  exact (regretRatio_self hpos.le).symm.trans_le
    ((regretRatio_mono_left (oracleAudienceRisk_le hD C τ θ₀ 0 hd) hpos.le).trans
      (le_audienceRegret Λ D C τ θ₀ d le_rfl))

/-- Supported bias-variance Pareto frontier `\mathcal{F}(d)` of a single design `d`. -/
def designFrontier
    (Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ) (C : UncertaintySet p_o)
    (τ : EuclideanSpace ℝ (Fin p) → ℝ) (θ₀ : EuclideanSpace ℝ (Fin p))
    (d : ExperimentDesign p_o p_e) : Set (ℝ × ℝ) :=
  { q : ℝ × ℝ | ∃ lam ∈ Set.Icc (0 : ℝ) 1, ∃ a : EuclideanSpace ℝ (Fin p_o ⊕ d.experiments),
    (Λ d.experiments)ᵀ *ᵥ a.ofLp = (gradient τ θ₀).ofLp ∧
    (∀ a' : EuclideanSpace ℝ (Fin p_o ⊕ d.experiments),
      (Λ d.experiments)ᵀ *ᵥ a'.ofLp = (gradient τ θ₀).ofLp →
      (1 - lam) * alphaVar d.cov a + lam * betaSens C a ≤
        (1 - lam) * alphaVar d.cov a' + lam * betaSens C a') ∧
    q = (alphaVar d.cov a, betaSens C a) }

lemma designFrontier_def
    (Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ) (C : UncertaintySet p_o)
    (τ : EuclideanSpace ℝ (Fin p) → ℝ) (θ₀ : EuclideanSpace ℝ (Fin p))
    (d : ExperimentDesign p_o p_e) :
    designFrontier Λ C τ θ₀ d =
      { q : ℝ × ℝ | ∃ lam ∈ Set.Icc (0 : ℝ) 1,
        ∃ a : EuclideanSpace ℝ (Fin p_o ⊕ d.experiments),
          (Λ d.experiments)ᵀ *ᵥ a.ofLp = (gradient τ θ₀).ofLp ∧
          (∀ a' : EuclideanSpace ℝ (Fin p_o ⊕ d.experiments),
            (Λ d.experiments)ᵀ *ᵥ a'.ofLp = (gradient τ θ₀).ofLp →
            (1 - lam) * alphaVar d.cov a + lam * betaSens C a ≤
              (1 - lam) * alphaVar d.cov a' + lam * betaSens C a') ∧
          q = (alphaVar d.cov a, betaSens C a) } :=
  rfl

lemma mem_designFrontier_iff
    (Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ) (C : UncertaintySet p_o)
    (τ : EuclideanSpace ℝ (Fin p) → ℝ) (θ₀ : EuclideanSpace ℝ (Fin p))
    (d : ExperimentDesign p_o p_e) (q : ℝ × ℝ) :
    q ∈ designFrontier Λ C τ θ₀ d ↔
      ∃ lam ∈ Set.Icc (0 : ℝ) 1, ∃ a : EuclideanSpace ℝ (Fin p_o ⊕ d.experiments),
        (Λ d.experiments)ᵀ *ᵥ a.ofLp = (gradient τ θ₀).ofLp ∧
        (∀ a' : EuclideanSpace ℝ (Fin p_o ⊕ d.experiments),
          (Λ d.experiments)ᵀ *ᵥ a'.ofLp = (gradient τ θ₀).ofLp →
          (1 - lam) * alphaVar d.cov a + lam * betaSens C a ≤
            (1 - lam) * alphaVar d.cov a' + lam * betaSens C a') ∧
        q = (alphaVar d.cov a, betaSens C a) :=
  Iff.rfl

lemma designFrontier_nonneg
    {Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ} {C : UncertaintySet p_o}
    {τ : EuclideanSpace ℝ (Fin p) → ℝ} {θ₀ : EuclideanSpace ℝ (Fin p)}
    {d : ExperimentDesign p_o p_e} (hcov : d.cov.PosSemidef) {q : ℝ × ℝ}
    (hq : q ∈ designFrontier Λ C τ θ₀ d) : 0 ≤ q.1 ∧ 0 ≤ q.2 := by
  rcases hq with ⟨_, _, a, _, _, rfl⟩; exact ⟨alphaVar_nonneg hcov a, betaSens_nonneg C a⟩

/-- Oracle bias-variance Pareto frontier `\mathcal{F}^\star` over all `d \in \mathcal{D}`. -/
def oracleFrontier
    (Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ)
    (D : Set (ExperimentDesign p_o p_e)) (C : UncertaintySet p_o)
    (τ : EuclideanSpace ℝ (Fin p) → ℝ) (θ₀ : EuclideanSpace ℝ (Fin p)) : Set (ℝ × ℝ) :=
  { q : ℝ × ℝ | ∃ lam ∈ Set.Icc (0 : ℝ) 1, ∃ d ∈ D,
    ∃ a : EuclideanSpace ℝ (Fin p_o ⊕ d.experiments),
      (Λ d.experiments)ᵀ *ᵥ a.ofLp = (gradient τ θ₀).ofLp ∧
      (∀ d' ∈ D, ∀ a' : EuclideanSpace ℝ (Fin p_o ⊕ d'.experiments),
        (Λ d'.experiments)ᵀ *ᵥ a'.ofLp = (gradient τ θ₀).ofLp →
        (1 - lam) * alphaVar d.cov a + lam * betaSens C a ≤
          (1 - lam) * alphaVar d'.cov a' + lam * betaSens C a') ∧
      q = (alphaVar d.cov a, betaSens C a) }

lemma oracleFrontier_def
    (Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ)
    (D : Set (ExperimentDesign p_o p_e)) (C : UncertaintySet p_o)
    (τ : EuclideanSpace ℝ (Fin p) → ℝ) (θ₀ : EuclideanSpace ℝ (Fin p)) :
    oracleFrontier Λ D C τ θ₀ =
      { q : ℝ × ℝ | ∃ lam ∈ Set.Icc (0 : ℝ) 1, ∃ d ∈ D,
        ∃ a : EuclideanSpace ℝ (Fin p_o ⊕ d.experiments),
          (Λ d.experiments)ᵀ *ᵥ a.ofLp = (gradient τ θ₀).ofLp ∧
          (∀ d' ∈ D, ∀ a' : EuclideanSpace ℝ (Fin p_o ⊕ d'.experiments),
            (Λ d'.experiments)ᵀ *ᵥ a'.ofLp = (gradient τ θ₀).ofLp →
            (1 - lam) * alphaVar d.cov a + lam * betaSens C a ≤
              (1 - lam) * alphaVar d'.cov a' + lam * betaSens C a') ∧
          q = (alphaVar d.cov a, betaSens C a) } :=
  rfl

lemma mem_oracleFrontier_iff
    (Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ)
    (D : Set (ExperimentDesign p_o p_e)) (C : UncertaintySet p_o)
    (τ : EuclideanSpace ℝ (Fin p) → ℝ) (θ₀ : EuclideanSpace ℝ (Fin p)) (q : ℝ × ℝ) :
    q ∈ oracleFrontier Λ D C τ θ₀ ↔
      ∃ lam ∈ Set.Icc (0 : ℝ) 1, ∃ d ∈ D, ∃ a : EuclideanSpace ℝ (Fin p_o ⊕ d.experiments),
        (Λ d.experiments)ᵀ *ᵥ a.ofLp = (gradient τ θ₀).ofLp ∧
        (∀ d' ∈ D, ∀ a' : EuclideanSpace ℝ (Fin p_o ⊕ d'.experiments),
          (Λ d'.experiments)ᵀ *ᵥ a'.ofLp = (gradient τ θ₀).ofLp →
          (1 - lam) * alphaVar d.cov a + lam * betaSens C a ≤
            (1 - lam) * alphaVar d'.cov a' + lam * betaSens C a') ∧
        q = (alphaVar d.cov a, betaSens C a) :=
  Iff.rfl

lemma oracleFrontier_nonneg
    {Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ}
    {D : Set (ExperimentDesign p_o p_e)} (hD : IsFeasibleDesignSet Λ D)
    {C : UncertaintySet p_o} {τ : EuclideanSpace ℝ (Fin p) → ℝ}
    {θ₀ : EuclideanSpace ℝ (Fin p)} {q : ℝ × ℝ} (hq : q ∈ oracleFrontier Λ D C τ θ₀) :
    0 ≤ q.1 ∧ 0 ≤ q.2 := by
  rcases hq with ⟨_, _, d, hd, a, _, _, rfl⟩
  exact ⟨alphaVar_nonneg (hD.cov_posSemidef hd) a, betaSens_nonneg C a⟩

end AudienceRegretAndFrontiers

/-! ### Scalarized objective attainment for all weights in `[0, 1]` -/

section ScalarizedAttainment

variable {p_o p p_e : ℕ}

private lemma isClosed_unbiasedWeights {E : Finset (Fin p_e)}
    (Λ_E : Matrix (Fin p_o ⊕ E) (Fin p) ℝ) (ω : EuclideanSpace ℝ (Fin p)) :
    IsClosed { a : EuclideanSpace ℝ (Fin p_o ⊕ E) | Λ_Eᵀ *ᵥ a.ofLp = ω.ofLp } :=
  isClosed_eq (continuous_pi fun _ ↦ by simp only [mulVec, dotProduct]; fun_prop) continuous_const

private lemma exists_pos_mul_norm_le_of_homog {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (S : Submodule ℝ V) (N : V → ℝ) (hcont : Continuous N)
    (hsmul : ∀ (c : ℝ) (v : V), 0 ≤ c → N (c • v) = c * N v)
    (hpos : ∀ v ∈ S, v ≠ 0 → 0 < N v) : ∃ c > 0, ∀ v ∈ S, c * ‖v‖ ≤ N v := by
  by_cases hbot : S = ⊥
  · refine ⟨1, zero_lt_one, fun v hv ↦ ?_⟩
    rw [hbot] at hv; simp only [Submodule.mem_bot] at hv; subst hv
    simpa [zero_smul] using (hsmul 0 0 le_rfl).symm.le
  · obtain ⟨z, hzS, hz0⟩ : ∃ z ∈ S, z ≠ 0 := by
      by_contra! hzero
      exact hbot (eq_bot_iff.2 fun z hz ↦ by simp only [Submodule.mem_bot]; exact hzero z hz)
    have hznorm : 0 < ‖z‖ := norm_pos_iff.2 hz0
    obtain ⟨u, hu_mem, hu_min⟩ := ((isCompact_sphere (0 : V) 1).of_isClosed_subset
      (Metric.isClosed_sphere.inter (Submodule.isClosed_of_finiteDimensional S))
        inter_subset_left).exists_isMinOn
      ⟨‖z‖⁻¹ • z, ⟨by rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.2
        hznorm.le), inv_mul_cancel₀ hznorm.ne'], S.smul_mem _ hzS⟩⟩ hcont.continuousOn
    have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.1 hu_mem.1
    refine ⟨N u, hpos u hu_mem.2 (fun h0 ↦ by subst h0; simp at hu_norm), fun v hv ↦ ?_⟩
    by_cases hv0 : v = 0
    · subst hv0; simpa [zero_smul] using (hsmul 0 0 le_rfl).symm.le
    · have hvnorm : 0 < ‖v‖ := norm_pos_iff.2 hv0
      have hle : N u ≤ N (‖v‖⁻¹ • v) := hu_min ⟨by rw [mem_sphere_zero_iff_norm, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 hvnorm.le), inv_mul_cancel₀ hvnorm.ne'], S.smul_mem _ hv⟩
      rwa [hsmul _ _ (inv_nonneg.2 hvnorm.le), ← div_eq_inv_mul, le_div_iff₀ hvnorm] at hle

private lemma exists_pos_mul_norm_sq_le_alphaVar {E : Finset (Fin p_e)}
    {covM : Matrix (Fin p_o ⊕ E) (Fin p_o ⊕ E) ℝ} (hcov : covM.PosDef) :
    ∃ c > 0, ∀ a : EuclideanSpace ℝ (Fin p_o ⊕ E), c * ‖a‖ ^ 2 ≤ alphaVar covM a := by
  obtain ⟨c, hc_pos, hc⟩ := exists_pos_mul_norm_le_of_homog
    (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin p_o ⊕ E))) (fun a ↦ √(alphaVar covM a))
    (continuous_alphaVar covM).sqrt (fun r a hr ↦ by rw [alphaVar_smul, Real.sqrt_mul (sq_nonneg
      r), Real.sqrt_sq hr])
    (fun a _ ha0 ↦ Real.sqrt_pos.2 (alphaVar_def covM a ▸
      hcov.dotProduct_mulVec_pos (fun h ↦ ha0 (by ext i; exact congrFun h i))))
  refine ⟨c ^ 2, sq_pos_of_pos hc_pos, fun a ↦ ?_⟩
  have h1 := pow_le_pow_left₀ (mul_nonneg hc_pos.le (norm_nonneg a)) (hc a Submodule.mem_top) 2
  rwa [mul_pow, Real.sq_sqrt (alphaVar_nonneg hcov.posSemidef a)] at h1

private noncomputable def betaNorm {E : Finset (Fin p_e)} (C : UncertaintySet p_o)
    (a : EuclideanSpace ℝ (Fin p_o ⊕ E)) : ℝ := √(betaSens C a)

private lemma betaNorm_add_le {E : Finset (Fin p_e)} (C : UncertaintySet p_o)
    (a₁ a₂ : EuclideanSpace ℝ (Fin p_o ⊕ E)) :
    betaNorm C (a₁ + a₂) ≤ betaNorm C a₁ + betaNorm C a₂ := by
  rw [betaNorm, Real.sqrt_le_iff]; refine ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  rw [betaSens_def, dualSeminormSq_def]; refine csSup_le (C.nonempty.image _) fun _ ⟨u, hu, h⟩ ↦ ?_
  dsimp only at h; rw [← h]
  have h1 : |⟪obsPart a₁, u⟫| ≤ betaNorm C a₁ :=
    Real.sqrt_sq_eq_abs ⟪obsPart a₁, u⟫ ▸ Real.sqrt_le_sqrt (inner_sq_le_dualSeminormSq C _ hu)
  have h2 : |⟪obsPart a₂, u⟫| ≤ betaNorm C a₂ :=
    Real.sqrt_sq_eq_abs ⟪obsPart a₂, u⟫ ▸ Real.sqrt_le_sqrt (inner_sq_le_dualSeminormSq C _ hu)
  rw [← sq_abs ⟪obsPart (a₁ + a₂), u⟫]; exact pow_le_pow_left₀ (abs_nonneg _)
    (by rw [obsPart_add, inner_add_left]; linarith [abs_add_le ⟪obsPart a₁, u⟫ ⟪obsPart a₂, u⟫]) 2

private def betaKernel (C : UncertaintySet p_o) (E : Finset (Fin p_e)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin p_o ⊕ E)) where
  carrier := { a | betaSens C a = 0 }
  zero_mem' := by
    change betaSens C (0 : EuclideanSpace ℝ (Fin p_o ⊕ E)) = 0
    simpa using betaSens_smul C (0 : ℝ) (0 : EuclideanSpace ℝ (Fin p_o ⊕ E))
  add_mem' {a₁ a₂} ha₁ ha₂ := by
    change betaSens C a₁ = 0 at ha₁; change betaSens C a₂ = 0 at ha₂
    change betaSens C (a₁ + a₂) = 0; have h0 : betaNorm C (a₁ + a₂) = 0 :=
      le_antisymm ((betaNorm_add_le C a₁ a₂).trans_eq (by simp [betaNorm, ha₁, ha₂]))
        (Real.sqrt_nonneg _)
    rw [← Real.sq_sqrt (betaSens_nonneg C (a₁ + a₂)), ← betaNorm, h0, sq, mul_zero]
  smul_mem' c a ha := by
    change betaSens C a = 0 at ha; change betaSens C (c • a) = 0; simp [betaSens_smul, ha]

private lemma betaSens_starProjection_orthogonal {E : Finset (Fin p_e)} (C : UncertaintySet p_o)
    (a : EuclideanSpace ℝ (Fin p_o ⊕ E)) :
    betaSens C ((betaKernel C E)ᗮ.starProjection a) = betaSens C a := by
  let K := betaKernel C E
  have hadd : ∀ x : EuclideanSpace ℝ (Fin p_o ⊕ E), ∀ k ∈ K, betaSens C (x + k) = betaSens C x :=
    fun x k hk ↦ by
      have hk0 : betaNorm C k = 0 := by have : betaSens C k = 0 := hk; simp [betaNorm, this]
      have hneg : betaNorm C (-k) = 0 := by
        have : betaSens C (-k) = 0 := K.neg_mem hk; simp [betaNorm, this]
      have h2 : betaNorm C x ≤ betaNorm C (x + k) :=
        (congrArg (betaNorm C) (by simp : x = (x + k) + (-k))).trans_le
          ((betaNorm_add_le C _ _).trans_eq (by rw [hneg, add_zero]))
      rw [← Real.sq_sqrt (betaSens_nonneg C (x + k)), ← Real.sq_sqrt (betaSens_nonneg C x),
        ← betaNorm, ← betaNorm,
        le_antisymm ((betaNorm_add_le C x k).trans_eq (by rw [hk0, add_zero])) h2]
  conv_rhs => rw [← K.starProjection_add_starProjection_orthogonal a, add_comm]
  exact (hadd _ _ (Submodule.starProjection_apply_mem K a)).symm

private lemma exists_pos_mul_norm_le_betaNorm_of_mem_orthogonal {E : Finset (Fin p_e)}
    (C : UncertaintySet p_o) : ∃ c > 0, ∀ y ∈ (betaKernel C E)ᗮ, c * ‖y‖ ≤ betaNorm C y :=
  exists_pos_mul_norm_le_of_homog (betaKernel C E)ᗮ (betaNorm C) (continuous_betaSens C).sqrt
    (fun r y hr ↦ by rw [betaNorm, betaSens_smul, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr,
      betaNorm])
    (fun y hy hy0 ↦ lt_of_le_of_ne (Real.sqrt_nonneg _) fun h0 ↦ hy0 <| by
      have hyK : y ∈ betaKernel C E := by
        change betaSens C y = 0
        rw [← Real.sq_sqrt (betaSens_nonneg C y), ← betaNorm, ← h0, sq, mul_zero]
      exact inner_self_eq_zero.1 (Submodule.inner_right_of_mem_orthogonal hyK hy))

lemma exists_isMinOn_betaSens {E : Finset (Fin p_e)}
    {Λ_E : Matrix (Fin p_o ⊕ E) (Fin p) ℝ} (hΛ : Function.Injective Λ_E.mulVecLin)
    (C : UncertaintySet p_o) (ω : EuclideanSpace ℝ (Fin p)) :
    ∃ a : EuclideanSpace ℝ (Fin p_o ⊕ E), Λ_Eᵀ *ᵥ a.ofLp = ω.ofLp ∧
      ∀ a' : EuclideanSpace ℝ (Fin p_o ⊕ E), Λ_Eᵀ *ᵥ a'.ofLp = ω.ofLp →
        betaSens C a ≤ betaSens C a' := by
  let V := EuclideanSpace ℝ (Fin p_o ⊕ E); let K := betaKernel C E; let P : V →L[ℝ] V :=
    Kᗮ.starProjection
  let L : V →ₗ[ℝ] (Fin p → ℝ) :=
    { toFun := fun a ↦ Λ_Eᵀ *ᵥ a.ofLp
      map_add' := fun a₁ a₂ ↦ Matrix.mulVec_add _ a₁.ofLp a₂.ofLp
      map_smul' := fun c a ↦ Matrix.mulVec_smul _ c a.ofLp }
  let A : Set V := { a | L a = ω.ofLp }; obtain ⟨a₀, ha₀⟩ := exists_feasible_weight hΛ ω
  have ha₀_A : a₀ ∈ A := ha₀; let W : Submodule ℝ V := Submodule.map P.toLinearMap (LinearMap.ker L)
  have hPA_closed : IsClosed (P '' A) := by
    have hPA_eq : P '' A = (fun y : V ↦ y - P a₀) ⁻¹' (W : Set V) := by
      ext y; simp only [mem_image, mem_preimage, SetLike.mem_coe, A]; rw [Submodule.mem_map]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ⟨a - a₀, LinearMap.mem_ker.2 (by rw [map_sub, ha, ha₀_A, sub_self]), by simp⟩
      · rintro ⟨z, hz, hy⟩; refine ⟨a₀ + z, ?_, ?_⟩
        · change L (a₀ + z) = ω.ofLp; rw [map_add, ha₀_A, LinearMap.mem_ker.1 hz, add_zero]
        · simp only [ContinuousLinearMap.coe_coe] at hy; rw [map_add, hy, add_sub_cancel]
    rw [hPA_eq]; exact (Submodule.isClosed_of_finiteDimensional W).preimage
      (continuous_id.sub continuous_const)
  obtain ⟨c, hc_pos, hc⟩ := exists_pos_mul_norm_le_betaNorm_of_mem_orthogonal C
  let R : ℝ := betaNorm C (P a₀) / c; let T : Set V := (P '' A) ∩ Metric.closedBall 0 R
  have hPa₀_T : P a₀ ∈ T := ⟨⟨a₀, ha₀_A, rfl⟩, mem_closedBall_zero_iff.2 <| by
    rw [le_div_iff₀ hc_pos, mul_comm]; exact hc (P a₀) (Submodule.starProjection_apply_mem Kᗮ a₀)⟩
  obtain ⟨yStar, hyStar_T, hyStar_min⟩ := ((isCompact_closedBall (0 : V) R).of_isClosed_subset
    (hPA_closed.inter Metric.isClosed_closedBall) inter_subset_right).exists_isMinOn
    ⟨P a₀, hPa₀_T⟩ (continuous_betaSens C).continuousOn
  obtain ⟨aStar, haStar_A, rfl⟩ := hyStar_T.1; refine ⟨aStar, haStar_A, fun a' ha' ↦ ?_⟩
  have hPa'_le : betaSens C (P aStar) ≤ betaSens C (P a') := by
    by_cases hball : P a' ∈ Metric.closedBall (0 : V) R
    · exact hyStar_min ⟨⟨a', ha', rfl⟩, hball⟩
    · have hlt : R < ‖P a'‖ := lt_of_not_ge fun hle ↦ hball (mem_closedBall_zero_iff.2 hle)
      have hnorm_lt : betaNorm C (P a₀) < betaNorm C (P a') :=
        (by dsimp only [R]; field_simp : betaNorm C (P a₀) = c * R).trans_lt
          ((mul_lt_mul_of_pos_left hlt hc_pos).trans_le
            (hc (P a') (Submodule.starProjection_apply_mem Kᗮ a')))
      have hsens_lt : betaSens C (P a₀) ≤ betaSens C (P a') := by
        rw [← Real.sq_sqrt (betaSens_nonneg C (P a₀)), ← Real.sq_sqrt (betaSens_nonneg C (P a')),
          ← betaNorm, ← betaNorm]
        exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hnorm_lt.le 2
      exact (hyStar_min hPa₀_T).trans hsens_lt
  dsimp only [P, K] at hPa'_le
  rwa [betaSens_starProjection_orthogonal C aStar, betaSens_starProjection_orthogonal C a'] at
    hPa'_le

private lemma exists_isMinOn_scalarized_of_lt_one {E : Finset (Fin p_e)}
    {covM : Matrix (Fin p_o ⊕ E) (Fin p_o ⊕ E) ℝ} (hcov : covM.PosDef)
    {Λ_E : Matrix (Fin p_o ⊕ E) (Fin p) ℝ} (hΛ : Function.Injective Λ_E.mulVecLin)
    (C : UncertaintySet p_o) (ω : EuclideanSpace ℝ (Fin p)) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    ∃ a : EuclideanSpace ℝ (Fin p_o ⊕ E), Λ_Eᵀ *ᵥ a.ofLp = ω.ofLp ∧
      ∀ a' : EuclideanSpace ℝ (Fin p_o ⊕ E), Λ_Eᵀ *ᵥ a'.ofLp = ω.ofLp →
        (1 - lam) * alphaVar covM a + lam * betaSens C a ≤
          (1 - lam) * alphaVar covM a' + lam * betaSens C a' := by
  let V := EuclideanSpace ℝ (Fin p_o ⊕ E); let A : Set V := { a | Λ_Eᵀ *ᵥ a.ofLp = ω.ofLp }
  obtain ⟨a₀, ha₀⟩ := exists_feasible_weight hΛ ω
  obtain ⟨c, hc_pos, hc⟩ := exists_pos_mul_norm_sq_le_alphaVar hcov
  have h1lam_pos : 0 < 1 - lam := sub_pos.2 hlam1
  let f : V → ℝ := fun a ↦ (1 - lam) * alphaVar covM a + lam * betaSens C a
  have hf_coercive : ∀ a : V, (1 - lam) * c * ‖a‖ ^ 2 ≤ f a := fun a ↦ by
    have h1 := mul_le_mul_of_nonneg_left (hc a) h1lam_pos.le; rw [← mul_assoc] at h1
    exact h1.trans (le_add_of_nonneg_right (mul_nonneg hlam0 (betaSens_nonneg C a)))
  let R : ℝ := √((f a₀ + 1) / ((1 - lam) * c)); have hcoerc_pos : 0 < (1 - lam) * c :=
    mul_pos h1lam_pos hc_pos
  have hfa₀ : 0 ≤ f a₀ := add_nonneg (mul_nonneg h1lam_pos.le (alphaVar_nonneg hcov.posSemidef a₀))
    (mul_nonneg hlam0 (betaSens_nonneg C a₀))
  have hR_sq : (1 - lam) * c * R ^ 2 = f a₀ + 1 := by
    dsimp only [R]; rw [Real.sq_sqrt (by positivity)]; field_simp
  have hcoerc0 := hf_coercive a₀; let X : Set V := A ∩ Metric.closedBall 0 R
  have ha₀_X : a₀ ∈ X := ⟨ha₀, mem_closedBall_zero_iff.2 (abs_le_of_sq_le_sq' (by nlinarith)
    (Real.sqrt_nonneg _)).2⟩
  have hf_cont : Continuous f := (continuous_const.mul (continuous_alphaVar covM)).add
    (continuous_const.mul (continuous_betaSens C))
  obtain ⟨aStar, haStar_X, haStar_min⟩ := ((isCompact_closedBall (0 : V) R).of_isClosed_subset
    ((isClosed_unbiasedWeights Λ_E ω).inter Metric.isClosed_closedBall)
      inter_subset_right).exists_isMinOn
    ⟨a₀, ha₀_X⟩ hf_cont.continuousOn
  refine ⟨aStar, haStar_X.1, fun a haA ↦ ?_⟩
  by_cases haX : a ∈ X
  · exact haStar_min haX
  · have hnorm_gt : R < ‖a‖ := lt_of_not_ge fun hle ↦ haX ⟨haA, mem_closedBall_zero_iff.2 hle⟩
    have hmul : (1 - lam) * c * R ^ 2 < (1 - lam) * c * ‖a‖ ^ 2 := mul_lt_mul_of_pos_left
      (sq_lt_sq' (by linarith [Real.sqrt_nonneg ((f a₀ + 1) / ((1 - lam) * c))]) hnorm_gt)
      hcoerc_pos
    exact (haStar_min ha₀_X).trans (by linarith [hf_coercive a])

/-- Attainment of `(1 - \lambda) \alpha(\Sigma, a) + \lambda \beta(C, a)` over unbiased weights
`\Lambda_{\mathcal{E}}^\top a = \omega` for all `\lambda \in [0, 1]`. -/
theorem exists_isMinOn_scalarized_risk {E : Finset (Fin p_e)}
    {covM : Matrix (Fin p_o ⊕ E) (Fin p_o ⊕ E) ℝ} (hcov : covM.PosDef)
    {Λ_E : Matrix (Fin p_o ⊕ E) (Fin p) ℝ} (hΛ : Function.Injective Λ_E.mulVecLin)
    (C : UncertaintySet p_o) (ω : EuclideanSpace ℝ (Fin p))
    {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    ∃ a : EuclideanSpace ℝ (Fin p_o ⊕ E), Λ_Eᵀ *ᵥ a.ofLp = ω.ofLp ∧
      ∀ a' : EuclideanSpace ℝ (Fin p_o ⊕ E), Λ_Eᵀ *ᵥ a'.ofLp = ω.ofLp →
        (1 - lam) * alphaVar covM a + lam * betaSens C a ≤
          (1 - lam) * alphaVar covM a' + lam * betaSens C a' := by
  rcases eq_or_lt_of_le hlam.2 with rfl | hlam1
  · obtain ⟨a, ha, hmin⟩ := exists_isMinOn_betaSens hΛ C ω
    exact ⟨a, ha, fun a' ha' ↦ by simpa using hmin a' ha'⟩
  · exact exists_isMinOn_scalarized_of_lt_one hcov hΛ C ω hlam.1 hlam1

lemma designFrontier_nonempty
    {Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ}
    {d : ExperimentDesign p_o p_e} (hcov : d.cov.PosDef)
    (hΛ : Function.Injective (Λ d.experiments).mulVecLin) (C : UncertaintySet p_o)
    (τ : EuclideanSpace ℝ (Fin p) → ℝ) (θ₀ : EuclideanSpace ℝ (Fin p)) :
    (designFrontier Λ C τ θ₀ d).Nonempty := by
  obtain ⟨a, ha, hmin⟩ :=
    exists_isMinOn_scalarized_risk hcov hΛ C (gradient τ θ₀) (left_mem_Icc.2 zero_le_one)
  exact ⟨(alphaVar d.cov a, betaSens C a), 0, left_mem_Icc.2 zero_le_one, a, ha, hmin, rfl⟩

end ScalarizedAttainment

/-! ### Upper-set characterization, closedness, and support identity -/

section FrontierUpperSet

variable {p_o p p_e : ℕ}

/-- Upper-comprehensive epigraph `\mathcal{G}(d) \subseteq \mathbb{R}_{\ge 0}^2` of `d`. -/
def designUpperSet
    (Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ) (C : UncertaintySet p_o)
    (τ : EuclideanSpace ℝ (Fin p) → ℝ) (θ₀ : EuclideanSpace ℝ (Fin p))
    (d : ExperimentDesign p_o p_e) : Set (ℝ × ℝ) :=
  { q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ ∃ a : EuclideanSpace ℝ (Fin p_o ⊕ d.experiments),
    (Λ d.experiments)ᵀ *ᵥ a.ofLp = (gradient τ θ₀).ofLp ∧
    alphaVar d.cov a ≤ q.1 ∧ betaSens C a ≤ q.2 }

lemma designUpperSet_def
    (Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ) (C : UncertaintySet p_o)
    (τ : EuclideanSpace ℝ (Fin p) → ℝ) (θ₀ : EuclideanSpace ℝ (Fin p))
    (d : ExperimentDesign p_o p_e) :
    designUpperSet Λ C τ θ₀ d =
      { q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ ∃ a : EuclideanSpace ℝ (Fin p_o ⊕ d.experiments),
        (Λ d.experiments)ᵀ *ᵥ a.ofLp = (gradient τ θ₀).ofLp ∧
        alphaVar d.cov a ≤ q.1 ∧ betaSens C a ≤ q.2 } :=
  rfl

lemma mem_designUpperSet_iff
    (Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ) (C : UncertaintySet p_o)
    (τ : EuclideanSpace ℝ (Fin p) → ℝ) (θ₀ : EuclideanSpace ℝ (Fin p))
    (d : ExperimentDesign p_o p_e) (q : ℝ × ℝ) :
    q ∈ designUpperSet Λ C τ θ₀ d ↔
      0 ≤ q.1 ∧ 0 ≤ q.2 ∧ ∃ a : EuclideanSpace ℝ (Fin p_o ⊕ d.experiments),
        (Λ d.experiments)ᵀ *ᵥ a.ofLp = (gradient τ θ₀).ofLp ∧
        alphaVar d.cov a ≤ q.1 ∧ betaSens C a ≤ q.2 :=
  Iff.rfl

lemma strongDual_prod_apply (f : StrongDual ℝ (ℝ × ℝ)) (z : ℝ × ℝ) :
    f z = f (1, 0) * z.1 + f (0, 1) * z.2 := by
  have hz : z = z.1 • ((1 : ℝ), (0 : ℝ)) + z.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  conv_lhs => rw [hz]
  rw [f.map_add, f.map_smul, f.map_smul, smul_eq_mul, smul_eq_mul]; ring

lemma strongDual_nonneg_of_ray {G : Set (ℝ × ℝ)} {f : StrongDual ℝ (ℝ × ℝ)} {u : ℝ}
    (hf : ∀ b ∈ G, u < f b) (p₀ v : ℝ × ℝ) (hray : ∀ r : ℝ, 0 < r → p₀ + r • v ∈ G) :
    0 ≤ f v := by
  by_contra! hfv; obtain ⟨n, hn⟩ := exists_nat_gt ((u - f p₀) / f v)
  have hr_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn1 : (u - f p₀) / f v < (n : ℝ) + 1 := hn.trans (lt_add_one (n : ℝ))
  rw [div_lt_iff_of_neg hfv] at hn1
  have hlt := hf _ (hray ((n : ℝ) + 1) hr_pos); rw [f.map_add, f.map_smul, smul_eq_mul] at hlt
  linarith

lemma convex_designUpperSet
    {Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ}
    {d : ExperimentDesign p_o p_e} (hcov : d.cov.PosSemidef) (C : UncertaintySet p_o)
    (τ : EuclideanSpace ℝ (Fin p) → ℝ) (θ₀ : EuclideanSpace ℝ (Fin p)) :
    Convex ℝ (designUpperSet Λ C τ θ₀ d) := by
  rintro p₁ ⟨hx₁, hy₁, a₁, ha₁, hα₁, hβ₁⟩ p₂ ⟨hx₂, hy₂, a₂, ha₂, hα₂, hβ₂⟩ t₁ t₂ ht₁ ht₂ ht
  refine ⟨?_, ?_, t₁ • a₁ + t₂ • a₂, ?_, ?_, ?_⟩
  · change 0 ≤ t₁ * p₁.1 + t₂ * p₂.1; positivity
  · change 0 ≤ t₁ * p₁.2 + t₂ * p₂.2; positivity
  · change (Λ d.experiments)ᵀ *ᵥ (t₁ • a₁ + t₂ • a₂).ofLp = (gradient τ θ₀).ofLp
    have hvec : (t₁ • a₁ + t₂ • a₂).ofLp = t₁ • a₁.ofLp + t₂ • a₂.ofLp := rfl
    rw [hvec, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, ha₁, ha₂, ← add_smul, ht,
      one_smul]
  · have hconv := (convexOn_alphaVar hcov).2 (mem_univ a₁) (mem_univ a₂) ht₁ ht₂ ht
    simp only [smul_eq_mul] at hconv
    change alphaVar d.cov (t₁ • a₁ + t₂ • a₂) ≤ t₁ * p₁.1 + t₂ * p₂.1
    exact hconv.trans (by gcongr)
  · have hconv := (convexOn_betaSens C).2 (mem_univ a₁) (mem_univ a₂) ht₁ ht₂ ht
    simp only [smul_eq_mul] at hconv; change betaSens C (t₁ • a₁ + t₂ • a₂) ≤ t₁ * p₁.2 + t₂ * p₂.2
    exact hconv.trans (by gcongr)

private lemma mem_interior_designUpperSet_of_lt
    {Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ}
    {C : UncertaintySet p_o} {τ : EuclideanSpace ℝ (Fin p) → ℝ}
    {θ₀ : EuclideanSpace ℝ (Fin p)} {d : ExperimentDesign p_o p_e} {z w : ℝ × ℝ}
    (hz : z ∈ designUpperSet Λ C τ θ₀ d) (h1 : z.1 < w.1) (h2 : z.2 < w.2) :
    w ∈ interior (designUpperSet Λ C τ θ₀ d) := by
  rcases hz with ⟨hz1, hz2, a, ha, hα, hβ⟩; rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨min (w.1 - z.1) (w.2 - z.2), lt_min (sub_pos.2 h1) (sub_pos.2 h2), fun y hy ↦ ?_⟩
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_sub_lt_iff,
    abs_sub_lt_iff] at hy
  have hy1 : z.1 ≤ y.1 := by linarith [hy.1.2, min_le_left (w.1 - z.1) (w.2 - z.2)]
  have hy2 : z.2 ≤ y.2 := by linarith [hy.2.2, min_le_right (w.1 - z.1) (w.2 - z.2)]
  exact ⟨hz1.trans hy1, hz2.trans hy2, a, ha, hα.trans hy1, hβ.trans hy2⟩

private lemma exists_isMinOn_sum_designUpperSet
    {Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ}
    {d : ExperimentDesign p_o p_e} (hcov : d.cov.PosDef) (C : UncertaintySet p_o)
    (τ : EuclideanSpace ℝ (Fin p) → ℝ) (θ₀ : EuclideanSpace ℝ (Fin p))
    {x y : ℝ} (hxy : (x, y) ∈ designUpperSet Λ C τ θ₀ d) :
    ∃ a : EuclideanSpace ℝ (Fin p_o ⊕ d.experiments),
      (Λ d.experiments)ᵀ *ᵥ a.ofLp = (gradient τ θ₀).ofLp ∧
      alphaVar d.cov a ≤ x ∧ betaSens C a ≤ y ∧
      ∀ a' : EuclideanSpace ℝ (Fin p_o ⊕ d.experiments),
        (Λ d.experiments)ᵀ *ᵥ a'.ofLp = (gradient τ θ₀).ofLp →
        alphaVar d.cov a' ≤ x → betaSens C a' ≤ y →
        alphaVar d.cov a + betaSens C a ≤ alphaVar d.cov a' + betaSens C a' := by
  let V := EuclideanSpace ℝ (Fin p_o ⊕ d.experiments)
  let S : Set V := { a | (Λ d.experiments)ᵀ *ᵥ a.ofLp = (gradient τ θ₀).ofLp ∧
    alphaVar d.cov a ≤ x ∧ betaSens C a ≤ y }
  rcases hxy with ⟨_, _, a₀, ha₀, hα₀, hβ₀⟩
  obtain ⟨c, hc_pos, hc⟩ := exists_pos_mul_norm_sq_le_alphaVar hcov
  have hx_nn : 0 ≤ x := (alphaVar_nonneg hcov.posSemidef a₀).trans hα₀; let R : ℝ := √(x / c)
  have hS_sub : S ⊆ Metric.closedBall (0 : V) R := fun a ha ↦ mem_closedBall_zero_iff.2
    (abs_le_of_sq_le_sq' (by
      rw [Real.sq_sqrt (by positivity), le_div_iff₀ hc_pos, mul_comm]; exact (hc a).trans ha.2.1)
      (Real.sqrt_nonneg _)).2
  have hS_closed : IsClosed S := by
    have hS_eq : S = { a : V | (Λ d.experiments)ᵀ *ᵥ a.ofLp = (gradient τ θ₀).ofLp } ∩
        (alphaVar d.cov ⁻¹' Set.Iic x) ∩ (betaSens C ⁻¹' Set.Iic y) := by ext a; simp [S, and_assoc]
    rw [hS_eq]; exact ((isClosed_unbiasedWeights (Λ d.experiments) (gradient τ θ₀)).inter
      ((isClosed_Iic (a := x)).preimage (continuous_alphaVar d.cov))).inter
      ((isClosed_Iic (a := y)).preimage (continuous_betaSens C))
  obtain ⟨aStar, haStar_S, haStar_min⟩ :=
    ((isCompact_closedBall (0 : V) R).of_isClosed_subset hS_closed hS_sub).exists_isMinOn
      ⟨a₀, ha₀, hα₀, hβ₀⟩ ((continuous_alphaVar d.cov).add (continuous_betaSens C)).continuousOn
  exact ⟨aStar, haStar_S.1, haStar_S.2.1, haStar_S.2.2, fun a' ha' hα' hβ' ↦
    haStar_min ⟨ha', hα', hβ'⟩⟩

/-- Upper-set characterization `\mathcal{F}(d) + \mathbb{R}_{\ge 0}^2 = \mathcal{G}(d)` via the
supporting hyperplane theorem on the open convex interior of `\mathcal{G}(d)`. -/
theorem designFrontier_add_nonneg_eq
    {Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ}
    {d : ExperimentDesign p_o p_e} (hcov : d.cov.PosDef) (C : UncertaintySet p_o)
    (τ : EuclideanSpace ℝ (Fin p) → ℝ) (θ₀ : EuclideanSpace ℝ (Fin p)) :
    designFrontier Λ C τ θ₀ d + (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) =
      designUpperSet Λ C τ θ₀ d := by
  ext ⟨x, y⟩; rw [Set.mem_add]; constructor
  · rintro ⟨⟨α, β⟩, ⟨_, _, a, ha, _, hαβ⟩, ⟨r₁, r₂⟩, ⟨hr₁, hr₂⟩, hsum⟩
    have h1 : 0 ≤ r₁ := hr₁; have h2 : 0 ≤ r₂ := hr₂
    have hα_eq : α = alphaVar d.cov a := congrArg Prod.fst hαβ
    have hβ_eq : β = betaSens C a := congrArg Prod.snd hαβ
    have hx : α + r₁ = x := congrArg Prod.fst hsum; have hy : β + r₂ = y := congrArg Prod.snd hsum
    exact ⟨by linarith [alphaVar_nonneg hcov.posSemidef a], by linarith [betaSens_nonneg C a],
      a, ha, by linarith, by linarith⟩
  · intro hxy
    obtain ⟨aTilde, haTilde, hαTilde, hβTilde, hmin⟩ :=
      exists_isMinOn_sum_designUpperSet hcov C τ θ₀ hxy
    let pPt : ℝ × ℝ := (alphaVar d.cov aTilde, betaSens C aTilde)
    have hpPt_mem : pPt ∈ designUpperSet Λ C τ θ₀ d :=
      ⟨alphaVar_nonneg hcov.posSemidef aTilde, betaSens_nonneg C aTilde, aTilde, haTilde, le_rfl,
        le_rfl⟩
    have hpPt_not_int : pPt ∉ interior (designUpperSet Λ C τ θ₀ d) := by
      intro hp_int; rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hp_int
      obtain ⟨ε, hε, hball⟩ := hp_int
      have hhalf : |-(ε / 2)| < ε := by rw [abs_neg, abs_of_pos (half_pos hε)]; linarith
      obtain ⟨_, _, aEps, haEps, hαEps, hβEps⟩ := hball (by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
        exact ⟨by simpa using hhalf, by simpa using hhalf⟩ :
          (pPt.1 - ε / 2, pPt.2 - ε / 2) ∈ Metric.ball pPt ε)
      linarith [hmin aEps haEps (by linarith) (by linarith)]
    obtain ⟨f, hf⟩ := geometric_hahn_banach_point_open
      (convex_designUpperSet hcov.posSemidef C τ θ₀).interior isOpen_interior hpPt_not_int
    let q₁ : ℝ := f (1, 0); let q₂ : ℝ := f (0, 1)
    have hf_eval : ∀ z : ℝ × ℝ, f z = q₁ * z.1 + q₂ * z.2 := strongDual_prod_apply f
    have hsum_pos : 0 < q₁ + q₂ := by
      have hlt := hf _ (mem_interior_designUpperSet_of_lt hpPt_mem
        (w := (pPt.1 + 1, pPt.2 + 1)) (lt_add_one pPt.1) (lt_add_one pPt.2))
      rw [hf_eval, hf_eval] at hlt; dsimp only at hlt; linarith
    have hq₁_nn : 0 ≤ q₁ := strongDual_nonneg_of_ray hf (pPt.1, pPt.2 + 1) (1, 0) fun r hr ↦
      mem_interior_designUpperSet_of_lt hpPt_mem (by change pPt.1 < pPt.1 + r * 1; linarith)
        (by change pPt.2 < pPt.2 + 1 + r * 0; linarith)
    have hq₂_nn : 0 ≤ q₂ := strongDual_nonneg_of_ray hf (pPt.1 + 1, pPt.2) (0, 1) fun r hr ↦
      mem_interior_designUpperSet_of_lt hpPt_mem (by change pPt.1 < pPt.1 + 1 + r * 0; linarith)
        (by change pPt.2 < pPt.2 + r * 1; linarith)
    have hf_le : ∀ z ∈ designUpperSet Λ C τ θ₀ d, f pPt ≤ f z := fun z hz ↦ by
      have h1 : Tendsto (fun n : ℕ ↦ z.1 + 1 / ((n : ℝ) + 1)) atTop (𝓝 (z.1 + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 : Tendsto (fun n : ℕ ↦ z.2 + 1 / ((n : ℝ) + 1)) atTop (𝓝 (z.2 + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
      rw [add_zero] at h1 h2
      refine ge_of_tendsto ((f.continuous.tendsto z).comp (h1.prodMk_nhds h2))
        (Eventually.of_forall fun n ↦ ?_)
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      exact (hf _ (mem_interior_designUpperSet_of_lt hz
        (w := (z.1 + 1 / ((n : ℝ) + 1), z.2 + 1 / ((n : ℝ) + 1)))
        (lt_add_of_pos_right z.1 hpos) (lt_add_of_pos_right z.2 hpos))).le
    let lam : ℝ := q₂ / (q₁ + q₂)
    have hlam_mem : lam ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hq₂_nn hsum_pos.le, (div_le_one hsum_pos).2 (by linarith)⟩
    have h1lam : 1 - lam = q₁ / (q₁ + q₂) := by dsimp only [lam]; field_simp; ring
    have hpPt_frontier : pPt ∈ designFrontier Λ C τ θ₀ d := by
      refine ⟨lam, hlam_mem, aTilde, haTilde, fun a' ha' ↦ ?_, rfl⟩
      have hle_f := hf_le (alphaVar d.cov a', betaSens C a')
        ((mem_designUpperSet_iff Λ C τ θ₀ d (alphaVar d.cov a', betaSens C a')).2
          ⟨alphaVar_nonneg hcov.posSemidef a', betaSens_nonneg C a', a', ha', le_rfl, le_rfl⟩)
      rw [hf_eval, hf_eval] at hle_f; rw [h1lam]; dsimp only [lam, pPt] at hle_f ⊢
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_mul_eq_mul_div,
        div_mul_eq_mul_div, ← add_div]
      exact div_le_div_of_nonneg_right hle_f hsum_pos.le
    refine ⟨pPt, hpPt_frontier, (x - pPt.1, y - pPt.2),
      ⟨sub_nonneg.2 hαTilde, sub_nonneg.2 hβTilde⟩, ?_⟩
    ext <;> simp [pPt]

lemma isClosed_designUpperSet
    {Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ}
    {d : ExperimentDesign p_o p_e} (hcov : d.cov.PosDef) (C : UncertaintySet p_o)
    (τ : EuclideanSpace ℝ (Fin p) → ℝ) (θ₀ : EuclideanSpace ℝ (Fin p)) :
    IsClosed (designUpperSet Λ C τ θ₀ d) := by
  rw [← isSeqClosed_iff_isClosed]; intro u z hu htend; choose a ha hα hβ using fun n ↦ (hu n).2.2
  obtain ⟨c, hc_pos, hc⟩ := exists_pos_mul_norm_sq_le_alphaVar hcov
  have h1_tend : Tendsto (fun n ↦ (u n).1) atTop (𝓝 z.1) :=
    continuous_fst.continuousAt.tendsto.comp htend
  have h2_tend : Tendsto (fun n ↦ (u n).2) atTop (𝓝 z.2) :=
    continuous_snd.continuousAt.tendsto.comp htend
  obtain ⟨M, hM⟩ := h1_tend.bddAbove_range
  have hM_nn : 0 ≤ M := (alphaVar_nonneg hcov.posSemidef (a 0)).trans ((hα 0).trans (hM ⟨0, rfl⟩))
  let R : ℝ := √(M / c)
  have ha_ball : ∀ n, a n ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin p_o ⊕ d.experiments)) R :=
    fun n ↦ mem_closedBall_zero_iff.2 (abs_le_of_sq_le_sq'
      (by rw [Real.sq_sqrt (by positivity), le_div_iff₀ hc_pos, mul_comm]; exact ((hc (a n)).trans
        (hα n)).trans (hM ⟨n, rfl⟩))
      (Real.sqrt_nonneg _)).2
  obtain ⟨aStar, _, φ, hφ_mono, hφ_tend⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin p_o ⊕ d.experiments)) R).tendsto_subseq ha_ball
  have hΛ_cont : Continuous (fun v : EuclideanSpace ℝ (Fin p_o ⊕ d.experiments) ↦
      (Λ d.experiments)ᵀ *ᵥ v.ofLp) := continuous_pi fun _ ↦ by
    simp only [mulVec, dotProduct]; fun_prop
  have haStar_feas : (Λ d.experiments)ᵀ *ᵥ aStar.ofLp = (gradient τ θ₀).ofLp :=
    tendsto_nhds_unique (hΛ_cont.continuousAt.tendsto.comp hφ_tend)
      (tendsto_const_nhds.congr fun n ↦ (ha (φ n)).symm)
  have hα_le : alphaVar d.cov aStar ≤ z.1 :=
    le_of_tendsto_of_tendsto ((continuous_alphaVar d.cov).continuousAt.tendsto.comp hφ_tend)
      (h1_tend.comp hφ_mono.tendsto_atTop) (Eventually.of_forall fun n ↦ hα (φ n))
  have hβ_le : betaSens C aStar ≤ z.2 :=
    le_of_tendsto_of_tendsto ((continuous_betaSens C).continuousAt.tendsto.comp hφ_tend)
      (h2_tend.comp hφ_mono.tendsto_atTop) (Eventually.of_forall fun n ↦ hβ (φ n))
  exact ⟨(alphaVar_nonneg hcov.posSemidef aStar).trans hα_le, (betaSens_nonneg C aStar).trans hβ_le,
    aStar, haStar_feas, hα_le, hβ_le⟩

/-- Support function identity for `\mathcal{G}(d)`: for `q_1 > 0` and `q_2 \ge 0`,
`\inf_{(x, y) \in \mathcal{G}(d)} (q_1 x + q_2 y) = q_1 \bar{L}_{\sqrt{q_2 / q_1}}(d)`. -/
theorem sInf_designUpperSet_eq
    {Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ}
    {d : ExperimentDesign p_o p_e} (hcov : d.cov.PosDef)
    (hΛ : Function.Injective (Λ d.experiments).mulVecLin) (C : UncertaintySet p_o)
    (τ : EuclideanSpace ℝ (Fin p) → ℝ) (θ₀ : EuclideanSpace ℝ (Fin p))
    {q₁ q₂ : ℝ} (hq₁ : 0 < q₁) (hq₂ : 0 ≤ q₂) :
    sInf ((fun z : ℝ × ℝ ↦ q₁ * z.1 + q₂ * z.2) '' designUpperSet Λ C τ θ₀ d) =
      q₁ * worstCaseAudienceRisk Λ d C √(q₂ / q₁) τ θ₀ := by
  let B : ℝ := √(q₂ / q₁)
  have hq₂_eq : q₂ = q₁ * B ^ 2 := by rw [Real.sq_sqrt (div_nonneg hq₂ hq₁.le)]; field_simp
  rw [worstCaseAudienceRisk_eq_min_riskCurve Λ hcov hΛ C B τ θ₀]
  let A : Set (EuclideanSpace ℝ (Fin p_o ⊕ d.experiments)) :=
    { a | (Λ d.experiments)ᵀ *ᵥ a.ofLp = (gradient τ θ₀).ofLp }
  obtain ⟨a₀, ha₀⟩ := exists_feasible_weight hΛ (gradient τ θ₀)
  have hmem₀ : (alphaVar d.cov a₀, betaSens C a₀) ∈ designUpperSet Λ C τ θ₀ d :=
    (mem_designUpperSet_iff Λ C τ θ₀ d (alphaVar d.cov a₀, betaSens C a₀)).2
      ⟨alphaVar_nonneg hcov.posSemidef a₀, betaSens_nonneg C a₀, a₀, ha₀, le_rfl, le_rfl⟩
  have hG_bdd : BddBelow ((fun z : ℝ × ℝ ↦ q₁ * z.1 + q₂ * z.2) '' designUpperSet Λ C τ θ₀ d) :=
    ⟨0, by rintro _ ⟨z, hz, rfl⟩
           rcases (mem_designUpperSet_iff Λ C τ θ₀ d z).1 hz with ⟨hz1, hz2, _⟩
           exact add_nonneg (mul_nonneg hq₁.le hz1) (mul_nonneg hq₂ hz2)⟩
  have hrisk_bdd : BddBelow ((fun a ↦ riskCurve C d.cov a B) '' A) :=
    ⟨0, fun _ ⟨a, _, h⟩ ↦ h ▸ riskCurve_nonneg C hcov.posSemidef a B⟩
  refine le_antisymm ?_ ?_
  · rw [← div_le_iff₀' hq₁]
    refine le_csInf ⟨riskCurve C d.cov a₀ B, ⟨a₀, ha₀, rfl⟩⟩ fun _ ⟨a, ha, h⟩ ↦ ?_
    dsimp only at h; rw [← h, div_le_iff₀' hq₁]
    have hmem : (alphaVar d.cov a, betaSens C a) ∈ designUpperSet Λ C τ θ₀ d :=
      (mem_designUpperSet_iff Λ C τ θ₀ d (alphaVar d.cov a, betaSens C a)).2
        ⟨alphaVar_nonneg hcov.posSemidef a, betaSens_nonneg C a, a, ha, le_rfl, le_rfl⟩
    exact (csInf_le hG_bdd ⟨_, hmem, rfl⟩).trans_eq (by rw [riskCurve_def, hq₂_eq]; ring)
  · refine le_csInf ⟨_, ⟨_, hmem₀, rfl⟩⟩ fun _ ⟨z, hz, h⟩ ↦ ?_
    dsimp only at h; rw [← h]
    rcases (mem_designUpperSet_iff Λ C τ θ₀ d z).1 hz with ⟨_, _, a, ha, hα, hβ⟩
    have hlin : q₁ * riskCurve C d.cov a B ≤ q₁ * z.1 + q₂ * z.2 := by
      rw [riskCurve_def, hq₂_eq]
      nlinarith [mul_le_mul_of_nonneg_left hα hq₁.le,
        mul_le_mul_of_nonneg_left hβ (mul_nonneg hq₁.le (sq_nonneg B))]
    exact (mul_le_mul_of_nonneg_left (csInf_le hrisk_bdd ⟨a, ha, rfl⟩) hq₁.le).trans hlin

end FrontierUpperSet

end Papers.arxiv_2510_23434
