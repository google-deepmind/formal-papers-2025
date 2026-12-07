/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Young-Pil Choi, Chiara Cicolani, Cristina
   Pignotti, "Time-delayed opinion dynamics with leader-follower interactions: consensus,
   stability, and mean-field limits", arXiv:2508.08157, https://arxiv.org/abs/2508.08157, DOI:
   https://doi.org/10.4310/CMS.260326190826. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_08157.MeanFieldExistence
public import Papers.arxiv_2508_08157.PathApprox
public import Papers.arxiv_2508_08157.WassersteinStability

/-!
# Support-Diameter Lipschitz Bounds and Mean-Field Limit Convergence

Quantitative `W_∞` / `ℓ^∞` Lipschitz continuity of opinion support diameters, the empirical-leader
bridge from `\eqref{pde1}` to `\eqref{pde2}`, and the quantitative mean-field limit theorems on
`EuclideanSpace ℝ (Fin d)` (`arXiv:2508.08157v1`, Section 4.2, Lemma `\ref{4.3}`,
Lemma `\ref{stab}`).

## Main declarations

* `abs_supportPairDiam_sub_le`, `abs_caseOneDiam_sub_le`, `abs_caseTwoDiam_sub_le`,
  `abs_caseOneInitDiam_sub_le`, `abs_caseTwoInitDiam_sub_le`.
* `caseTwoDiam_empiricalLeader_eq_caseOneDiam`, `isCaseTwoSol_of_isCaseOneSol_empiricalLeader`,
  `caseTwoInitDiam_empiricalLeader_eq_caseOneInitDiam`.
* `caseOne_empirical_meanField_limit`, `tendsto_caseOne_empirical_WInfty`,
  `caseTwo_hybrid_meanField_limit`, `tendsto_caseTwo_hybrid_WInfty`.

## Formalization Notes

None in this module.
-/

public section
noncomputable section

namespace Papers.arxiv_2508_08157

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal
open TauCeti.Probability (empiricalMeasureOfFintype)

private abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev Prob (d : ℕ) := ProbabilityMeasure (Vec d)
private abbrev wDist {d : ℕ} (p : ℝ≥0∞) (α β : Prob d) : ℝ :=
  (TauCeti.wassersteinEDist p α.toMeasure β.toMeasure).toReal

/-! ### 1. `W_∞` / `ℓ^∞` Lipschitz Continuity of Opinion Support Diameters -/

section DiameterLipschitz

/-- Instantaneous macroscopic diameter `caseTwoDiam` at an empirical leader curve equals
`caseOneDiam`. -/
theorem caseTwoDiam_empiricalLeader_eq_caseOneDiam {d m : ℕ} [NeZero m]
    (y : Fin m → ℝ → EuclideanSpace ℝ (Fin d))
    (ν : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) (t : ℝ) :
    caseTwoDiam (fun s ↦ empiricalMeasureOfFintype fun i : Fin m ↦ y i s) ν t =
      caseOneDiam y ν t := by
  rw [caseTwoDiam_def, caseOneDiam_def]; congr 1; congr 1
  · rw [supportPairDiam_def, finDiam_def, support_empiricalMeasureOfFintype_eq_range]
    congr 1; ext r; simp only [mem_ofPred_eq, mem_range]
    exact ⟨fun ⟨_, ⟨i, hi⟩, _, ⟨j, hj⟩, hr⟩ ↦ ⟨i, j, by rw [hr, hi, hj]⟩,
      fun ⟨i, j, hr⟩ ↦ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, hr⟩⟩
  · rw [supportPairDiam_comm, supportPairDiam_def, agentSupportDiam_def,
      support_empiricalMeasureOfFintype_eq_range]
    congr 1; ext r; simp only [mem_ofPred_eq, mem_range]
    exact ⟨fun ⟨_, ⟨i, hi⟩, x, hx, hr⟩ ↦ ⟨i, x, hx, by rw [hr, hi]⟩,
      fun ⟨i, x, hx, hr⟩ ↦ ⟨_, ⟨i, rfl⟩, x, hx, hr⟩⟩

/-- Initial macroscopic window discrepancy `caseTwoInitDiam` at an empirical leader history equals
`caseOneInitDiam`. -/
theorem caseTwoInitDiam_empiricalLeader_eq_caseOneInitDiam {d m : ℕ} [NeZero m] (τ : ℝ)
    (y₀ : Fin m → ℝ → EuclideanSpace ℝ (Fin d))
    (g : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
    caseTwoInitDiam τ (fun s ↦ empiricalMeasureOfFintype fun i : Fin m ↦ y₀ i s) g =
      caseOneInitDiam τ y₀ g := by
  rw [caseTwoInitDiam_def, caseOneInitDiam_def]; congr 1; congr 1
  · rw [supportWindowPairDiam_def, pairWindowDist_def]; congr 1; ext r; simp only [mem_ofPred_eq]
    simp_rw [support_empiricalMeasureOfFintype_eq_range, mem_range]
    exact ⟨fun ⟨s, hs, t, ht, _, ⟨i, hi⟩, _, ⟨j, hj⟩, hr⟩ ↦
        ⟨i, j, s, hs, t, ht, by rw [hr, hi, hj]⟩,
      fun ⟨i, j, s, hs, t, ht, hr⟩ ↦ ⟨s, hs, t, ht, _, ⟨i, rfl⟩, _, ⟨j, rfl⟩, hr⟩⟩
  · rw [supportWindowPairDiam_def, agentWindowSupportDiam_def]; congr 1; ext r
    simp only [mem_ofPred_eq]; simp_rw [support_empiricalMeasureOfFintype_eq_range, mem_range]
    exact ⟨fun ⟨s, hs, t, ht, _, ⟨i, hi⟩, x, hx, hr⟩ ↦ ⟨i, s, hs, t, ht, x, hx, by rw [hr, hi]⟩,
      fun ⟨i, s, hs, t, ht, x, hx, hr⟩ ↦ ⟨s, hs, t, ht, _, ⟨i, rfl⟩, x, hx, hr⟩⟩

private lemma abs_max₃_sub_le {a₁ b₁ c₁ a₂ b₂ c₂ E : ℝ}
    (ha : |a₁ - a₂| ≤ E) (hb : |b₁ - b₂| ≤ E) (hc : |c₁ - c₂| ≤ E) :
    |max a₁ (max b₁ c₁) - max a₂ (max b₂ c₂)| ≤ E :=
  (abs_max_sub_max_le_max a₁ (max b₁ c₁) a₂ (max b₂ c₂)).trans
    (max_le ha ((abs_max_sub_max_le_max b₁ c₁ b₂ c₂).trans (max_le hb hc)))

private lemma bddAbove_leaderLInftyDist_image {d m : ℕ} {a b : ℝ} {y₁ y₂ : Fin m → ℝ → Vec d}
    (hy₁ : ∀ i, ContinuousOn (y₁ i) (Icc a b)) (hy₂ : ∀ i, ContinuousOn (y₂ i) (Icc a b)) :
    BddAbove ((fun s ↦ leaderLInftyDist (fun i ↦ y₁ i s) (fun i ↦ y₂ i s)) '' Icc a b) :=
  ⟨finWindowRadius y₁ (Icc a b) + finWindowRadius y₂ (Icc a b), fun _ ⟨s, hs, hr⟩ ↦ hr ▸
    Real.sSup_le (fun _ ⟨i, hi⟩ ↦ hi ▸ (norm_sub_le (y₁ i s) (y₂ i s)).trans
      (add_le_add (norm_le_finWindowRadius hy₁ hs) (norm_le_finWindowRadius hy₂ hs)))
      (add_nonneg (finWindowRadius_nonneg _ _) (finWindowRadius_nonneg _ _))⟩

private lemma abs_supportWindowPairDiam_sub_le {d : ℕ} {S T : Set ℝ} {f₁ f₂ g₁ g₂ : ℝ → Prob d}
    (hf₁ : IsUniformCompactSupport f₁ S) (hf₂ : IsUniformCompactSupport f₂ S)
    (hg₁ : IsUniformCompactSupport g₁ T) (hg₂ : IsUniformCompactSupport g₂ T) :
    |supportWindowPairDiam (fun s ↦ (f₁ s).toMeasure) (fun t ↦ (g₁ t).toMeasure) S T -
        supportWindowPairDiam (fun s ↦ (f₂ s).toMeasure) (fun t ↦ (g₂ t).toMeasure) S T| ≤
      sSup ((fun s ↦ wDist ∞ (f₁ s) (f₂ s)) '' S) +
        sSup ((fun t ↦ wDist ∞ (g₁ t) (g₂ t)) '' T) := by
  have hone (α₁ α₂ β₁ β₂ : ℝ → Prob d) (hα₁ : IsUniformCompactSupport α₁ S)
      (hα₂ : IsUniformCompactSupport α₂ S) (hβ₁ : IsUniformCompactSupport β₁ T)
      (hβ₂ : IsUniformCompactSupport β₂ T) :
      supportWindowPairDiam (fun s ↦ (α₁ s).toMeasure) (fun t ↦ (β₁ t).toMeasure) S T -
        supportWindowPairDiam (fun s ↦ (α₂ s).toMeasure) (fun t ↦ (β₂ t).toMeasure) S T ≤
        sSup ((fun s ↦ wDist ∞ (α₁ s) (α₂ s)) '' S) +
          sSup ((fun t ↦ wDist ∞ (β₁ t) (β₂ t)) '' T) := by
    have ⟨_, _, hα₁R⟩ := hα₁; have ⟨_, _, hα₂R⟩ := hα₂
    have ⟨_, _, hβ₁R⟩ := hβ₁; have ⟨_, _, hβ₂R⟩ := hβ₂
    rw [sub_le_iff_le_add', supportWindowPairDiam_def]
    refine Real.sSup_le ?_ (add_nonneg (supportWindowPairDiam_nonneg _ _ _ _)
      (add_nonneg (Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ ENNReal.toReal_nonneg)
        (Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ ENNReal.toReal_nonneg)))
    rintro _ ⟨s, hs, t, ht, x, hx, y, hy, rfl⟩
    obtain ⟨x', hx', hxx'⟩ := exists_mem_support_of_wassersteinEDist_top_le ENNReal.toReal_nonneg
      (ENNReal.ofReal_toReal ((hα₁.isBoundedSupport hs).wassersteinEDist_top_lt_top
        (hα₂.isBoundedSupport hs)).ne).ge hx
    obtain ⟨y', hy', hyy'⟩ := exists_mem_support_of_wassersteinEDist_top_le ENNReal.toReal_nonneg
      (ENNReal.ofReal_toReal ((hβ₁.isBoundedSupport ht).wassersteinEDist_top_lt_top
        (hβ₂.isBoundedSupport ht)).ne).ge hy
    have h1 := norm_sub_le_norm_sub_add_norm_sub x x' y
    have h2 := norm_sub_le_norm_sub_add_norm_sub x' y' y; rw [norm_sub_rev y' y] at h2
    linarith [norm_sub_le_supportWindowPairDiam hα₂ hβ₂ hs ht hx' hy',
      hxx'.trans (le_csSup (bddAbove_wDist_image hα₁R hα₂R ∞) ⟨s, hs, rfl⟩),
      hyy'.trans (le_csSup (bddAbove_wDist_image hβ₁R hβ₂R ∞) ⟨t, ht, rfl⟩)]
  have hwcomm (α β : Prob d) : wDist ∞ α β = wDist ∞ β α := congrArg ENNReal.toReal
    (TauCeti.wassersteinEDist_comm measurable_edist ∞ α.toMeasure β.toMeasure)
  refine abs_sub_le_iff.2 ⟨hone f₁ f₂ g₁ g₂ hf₁ hf₂ hg₁ hg₂,
    (hone f₂ f₁ g₂ g₁ hf₂ hf₁ hg₂ hg₁).trans_eq ?_⟩
  simp_rw [hwcomm]

private lemma wDist_top_emp_le {d m : ℕ} [NeZero m] (u v : Fin m → Vec d) :
    wDist ∞ (empiricalMeasureOfFintype u) (empiricalMeasureOfFintype v) ≤ leaderLInftyDist u v :=
  (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (wassersteinEDist_top_empiricalMeasureOfFintype_le_ofReal
      fun i ↦ norm_sub_le_leaderLInftyDist u v i)).trans_eq
    (ENNReal.toReal_ofReal (leaderLInftyDist_nonneg u v))

/-- Quantitative `W_∞`-Lipschitz bound for `supportPairDiam` across bounded-support probability
measures. -/
theorem abs_supportPairDiam_sub_le {d : ℕ}
    {μ₁ μ₂ ν₁ ν₂ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (hμ₁ : IsBoundedSupport μ₁.toMeasure) (hμ₂ : IsBoundedSupport μ₂.toMeasure)
    (hν₁ : IsBoundedSupport ν₁.toMeasure) (hν₂ : IsBoundedSupport ν₂.toMeasure) :
    |supportPairDiam μ₁.toMeasure ν₁.toMeasure - supportPairDiam μ₂.toMeasure ν₂.toMeasure| ≤
      (TauCeti.wassersteinEDist ∞ μ₁.toMeasure μ₂.toMeasure).toReal +
        (TauCeti.wassersteinEDist ∞ ν₁.toMeasure ν₂.toMeasure).toReal := by
  have heq (α β : Prob d) : supportWindowPairDiam (fun _ ↦ α.toMeasure) (fun _ ↦ β.toMeasure)
      {0} {0} = supportPairDiam α.toMeasure β.toMeasure := by
    rw [supportWindowPairDiam_def, supportPairDiam_def]; simp
  obtain ⟨Rμ₁, hRμ₁, hμ₁0⟩ := hμ₁; obtain ⟨Rμ₂, hRμ₂, hμ₂0⟩ := hμ₂
  obtain ⟨Rν₁, hRν₁, hν₁0⟩ := hν₁; obtain ⟨Rν₂, hRν₂, hν₂0⟩ := hν₂
  simpa only [heq, image_singleton, csSup_singleton] using
    abs_supportWindowPairDiam_sub_le (S := {0}) (T := {0})
      ⟨Rμ₁, hRμ₁, fun _ _ ↦ hμ₁0⟩ ⟨Rμ₂, hRμ₂, fun _ _ ↦ hμ₂0⟩
      ⟨Rν₁, hRν₁, fun _ _ ↦ hν₁0⟩ ⟨Rν₂, hRν₂, fun _ _ ↦ hν₂0⟩

/-- Quantitative `W_∞`-Lipschitz bound for the instantaneous macroscopic diameter `caseTwoDiam`. -/
theorem abs_caseTwoDiam_sub_le {d : ℕ}
    {μ₁ μ₂ ν₁ ν₂ : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))} {t : ℝ}
    (hμ₁ : IsBoundedSupport (μ₁ t).toMeasure) (hμ₂ : IsBoundedSupport (μ₂ t).toMeasure)
    (hν₁ : IsBoundedSupport (ν₁ t).toMeasure) (hν₂ : IsBoundedSupport (ν₂ t).toMeasure) :
    |caseTwoDiam μ₁ ν₁ t - caseTwoDiam μ₂ ν₂ t| ≤
      2 * ((TauCeti.wassersteinEDist ∞ (μ₁ t).toMeasure (μ₂ t).toMeasure).toReal +
          (TauCeti.wassersteinEDist ∞ (ν₁ t).toMeasure (ν₂ t).toMeasure).toReal) := by
  have hrμ : 0 ≤ wDist ∞ (μ₁ t) (μ₂ t) := ENNReal.toReal_nonneg
  have hrν : 0 ≤ wDist ∞ (ν₁ t) (ν₂ t) := ENNReal.toReal_nonneg
  rw [caseTwoDiam_def, caseTwoDiam_def]; dsimp only [wDist] at hrμ hrν
  exact abs_max₃_sub_le ((abs_supportPairDiam_sub_le hν₁ hν₂ hν₁ hν₂).trans (by linarith))
    ((abs_supportPairDiam_sub_le hμ₁ hμ₂ hμ₁ hμ₂).trans (by linarith))
    ((abs_supportPairDiam_sub_le hν₁ hν₂ hμ₁ hμ₂).trans (by linarith))

/-- Quantitative `(W_∞, ℓ^∞)`-Lipschitz bound for the hybrid opinion diameter `caseOneDiam`. -/
theorem abs_caseOneDiam_sub_le {d m : ℕ} {y₁ y₂ : Fin m → ℝ → EuclideanSpace ℝ (Fin d)}
    {ν₁ ν₂ : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))} {t : ℝ}
    (hν₁ : IsBoundedSupport (ν₁ t).toMeasure) (hν₂ : IsBoundedSupport (ν₂ t).toMeasure) :
    |caseOneDiam y₁ ν₁ t - caseOneDiam y₂ ν₂ t| ≤
      2 * ((TauCeti.wassersteinEDist ∞ (ν₁ t).toMeasure (ν₂ t).toMeasure).toReal +
          leaderLInftyDist (fun i ↦ y₁ i t) (fun i ↦ y₂ i t)) := by
  rcases eq_or_ne m 0 with rfl | hm
  · have h0 (y : Fin 0 → ℝ → Vec d) (ν : ℝ → Prob d) :
        caseOneDiam y ν t = supportPairDiam (ν t).toMeasure (ν t).toMeasure := by
      rw [caseOneDiam_def, finDiam_def, agentSupportDiam_def]
      simp [max_eq_left (supportPairDiam_nonneg _ _)]
    rw [h0, h0]; linarith [abs_supportPairDiam_sub_le hν₁ hν₂ hν₁ hν₂,
      leaderLInftyDist_nonneg (fun i ↦ y₁ i t) (fun i ↦ y₂ i t)]
  · have : NeZero m := ⟨hm⟩
    have hb (u : Fin m → Vec d) : IsBoundedSupport (empiricalMeasureOfFintype u).toMeasure :=
      (isUniformCompactSupport_empiricalMeasureOfFintype (a := 0) (b := 0)
        (x := fun i _ ↦ u i) fun _ ↦ continuousOn_const).isBoundedSupport ⟨le_rfl, le_rfl⟩
    rw [← caseTwoDiam_empiricalLeader_eq_caseOneDiam y₁ ν₁ t,
      ← caseTwoDiam_empiricalLeader_eq_caseOneDiam y₂ ν₂ t]
    exact (abs_caseTwoDiam_sub_le (hb _) (hb _) hν₁ hν₂).trans
      (by linarith [wDist_top_emp_le (fun i ↦ y₁ i t) (fun i ↦ y₂ i t)])

/-- Quantitative uniform `W_∞`-Lipschitz bound for `caseTwoInitDiam` on `Icc (-τ) 0`. -/
theorem abs_caseTwoInitDiam_sub_le {d : ℕ} {τ : ℝ}
    {f₁ f₂ g₁ g₂ : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (hf₁ : IsUniformCompactSupport f₁ (Icc (-τ) 0)) (hf₂ : IsUniformCompactSupport f₂ (Icc (-τ) 0))
    (hg₁ : IsUniformCompactSupport g₁ (Icc (-τ) 0))
    (hg₂ : IsUniformCompactSupport g₂ (Icc (-τ) 0)) :
    |caseTwoInitDiam τ f₁ g₁ - caseTwoInitDiam τ f₂ g₂| ≤
      2 * (sSup ((fun s ↦ (TauCeti.wassersteinEDist ∞ (f₁ s).toMeasure (f₂ s).toMeasure).toReal) ''
            Icc (-τ) 0) +
          sSup ((fun s ↦ (TauCeti.wassersteinEDist ∞ (g₁ s).toMeasure (g₂ s).toMeasure).toReal) ''
            Icc (-τ) 0)) := by
  have hSf : 0 ≤ sSup ((fun s ↦ wDist ∞ (f₁ s) (f₂ s)) '' Icc (-τ) 0) :=
    Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ ENNReal.toReal_nonneg
  have hSg : 0 ≤ sSup ((fun s ↦ wDist ∞ (g₁ s) (g₂ s)) '' Icc (-τ) 0) :=
    Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ ENNReal.toReal_nonneg
  have h1 := abs_supportWindowPairDiam_sub_le hg₁ hg₂ hg₁ hg₂
  have h2 := abs_supportWindowPairDiam_sub_le hf₁ hf₂ hf₁ hf₂
  have h3 := abs_supportWindowPairDiam_sub_le hf₁ hf₂ hg₁ hg₂
  rw [caseTwoInitDiam_def, caseTwoInitDiam_def]; dsimp only [wDist] at hSf hSg h1 h2 h3
  exact abs_max₃_sub_le (h1.trans (by linarith)) (h2.trans (by linarith)) (h3.trans (by linarith))

/-- Quantitative uniform `(W_∞, ℓ^∞)`-Lipschitz bound for `caseOneInitDiam` on `Icc (-τ) 0`. -/
theorem abs_caseOneInitDiam_sub_le {d m : ℕ} {τ : ℝ}
    {y₀₁ y₀₂ : Fin m → ℝ → EuclideanSpace ℝ (Fin d)}
    {g₁ g₂ : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (hy₀₁ : ∀ i, ContinuousOn (y₀₁ i) (Icc (-τ) 0)) (hy₀₂ : ∀ i, ContinuousOn (y₀₂ i) (Icc (-τ) 0))
    (hg₁ : IsUniformCompactSupport g₁ (Icc (-τ) 0))
    (hg₂ : IsUniformCompactSupport g₂ (Icc (-τ) 0)) :
    |caseOneInitDiam τ y₀₁ g₁ - caseOneInitDiam τ y₀₂ g₂| ≤
      2 * (sSup ((fun s ↦ (TauCeti.wassersteinEDist ∞ (g₁ s).toMeasure (g₂ s).toMeasure).toReal) ''
            Icc (-τ) 0) +
          sSup ((fun s ↦ leaderLInftyDist (fun i ↦ y₀₁ i s) (fun i ↦ y₀₂ i s)) '' Icc (-τ) 0)) := by
  let W : Set ℝ := Icc (-τ) 0
  rcases eq_or_ne m 0 with rfl | hm
  · have h0 (y : Fin 0 → ℝ → Vec d) (g : ℝ → Prob d) : caseOneInitDiam τ y g =
        supportWindowPairDiam (fun s ↦ (g s).toMeasure) (fun s ↦ (g s).toMeasure) W W := by
      rw [caseOneInitDiam_def, pairWindowDist_def, agentWindowSupportDiam_def]
      simp [W, max_eq_left (supportWindowPairDiam_nonneg _ _ _ _)]
    have hSy : 0 ≤ sSup ((fun s ↦ leaderLInftyDist (fun i ↦ y₀₁ i s) (fun i ↦ y₀₂ i s)) '' W) :=
      Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ leaderLInftyDist_nonneg _ _
    have h1 := abs_supportWindowPairDiam_sub_le hg₁ hg₂ hg₁ hg₂
    rw [h0, h0]; dsimp only [wDist] at h1; linarith
  · have : NeZero m := ⟨hm⟩
    rw [← caseTwoInitDiam_empiricalLeader_eq_caseOneInitDiam τ y₀₁ g₁,
      ← caseTwoInitDiam_empiricalLeader_eq_caseOneInitDiam τ y₀₂ g₂]
    have h2 := abs_caseTwoInitDiam_sub_le (isUniformCompactSupport_empiricalMeasureOfFintype hy₀₁)
      (isUniformCompactSupport_empiricalMeasureOfFintype hy₀₂) hg₁ hg₂
    have hle : sSup ((fun s ↦ wDist ∞ (empiricalMeasureOfFintype fun i ↦ y₀₁ i s)
          (empiricalMeasureOfFintype fun i ↦ y₀₂ i s)) '' W) ≤
        sSup ((fun s ↦ leaderLInftyDist (fun i ↦ y₀₁ i s) (fun i ↦ y₀₂ i s)) '' W) := by
      rcases W.eq_empty_or_nonempty with hWe | hWne
      · simp [hWe]
      · exact csSup_le (hWne.image _) fun _ ⟨s, hs, hr⟩ ↦ hr ▸ (wDist_top_emp_le _ _).trans
          (le_csSup (bddAbove_leaderLInftyDist_image hy₀₁ hy₀₂) ⟨s, hs, rfl⟩)
    dsimp only [wDist] at hle; linarith

end DiameterLipschitz

/-! ### 2. Hybrid-to-Macroscopic Empirical Leader Bridge -/

section EmpiricalLeaderBridge

private lemma integral_emp_kernel {d m : ℕ} [NeZero m] {w : Vec d → Vec d → ℝ}
    (hw : Continuous (uncurry w)) (u : Fin m → Vec d) (z : Vec d) :
    ∫ a, w z a • (a - z) ∂(empiricalMeasureOfFintype u).toMeasure =
      ((m : ℝ)⁻¹) • ∑ i : Fin m, w z (u i) • (u i - z) := by
  have hsm : StronglyMeasurable fun a : Vec d ↦ w z a • (a - z) :=
    ((hw.comp (continuous_const.prodMk continuous_id)).smul
      (continuous_id.sub continuous_const)).stronglyMeasurable
  rw [TauCeti.Probability.integral_empiricalMeasureOfFintype hsm, Fintype.card_fin]

private lemma isMeasureContinuitySol_empirical_leader {d m : ℕ} [NeZero m]
    {ψ : Vec d → Vec d → ℝ} {τ₁ T : ℝ} {y₀ y : Fin m → ℝ → Vec d}
    (hψ : IsWeightKernel ψ) (hτ₁ : 0 ≤ τ₁) (hT : 0 < T) (hy : IsLeaderSolOn ψ τ₁ y₀ T y) :
    let μ_emp := fun t ↦ empiricalMeasureOfFintype fun i : Fin m ↦ y i t
    IsMeasureContinuitySol μ_emp (caseTwoLeaderVel ψ τ₁ fun s ↦ (μ_emp s).toMeasure) T := by
  intro μ_emp; obtain ⟨hy_c, hy_d, hy_eq⟩ := (isLeaderSolOn_iff ..).1 hy
  have hy₀_c (i : Fin m) : ContinuousOn (y₀ i) (Icc (-τ₁) 0) :=
    ((hy_c i).mono (Icc_subset_Ico_right hT)).congr fun s hs ↦ (hy_eq i s hs).symm
  let R : ℝ := leaderInitRadius τ₁ y₀; have hR : 0 ≤ R := leaderInitRadius_nonneg τ₁ y₀
  have hy_bd := norm_le_leaderInitRadius_of_isLeaderSolOn hψ hτ₁ hy₀_c hy
  let v := caseTwoLeaderVel ψ τ₁ fun s ↦ (μ_emp s).toMeasure
  have hv_eq (t : ℝ) (z : Vec d) :
      v t z = ((m : ℝ)⁻¹) • ∑ i : Fin m, ψ z (y i (t - τ₁)) • (y i (t - τ₁) - z) := by
    dsimp only [v]; rw [caseTwoLeaderVel_def, integral_emp_kernel hψ.continuous]
  have hv_cont : ContinuousOn (uncurry v) (Ico 0 T ×ˢ univ) :=
    (continuousOn_avg_kernel hψ.continuous fun i ↦ (hy_c i).comp
      (continuous_fst.sub continuous_const).continuousOn
      fun _ hq ↦ ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩).congr fun q _ ↦ hv_eq q.1 q.2
  let Mv : ℝ := kernelInfNorm ψ * (R + R)
  have hMv : 0 ≤ Mv := mul_nonneg (kernelInfNorm_nonneg ψ) (add_nonneg hR hR)
  have hv_bdd (t : ℝ) (ht : t ∈ Ico 0 T) (z : Vec d) (hz : z ∈ closedBall (0 : Vec d) R) :
      ‖v t z‖ ≤ Mv := by
    rw [mem_closedBall_zero_iff] at hz; rw [hv_eq]
    exact norm_avg_le_of_forall hMv fun i ↦
      norm_kernelInteraction_le hψ hz (hy_bd i (t - τ₁) ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  let _ : MeasurableSpace (Fin m) := ⊤; have : MeasurableSingletonClass (Fin m) := ⟨fun _ ↦ trivial⟩
  refine isMeasureContinuitySol_of_map_curves (ProbabilityTheory.uniformOn (Set.univ : Set (Fin m)))
    hT (continuousOn_empiricalMeasureOfFintype fun i ↦
      (hy_c i).mono fun t ht ↦ ⟨(neg_nonpos.2 hτ₁).trans ht.1, ht.2⟩) hv_cont fun b hb ↦ ?_
  let γ (i : Fin m) (t : ℝ) := y i (projIcc 0 b hb.1.le t)
  have hγ_c (i : Fin m) : Continuous (γ i) := (hy_c i).comp_continuous
    (continuous_subtype_val.comp continuous_projIcc) fun t ↦
      ⟨(neg_nonpos.2 hτ₁).trans (projIcc 0 b hb.1.le t).2.1,
        (projIcc 0 b hb.1.le t).2.2.trans_lt hb.2⟩
  have hγ_dw (i : Fin m) (t : ℝ) (ht : t ∈ Icc 0 b) :
      HasDerivWithinAt (γ i) (v t (y i t)) (Icc 0 b) t := by
    have hd := (hy_d i t ⟨ht.1, ht.2.trans_lt hb.2⟩).mono fun _ (hs : _ ∈ Icc 0 b) ↦ hs.1
    rw [← caseTwoLeaderVel_empiricalMeasureOfFintype_eq_particleLeaderRHS hψ.continuous τ₁ y i t]
      at hd
    exact hd.congr (fun s hs ↦ by dsimp only [γ]; rw [projIcc_of_mem hb.1.le hs])
      (by dsimp only [γ]; rw [projIcc_of_mem hb.1.le ht])
  have hγ_d (i : Fin m) (t : ℝ) (ht : t ∈ Ioo 0 b) : HasDerivAt (γ i) (v t (γ i t)) t := by
    simpa only [γ, congrArg Subtype.val (projIcc_of_mem hb.1.le ⟨ht.1.le, ht.2.le⟩)] using
      (hγ_dw i t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  refine ⟨γ, Mv, measurable_from_prod_countable_right fun i ↦ (hγ_c i).measurable,
    .of_forall fun i ↦ ?_, .of_forall hγ_d, fun t ht ↦ by
      rw [← TauCeti.Probability.empiricalMeasureOfFintype_eq_map_uniformOn]
      exact congrArg (fun f : Fin m → Vec d ↦ (empiricalMeasureOfFintype f).toMeasure)
        (funext fun i ↦ by dsimp only [γ]; rw [projIcc_of_mem hb.1.le ⟨ht.1.le, ht.2.le⟩]),
    .of_forall fun i t ht ↦ by
      dsimp only [γ]; rw [projIcc_of_mem hb.1.le ⟨ht.1.le, ht.2.le⟩]
      exact hv_bdd t ⟨ht.1.le, ht.2.trans hb.2⟩ _
        (mem_closedBall_zero_iff.2 (hy_bd i t ⟨(neg_nonpos.2 hτ₁).trans ht.1.le, ht.2.trans hb.2⟩))⟩
  refine (LipschitzOnWith.absolutelyContinuousOnInterval (K := ⟨Mv, hMv⟩) ?_)
  rw [uIcc_of_le hb.1.le]
  exact (convex_Icc 0 b).lipschitzOnWith_of_nnNorm_hasDerivWithin_le (hγ_dw i) fun t ht ↦
    hv_bdd t ⟨ht.1, ht.2.trans_lt hb.2⟩ _
      (mem_closedBall_zero_iff.2 (hy_bd i t ⟨(neg_nonpos.2 hτ₁).trans ht.1, ht.2.trans_lt hb.2⟩))

/-- Pairing the leader empirical measure curve of a hybrid solution `(y, ν)` with `ν` produces a
macroscopic solution with uniform compact leader support and identical opinion diameters. -/
theorem isCaseTwoSol_of_isCaseOneSol_empiricalLeader {d m : ℕ} [NeZero m]
    {ψ φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {τ₁ τ₂ T : ℝ}
    {y₀ y : Fin m → ℝ → EuclideanSpace ℝ (Fin d)}
    {g ν : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (hψ : IsWeightKernel ψ) (hρ : IsWeightKernel ρ) (hτ₁ : 0 ≤ τ₁) (hT : 0 < T)
    (hsol : IsCaseOneSol ψ φ ρ τ₁ τ₂ y₀ g T y ν) :
    let f_emp := fun s ↦ empiricalMeasureOfFintype fun i : Fin m ↦ y₀ i s
    let μ_emp := fun t ↦ empiricalMeasureOfFintype fun i : Fin m ↦ y i t
    IsCaseTwoSol ψ φ ρ τ₁ τ₂ f_emp g T μ_emp ν ∧ IsUniformCompactSupport μ_emp (Ico (-τ₁) T) ∧
    (∀ t : ℝ, caseTwoDiam μ_emp ν t = caseOneDiam y ν t) ∧
    caseTwoInitDiam (max τ₁ τ₂) f_emp g = caseOneInitDiam (max τ₁ τ₂) y₀ g := by
  dsimp only; obtain ⟨hy, hν_sol, hν_eq⟩ := (isCaseOneSol_iff ..).1 hsol
  have hy₀_c (i : Fin m) : ContinuousOn (y₀ i) (Icc (-τ₁) 0) :=
    ((hy.1 i).mono (Icc_subset_Ico_right hT)).congr fun s hs ↦ (hy.2.2 i s hs).symm
  have hy_bd := norm_le_leaderInitRadius_of_isLeaderSolOn hψ hτ₁ hy₀_c hy
  refine ⟨(isCaseTwoSol_iff ..).2 ⟨isMeasureContinuitySol_empirical_leader hψ hτ₁ hT hy,
      isMeasureContinuitySol_congr_vel hν_sol fun t _ x ↦ by
        rw [caseOneVel_def, caseTwoFollowerVel_def, integral_emp_kernel hρ.continuous],
      fun t ht ↦ congrArg empiricalMeasureOfFintype (funext fun i ↦ hy.2.2 i t ht), hν_eq⟩,
    ⟨leaderInitRadius τ₁ y₀, leaderInitRadius_nonneg τ₁ y₀, fun t ht ↦
      empiricalMeasureOfFintype_compl_closedBall_eq_zero fun i ↦ hy_bd i t ht⟩,
    caseTwoDiam_empiricalLeader_eq_caseOneDiam y ν,
    caseTwoInitDiam_empiricalLeader_eq_caseOneInitDiam (max τ₁ τ₂) y₀ g⟩

end EmpiricalLeaderBridge

/-! ### 3. Quantitative Mean-Field Limit Bounds and `W_∞` Sequence Convergence -/

section MeanFieldLimits

private lemma compl_closedBall_mono {d : ℕ} {μ : Measure (Vec d)} {r R : ℝ} (h : r ≤ R)
    (h0 : μ (closedBall 0 r)ᶜ = 0) : μ (closedBall 0 R)ᶜ = 0 :=
  measure_mono_null (compl_subset_compl.2 (closedBall_subset_closedBall h)) h0

private lemma csSup_image_Icc_mono {f : ℝ → ℝ} {τ₀ τ : ℝ} (h0 : 0 ≤ τ₀) (hle : τ₀ ≤ τ)
    (hb : BddAbove (f '' Icc (-τ) 0)) : sSup (f '' Icc (-τ₀) 0) ≤ sSup (f '' Icc (-τ) 0) :=
  csSup_le_csSup hb ((nonempty_Icc.2 (neg_nonpos.2 h0)).image f)
    (image_mono (Icc_subset_Icc_left (neg_le_neg hle)))

private lemma caseOneSol_compl_closedBall_of_init_bound {d m : ℕ}
    {ψ φ ρ : Vec d → Vec d → ℝ} {Lψ Lφ Lρ : ℝ≥0}
    (hψ : IsLipWeightKernel ψ Lψ) (hφ : IsLipWeightKernel φ Lφ) (hρ : IsLipWeightKernel ρ Lρ)
    {τ₁ τ₂ T R : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂) (hT : 0 < T) (hR : 0 ≤ R)
    {y₀ y : Fin m → ℝ → Vec d} {g ν : ℝ → Prob d} (hg : ContinuousOn g (Icc (-τ₂) 0))
    (hsol : IsCaseOneSol ψ φ ρ τ₁ τ₂ y₀ g T y ν) (hν_supp : IsUniformCompactSupport ν (Ico (-τ₂) T))
    (hy₀_b : ∀ i, ∀ s ∈ Icc (-τ₁) 0, ‖y₀ i s‖ ≤ R)
    (hg_b : ∀ s ∈ Icc (-τ₂) 0, (g s).toMeasure (closedBall 0 R)ᶜ = 0) :
    (∀ i, ∀ t ∈ Ico (-τ₁) T, ‖y i t‖ ≤ R) ∧
    (∀ t ∈ Ico (-τ₂) T, (ν t).toMeasure (closedBall 0 R)ᶜ = 0) := by
  have hy₀_c : ∀ i, ContinuousOn (y₀ i) (Icc (-τ₁) 0) := fun i ↦
    ((hsol.1.1 i).mono (Icc_subset_Ico_right hT)).congr fun s hs ↦ (hsol.1.2.2 i s hs).symm
  have hRy : leaderInitRadius τ₁ y₀ ≤ R := by
    rw [leaderInitRadius_def, finWindowRadius_def]
    exact Real.sSup_le (fun _ ⟨i, s, hs, hr⟩ ↦ hr ▸ hy₀_b i s hs) hR
  have hRg : supportWindowRadius (fun s ↦ (g s).toMeasure) (Icc (-τ₂) 0) ≤ R := by
    rw [supportWindowRadius_def]
    exact Real.sSup_le (fun _ ⟨s, hs, z, hz, hr⟩ ↦ hr ▸ mem_closedBall_zero_iff.1
      (Measure.support_subset_of_isClosed isClosed_closedBall (hg_b s hs) hz)) hR
  obtain ⟨_, ν_ex, _, hν_ex_ball, hall⟩ :=
    exists_global_caseOneSol hψ hφ hρ hτ₁ hτ₂ hy₀_c ⟨hg, R, hR, hg_b⟩
  obtain ⟨hsol_ex, _, _, hsupp_ex, _, _⟩ := hall T hT
  have hν_eq := (eqOn_of_isCaseOneSol hψ hφ hρ hτ₁ hτ₂ hg hsol hsol_ex hν_supp hsupp_ex).2
  refine ⟨fun i t ht ↦ (norm_le_leaderInitRadius_of_isLeaderSolOn hψ.isWeightKernel hτ₁ hy₀_c
    hsol.1 i t ht).trans hRy, fun t ht ↦ ?_⟩
  rcases lt_or_ge t 0 with hlt | hge
  · rw [hsol.2.2 t ⟨ht.1, hlt.le⟩]; exact hg_b t ⟨ht.1, hlt.le⟩
  · rw [hν_eq ht]; exact compl_closedBall_mono (max_le hRg hRy) (hν_ex_ball t hge)

private lemma compl_closedBall_of_sSup_wDist_lt_one {d : ℕ} {W : Set ℝ} {R₀ R : ℝ}
    (hR : R₀ + 1 ≤ R) {α β : ℝ → Prob d} (hα : IsUniformCompactSupport α W)
    (hβR : ∀ s ∈ W, (β s).toMeasure (closedBall 0 R₀)ᶜ = 0)
    (hlt : sSup ((fun s ↦ wDist ∞ (α s) (β s)) '' W) < 1) {s : ℝ} (hs : s ∈ W) :
    (α s).toMeasure (closedBall 0 R)ᶜ = 0 := by
  have ⟨_, _, hαR⟩ := hα
  have hβs := isBoundedSupport_of_compl_closedBall_eq_zero (hβR s hs)
  have hWed : TauCeti.wassersteinEDist ∞ (α s).toMeasure (β s).toMeasure ≤ ENNReal.ofReal 1 := by
    rw [← ENNReal.ofReal_toReal ((hα.isBoundedSupport hs).wassersteinEDist_top_lt_top hβs).ne]
    exact ENNReal.ofReal_le_ofReal
      ((le_csSup (bddAbove_wDist_image hαR hβR ∞) ⟨s, hs, rfl⟩).trans hlt.le)
  exact compl_closedBall_mono hR
    (compl_closedBall_eq_zero_of_wassersteinEDist_top_le zero_le_one hWed (hβR s hs))

private lemma norm_le_of_sSup_emp_wDist_lt_one {d K : ℕ} [NeZero K] {a b R₀ R : ℝ}
    (hR : R₀ + 1 ≤ R) {u : Fin K → ℝ → Vec d} (hu : ∀ j, ContinuousOn (u j) (Icc a b))
    {β : ℝ → Prob d} (hβR : ∀ s ∈ Icc a b, (β s).toMeasure (closedBall 0 R₀)ᶜ = 0)
    (hlt : sSup ((fun s ↦ wDist ∞ (empiricalMeasureOfFintype fun j ↦ u j s) (β s)) ''
      Icc a b) < 1) (j : Fin K) {s : ℝ} (hs : s ∈ Icc a b) : ‖u j s‖ ≤ R :=
  mem_closedBall_zero_iff.1 (Measure.support_subset_of_isClosed isClosed_closedBall
    (compl_closedBall_of_sSup_wDist_lt_one hR
      (isUniformCompactSupport_empiricalMeasureOfFintype hu) hβR hlt hs)
    (by rw [support_empiricalMeasureOfFintype_eq_range]; exact ⟨j, rfl⟩))

private lemma tendsto_of_abs_sub_le_two_mul {d_seq e₁ e₂ : ℕ → ℝ} {d_lim : ℝ}
    (he₁ : Tendsto e₁ atTop (𝓝 0)) (he₂ : Tendsto e₂ atTop (𝓝 0))
    (hbd : ∀ k, |d_seq k - d_lim| ≤ 2 * (e₁ k + e₂ k)) : Tendsto d_seq atTop (𝓝 d_lim) :=
  tendsto_iff_norm_sub_tendsto_zero.2 <| tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds (by simpa only [add_zero, mul_zero] using (he₁.add he₂).const_mul 2)
    (fun _ ↦ norm_nonneg _) fun k ↦ by rw [Real.norm_eq_abs]; exact hbd k

private lemma tendsto_pair_and_diam_of_eventually_le {S : Set ℝ}
    {a b dm : ℝ → ℕ → ℝ} {dlim : ℝ → ℝ} {err : ℕ → ℝ} (herr : Tendsto err atTop (𝓝 0))
    (ha : ∀ t ∈ S, ∀ k, 0 ≤ a t k) (hb : ∀ t ∈ S, ∀ k, 0 ≤ b t k)
    (hbd : ∀ᶠ k in atTop, ∀ t ∈ S, a t k + b t k ≤ err k ∧ |dm t k - dlim t| ≤ 2 * err k) :
    (∀ t ∈ S, Tendsto (a t) atTop (𝓝 0)) ∧ (∀ t ∈ S, Tendsto (b t) atTop (𝓝 0)) ∧
    (∀ t ∈ S, Tendsto (dm t) atTop (𝓝 (dlim t))) :=
  ⟨fun t ht ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds herr
      (Eventually.of_forall (ha t ht)) (hbd.mono fun k hk ↦ by linarith [(hk t ht).1, hb t ht k]),
   fun t ht ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds herr
      (Eventually.of_forall (hb t ht)) (hbd.mono fun k hk ↦ by linarith [(hk t ht).1, ha t ht k]),
   fun t ht ↦ tendsto_iff_norm_sub_tendsto_zero.2 <| tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds (by simpa only [mul_zero] using herr.const_mul 2)
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (hbd.mono fun k hk ↦ by rw [Real.norm_eq_abs]; exact (hk t ht).2)⟩

/-- Quantitative `N`-independent `W_p` (`1 ≤ p < ∞`), `W_∞`, and diameter stability between the
empirical measure of a coupled particle solution `(yN, xN)` bounded initially in `closedBall 0 R`
and a hybrid mean-field solution `(y, ν)` on `[0, T)`. -/
theorem caseOne_empirical_meanField_limit {d m N : ℕ} [NeZero m] [NeZero N]
    {ψ φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Lψ Lφ Lρ : ℝ≥0}
    (hψ : IsLipWeightKernel ψ Lψ) (hφ : IsLipWeightKernel φ Lφ) (hρ : IsLipWeightKernel ρ Lρ)
    {τ₁ τ₂ T R : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂) (hT : 0 < T) (hR : 0 ≤ R)
    {y₀ y y₀N yN : Fin m → ℝ → EuclideanSpace ℝ (Fin d)}
    {x₀N xN : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    {g ν : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (hy₀ : ∀ i, ContinuousOn (y₀ i) (Icc (-max τ₁ τ₂) 0))
    (hg : IsNarrowBoundedContOn g (Icc (-max τ₁ τ₂) 0))
    (hsol : IsCaseOneSol ψ φ ρ τ₁ τ₂ y₀ g T y ν) (hν_supp : IsUniformCompactSupport ν (Ico (-τ₂) T))
    (hsolN : IsParticleSol ψ φ ρ τ₁ τ₂ y₀N x₀N yN xN)
    (hy₀N_ball : ∀ i, ∀ s ∈ Icc (-max τ₁ τ₂) 0, ‖y₀N i s‖ ≤ R)
    (hx₀N_ball : ∀ j, ∀ s ∈ Icc (-max τ₁ τ₂) 0, ‖x₀N j s‖ ≤ R) :
    let R_tot : ℝ := max R (max
      (supportWindowRadius (fun s ↦ (ν s).toMeasure) (Ico (-τ₂) T)) (leaderInitRadius τ₁ y₀))
    let C : ℝ := caseOneStabilityConst (kernelBound ψ φ ρ) Lψ Lφ Lρ R_tot T
    let gN := fun s ↦ empiricalMeasureOfFintype fun j : Fin N ↦ x₀N j s
    let νN := fun t ↦ empiricalMeasureOfFintype fun j : Fin N ↦ xN j t
    (∀ (p : ℝ), 1 ≤ p → ∀ t ∈ Ico 0 T,
      (TauCeti.wassersteinEDist (ENNReal.ofReal p) (νN t).toMeasure (ν t).toMeasure).toReal +
        leaderLpDist p (fun i ↦ yN i t) (fun i ↦ y i t) ≤
        C * sSup ((fun s ↦ (TauCeti.wassersteinEDist (ENNReal.ofReal p)
            (gN s).toMeasure (g s).toMeasure).toReal) '' Icc (-max τ₁ τ₂) 0) +
        C * sSup ((fun s ↦ leaderLpDist p (fun i ↦ y₀N i s) (fun i ↦ y₀ i s)) ''
            Icc (-max τ₁ τ₂) 0)) ∧
    (∀ t ∈ Ico 0 T,
      (TauCeti.wassersteinEDist ∞ (νN t).toMeasure (ν t).toMeasure).toReal +
        leaderLInftyDist (fun i ↦ yN i t) (fun i ↦ y i t) ≤
        C * sSup ((fun s ↦ (TauCeti.wassersteinEDist ∞ (gN s).toMeasure (g s).toMeasure).toReal) ''
            Icc (-max τ₁ τ₂) 0) +
        C * sSup ((fun s ↦ leaderLInftyDist (fun i ↦ y₀N i s) (fun i ↦ y₀ i s)) ''
            Icc (-max τ₁ τ₂) 0)) ∧
    (∀ t ∈ Ico 0 T, |particleDiam yN xN t - caseOneDiam y ν t| ≤
      2 * (C * sSup ((fun s ↦ (TauCeti.wassersteinEDist ∞
              (gN s).toMeasure (g s).toMeasure).toReal) '' Icc (-max τ₁ τ₂) 0) +
          C * sSup ((fun s ↦ leaderLInftyDist (fun i ↦ y₀N i s) (fun i ↦ y₀ i s)) ''
              Icc (-max τ₁ τ₂) 0))) := by
  dsimp only; let τ : ℝ := max τ₁ τ₂
  let R_tot : ℝ := max R (max (supportWindowRadius (fun s ↦ (ν s).toMeasure) (Ico (-τ₂) T))
    (leaderInitRadius τ₁ y₀))
  let C : ℝ := caseOneStabilityConst (kernelBound ψ φ ρ) Lψ Lφ Lρ R_tot T
  have hC_nn : 0 ≤ C := (caseOneStabilityConst_pos ..).le
  have hsub₁ : Icc (-τ₁) 0 ⊆ Icc (-τ) 0 := Icc_subset_Icc_left (neg_le_neg (le_max_left _ _))
  have hsub₂ : Icc (-τ₂) 0 ⊆ Icc (-τ) 0 := Icc_subset_Icc_left (neg_le_neg (le_max_right _ _))
  have hinitN : particleInitRadius τ y₀N x₀N ≤ R := by
    rw [particleInitRadius_def, finWindowRadius_def, finWindowRadius_def]
    exact max_le (Real.sSup_le (fun _ ⟨j, s, hs, hr⟩ ↦ hr ▸ hx₀N_ball j s hs) hR)
      (Real.sSup_le (fun _ ⟨i, s, hs, hr⟩ ↦ hr ▸ hy₀N_ball i s hs) hR)
  have hballN := norm_le_particleInitRadius_of_isParticleSol hψ.isWeightKernel hφ.isWeightKernel
    hρ.isWeightKernel hτ₁ hτ₂ hsolN
  have hx₀N_c : ∀ j, ContinuousOn (x₀N j) (Icc (-τ) 0) := fun j ↦
    ((hsolN.2.1 j).mono Icc_subset_Ici_self).congr fun s hs ↦ (hsolN.2.2.2.2.2 j s hs).symm
  have hy₀N_c : ∀ i, ContinuousOn (y₀N i) (Icc (-τ) 0) := fun i ↦
    ((hsolN.1 i).mono Icc_subset_Ici_self).congr fun s hs ↦ (hsolN.2.2.2.2.1 i s hs).symm
  have hνN_ball (t : ℝ) (ht : t ∈ Ico (-τ₂) T) :
      (empiricalMeasureOfFintype fun j : Fin N ↦ xN j t).toMeasure (closedBall 0 R_tot)ᶜ = 0 :=
    empiricalMeasureOfFintype_compl_closedBall_eq_zero fun j ↦
      ((hballN t ((neg_le_neg (le_max_right τ₁ τ₂)).trans ht.1)).2 j).trans
        (hinitN.trans (le_max_left _ _))
  obtain ⟨hfin, htop⟩ := caseOne_wasserstein_stability_of_radius hψ hφ hρ hτ₁ hτ₂ hT
    (hR.trans (le_max_left _ _))
    (continuousOn_empiricalMeasureOfFintype fun j ↦ (hx₀N_c j).mono hsub₂) (hg.1.mono hsub₂)
    (isCaseOneSol_empiricalMeasureOfFintype hψ.isWeightKernel hφ.isWeightKernel
      hρ.isWeightKernel hτ₁ hτ₂ hT hsolN).1 hsol hνN_ball
    (fun t ht ↦ compl_closedBall_mono ((le_max_left _ _).trans (le_max_right _ _))
      (compl_closedBall_supportWindowRadius hν_supp ht))
    (fun i t ht ↦ ((hballN t ((neg_le_neg (le_max_left τ₁ τ₂)).trans ht.1)).1 i).trans
      (hinitN.trans (le_max_left _ _)))
    (fun i t ht ↦ (norm_le_leaderInitRadius_of_isLeaderSolOn hψ.isWeightKernel hτ₁
      (fun k ↦ (hy₀ k).mono hsub₁) hsol.1 i t ht).trans
      ((le_max_right _ _).trans (le_max_right _ _)))
  have ⟨_, _, hgR⟩ := hg.2
  have hgN_R (s : ℝ) (hs : s ∈ Icc (-τ) 0) :
      (empiricalMeasureOfFintype fun j : Fin N ↦ x₀N j s).toMeasure (closedBall 0 R)ᶜ = 0 :=
    empiricalMeasureOfFintype_compl_closedBall_eq_zero fun j ↦ hx₀N_ball j s hs
  have hy_bdd := bddAbove_leaderLInftyDist_image hy₀N_c hy₀
  have htop_win (t : ℝ) (ht : t ∈ Ico 0 T) := (htop t ht).trans (add_le_add
    (mul_le_mul_of_nonneg_left (csSup_image_Icc_mono hτ₂ (le_max_right _ _)
      (bddAbove_wDist_image hgN_R hgR ∞)) hC_nn)
    (mul_le_mul_of_nonneg_left (csSup_image_Icc_mono hτ₁ (le_max_left _ _) hy_bdd) hC_nn))
  refine ⟨fun p hp1 t ht ↦ (hfin p hp1 t ht).trans (add_le_add
      (mul_le_mul_of_nonneg_left (csSup_image_Icc_mono hτ₂ (le_max_right _ _)
        (bddAbove_wDist_image hgN_R hgR _)) hC_nn)
      (mul_le_mul_of_nonneg_left (csSup_image_Icc_mono hτ₁ (le_max_left _ _) ?_) hC_nn)),
    htop_win, fun t ht ↦ ?_⟩
  · obtain ⟨B, hB⟩ := hy_bdd
    exact ⟨B, fun _ ⟨s, hs, hr⟩ ↦ hr ▸ (leaderLpDist_le_leaderLInftyDist
      (zero_lt_one.trans_le hp1) _ _).trans (hB ⟨s, hs, rfl⟩)⟩
  · rw [← caseOneDiam_empiricalMeasureOfFintype_eq_particleDiam]
    exact (abs_caseOneDiam_sub_le ⟨R_tot, hR.trans (le_max_left _ _),
        hνN_ball t ⟨(neg_nonpos.2 hτ₂).trans ht.1, ht.2⟩⟩
      (hν_supp.isBoundedSupport ⟨(neg_nonpos.2 hτ₂).trans ht.1, ht.2⟩)).trans
      (mul_le_mul_of_nonneg_left (htop_win t ht) zero_le_two)

/-- Sequence `(W_∞, ℓ^∞)` and opinion-diameter convergence for the hybrid mean-field limit along a
sequence of coupled particle solutions whose initial errors on `Icc (-max τ₁ τ₂) 0` tend to `0`. -/
theorem tendsto_caseOne_empirical_WInfty {d m : ℕ} [NeZero m] {N : ℕ → ℕ} [∀ k, NeZero (N k)]
    {ψ φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Lψ Lφ Lρ : ℝ≥0}
    (hψ : IsLipWeightKernel ψ Lψ) (hφ : IsLipWeightKernel φ Lφ) (hρ : IsLipWeightKernel ρ Lρ)
    {τ₁ τ₂ T : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂) (hT : 0 < T)
    {y₀ y : Fin m → ℝ → EuclideanSpace ℝ (Fin d)}
    {y₀_seq y_seq : ℕ → Fin m → ℝ → EuclideanSpace ℝ (Fin d)}
    {x₀_seq x_seq : (k : ℕ) → Fin (N k) → ℝ → EuclideanSpace ℝ (Fin d)}
    {g ν : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (hy₀ : ∀ i, ContinuousOn (y₀ i) (Icc (-max τ₁ τ₂) 0))
    (hg : IsNarrowBoundedContOn g (Icc (-max τ₁ τ₂) 0))
    (hsol : IsCaseOneSol ψ φ ρ τ₁ τ₂ y₀ g T y ν) (hν_supp : IsUniformCompactSupport ν (Ico (-τ₂) T))
    (hsol_seq : ∀ k, IsParticleSol ψ φ ρ τ₁ τ₂ (y₀_seq k) (x₀_seq k) (y_seq k) (x_seq k))
    (hW_init : Tendsto (fun k ↦ sSup ((fun s ↦ (TauCeti.wassersteinEDist ∞
        (empiricalMeasureOfFintype fun j : Fin (N k) ↦ x₀_seq k j s).toMeasure
        (g s).toMeasure).toReal) '' Icc (-max τ₁ τ₂) 0)) atTop (𝓝 0))
    (hy_init : Tendsto (fun k ↦ sSup ((fun s ↦ leaderLInftyDist
        (fun i ↦ y₀_seq k i s) (fun i ↦ y₀ i s)) '' Icc (-max τ₁ τ₂) 0)) atTop (𝓝 0)) :
    (∀ t ∈ Ico 0 T, Tendsto (fun k ↦ (TauCeti.wassersteinEDist ∞
        (empiricalMeasureOfFintype fun j : Fin (N k) ↦ x_seq k j t).toMeasure
        (ν t).toMeasure).toReal) atTop (𝓝 0)) ∧
    (∀ t ∈ Ico 0 T, Tendsto (fun k ↦ leaderLInftyDist (fun i ↦ y_seq k i t) (fun i ↦ y i t))
        atTop (𝓝 0)) ∧
    (∀ t ∈ Ico 0 T, Tendsto (fun k ↦ particleDiam (y_seq k) (x_seq k) t)
        atTop (𝓝 (caseOneDiam y ν t))) ∧
    Tendsto (fun k ↦ particleWindowDiam (max τ₁ τ₂) (y₀_seq k) (x₀_seq k) 0)
        atTop (𝓝 (caseOneInitDiam (max τ₁ τ₂) y₀ g)) := by
  let τ : ℝ := max τ₁ τ₂; let W : Set ℝ := Icc (-τ) 0
  have hy₀k_c (k : ℕ) (i : Fin m) : ContinuousOn (y₀_seq k i) W :=
    (((hsol_seq k).1 i).mono Icc_subset_Ici_self).congr
      fun s hs ↦ ((hsol_seq k).2.2.2.2.1 i s hs).symm
  have hx₀k_c (k : ℕ) (j : Fin (N k)) : ContinuousOn (x₀_seq k j) W :=
    (((hsol_seq k).2.1 j).mono Icc_subset_Ici_self).congr
      fun s hs ↦ ((hsol_seq k).2.2.2.2.2 j s hs).symm
  have ⟨Rg, _, hgR⟩ := hg.2; let R : ℝ := max Rg (finWindowRadius y₀ W) + 1
  have hR : 0 ≤ R := add_nonneg (le_max_of_le_right (finWindowRadius_nonneg _ _)) zero_le_one
  let R_tot : ℝ := max R (max (supportWindowRadius (fun s ↦ (ν s).toMeasure) (Ico (-τ₂) T))
    (leaderInitRadius τ₁ y₀))
  let C : ℝ := caseOneStabilityConst (kernelBound ψ φ ρ) Lψ Lφ Lρ R_tot T
  have herr : Tendsto (fun k ↦
      C * sSup ((fun s ↦ wDist ∞ (empiricalMeasureOfFintype fun j ↦ x₀_seq k j s) (g s)) '' W) +
        C * sSup ((fun s ↦ leaderLInftyDist (fun i ↦ y₀_seq k i s) (fun i ↦ y₀ i s)) '' W))
      atTop (𝓝 0) := by simpa only [mul_zero, add_zero] using
        (hW_init.const_mul C).add (hy_init.const_mul C)
  obtain ⟨h1, h2, h3⟩ := tendsto_pair_and_diam_of_eventually_le herr
    (fun _ _ _ ↦ ENNReal.toReal_nonneg) (fun _ _ _ ↦ leaderLInftyDist_nonneg _ _) <| by
      filter_upwards [hW_init.eventually (gt_mem_nhds zero_lt_one),
        hy_init.eventually (gt_mem_nhds zero_lt_one)] with k hWk hyk t ht
      have hy_b (i : Fin m) (s : ℝ) (hs : s ∈ W) : ‖y₀_seq k i s‖ ≤ R := by
        have hd := ((norm_sub_le_leaderLInftyDist _ _ i).trans
          (le_csSup (bddAbove_leaderLInftyDist_image (hy₀k_c k) hy₀) ⟨s, hs, rfl⟩)).trans hyk.le
        linarith [norm_le_norm_add_norm_sub' (y₀_seq k i s) (y₀ i s),
          (norm_le_finWindowRadius hy₀ hs (i := i)).trans (le_max_right Rg _)]
      have hlim := caseOne_empirical_meanField_limit hψ hφ hρ hτ₁ hτ₂ hT hR hy₀ hg hsol hν_supp
        (hsol_seq k) hy_b fun j s hs ↦ norm_le_of_sSup_emp_wDist_lt_one
          (by linarith [le_max_left Rg (finWindowRadius y₀ W)]) (hx₀k_c k) hgR hWk j hs
      exact ⟨hlim.2.1 t ht, hlim.2.2 t ht⟩
  refine ⟨h1, h2, h3, tendsto_of_abs_sub_le_two_mul hW_init hy_init fun k ↦ ?_⟩
  rw [← caseOneInitDiam_empiricalMeasureOfFintype_eq_particleWindowDiam]
  exact abs_caseOneInitDiam_sub_le (hy₀k_c k) hy₀
    (isUniformCompactSupport_empiricalMeasureOfFintype (hx₀k_c k)) hg.2

/-- Quantitative `m`-independent `W_p` (`1 ≤ p ≤ ∞`) and diameter stability between a hybrid
solution `(ym, νm)` bounded initially in `closedBall 0 R` and a macroscopic solution `(μ, ν)`. -/
theorem caseTwo_hybrid_meanField_limit {d m : ℕ} [NeZero m]
    {ψ φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Lψ Lφ Lρ : ℝ≥0}
    (hψ : IsLipWeightKernel ψ Lψ) (hφ : IsLipWeightKernel φ Lφ) (hρ : IsLipWeightKernel ρ Lρ)
    {τ₁ τ₂ T R : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂) (hT : 0 < T) (hR : 0 ≤ R)
    {y₀m ym : Fin m → ℝ → EuclideanSpace ℝ (Fin d)}
    {gm νm f g μ ν : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (hf : IsNarrowBoundedContOn f (Icc (-max τ₁ τ₂) 0))
    (hg : IsNarrowBoundedContOn g (Icc (-max τ₁ τ₂) 0)) (hsol : IsCaseTwoSol ψ φ ρ τ₁ τ₂ f g T μ ν)
    (hμ_supp : IsUniformCompactSupport μ (Ico (-τ₁) T))
    (hν_supp : IsUniformCompactSupport ν (Ico (-τ₂) T))
    (hgm_cont : ContinuousOn gm (Icc (-τ₂) 0)) (hsolm : IsCaseOneSol ψ φ ρ τ₁ τ₂ y₀m gm T ym νm)
    (hνm_supp : IsUniformCompactSupport νm (Ico (-τ₂) T))
    (hy₀m_ball : ∀ i, ∀ s ∈ Icc (-max τ₁ τ₂) 0, ‖y₀m i s‖ ≤ R)
    (hgm_ball : ∀ s ∈ Icc (-max τ₁ τ₂) 0, (gm s).toMeasure (closedBall 0 R)ᶜ = 0) :
    let R_tot : ℝ := max R (max (supportWindowRadius (fun s ↦ (μ s).toMeasure) (Ico (-τ₁) T))
      (supportWindowRadius (fun s ↦ (ν s).toMeasure) (Ico (-τ₂) T)))
    let C : ℝ := caseTwoStabilityConst (kernelBound ψ φ ρ) Lψ Lφ Lρ R_tot T
    let fm := fun s ↦ empiricalMeasureOfFintype fun i : Fin m ↦ y₀m i s
    let μm := fun t ↦ empiricalMeasureOfFintype fun i : Fin m ↦ ym i t
    (∀ (p : ℝ≥0∞), 1 ≤ p → ∀ t ∈ Ico 0 T,
      (TauCeti.wassersteinEDist p (μm t).toMeasure (μ t).toMeasure).toReal +
        (TauCeti.wassersteinEDist p (νm t).toMeasure (ν t).toMeasure).toReal ≤
        C * sSup ((fun s ↦ (TauCeti.wassersteinEDist p (fm s).toMeasure (f s).toMeasure).toReal) ''
            Icc (-max τ₁ τ₂) 0) +
        C * sSup ((fun s ↦ (TauCeti.wassersteinEDist p (gm s).toMeasure (g s).toMeasure).toReal) ''
            Icc (-max τ₁ τ₂) 0)) ∧
    (∀ t ∈ Ico 0 T, |caseOneDiam ym νm t - caseTwoDiam μ ν t| ≤
      2 * (C * sSup ((fun s ↦ (TauCeti.wassersteinEDist ∞
              (fm s).toMeasure (f s).toMeasure).toReal) '' Icc (-max τ₁ τ₂) 0) +
          C * sSup ((fun s ↦ (TauCeti.wassersteinEDist ∞
              (gm s).toMeasure (g s).toMeasure).toReal) '' Icc (-max τ₁ τ₂) 0))) := by
  dsimp only; let τ : ℝ := max τ₁ τ₂
  let R_tot : ℝ := max R (max (supportWindowRadius (fun s ↦ (μ s).toMeasure) (Ico (-τ₁) T))
    (supportWindowRadius (fun s ↦ (ν s).toMeasure) (Ico (-τ₂) T)))
  let C : ℝ := caseTwoStabilityConst (kernelBound ψ φ ρ) Lψ Lφ Lρ R_tot T
  have hC_nn : 0 ≤ C := (caseTwoStabilityConst_pos ..).le
  have hsub₁ : Icc (-τ₁) 0 ⊆ Icc (-τ) 0 := Icc_subset_Icc_left (neg_le_neg (le_max_left _ _))
  have hsub₂ : Icc (-τ₂) 0 ⊆ Icc (-τ) 0 := Icc_subset_Icc_left (neg_le_neg (le_max_right _ _))
  obtain ⟨hym_ball, hνm_ball⟩ := caseOneSol_compl_closedBall_of_init_bound hψ hφ hρ hτ₁ hτ₂ hT hR
    hgm_cont hsolm hνm_supp (fun i s hs ↦ hy₀m_ball i s (hsub₁ hs))
    (fun s hs ↦ hgm_ball s (hsub₂ hs))
  have hy₀m_c (i : Fin m) : ContinuousOn (y₀m i) (Icc (-τ₁) 0) :=
    ((hsolm.1.1 i).mono (Icc_subset_Ico_right hT)).congr fun s hs ↦ (hsolm.1.2.2 i s hs).symm
  have hbridge := isCaseTwoSol_of_isCaseOneSol_empiricalLeader
    hψ.isWeightKernel hρ.isWeightKernel hτ₁ hT hsolm
  have ⟨_, _, hfR⟩ := hf.2; have ⟨_, _, hgR⟩ := hg.2
  have hfm_ball (s : ℝ) (hs : s ∈ Icc (-τ) 0) :
      (empiricalMeasureOfFintype fun i : Fin m ↦ y₀m i s).toMeasure (closedBall 0 R)ᶜ = 0 :=
    empiricalMeasureOfFintype_compl_closedBall_eq_zero fun i ↦ hy₀m_ball i s hs
  have hstab (p : ℝ≥0∞) (hp1 : 1 ≤ p) (t : ℝ) (ht : t ∈ Ico 0 T) :=
    (caseTwo_wasserstein_stability_of_radius hψ hφ hρ hτ₁ hτ₂ hT (hR.trans (le_max_left _ _))
      (continuousOn_empiricalMeasureOfFintype hy₀m_c) (hf.1.mono hsub₁) hgm_cont (hg.1.mono hsub₂)
      hbridge.1 hsol (fun r hr ↦ empiricalMeasureOfFintype_compl_closedBall_eq_zero fun i ↦
        (hym_ball i r hr).trans (le_max_left _ _))
      (fun r hr ↦ compl_closedBall_mono ((le_max_left _ _).trans (le_max_right _ _))
        (compl_closedBall_supportWindowRadius hμ_supp hr))
      (fun r hr ↦ compl_closedBall_mono (le_max_left _ _) (hνm_ball r hr))
      (fun r hr ↦ compl_closedBall_mono ((le_max_right _ _).trans (le_max_right _ _))
        (compl_closedBall_supportWindowRadius hν_supp hr)) hp1 t ht).trans
      (add_le_add (mul_le_mul_of_nonneg_left (csSup_image_Icc_mono hτ₁ (le_max_left _ _)
          (bddAbove_wDist_image hfm_ball hfR p)) hC_nn)
        (mul_le_mul_of_nonneg_left (csSup_image_Icc_mono hτ₂ (le_max_right _ _)
          (bddAbove_wDist_image hgm_ball hgR p)) hC_nn))
  refine ⟨hstab, fun t ht ↦ ?_⟩; rw [← hbridge.2.2.1 t]
  exact (abs_caseTwoDiam_sub_le (hbridge.2.1.isBoundedSupport ⟨(neg_nonpos.2 hτ₁).trans ht.1, ht.2⟩)
    (hμ_supp.isBoundedSupport ⟨(neg_nonpos.2 hτ₁).trans ht.1, ht.2⟩)
    (hνm_supp.isBoundedSupport ⟨(neg_nonpos.2 hτ₂).trans ht.1, ht.2⟩)
    (hν_supp.isBoundedSupport ⟨(neg_nonpos.2 hτ₂).trans ht.1, ht.2⟩)).trans
    (mul_le_mul_of_nonneg_left (hstab ∞ le_top t ht) zero_le_two)

/-- Sequence `W_∞` and opinion-diameter convergence for the hybrid-to-macroscopic mean-field limit
along hybrid solutions whose initial `W_∞` errors on `Icc (-max τ₁ τ₂) 0` tend to `0`. -/
theorem tendsto_caseTwo_hybrid_WInfty {d : ℕ} {m : ℕ → ℕ} [∀ k, NeZero (m k)]
    {ψ φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Lψ Lφ Lρ : ℝ≥0}
    (hψ : IsLipWeightKernel ψ Lψ) (hφ : IsLipWeightKernel φ Lφ) (hρ : IsLipWeightKernel ρ Lρ)
    {τ₁ τ₂ T : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂) (hT : 0 < T)
    {y₀_seq y_seq : (k : ℕ) → Fin (m k) → ℝ → EuclideanSpace ℝ (Fin d)}
    {g_seq ν_seq : ℕ → ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    {f g μ ν : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (hf : IsNarrowBoundedContOn f (Icc (-max τ₁ τ₂) 0))
    (hg : IsNarrowBoundedContOn g (Icc (-max τ₁ τ₂) 0)) (hsol : IsCaseTwoSol ψ φ ρ τ₁ τ₂ f g T μ ν)
    (hμ_supp : IsUniformCompactSupport μ (Ico (-τ₁) T))
    (hν_supp : IsUniformCompactSupport ν (Ico (-τ₂) T))
    (hy₀_seq : ∀ k i, ContinuousOn (y₀_seq k i) (Icc (-max τ₁ τ₂) 0))
    (hg_seq : ∀ k, IsNarrowBoundedContOn (g_seq k) (Icc (-max τ₁ τ₂) 0))
    (hsol_seq : ∀ k, IsCaseOneSol ψ φ ρ τ₁ τ₂ (y₀_seq k) (g_seq k) T (y_seq k) (ν_seq k))
    (hν_seq_supp : ∀ k, IsUniformCompactSupport (ν_seq k) (Ico (-τ₂) T))
    (hf_init : Tendsto (fun k ↦ sSup ((fun s ↦ (TauCeti.wassersteinEDist ∞
        (empiricalMeasureOfFintype fun i : Fin (m k) ↦ y₀_seq k i s).toMeasure
        (f s).toMeasure).toReal) '' Icc (-max τ₁ τ₂) 0)) atTop (𝓝 0))
    (hg_init : Tendsto (fun k ↦ sSup ((fun s ↦ (TauCeti.wassersteinEDist ∞
        (g_seq k s).toMeasure (g s).toMeasure).toReal) '' Icc (-max τ₁ τ₂) 0)) atTop (𝓝 0)) :
    (∀ t ∈ Ico 0 T, Tendsto (fun k ↦ (TauCeti.wassersteinEDist ∞
        (empiricalMeasureOfFintype fun i : Fin (m k) ↦ y_seq k i t).toMeasure
        (μ t).toMeasure).toReal) atTop (𝓝 0)) ∧
    (∀ t ∈ Ico 0 T, Tendsto (fun k ↦ (TauCeti.wassersteinEDist ∞
        (ν_seq k t).toMeasure (ν t).toMeasure).toReal) atTop (𝓝 0)) ∧
    (∀ t ∈ Ico 0 T, Tendsto (fun k ↦ caseOneDiam (y_seq k) (ν_seq k) t)
        atTop (𝓝 (caseTwoDiam μ ν t))) ∧
    Tendsto (fun k ↦ caseOneInitDiam (max τ₁ τ₂) (y₀_seq k) (g_seq k))
        atTop (𝓝 (caseTwoInitDiam (max τ₁ τ₂) f g)) := by
  let τ : ℝ := max τ₁ τ₂; let W : Set ℝ := Icc (-τ) 0
  have hsub₂ : Icc (-τ₂) 0 ⊆ W := Icc_subset_Icc_left (neg_le_neg (le_max_right _ _))
  have ⟨Rf, hRf, hfR⟩ := hf.2; have ⟨Rg, _, hgR⟩ := hg.2
  let R : ℝ := max Rf Rg + 1; have hR : 0 ≤ R := add_nonneg (le_max_of_le_left hRf) zero_le_one
  let R_tot : ℝ := max R (max (supportWindowRadius (fun s ↦ (μ s).toMeasure) (Ico (-τ₁) T))
    (supportWindowRadius (fun s ↦ (ν s).toMeasure) (Ico (-τ₂) T)))
  let C : ℝ := caseTwoStabilityConst (kernelBound ψ φ ρ) Lψ Lφ Lρ R_tot T
  have herr : Tendsto (fun k ↦
      C * sSup ((fun s ↦ wDist ∞ (empiricalMeasureOfFintype fun i ↦ y₀_seq k i s) (f s)) '' W) +
        C * sSup ((fun s ↦ wDist ∞ (g_seq k s) (g s)) '' W)) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (hf_init.const_mul C).add (hg_init.const_mul C)
  obtain ⟨h1, h2, h3⟩ := tendsto_pair_and_diam_of_eventually_le herr
    (fun _ _ _ ↦ ENNReal.toReal_nonneg) (fun _ _ _ ↦ ENNReal.toReal_nonneg) <| by
      filter_upwards [hf_init.eventually (gt_mem_nhds zero_lt_one),
        hg_init.eventually (gt_mem_nhds zero_lt_one)] with k hfk hgk t ht
      have hlim := caseTwo_hybrid_meanField_limit hψ hφ hρ hτ₁ hτ₂ hT hR hf hg hsol hμ_supp hν_supp
        ((hg_seq k).1.mono hsub₂) (hsol_seq k) (hν_seq_supp k)
        (fun i s hs ↦ norm_le_of_sSup_emp_wDist_lt_one (by linarith [le_max_left Rf Rg])
          (hy₀_seq k) hfR hfk i hs) (fun s hs ↦ compl_closedBall_of_sSup_wDist_lt_one
          (by linarith [le_max_right Rf Rg]) (hg_seq k).2 hgR hgk hs)
      exact ⟨hlim.1 ∞ le_top t ht, hlim.2 t ht⟩
  refine ⟨h1, h2, h3, tendsto_of_abs_sub_le_two_mul hf_init hg_init fun k ↦ ?_⟩
  rw [← caseTwoInitDiam_empiricalLeader_eq_caseOneInitDiam]
  exact abs_caseTwoInitDiam_sub_le (isUniformCompactSupport_empiricalMeasureOfFintype (hy₀_seq k))
    hf.2 (hg_seq k).2 hg.2

end MeanFieldLimits
end Papers.arxiv_2508_08157
