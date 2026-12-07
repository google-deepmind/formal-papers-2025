module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Diego García-Pérez, Emilio Parrado-Hernández,
John Shawe-Taylor, "Some theoretical improvements on the tightness of PAC-Bayes risk certificates
for neural networks", arXiv:2510.07935 (v2), https://arxiv.org/abs/2510.07935v2. Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2510_07935.Relaxations

import Papers.arxiv_2510_07935.MaurerBound

/-!
# PAC-Bayes Risk Certificates, Dominance Comparisons, and Three-Regime Partition

This module wires the closed-form relaxations of `Relaxations.lean` to Maurer's
PAC-Bayes-kl theorem (`MaurerBound.lean`) and formalizes all dominance, threshold, and regime
results from Sections 2.1 and 3 and Figures 1–2 of Diego García-Pérez, Emilio Parrado-Hernández,
and John Shawe-Taylor, *"Some theoretical improvements on the tightness of PAC-Bayes risk
certificates for neural networks"* (`arXiv:2510.07935v2`):

1. **Wired posterior risk certificates**: deterministic `posteriorRisk_le_*` certificates,
   simultaneous high-probability PAC-Bayes certificates (`pac_bayes_*_bound_simultaneous`) using
   `pacBayesPenalty Q₀ Q n δ` for all five relaxations and the three-bound minimum, and a
   classification non-vacuity witness on `(Fin 2 → ℝ) × Bool`.
2. **Exact `< 1/4` threshold comparison (Section 2.1.2)**: `refinedPinskerBound p K <
   classicPinskerBound p K ↔ refinedPinskerBound p K < 1 / 4`, plus the nuanced separation
   showing $L(Q) < 1/4$ does not by itself force $\mathrm{PBQ} < \mathrm{CP}$.
3. **Universal strict dominance & three-bound reduction (Sections 3.1–3.2)**:
   `TRP < PBQ`, `RTS < PBQ`, `RTS < TS`, and `min_fiveBounds_eq_min_threeBounds`.
4. **Regime geometry & Figures 1–2**: $p = 0$ ordering (`RTS < TRP`), large-$K$ Classic Pinsker
   dominance ($K > 1/2$), exact `TRP < CP` boundary $4(1 - p)\,\mathrm{TRP}(p, K) < 1$ (giving
   $\mathrm{TRP} < \mathrm{CP}$ whenever $p > 3/4$ and $\mathrm{TRP} \le 1$), the Figure 1(b)
   ordering at $(1/5, 1/10)$, and concrete strict-winner witnesses for each surviving bound.

## Main declarations

* `Papers.arxiv_2510_07935.pac_bayes_classicPinsker_bound_simultaneous`,
  `Papers.arxiv_2510_07935.pac_bayes_refinedPinsker_bound_simultaneous`,
  `Papers.arxiv_2510_07935.pac_bayes_tolstikhinSeldin_bound_simultaneous`,
  `Papers.arxiv_2510_07935.pac_bayes_trp_bound_simultaneous`,
  `Papers.arxiv_2510_07935.pac_bayes_rts_bound_simultaneous`,
  `Papers.arxiv_2510_07935.pac_bayes_threeBounds_simultaneous`
* `Papers.arxiv_2510_07935.exists_pac_bayes_threeBounds_nontrivial_witness`
* `Papers.arxiv_2510_07935.refinedPinskerBound_lt_classicPinskerBound_iff`,
  `Papers.arxiv_2510_07935.exists_posteriorRisk_lt_quarter_classicPinsker_lt_pbq`
* `Papers.arxiv_2510_07935.tighterRefinedPinskerBound_lt_refinedPinskerBound`,
  `Papers.arxiv_2510_07935.refinedTolstikhinSeldinBound_lt_refinedPinskerBound`,
  `Papers.arxiv_2510_07935.refinedTolstikhinSeldinBound_lt_tolstikhinSeldinBound`,
  `Papers.arxiv_2510_07935.min_fiveBounds_eq_min_threeBounds`,
  `Papers.arxiv_2510_07935.binaryKLInv_le_min_threeBounds`
* `Papers.arxiv_2510_07935.tighterRefinedPinskerBound_lt_classicPinskerBound_iff`,
  `Papers.arxiv_2510_07935.tighterRefinedPinskerBound_lt_refinedTolstikhinSeldinBound_of_half_le`,
  `Papers.arxiv_2510_07935.tighterRefinedPinskerBound_strictly_tightest_of_three_quarters_lt`,
  `Papers.arxiv_2510_07935.classicPinskerBound_lt_refinedTolstikhinSeldinBound_of_half_lt`,
  `Papers.arxiv_2510_07935.fig1_large_error_ordering`
* `Papers.arxiv_2510_07935.exists_refinedTolstikhinSeldinBound_strictly_tightest`,
  `Papers.arxiv_2510_07935.exists_tighterRefinedPinskerBound_strictly_tightest_small`,
  `Papers.arxiv_2510_07935.exists_tighterRefinedPinskerBound_strictly_tightest_large`,
  `Papers.arxiv_2510_07935.exists_classicPinskerBound_strictly_tightest`

## Source correspondence

* Section 2.1 (`inputs/sec2_1.tex`): `\label{eq: classic_pinsker}`, `\label{eq: ts-bound}`.
* Sections 3.1–3.2 (`inputs/sec3_1.tex`, `inputs/sec3_2.tex`) and Figures 1–2
  (`inputs/figure1.tex`, `inputs/figure2.tex`): `\label{eq: TRP1}`, `\label{fig:tightest_bounds}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_07935

open InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal unitInterval

/-! ### Wired deterministic and high-probability PAC-Bayes risk certificates -/

section PosteriorCertificates

variable {H Z : Type*} [MeasurableSpace H] [MeasurableSpace Z]

/-- Classic Pinsker posterior risk certificate derived from an inverse-KL risk bound. -/
theorem posteriorRisk_le_classicPinskerBound (μZ : Measure Z) {n : ℕ} {l : H → Z → ℝ}
    (hl : ∀ h z, l h z ∈ Set.Icc (0 : ℝ) 1) (S : Fin n → Z)
    (Q : Measure H) [IsProbabilityMeasure Q] {K : ℝ} (hK : 0 ≤ K)
    (hinv : posteriorRisk μZ l Q ≤ binaryKLInv (empiricalPosteriorRiskUnit hl S Q) K) :
    posteriorRisk μZ l Q ≤ classicPinskerBound (empiricalPosteriorRisk l S Q) K :=
  hinv.trans (by
    simpa [coe_empiricalPosteriorRiskUnit] using
      binaryKLInv_le_classicPinskerBound (empiricalPosteriorRiskUnit hl S Q) hK)

/-- Refined Pinsker (PBQ) posterior risk certificate derived from an inverse-KL risk bound. -/
theorem posteriorRisk_le_refinedPinskerBound (μZ : Measure Z) {n : ℕ} {l : H → Z → ℝ}
    (hl : ∀ h z, l h z ∈ Set.Icc (0 : ℝ) 1) (S : Fin n → Z)
    (Q : Measure H) [IsProbabilityMeasure Q] {K : ℝ} (hK : 0 ≤ K)
    (hinv : posteriorRisk μZ l Q ≤ binaryKLInv (empiricalPosteriorRiskUnit hl S Q) K) :
    posteriorRisk μZ l Q ≤ refinedPinskerBound (empiricalPosteriorRisk l S Q) K :=
  hinv.trans (by
    simpa [coe_empiricalPosteriorRiskUnit] using
      binaryKLInv_le_refinedPinskerBound (empiricalPosteriorRiskUnit hl S Q) hK)

/-- Tolstikhin–Seldin (TS) posterior risk certificate derived from an inverse-KL risk bound. -/
theorem posteriorRisk_le_tolstikhinSeldinBound (μZ : Measure Z) {n : ℕ} {l : H → Z → ℝ}
    (hl : ∀ h z, l h z ∈ Set.Icc (0 : ℝ) 1) (S : Fin n → Z)
    (Q : Measure H) [IsProbabilityMeasure Q] {K : ℝ} (hK : 0 ≤ K)
    (hinv : posteriorRisk μZ l Q ≤ binaryKLInv (empiricalPosteriorRiskUnit hl S Q) K) :
    posteriorRisk μZ l Q ≤ tolstikhinSeldinBound (empiricalPosteriorRisk l S Q) K :=
  hinv.trans (by
    simpa [coe_empiricalPosteriorRiskUnit] using
      binaryKLInv_le_tolstikhinSeldinBound (empiricalPosteriorRiskUnit hl S Q) hK)

/-- Tighter Refined Pinsker (TRP) posterior risk certificate derived from an inverse-KL risk
bound. -/
theorem posteriorRisk_le_tighterRefinedPinskerBound (μZ : Measure Z) {n : ℕ} {l : H → Z → ℝ}
    (hl : ∀ h z, l h z ∈ Set.Icc (0 : ℝ) 1) (S : Fin n → Z)
    (Q : Measure H) [IsProbabilityMeasure Q] {K : ℝ} (hK : 0 ≤ K)
    (hinv : posteriorRisk μZ l Q ≤ binaryKLInv (empiricalPosteriorRiskUnit hl S Q) K) :
    posteriorRisk μZ l Q ≤ tighterRefinedPinskerBound (empiricalPosteriorRisk l S Q) K :=
  hinv.trans (by
    simpa [coe_empiricalPosteriorRiskUnit] using
      binaryKLInv_le_tighterRefinedPinskerBound (empiricalPosteriorRiskUnit hl S Q) hK)

/-- Refined Tolstikhin–Seldin (RTS) posterior risk certificate derived from an inverse-KL risk
bound. -/
theorem posteriorRisk_le_refinedTolstikhinSeldinBound (μZ : Measure Z) {n : ℕ} {l : H → Z → ℝ}
    (hl : ∀ h z, l h z ∈ Set.Icc (0 : ℝ) 1) (S : Fin n → Z)
    (Q : Measure H) [IsProbabilityMeasure Q] {K : ℝ} (hK : 0 ≤ K)
    (hinv : posteriorRisk μZ l Q ≤ binaryKLInv (empiricalPosteriorRiskUnit hl S Q) K) :
    posteriorRisk μZ l Q ≤ refinedTolstikhinSeldinBound (empiricalPosteriorRisk l S Q) K :=
  hinv.trans (by
    simpa [coe_empiricalPosteriorRiskUnit] using
      binaryKLInv_le_refinedTolstikhinSeldinBound (empiricalPosteriorRiskUnit hl S Q) hK)

/-- Combined upper bound on `binaryKLInv p K` by the minimum of the three surviving bounds
(Classic Pinsker, TRP, and RTS) for $p \in [0, 1]$ and $K \ge 0$. -/
theorem binaryKLInv_le_min_threeBounds (p : unitInterval) {K : ℝ} (hK : 0 ≤ K) :
    binaryKLInv p K ≤ min (classicPinskerBound p K)
      (min (tighterRefinedPinskerBound p K) (refinedTolstikhinSeldinBound p K)) :=
  le_min (binaryKLInv_le_classicPinskerBound p hK)
    (le_min (binaryKLInv_le_tighterRefinedPinskerBound p hK)
      (binaryKLInv_le_refinedTolstikhinSeldinBound p hK))

/-- Posterior risk certificate by the minimum of the three surviving bounds (Classic Pinsker, TRP,
and RTS). -/
theorem posteriorRisk_le_min_threeBounds (μZ : Measure Z) {n : ℕ} {l : H → Z → ℝ}
    (hl : ∀ h z, l h z ∈ Set.Icc (0 : ℝ) 1) (S : Fin n → Z)
    (Q : Measure H) [IsProbabilityMeasure Q] {K : ℝ} (hK : 0 ≤ K)
    (hinv : posteriorRisk μZ l Q ≤ binaryKLInv (empiricalPosteriorRiskUnit hl S Q) K) :
    posteriorRisk μZ l Q ≤ min (classicPinskerBound (empiricalPosteriorRisk l S Q) K)
      (min (tighterRefinedPinskerBound (empiricalPosteriorRisk l S Q) K)
        (refinedTolstikhinSeldinBound (empiricalPosteriorRisk l S Q) K)) :=
  hinv.trans (by
    simpa [coe_empiricalPosteriorRiskUnit] using
      binaryKLInv_le_min_threeBounds (empiricalPosteriorRiskUnit hl S Q) hK)

/-- **Simultaneous Classic Pinsker PAC-Bayes bound** (`\label{eq: classic_pinsker}`, Eq. (3)):
with probability at least $1 - \delta$ over $S \sim \mu_Z^{\otimes n}$, simultaneously for all
posterior probability measures $Q$ with $\mathrm{KL}(Q \Vert Q_0) < \infty$,
$L(Q) \le \hat{L}_S(Q) + \sqrt{K/2}$ where $K = \mathrm{pacBayesPenalty}\ Q_0\ Q\ n\ \delta$. -/
theorem pac_bayes_classicPinsker_bound_simultaneous (Q₀ : Measure H) [IsProbabilityMeasure Q₀]
    (μZ : Measure Z) [IsProbabilityMeasure μZ] {l : H → Z → ℝ}
    (hl_meas : Measurable (Function.uncurry l)) (hl : ∀ h z, l h z ∈ Set.Icc (0 : ℝ) 1)
    {n : ℕ} (hn : 8 ≤ n) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ μZ).real
      {S : Fin n → Z | ∀ (Q : Measure H) [IsProbabilityMeasure Q], klDiv Q Q₀ ≠ ⊤ →
        posteriorRisk μZ l Q ≤
          classicPinskerBound (empiricalPosteriorRisk l S Q) (pacBayesPenalty Q₀ Q n δ)} := by
  refine (pac_bayes_klInv_bound_simultaneous Q₀ μZ hl_meas hl hn hδ).trans ?_
  refine measureReal_mono fun S hS Q hQ hkl ↦
    posteriorRisk_le_classicPinskerBound μZ hl S Q ?_ (hS Q hkl)
  exact (pacBayesPenalty_pos Q₀ Q (by omega) hδ.1 hδ.2.le).le

/-- **Simultaneous PAC-Bayes-quadratic (PBQ) bound** (`\label{eq: refined_pinsker}`, Eq. (4)):
with probability at least $1 - \delta$, simultaneously for all posteriors $Q$ with
$\mathrm{KL}(Q \Vert Q_0) < \infty$, $L(Q) \le \mathrm{refinedPinskerBound}\ \hat{L}_S(Q)\ K$. -/
theorem pac_bayes_refinedPinsker_bound_simultaneous (Q₀ : Measure H) [IsProbabilityMeasure Q₀]
    (μZ : Measure Z) [IsProbabilityMeasure μZ] {l : H → Z → ℝ}
    (hl_meas : Measurable (Function.uncurry l)) (hl : ∀ h z, l h z ∈ Set.Icc (0 : ℝ) 1)
    {n : ℕ} (hn : 8 ≤ n) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ μZ).real
      {S : Fin n → Z | ∀ (Q : Measure H) [IsProbabilityMeasure Q], klDiv Q Q₀ ≠ ⊤ →
        posteriorRisk μZ l Q ≤
          refinedPinskerBound (empiricalPosteriorRisk l S Q) (pacBayesPenalty Q₀ Q n δ)} := by
  refine (pac_bayes_klInv_bound_simultaneous Q₀ μZ hl_meas hl hn hδ).trans ?_
  refine measureReal_mono fun S hS Q hQ hkl ↦
    posteriorRisk_le_refinedPinskerBound μZ hl S Q ?_ (hS Q hkl)
  exact (pacBayesPenalty_pos Q₀ Q (by omega) hδ.1 hδ.2.le).le

/-- **Simultaneous Tolstikhin–Seldin (TS) bound** (`\label{eq: ts-bound}`, Eq. (5)):
with probability at least $1 - \delta$, simultaneously for all posteriors $Q$ with
$\mathrm{KL}(Q \Vert Q_0) < \infty$, $L(Q) \le \mathrm{tolstikhinSeldinBound}\ \hat{L}_S(Q)\ K$. -/
theorem pac_bayes_tolstikhinSeldin_bound_simultaneous (Q₀ : Measure H) [IsProbabilityMeasure Q₀]
    (μZ : Measure Z) [IsProbabilityMeasure μZ] {l : H → Z → ℝ}
    (hl_meas : Measurable (Function.uncurry l)) (hl : ∀ h z, l h z ∈ Set.Icc (0 : ℝ) 1)
    {n : ℕ} (hn : 8 ≤ n) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ μZ).real
      {S : Fin n → Z | ∀ (Q : Measure H) [IsProbabilityMeasure Q], klDiv Q Q₀ ≠ ⊤ →
        posteriorRisk μZ l Q ≤
          tolstikhinSeldinBound (empiricalPosteriorRisk l S Q)
            (pacBayesPenalty Q₀ Q n δ)} := by
  refine (pac_bayes_klInv_bound_simultaneous Q₀ μZ hl_meas hl hn hδ).trans ?_
  refine measureReal_mono fun S hS Q hQ hkl ↦
    posteriorRisk_le_tolstikhinSeldinBound μZ hl S Q ?_ (hS Q hkl)
  exact (pacBayesPenalty_pos Q₀ Q (by omega) hδ.1 hδ.2.le).le

/-- **Simultaneous Tighter Refined Pinsker (TRP) bound** (`\label{eq: TRP1}`, Eq. (6)):
with probability at least $1 - \delta$, simultaneously for all posteriors $Q$ with
$\mathrm{KL}(Q \Vert Q_0) < \infty$,
$L(Q) \le \mathrm{tighterRefinedPinskerBound}\ \hat{L}_S(Q)\ K$. -/
theorem pac_bayes_trp_bound_simultaneous (Q₀ : Measure H) [IsProbabilityMeasure Q₀]
    (μZ : Measure Z) [IsProbabilityMeasure μZ] {l : H → Z → ℝ}
    (hl_meas : Measurable (Function.uncurry l)) (hl : ∀ h z, l h z ∈ Set.Icc (0 : ℝ) 1)
    {n : ℕ} (hn : 8 ≤ n) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ μZ).real
      {S : Fin n → Z | ∀ (Q : Measure H) [IsProbabilityMeasure Q], klDiv Q Q₀ ≠ ⊤ →
        posteriorRisk μZ l Q ≤
          tighterRefinedPinskerBound (empiricalPosteriorRisk l S Q)
            (pacBayesPenalty Q₀ Q n δ)} := by
  refine (pac_bayes_klInv_bound_simultaneous Q₀ μZ hl_meas hl hn hδ).trans ?_
  refine measureReal_mono fun S hS Q hQ hkl ↦
    posteriorRisk_le_tighterRefinedPinskerBound μZ hl S Q ?_ (hS Q hkl)
  exact (pacBayesPenalty_pos Q₀ Q (by omega) hδ.1 hδ.2.le).le

/-- **Simultaneous Refined Tolstikhin–Seldin (RTS) bound** (`\label{eq: TRP2}`, Eq. (7)):
with probability at least $1 - \delta$, simultaneously for all posteriors $Q$ with
$\mathrm{KL}(Q \Vert Q_0) < \infty$,
$L(Q) \le \mathrm{refinedTolstikhinSeldinBound}\ \hat{L}_S(Q)\ K$. -/
theorem pac_bayes_rts_bound_simultaneous (Q₀ : Measure H) [IsProbabilityMeasure Q₀]
    (μZ : Measure Z) [IsProbabilityMeasure μZ] {l : H → Z → ℝ}
    (hl_meas : Measurable (Function.uncurry l)) (hl : ∀ h z, l h z ∈ Set.Icc (0 : ℝ) 1)
    {n : ℕ} (hn : 8 ≤ n) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ μZ).real
      {S : Fin n → Z | ∀ (Q : Measure H) [IsProbabilityMeasure Q], klDiv Q Q₀ ≠ ⊤ →
        posteriorRisk μZ l Q ≤
          refinedTolstikhinSeldinBound (empiricalPosteriorRisk l S Q)
            (pacBayesPenalty Q₀ Q n δ)} := by
  refine (pac_bayes_klInv_bound_simultaneous Q₀ μZ hl_meas hl hn hδ).trans ?_
  refine measureReal_mono fun S hS Q hQ hkl ↦
    posteriorRisk_le_refinedTolstikhinSeldinBound μZ hl S Q ?_ (hS Q hkl)
  exact (pacBayesPenalty_pos Q₀ Q (by omega) hδ.1 hδ.2.le).le

/-- **Simultaneous three-bound certificate**: with probability at least $1 - \delta$ over
$S \sim \mu_Z^{\otimes n}$, simultaneously for all posteriors $Q$ with
$\mathrm{KL}(Q \Vert Q_0) < \infty$, $L(Q)$ is bounded above by the minimum of Classic Pinsker
(Eq. (3)), TRP (Eq. (6)), and RTS (Eq. (7)). -/
theorem pac_bayes_threeBounds_simultaneous (Q₀ : Measure H) [IsProbabilityMeasure Q₀]
    (μZ : Measure Z) [IsProbabilityMeasure μZ] {l : H → Z → ℝ}
    (hl_meas : Measurable (Function.uncurry l)) (hl : ∀ h z, l h z ∈ Set.Icc (0 : ℝ) 1)
    {n : ℕ} (hn : 8 ≤ n) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ μZ).real
      {S : Fin n → Z | ∀ (Q : Measure H) [IsProbabilityMeasure Q], klDiv Q Q₀ ≠ ⊤ →
        posteriorRisk μZ l Q ≤
          min (classicPinskerBound (empiricalPosteriorRisk l S Q) (pacBayesPenalty Q₀ Q n δ))
            (min (tighterRefinedPinskerBound (empiricalPosteriorRisk l S Q)
                (pacBayesPenalty Q₀ Q n δ))
              (refinedTolstikhinSeldinBound (empiricalPosteriorRisk l S Q)
                (pacBayesPenalty Q₀ Q n δ)))} := by
  refine (pac_bayes_klInv_bound_simultaneous Q₀ μZ hl_meas hl hn hδ).trans ?_
  refine measureReal_mono fun S hS Q hQ hkl ↦
    posteriorRisk_le_min_threeBounds μZ hl S Q ?_ (hS Q hkl)
  exact (pacBayesPenalty_pos Q₀ Q (by omega) hδ.1 hδ.2.le).le

/-- Non-vacuity witness for the simultaneous three-bound PAC-Bayes risk certificate on
`Z = (Fin 2 → ℝ) × Bool` with diagonal Gaussian prior and posterior (`n = 8, δ = 1/4`). -/
theorem exists_pac_bayes_threeBounds_nontrivial_witness :
    ∃ (Q₀ Q : Measure (Fin 2 → ℝ)) (μZ : Measure ((Fin 2 → ℝ) × Bool))
      (l : (Fin 2 → ℝ) → ((Fin 2 → ℝ) × Bool) → ℝ),
      (∀ h z, l h z ∈ Set.Icc (0 : ℝ) 1) ∧
      Measurable (Function.uncurry l) ∧
      IsProbabilityMeasure Q₀ ∧ IsProbabilityMeasure Q ∧ IsProbabilityMeasure μZ ∧
      Q ≠ Q₀ ∧ 0 < posteriorRisk μZ l Q ∧ posteriorRisk μZ l Q < 1 ∧
      ∀ [IsProbabilityMeasure μZ],
        3 / 4 ≤ (Measure.pi fun _ : Fin 8 ↦ μZ).real
          {S : Fin 8 → ((Fin 2 → ℝ) × Bool) |
            ∀ (Q' : Measure (Fin 2 → ℝ)) [IsProbabilityMeasure Q'], klDiv Q' Q₀ ≠ ⊤ →
              posteriorRisk μZ l Q' ≤
                min (classicPinskerBound (empiricalPosteriorRisk l S Q')
                      (pacBayesPenalty Q₀ Q' 8 (1 / 4)))
                  (min (tighterRefinedPinskerBound (empiricalPosteriorRisk l S Q')
                        (pacBayesPenalty Q₀ Q' 8 (1 / 4)))
                    (refinedTolstikhinSeldinBound (empiricalPosteriorRisk l S Q')
                      (pacBayesPenalty Q₀ Q' 8 (1 / 4))))} := by
  obtain ⟨Q₀, Q, μZ, l, hl, hl_meas, hQ₀, hQ, hμZ, hne, _, _, hR0, hR1, _, hprob⟩ :=
    exists_pac_bayes_kl_bound_nontrivial_witness
  refine ⟨Q₀, Q, μZ, l, hl, hl_meas, hQ₀, hQ, hμZ, hne, hR0, hR1, fun {inst} ↦ ?_⟩
  refine (hprob).trans (measureReal_mono fun S hS Q' _ hkl' ↦ ?_)
  exact posteriorRisk_le_min_threeBounds μZ hl S Q'
    (pacBayesPenalty_pos Q₀ Q' (by norm_num : 1 ≤ 8) (by norm_num) (by norm_num)).le
    (hS Q' hkl').2

end PosteriorCertificates

/-! ### Exact `< 1/4` PBQ comparison, universal dominance, and Figure 1–2 regimes -/

section DominanceAndRegimes

/-- At the KL lower-bound level, for $0 \le p < q$, Refined Pinsker strictly beats Classic Pinsker
if and only if $q < 1/4$. -/
theorem two_mul_sq_sub_lt_refinedPinskerLowerBound_iff {p q : ℝ} (hp : 0 ≤ p) (hpq : p < q) :
    2 * (q - p) ^ 2 < refinedPinskerLowerBound p q ↔ q < 1 / 4 := by
  have hq : 0 < q := hp.trans_lt hpq
  have hsq : 0 < (q - p) ^ 2 := sq_pos_of_pos (sub_pos.mpr hpq)
  rw [refinedPinskerLowerBound_def, lt_div_iff₀ (by linarith)]
  constructor
  · intro h
    nlinarith
  · intro hq4
    have hmul : 4 * q < 1 := by linarith
    nlinarith

/-- **Section 2.1.2 exact `< 1/4` threshold**: for $p \ge 0$ and $K > 0$, the PBQ bound is
strictly tighter than the classic Pinsker bound if and only if the PBQ bound itself is strictly less
than $1/4$. -/
theorem refinedPinskerBound_lt_classicPinskerBound_iff {p K : ℝ} (hp : 0 ≤ p) (hK : 0 < K) :
    refinedPinskerBound p K < classicPinskerBound p K ↔ refinedPinskerBound p K < 1 / 4 := by
  let q_pbq := refinedPinskerBound p K
  let q_cp := classicPinskerBound p K
  have hpbq_gt : p < q_pbq := by
    dsimp [q_pbq]
    rw [refinedPinskerBound_eq_add_sqrt hp hK.le]
    linarith [Real.sqrt_nonneg (2 * p * K + K ^ 2)]
  have hcp_gt : p < q_cp := by
    dsimp [q_cp]
    rw [classicPinskerBound_def]
    linarith [Real.sqrt_pos.mpr (by linarith : 0 < K / 2)]
  have hpbq_pos : 0 < q_pbq := hp.trans_lt hpbq_gt
  have hpbq_eq : refinedPinskerLowerBound p q_pbq = K :=
    refinedPinskerLowerBound_refinedPinskerBound hp hK.le
  have hcp_eq : 2 * (q_cp - p) ^ 2 = K := two_mul_sq_sub_classicPinskerBound p hK.le
  have hdiff_iff : q_pbq < q_cp ↔ 2 * (q_pbq - p) ^ 2 < K := by
    rw [← hcp_eq]
    constructor <;> intro h
    · nlinarith
    · nlinarith
  rw [hdiff_iff]
  nth_rw 1 [← hpbq_eq]
  exact two_mul_sq_sub_lt_refinedPinskerLowerBound_iff hp hpbq_gt

/-- Non-strict `< 1/4` characterization comparing PBQ against Classic Pinsker for $p \ge 0$ and
$K > 0$. -/
theorem refinedPinskerBound_le_classicPinskerBound_iff {p K : ℝ} (hp : 0 ≤ p) (hK : 0 < K) :
    refinedPinskerBound p K ≤ classicPinskerBound p K ↔ refinedPinskerBound p K ≤ 1 / 4 := by
  let q_pbq := refinedPinskerBound p K
  let q_cp := classicPinskerBound p K
  have hpbq_gt : p < q_pbq := by
    dsimp [q_pbq]
    rw [refinedPinskerBound_eq_add_sqrt hp hK.le]
    linarith [Real.sqrt_nonneg (2 * p * K + K ^ 2)]
  have hcp_gt : p < q_cp := by
    dsimp [q_cp]
    rw [classicPinskerBound_def]
    linarith [Real.sqrt_pos.mpr (by linarith : 0 < K / 2)]
  have hpbq_pos : 0 < q_pbq := hp.trans_lt hpbq_gt
  have hpbq_eq : refinedPinskerLowerBound p q_pbq = K :=
    refinedPinskerLowerBound_refinedPinskerBound hp hK.le
  have hcp_eq : 2 * (q_cp - p) ^ 2 = K := two_mul_sq_sub_classicPinskerBound p hK.le
  have hsq_pos : 0 < (q_pbq - p) ^ 2 := sq_pos_of_pos (sub_pos.mpr hpbq_gt)
  have hdiff_iff : q_pbq ≤ q_cp ↔ 2 * (q_pbq - p) ^ 2 ≤ K := by
    rw [← hcp_eq]
    constructor <;> intro h <;> nlinarith
  rw [hdiff_iff]
  nth_rw 1 [← hpbq_eq]
  rw [refinedPinskerLowerBound_def, le_div_iff₀ (by linarith)]
  constructor <;> intro h <;> nlinarith

/-- Nuance on Section 2.1.2 (`inputs/sec2_1.tex` line 21): having the true risk $q = L(Q) < 1/4$
(with $\mathrm{kl}(p \Vert q) \le K$) does *not* guarantee $\mathrm{PBQ}(p, K) < \mathrm{CP}(p, K)$;
rather, the exact equivalence governs $\mathrm{PBQ}(p, K) < 1/4$. At $p = 1/10$, $q = 1/8 < 1/4$,
and $K = 1/20$, $\mathrm{kl}(p \Vert q) \le K$ yet $\mathrm{CP}(p, K) < \mathrm{PBQ}(p, K)$. -/
theorem exists_posteriorRisk_lt_quarter_classicPinsker_lt_pbq :
    ∃ p q K : ℝ, 0 < p ∧ p ≤ q ∧ q < 1 / 4 ∧ 0 < K ∧ binaryKLDiv p q ≤ K ∧
      classicPinskerBound p K < refinedPinskerBound p K := by
  refine ⟨1 / 10, 1 / 8, 1 / 20, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · rw [binaryKLDiv_def]
    have hlog1 : Real.log ((1 / 10 : ℝ) / (1 / 8)) ≤ (1 / 10 : ℝ) / (1 / 8) - 1 :=
      Real.log_le_sub_one_of_pos (by norm_num)
    have hlog2 : Real.log ((1 - 1 / 10 : ℝ) / (1 - 1 / 8)) ≤
        (1 - 1 / 10 : ℝ) / (1 - 1 / 8) - 1 :=
      Real.log_le_sub_one_of_pos (by norm_num)
    nlinarith
  · have hpbq : (1 / 4 : ℝ) < refinedPinskerBound (1 / 10) (1 / 20) := by
      rw [refinedPinskerBound_eq_add_sqrt (by norm_num) (by norm_num)]
      have hs : (1 / 10 : ℝ) < Real.sqrt (2 * (1 / 10) * (1 / 20) + (1 / 20) ^ 2) :=
        Real.lt_sqrt_of_sq_lt (by norm_num)
      linarith
    have hnot : ¬ refinedPinskerBound (1 / 10) (1 / 20) ≤
        classicPinskerBound (1 / 10) (1 / 20) := by
      rw [refinedPinskerBound_le_classicPinskerBound_iff (by norm_num) (by norm_num)]
      linarith
    exact lt_of_not_ge hnot

/-- Non-strict universal dominance `tighterRefinedPinskerBound p K ≤ refinedPinskerBound p K`
for $p \ge 0$ and $K \ge 0$. -/
theorem tighterRefinedPinskerBound_le_refinedPinskerBound {p K : ℝ} (hp0 : 0 ≤ p) (hK : 0 ≤ K) :
    tighterRefinedPinskerBound p K ≤ refinedPinskerBound p K := by
  rw [tighterRefinedPinskerBound_eq_refinedPinskerBound_mul]
  exact refinedPinskerBound_mono_right p (mul_le_of_le_one_right hK (by linarith))

/-- Strict universal dominance `tighterRefinedPinskerBound p K < refinedPinskerBound p K` for
$p \in (0, 1)$ and $K > 0$ (Section 3.1). -/
theorem tighterRefinedPinskerBound_lt_refinedPinskerBound {p K : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hK : 0 < K) :
    tighterRefinedPinskerBound p K < refinedPinskerBound p K := by
  rw [tighterRefinedPinskerBound_eq_add_sqrt hp0.le hp1.le hK.le,
    refinedPinskerBound_eq_add_sqrt hp0.le hK.le]
  have h1p : 1 - p < 1 := by linarith
  have h1p_nonneg : 0 ≤ 1 - p := sub_nonneg.mpr hp1.le
  have h1p_sq_lt : (1 - p) ^ 2 < 1 := by nlinarith
  have hlin : (1 - p) * K < K := mul_lt_of_lt_one_left hK h1p
  have hrad_lt : 2 * p * (1 - p) * K + K ^ 2 * (1 - p) ^ 2 < 2 * p * K + K ^ 2 := by
    have h1 : 2 * p * (1 - p) * K < 2 * p * K := by nlinarith
    have h2 : K ^ 2 * (1 - p) ^ 2 < K ^ 2 := by nlinarith [sq_pos_of_pos hK]
    linarith
  have hsqrt_lt :
      Real.sqrt (2 * p * (1 - p) * K + K ^ 2 * (1 - p) ^ 2) <
        Real.sqrt (2 * p * K + K ^ 2) :=
    Real.sqrt_lt_sqrt (by positivity) hrad_lt
  linarith

/-- Non-strict universal dominance `refinedTolstikhinSeldinBound p K ≤ refinedPinskerBound p K`
for $p \ge 0$ and $K \ge 0$. -/
theorem refinedTolstikhinSeldinBound_le_refinedPinskerBound {p K : ℝ} (hp : 0 ≤ p) (hK : 0 ≤ K) :
    refinedTolstikhinSeldinBound p K ≤ refinedPinskerBound p K := by
  rw [refinedTolstikhinSeldinBound_def, refinedPinskerBound_eq_add_sqrt hp hK]
  gcongr
  linarith [sq_nonneg K]

/-- Strict universal dominance `refinedTolstikhinSeldinBound p K < refinedPinskerBound p K` for
$p \ge 0$ and $K > 0$ (Section 3.2). -/
theorem refinedTolstikhinSeldinBound_lt_refinedPinskerBound {p K : ℝ} (hp : 0 ≤ p) (hK : 0 < K) :
    refinedTolstikhinSeldinBound p K < refinedPinskerBound p K := by
  rw [refinedTolstikhinSeldinBound_def, refinedPinskerBound_eq_add_sqrt hp hK.le]
  have hsqrt_lt : Real.sqrt (2 * p * K) < Real.sqrt (2 * p * K + K ^ 2) :=
    Real.sqrt_lt_sqrt (by positivity) (by linarith [sq_pos_of_pos hK])
  linarith

/-- Non-strict universal dominance `refinedTolstikhinSeldinBound p K ≤ tolstikhinSeldinBound p K`
for $K \ge 0$. -/
theorem refinedTolstikhinSeldinBound_le_tolstikhinSeldinBound (p : ℝ) {K : ℝ} (hK : 0 ≤ K) :
    refinedTolstikhinSeldinBound p K ≤ tolstikhinSeldinBound p K := by
  rw [refinedTolstikhinSeldinBound_def, tolstikhinSeldinBound_def]
  linarith

/-- Strict universal dominance `refinedTolstikhinSeldinBound p K < tolstikhinSeldinBound p K` for
$K > 0$ (Section 3.2). -/
theorem refinedTolstikhinSeldinBound_lt_tolstikhinSeldinBound (p : ℝ) {K : ℝ} (hK : 0 < K) :
    refinedTolstikhinSeldinBound p K < tolstikhinSeldinBound p K := by
  rw [refinedTolstikhinSeldinBound_def, tolstikhinSeldinBound_def]
  linarith

/-- Three-bound reduction (Figure 2, `inputs/sec3_2.tex`): for $p \ge 0$ and $K \ge 0$, the minimum
of all five closed-form bounds equals the minimum of Classic Pinsker, Tighter Refined Pinsker (TRP),
and Refined Tolstikhin–Seldin (RTS). -/
theorem min_fiveBounds_eq_min_threeBounds {p K : ℝ} (hp0 : 0 ≤ p) (hK : 0 ≤ K) :
    min (classicPinskerBound p K) (min (refinedPinskerBound p K)
      (min (tolstikhinSeldinBound p K)
        (min (tighterRefinedPinskerBound p K) (refinedTolstikhinSeldinBound p K)))) =
      min (classicPinskerBound p K)
        (min (tighterRefinedPinskerBound p K) (refinedTolstikhinSeldinBound p K)) := by
  have htrp := tighterRefinedPinskerBound_le_refinedPinskerBound hp0 hK
  have hrts := refinedTolstikhinSeldinBound_le_tolstikhinSeldinBound p hK
  refine le_antisymm ?_ ?_
  · refine le_min (min_le_left _ _) (le_min ?_ ?_)
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _)))
  · refine le_min (min_le_left _ _) (le_min ?_ (le_min ?_ (min_le_right _ _)))
    · exact (min_le_right _ _).trans ((min_le_left _ _).trans htrp)
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans hrts)

/-- At $p = 0$ with $K \ge 0$, `refinedTolstikhinSeldinBound 0 K = K`. -/
theorem refinedTolstikhinSeldinBound_zero_left {K : ℝ} :
    refinedTolstikhinSeldinBound 0 K = K := by
  simp [refinedTolstikhinSeldinBound_def]

/-- At $p = 0$ with $K \ge 0$, `tighterRefinedPinskerBound 0 K = 2 * K`. -/
theorem tighterRefinedPinskerBound_zero_left {K : ℝ} (hK : 0 ≤ K) :
    tighterRefinedPinskerBound 0 K = 2 * K := by
  rw [tighterRefinedPinskerBound_eq_add_sqrt le_rfl zero_le_one hK]
  simp [Real.sqrt_sq hK]
  ring

/-- Along the boundary $p = 0$, RTS strictly beats TRP for every $K > 0$. -/
theorem refinedTolstikhinSeldinBound_zero_left_lt_trp {K : ℝ} (hK : 0 < K) :
    refinedTolstikhinSeldinBound 0 K < tighterRefinedPinskerBound 0 K := by
  rw [refinedTolstikhinSeldinBound_zero_left, tighterRefinedPinskerBound_zero_left hK.le]
  linarith

/-- Along the boundary $p = 0$ for $K > 0$, RTS strictly beats Classic Pinsker iff $K < 1/2$. -/
theorem refinedTolstikhinSeldinBound_zero_left_lt_classicPinsker_iff {K : ℝ} (hK : 0 < K) :
    refinedTolstikhinSeldinBound 0 K < classicPinskerBound 0 K ↔ K < 1 / 2 := by
  rw [refinedTolstikhinSeldinBound_zero_left, classicPinskerBound_def, zero_add,
    Real.lt_sqrt hK.le]
  constructor <;> intro h <;> nlinarith

/-- **Large-$K$ Classic Pinsker dominance**: for any $p \in \mathbb{R}$ and $K > 1/2$, Classic
Pinsker strictly outperforms RTS (and hence also PBQ and TS when $p \ge 0$). -/
theorem classicPinskerBound_lt_refinedTolstikhinSeldinBound_of_half_lt (p : ℝ) {K : ℝ}
    (hK : 1 / 2 < K) :
    classicPinskerBound p K < refinedTolstikhinSeldinBound p K := by
  rw [classicPinskerBound_def, refinedTolstikhinSeldinBound_def]
  have hsqrt : Real.sqrt (K / 2) < K := by
    rw [Real.sqrt_lt' (by linarith)]
    nlinarith
  linarith [Real.sqrt_nonneg (2 * p * K)]

/-- **Exact Figure 2 boundary between TRP and Classic Pinsker**: for $p \in [0, 1)$ and $K > 0$,
`tighterRefinedPinskerBound p K < classicPinskerBound p K ↔
  4 * (1 - p) * tighterRefinedPinskerBound p K < 1`. -/
theorem tighterRefinedPinskerBound_lt_classicPinskerBound_iff {p K : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p < 1) (hK : 0 < K) :
    tighterRefinedPinskerBound p K < classicPinskerBound p K ↔
      4 * (1 - p) * tighterRefinedPinskerBound p K < 1 := by
  let q_trp := tighterRefinedPinskerBound p K
  let q_cp := classicPinskerBound p K
  have htrp_gt : p < q_trp := by
    dsimp [q_trp]
    rw [tighterRefinedPinskerBound_eq_add_sqrt hp0 hp1.le hK.le]
    have h1p : 0 < 1 - p := sub_pos.mpr hp1
    linarith [mul_pos h1p hK, Real.sqrt_nonneg (2 * p * (1 - p) * K + K ^ 2 * (1 - p) ^ 2)]
  have hcp_gt : p < q_cp := by
    dsimp [q_cp]
    rw [classicPinskerBound_def]
    linarith [Real.sqrt_pos.mpr (by linarith : 0 < K / 2)]
  have htrp_pos : 0 < q_trp := hp0.trans_lt htrp_gt
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp1
  have htrp_eq : trpLowerBound p q_trp = K := trpLowerBound_tighterRefinedPinskerBound hp0 hp1 hK.le
  have hcp_eq : 2 * (q_cp - p) ^ 2 = K := two_mul_sq_sub_classicPinskerBound p hK.le
  have hdiff_iff : q_trp < q_cp ↔ 2 * (q_trp - p) ^ 2 < K := by
    rw [← hcp_eq]
    constructor <;> intro h <;> nlinarith
  rw [hdiff_iff]
  nth_rw 1 [← htrp_eq]
  rw [trpLowerBound_def, lt_div_iff₀ (by positivity)]
  have hsq : 0 < (q_trp - p) ^ 2 := sq_pos_of_pos (sub_pos.mpr htrp_gt)
  constructor <;> intro h <;> nlinarith

/-- **Large-$p$ TRP dominance over Classic Pinsker (Figure 2 right green wedge)**: whenever
$p \in (3/4, 1)$, $K > 0$, and the TRP bound is non-vacuous ($\mathrm{TRP}(p, K) \le 1$), TRP is
strictly tighter than Classic Pinsker. -/
theorem tighterRefinedPinskerBound_lt_classicPinskerBound_of_three_quarters_lt {p K : ℝ}
    (hp34 : 3 / 4 < p) (hp1 : p < 1) (hK : 0 < K)
    (hle1 : tighterRefinedPinskerBound p K ≤ 1) :
    tighterRefinedPinskerBound p K < classicPinskerBound p K := by
  rw [tighterRefinedPinskerBound_lt_classicPinskerBound_iff (by linarith) hp1 hK]
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp1
  have htrp_pos : 0 < tighterRefinedPinskerBound p K :=
    lt_of_lt_of_le (by linarith) (le_tighterRefinedPinskerBound hp1.le hK.le)
  nlinarith

/-- **Large-$p$ TRP dominance over RTS (Figure 2 right green wedge)**: whenever $p \in [1/2, 1)$,
$K > 0$, and the TRP bound is non-vacuous ($\mathrm{TRP}(p, K) \le 1$), TRP is strictly tighter
than RTS. -/
theorem tighterRefinedPinskerBound_lt_refinedTolstikhinSeldinBound_of_half_le {p K : ℝ}
    (hp12 : 1 / 2 ≤ p) (hp1 : p < 1) (hK : 0 < K)
    (hle1 : tighterRefinedPinskerBound p K ≤ 1) :
    tighterRefinedPinskerBound p K < refinedTolstikhinSeldinBound p K := by
  have hp0 : 0 ≤ p := by linarith
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp1
  rw [tighterRefinedPinskerBound_eq_add_sqrt hp0 hp1.le hK.le, refinedTolstikhinSeldinBound_def]
  have htrp_lb : p + (1 - p) * K ≤ 1 := by
    have hsq := Real.sqrt_nonneg (2 * p * (1 - p) * K + K ^ 2 * (1 - p) ^ 2)
    rw [tighterRefinedPinskerBound_eq_add_sqrt hp0 hp1.le hK.le] at hle1
    linarith
  have hK1 : K ≤ 1 := by
    have hmul : (1 - p) * K ≤ (1 - p) * 1 := by linarith
    exact le_of_mul_le_mul_left hmul h1p_pos
  have h1p_le : 1 - p ≤ 1 / 2 := by linarith
  have hdiff : K * (1 - p) ^ 2 < 2 * p ^ 2 := by
    have hleft : K * (1 - p) ^ 2 ≤ 1 / 4 := by nlinarith
    have hright : 1 / 2 ≤ 2 * p ^ 2 := by nlinarith
    linarith
  have hrad_lt : 2 * p * (1 - p) * K + K ^ 2 * (1 - p) ^ 2 < 2 * p * K := by
    have hmul : K * (K * (1 - p) ^ 2) < K * (2 * p ^ 2) := mul_lt_mul_of_pos_left hdiff hK
    linarith
  have hsqrt_lt :
      Real.sqrt (2 * p * (1 - p) * K + K ^ 2 * (1 - p) ^ 2) < Real.sqrt (2 * p * K) :=
    Real.sqrt_lt_sqrt (by positivity) hrad_lt
  have hlin : (1 - p) * K < K := by nlinarith
  linarith

/-- **Large-$p$ TRP universal strict-tightness regime (Figure 2 right green wedge)**: whenever
$p \in (3/4, 1)$, $K > 0$, and the TRP bound is non-vacuous ($\mathrm{TRP}(p, K) \le 1$), TRP is
strictly tighter than Classic Pinsker, PBQ, TS, and RTS simultaneously. -/
theorem tighterRefinedPinskerBound_strictly_tightest_of_three_quarters_lt {p K : ℝ}
    (hp34 : 3 / 4 < p) (hp1 : p < 1) (hK : 0 < K)
    (hle1 : tighterRefinedPinskerBound p K ≤ 1) :
    tighterRefinedPinskerBound p K < classicPinskerBound p K ∧
      tighterRefinedPinskerBound p K < refinedPinskerBound p K ∧
      tighterRefinedPinskerBound p K < tolstikhinSeldinBound p K ∧
      tighterRefinedPinskerBound p K < refinedTolstikhinSeldinBound p K := by
  have hp0 : 0 < p := by linarith
  have hp12 : 1 / 2 ≤ p := by linarith
  have hcp :=
    tighterRefinedPinskerBound_lt_classicPinskerBound_of_three_quarters_lt hp34 hp1 hK hle1
  have hpbq := tighterRefinedPinskerBound_lt_refinedPinskerBound hp0 hp1 hK
  have hrts :=
    tighterRefinedPinskerBound_lt_refinedTolstikhinSeldinBound_of_half_le hp12 hp1 hK hle1
  have hts := hrts.trans (refinedTolstikhinSeldinBound_lt_tolstikhinSeldinBound p hK)
  exact ⟨hcp, hpbq, hts, hrts⟩

/-- **Figure 1(b) large-empirical-risk ordering** (`images/large_error_inv.png`, `p = 1/5`,
`K = 1/10`): `binaryKLInv ≤ CP < TRP < RTS < PBQ < TS`. -/
theorem fig1_large_error_ordering :
    let pu : unitInterval := ⟨1 / 5, by norm_num, by norm_num⟩
    binaryKLInv pu (1 / 10) ≤ classicPinskerBound (1 / 5) (1 / 10) ∧
      classicPinskerBound (1 / 5) (1 / 10) < tighterRefinedPinskerBound (1 / 5) (1 / 10) ∧
      tighterRefinedPinskerBound (1 / 5) (1 / 10) <
        refinedTolstikhinSeldinBound (1 / 5) (1 / 10) ∧
      refinedTolstikhinSeldinBound (1 / 5) (1 / 10) < refinedPinskerBound (1 / 5) (1 / 10) ∧
      refinedPinskerBound (1 / 5) (1 / 10) < tolstikhinSeldinBound (1 / 5) (1 / 10) := by
  refine ⟨binaryKLInv_le_classicPinskerBound _ (by norm_num), ?_, ?_, ?_, ?_⟩
  · rw [classicPinskerBound_def,
      tighterRefinedPinskerBound_eq_add_sqrt (by norm_num) (by norm_num) (by norm_num)]
    have h1 : Real.sqrt (1 / 10 / 2 : ℝ) < 23 / 100 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have h2 : (19 / 100 : ℝ) <
        Real.sqrt (2 * (1 / 5) * (1 - 1 / 5) * (1 / 10) + (1 / 10) ^ 2 * (1 - 1 / 5) ^ 2) :=
      Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith
  · rw [tighterRefinedPinskerBound_eq_add_sqrt (by norm_num) (by norm_num) (by norm_num),
      refinedTolstikhinSeldinBound_def]
    have h1 :
        Real.sqrt (2 * (1 / 5) * (1 - 1 / 5) * (1 / 10) + (1 / 10) ^ 2 * (1 - 1 / 5) ^ 2) <
          1 / 5 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have h2 : Real.sqrt (2 * (1 / 5) * (1 / 10) : ℝ) = 1 / 5 := by
      rw [show (2 * (1 / 5) * (1 / 10) : ℝ) = (1 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  · exact refinedTolstikhinSeldinBound_lt_refinedPinskerBound (by norm_num) (by norm_num)
  · rw [refinedPinskerBound_eq_add_sqrt (by norm_num) (by norm_num), tolstikhinSeldinBound_def]
    have h1 : Real.sqrt (2 * (1 / 5) * (1 / 10) + (1 / 10) ^ 2 : ℝ) < 1 / 4 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have h2 : Real.sqrt (2 * (1 / 5) * (1 / 10) : ℝ) = 1 / 5 := by
      rw [show (2 * (1 / 5) * (1 / 10) : ℝ) = (1 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith

/-- Concrete small-`p`, small-`K` witness in `(0, 1/4)^2` (at `p = 1/50`, `K = 1/20`) where
Refined Tolstikhin–Seldin (RTS) is strictly tighter than all four other bounds (and below `1`). -/
theorem exists_refinedTolstikhinSeldinBound_strictly_tightest :
    ∃ p ∈ Ioo (0 : ℝ) (1 / 4), ∃ K ∈ Ioo (0 : ℝ) (1 / 4),
      refinedTolstikhinSeldinBound p K < 1 ∧
      refinedTolstikhinSeldinBound p K < classicPinskerBound p K ∧
      refinedTolstikhinSeldinBound p K < refinedPinskerBound p K ∧
      refinedTolstikhinSeldinBound p K < tolstikhinSeldinBound p K ∧
      refinedTolstikhinSeldinBound p K < tighterRefinedPinskerBound p K := by
  refine ⟨1 / 50, by norm_num, 1 / 20, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · rw [refinedTolstikhinSeldinBound_def]
    have hs : Real.sqrt (2 * (1 / 50) * (1 / 20)) < 1 / 10 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith
  · rw [refinedTolstikhinSeldinBound_def, classicPinskerBound_def]
    have h1 : Real.sqrt (2 * (1 / 50) * (1 / 20)) < 9 / 200 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have h2 : (3 / 20 : ℝ) < Real.sqrt (1 / 20 / 2) :=
      Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith
  · exact refinedTolstikhinSeldinBound_lt_refinedPinskerBound (by norm_num) (by norm_num)
  · exact refinedTolstikhinSeldinBound_lt_tolstikhinSeldinBound _ (by norm_num)
  · rw [refinedTolstikhinSeldinBound_def,
      tighterRefinedPinskerBound_eq_add_sqrt (by norm_num) (by norm_num) (by norm_num)]
    have h1 : Real.sqrt (2 * (1 / 50) * (1 / 20)) < 9 / 200 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have h2 : (3 / 50 : ℝ) <
        Real.sqrt (2 * (1 / 50) * (1 - 1 / 50) * (1 / 20) + (1 / 20) ^ 2 * (1 - 1 / 50) ^ 2) :=
      Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith

/-- Concrete witness in the small-`p`, small-`K` regime `(0, 1/4)^2` (`p = 1/10`, `K = 1/50`)
where Tighter Refined Pinsker (TRP) is strictly tighter than all four other bounds (and `< 1`). -/
theorem exists_tighterRefinedPinskerBound_strictly_tightest_small :
    ∃ p ∈ Ioo (0 : ℝ) (1 / 4), ∃ K ∈ Ioo (0 : ℝ) (1 / 4),
      tighterRefinedPinskerBound p K < 1 ∧
      tighterRefinedPinskerBound p K < classicPinskerBound p K ∧
      tighterRefinedPinskerBound p K < refinedPinskerBound p K ∧
      tighterRefinedPinskerBound p K < tolstikhinSeldinBound p K ∧
      tighterRefinedPinskerBound p K < refinedTolstikhinSeldinBound p K := by
  refine ⟨1 / 10, by norm_num, 1 / 50, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · rw [tighterRefinedPinskerBound_eq_add_sqrt (by norm_num) (by norm_num) (by norm_num)]
    have hrad :
        Real.sqrt (2 * (1 / 10) * (1 - 1 / 10) * (1 / 50) + (1 / 50) ^ 2 * (1 - 1 / 10) ^ 2) <
          1 / 10 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith
  · rw [tighterRefinedPinskerBound_eq_add_sqrt (by norm_num) (by norm_num) (by norm_num),
      classicPinskerBound_def]
    have hcp : Real.sqrt (1 / 50 / 2) = 1 / 10 := by
      rw [show (1 / 50 / 2 : ℝ) = (1 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hrad :
        Real.sqrt (2 * (1 / 10) * (1 - 1 / 10) * (1 / 50) + (1 / 50) ^ 2 * (1 - 1 / 10) ^ 2) <
          41 / 500 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith
  · exact tighterRefinedPinskerBound_lt_refinedPinskerBound
      (by norm_num) (by norm_num) (by norm_num)
  · have hrts_ts : refinedTolstikhinSeldinBound (1 / 10) (1 / 50) <
        tolstikhinSeldinBound (1 / 10) (1 / 50) :=
      refinedTolstikhinSeldinBound_lt_tolstikhinSeldinBound _ (by norm_num)
    have htrp_rts : tighterRefinedPinskerBound (1 / 10) (1 / 50) <
        refinedTolstikhinSeldinBound (1 / 10) (1 / 50) := by
      rw [tighterRefinedPinskerBound_eq_add_sqrt (by norm_num) (by norm_num) (by norm_num),
        refinedTolstikhinSeldinBound_def]
      have hrad :
          Real.sqrt (2 * (1 / 10) * (1 - 1 / 10) * (1 / 50) + (1 / 50) ^ 2 * (1 - 1 / 10) ^ 2) <
            Real.sqrt (2 * (1 / 10) * (1 / 50)) :=
        Real.sqrt_lt_sqrt (by positivity) (by norm_num)
      linarith
    exact htrp_rts.trans hrts_ts
  · rw [tighterRefinedPinskerBound_eq_add_sqrt (by norm_num) (by norm_num) (by norm_num),
      refinedTolstikhinSeldinBound_def]
    have hrad :
        Real.sqrt (2 * (1 / 10) * (1 - 1 / 10) * (1 / 50) + (1 / 50) ^ 2 * (1 - 1 / 10) ^ 2) <
          Real.sqrt (2 * (1 / 10) * (1 / 50)) :=
      Real.sqrt_lt_sqrt (by positivity) (by norm_num)
    linarith

/-- Concrete witness in the large-`p` regime `p ∈ (3/4, 1)` (`p = 9/10`, `K = 1/200`) where
Tighter Refined Pinsker (TRP) is strictly tighter than all four other bounds (and `< 1`). -/
theorem exists_tighterRefinedPinskerBound_strictly_tightest_large :
    ∃ p ∈ Ioo (3 / 4 : ℝ) 1, ∃ K ∈ Ioo (0 : ℝ) 1,
      tighterRefinedPinskerBound p K < 1 ∧
      tighterRefinedPinskerBound p K < classicPinskerBound p K ∧
      tighterRefinedPinskerBound p K < refinedPinskerBound p K ∧
      tighterRefinedPinskerBound p K < tolstikhinSeldinBound p K ∧
      tighterRefinedPinskerBound p K < refinedTolstikhinSeldinBound p K := by
  have hlt1 : tighterRefinedPinskerBound (9 / 10) (1 / 200) < 1 := by
    rw [tighterRefinedPinskerBound_eq_add_sqrt (by norm_num) (by norm_num) (by norm_num)]
    have hrad :
        Real.sqrt (2 * (9 / 10) * (1 - 9 / 10) * (1 / 200) +
          (1 / 200) ^ 2 * (1 - 9 / 10) ^ 2) < 9 / 100 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith
  have hall := tighterRefinedPinskerBound_strictly_tightest_of_three_quarters_lt
    (p := 9 / 10) (K := 1 / 200) (by norm_num) (by norm_num) (by norm_num) hlt1.le
  exact ⟨9 / 10, by norm_num, 1 / 200, by norm_num, hlt1, hall⟩

/-- Concrete witness in $(0, 1)^2$ ($p = 1/2$, $K = 1/50$) where Classic Pinsker is strictly
tighter than all four other bounds (and strictly below $1$). -/
theorem exists_classicPinskerBound_strictly_tightest :
    ∃ p ∈ Ioo (0 : ℝ) 1, ∃ K ∈ Ioo (0 : ℝ) 1,
      classicPinskerBound p K < 1 ∧
      classicPinskerBound p K < refinedPinskerBound p K ∧
      classicPinskerBound p K < tolstikhinSeldinBound p K ∧
      classicPinskerBound p K < tighterRefinedPinskerBound p K ∧
      classicPinskerBound p K < refinedTolstikhinSeldinBound p K := by
  refine ⟨1 / 2, by norm_num, 1 / 50, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · rw [classicPinskerBound_def, show (1 / 50 / 2 : ℝ) = (1 / 10) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  · have htrp_pbq := tighterRefinedPinskerBound_lt_refinedPinskerBound
      (p := 1 / 2) (K := 1 / 50) (by norm_num) (by norm_num) (by norm_num)
    have hcp_trp : classicPinskerBound (1 / 2) (1 / 50) <
        tighterRefinedPinskerBound (1 / 2) (1 / 50) := by
      rw [classicPinskerBound_def,
        tighterRefinedPinskerBound_eq_add_sqrt (by norm_num) (by norm_num) (by norm_num),
        show (1 / 50 / 2 : ℝ) = (1 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hrad : (1 / 10 : ℝ) <
          Real.sqrt (2 * (1 / 2) * (1 - 1 / 2) * (1 / 50) + (1 / 50) ^ 2 * (1 - 1 / 2) ^ 2) :=
        Real.lt_sqrt_of_sq_lt (by norm_num)
      linarith
    exact hcp_trp.trans htrp_pbq
  · have hrts_ts := refinedTolstikhinSeldinBound_lt_tolstikhinSeldinBound (1 / 2) (K := 1 / 50)
      (by norm_num)
    have hcp_rts : classicPinskerBound (1 / 2) (1 / 50) <
        refinedTolstikhinSeldinBound (1 / 2) (1 / 50) := by
      rw [classicPinskerBound_def, refinedTolstikhinSeldinBound_def,
        show (1 / 50 / 2 : ℝ) = (1 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hrad : (1 / 10 : ℝ) < Real.sqrt (2 * (1 / 2) * (1 / 50)) :=
        Real.lt_sqrt_of_sq_lt (by norm_num)
      linarith
    exact hcp_rts.trans hrts_ts
  · rw [classicPinskerBound_def,
      tighterRefinedPinskerBound_eq_add_sqrt (by norm_num) (by norm_num) (by norm_num),
      show (1 / 50 / 2 : ℝ) = (1 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hrad : (1 / 10 : ℝ) <
        Real.sqrt (2 * (1 / 2) * (1 - 1 / 2) * (1 / 50) + (1 / 50) ^ 2 * (1 - 1 / 2) ^ 2) :=
      Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith
  · rw [classicPinskerBound_def, refinedTolstikhinSeldinBound_def,
      show (1 / 50 / 2 : ℝ) = (1 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hrad : (1 / 10 : ℝ) < Real.sqrt (2 * (1 / 2) * (1 / 50)) :=
      Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith

/-- Non-dominance between Tolstikhin–Seldin (TS) and Classic Pinsker (Section 2.1.3): depending
on $(p, K)$, either bound can strictly outperform the other. -/
theorem exists_tolstikhinSeldinBound_vs_classicPinskerBound_split :
    (∃ p ∈ Ioo (0 : ℝ) 1, ∃ K ∈ Ioo (0 : ℝ) 1,
      tolstikhinSeldinBound p K < classicPinskerBound p K) ∧
    (∃ p ∈ Ioo (0 : ℝ) 1, ∃ K ∈ Ioo (0 : ℝ) 1,
      classicPinskerBound p K < tolstikhinSeldinBound p K) := by
  refine ⟨⟨1 / 50, by norm_num, 1 / 20, by norm_num, ?_⟩,
    ⟨1 / 2, by norm_num, 1 / 50, by norm_num, ?_⟩⟩
  · rw [tolstikhinSeldinBound_def, classicPinskerBound_def]
    have h1 : Real.sqrt (2 * (1 / 50) * (1 / 20)) < 9 / 200 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have h2 : (3 / 20 : ℝ) < Real.sqrt (1 / 20 / 2) :=
      Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith
  · rw [classicPinskerBound_def, tolstikhinSeldinBound_def,
      show (1 / 50 / 2 : ℝ) = (1 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hrad : (1 / 10 : ℝ) < Real.sqrt (2 * (1 / 2) * (1 / 50)) :=
      Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith

end DominanceAndRegimes

end Papers.arxiv_2510_07935
