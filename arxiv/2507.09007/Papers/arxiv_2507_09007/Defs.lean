module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Martin, "Possibilistic inferential
   models: a review", arXiv:2507.09007 (v2), https://arxiv.org/abs/2507.09007, DOI:
   https://doi.org/10.1080/01621459.2025.2606127. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.InferentialModel.Possibility
public import PaperLib.Statistics.Resampling.Bootstrap
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.GroupTheory.Perm.Fin

/-!
# Core Definitions for Possibilistic Inferential Models

This module defines the shared statistical and possibility-theoretic constructions for
possibilistic inferential models (IMs), stated on canonical `MeasureTheory.Measure`,
`MeasureTheory.ProbabilityMeasure`, and `ProbabilityTheory` carriers:

1. **False confidence rate and imprecise probability envelopes**: `lowerProbFCR`,
   `falseConfidenceRate`, `impreciseLowerProb`, and `impreciseUpperProb`.
2. **Relative-likelihood possibilistic IM construction**: `relativeLikelihood`,
   `possibilisticIMContour`, `possibilisticIMUpper`, `possibilisticIMLower`, `imConfidenceSet`, and
   `imStrongCut`.
3. **Sampling-based calibration predicates**: `IsStronglyValidContour`, `IsValidUpperIM`, and
   `IsUniformlyValidUpperIM`, together with pointwise characterizations on probability families.
4. **Marginal, functional, risk-minimizer, and conformal predictive IMs**:
   `extensionMarginalContour`, `relativeProfileLikelihood`, `profileMarginalContour`,
   `oracleProfileContourFull`, `oracleProfileContourSplit`, `functionalIMContour`,
   `populationRisk`, `empiricalRisk`, `empiricalRiskRanking`, `bootstrapRiskContour`,
   `IsFirstArgSymmetric`, `supPredictiveContour`, `permPredictiveContour`, and
   `conformalPredictiveContour`.

## Main declarations

- `Papers.arxiv_2507_09007.lowerProbFCR`, `Papers.arxiv_2507_09007.falseConfidenceRate`
- `Papers.arxiv_2507_09007.impreciseLowerProb`, `Papers.arxiv_2507_09007.impreciseUpperProb`
- `Papers.arxiv_2507_09007.relativeLikelihood`,
  `Papers.arxiv_2507_09007.possibilisticIMContour`,
  `Papers.arxiv_2507_09007.possibilisticIMUpper`,
  `Papers.arxiv_2507_09007.possibilisticIMLower`,
  `Papers.arxiv_2507_09007.imConfidenceSet`, `Papers.arxiv_2507_09007.imStrongCut`
- `Papers.arxiv_2507_09007.IsStronglyValidContour`,
  `Papers.arxiv_2507_09007.IsValidUpperIM`,
  `Papers.arxiv_2507_09007.IsUniformlyValidUpperIM`
- `Papers.arxiv_2507_09007.extensionMarginalContour`,
  `Papers.arxiv_2507_09007.relativeProfileLikelihood`,
  `Papers.arxiv_2507_09007.profileMarginalContour`,
  `Papers.arxiv_2507_09007.oracleProfileContourFull`,
  `Papers.arxiv_2507_09007.oracleProfileContourSplit`
- `Papers.arxiv_2507_09007.functionalIMContour`,
  `Papers.arxiv_2507_09007.populationRisk`, `Papers.arxiv_2507_09007.empiricalRisk`,
  `Papers.arxiv_2507_09007.empiricalRiskRanking`,
  `Papers.arxiv_2507_09007.bootstrapRiskContour`
- `Papers.arxiv_2507_09007.IsFirstArgSymmetric`,
  `Papers.arxiv_2507_09007.supPredictiveContour`,
  `Papers.arxiv_2507_09007.permPredictiveContour`,
  `Papers.arxiv_2507_09007.conformalPredictiveContour`

## Source correspondence

Corresponds to `imreview.tex` (`arXiv:2507.09007v2`):
- Section 2.4, Eq. (1), and Section 3.3.1 Corollary 2 (`imreview.tex:268-271, 490`):
  `lowerProbFCR`, `falseConfidenceRate`.
- Section 2.5 (`imreview.tex:359-361`): `impreciseLowerProb`, `impreciseUpperProb`.
- Section 3.2, Eqs. (2)–(3) (`imreview.tex:406-423`): `relativeLikelihood`,
  `possibilisticIMContour`, `possibilisticIMUpper`, `possibilisticIMLower`.
- Section 3.3.1, Eqs. (4)–(6), and Appendix C Remark 2 (`imreview.tex:452-494, 999-1004`):
  `IsStronglyValidContour`, `imConfidenceSet`, `imStrongCut`, `IsValidUpperIM`,
  `IsUniformlyValidUpperIM`.
- Section 5, Eqs. (12)–(13), and Trick 2 (`imreview.tex:708-731, 758-773`):
  `extensionMarginalContour`, `relativeProfileLikelihood`, `profileMarginalContour`,
  `oracleProfileContourFull`, `oracleProfileContourSplit`.
- Section 6, Eqs. (14)–(15) (`imreview.tex:797-859`): `functionalIMContour`, `populationRisk`,
  `empiricalRisk`, `empiricalRiskRanking`, `bootstrapRiskContour`, `IsFirstArgSymmetric`,
  `supPredictiveContour`, `permPredictiveContour`, `conformalPredictiveContour`.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_09007

open MeasureTheory ProbabilityTheory Set

/-! ### 1. False Confidence Rate and Imprecise Probability Envelopes -/

section FalseConfidenceAndImprecise

variable {D Z TT : Type*}

/-- The false confidence rate associated with a general data-dependent lower probability
`lowerProb : Z → Set TT → ℝ` at threshold `α` and hypothesis `H ⊆ TT`, defined as
`sup_{θ ∉ H} P_θ{ lowerProb Z H > 1 - α }`. -/
def lowerProbFCR [MeasurableSpace Z] (P : TT → Measure Z) (lowerProb : Z → Set TT → ℝ)
    (α : ℝ) (H : Set TT) : ℝ :=
  sSup ((fun θ : TT ↦ (P θ).real {z : Z | 1 - α < lowerProb z H}) '' Hᶜ)

/-- Unfolding formula for `lowerProbFCR`. -/
lemma lowerProbFCR_def [MeasurableSpace Z] (P : TT → Measure Z) (lowerProb : Z → Set TT → ℝ)
    (α : ℝ) (H : Set TT) :
    lowerProbFCR P lowerProb α H =
      sSup ((fun θ : TT ↦ (P θ).real {z : Z | 1 - α < lowerProb z H}) '' Hᶜ) := by
  rfl

@[simp, grind =]
lemma lowerProbFCR_univ [MeasurableSpace Z] (P : TT → Measure Z) (lowerProb : Z → Set TT → ℝ)
    (α : ℝ) : lowerProbFCR P lowerProb α univ = 0 := by
  simp [lowerProbFCR]

/-- The false confidence rate `FCR_Q(α, H) = sup_{θ ∉ H} P_θ{ Q_Z(H) > 1 - α }` associated with a
data-dependent probability distribution `z ↦ Q z` on `TT`. -/
def falseConfidenceRate [MeasurableSpace Z] [MeasurableSpace TT] (P : TT → Measure Z)
    (Q : Z → Measure TT) (α : ℝ) (H : Set TT) : ℝ :=
  lowerProbFCR P (fun z A ↦ (Q z).real A) α H

/-- Unfolding formula for `falseConfidenceRate`. -/
lemma falseConfidenceRate_def [MeasurableSpace Z] [MeasurableSpace TT] (P : TT → Measure Z)
    (Q : Z → Measure TT) (α : ℝ) (H : Set TT) :
    falseConfidenceRate P Q α H =
      sSup ((fun θ : TT ↦ (P θ).real {z : Z | 1 - α < (Q z).real H}) '' Hᶜ) := by
  rfl

@[simp, grind =]
lemma falseConfidenceRate_eq_lowerProbFCR [MeasurableSpace Z] [MeasurableSpace TT]
    (P : TT → Measure Z) (Q : Z → Measure TT) (α : ℝ) (H : Set TT) :
    falseConfidenceRate P Q α H = lowerProbFCR P (fun z A ↦ (Q z).real A) α H := by
  rfl

/-- Lower probability `inf_{d ∈ 𝒟} P_d(A)` over a family of probability distributions indexed by a
set `𝒟` of candidate data-generating mechanisms (`0` when `𝒟` is empty). -/
def impreciseLowerProb [MeasurableSpace Z] (𝒟 : Set D) (P : D → Measure Z) (A : Set Z) : ℝ :=
  by classical exact if 𝒟.Nonempty then sInf ((fun d : D ↦ (P d).real A) '' 𝒟) else 0

/-- Unfolding formula for `impreciseLowerProb`. -/
lemma impreciseLowerProb_def [MeasurableSpace Z] (𝒟 : Set D) (P : D → Measure Z) (A : Set Z) :
    impreciseLowerProb 𝒟 P A =
      (by classical exact if 𝒟.Nonempty then sInf ((fun d : D ↦ (P d).real A) '' 𝒟) else 0) := by
  rfl

@[simp, grind =]
lemma impreciseLowerProb_of_nonempty [MeasurableSpace Z] {𝒟 : Set D} (h𝒟 : 𝒟.Nonempty)
    (P : D → Measure Z) (A : Set Z) :
    impreciseLowerProb 𝒟 P A = sInf ((fun d : D ↦ (P d).real A) '' 𝒟) := by
  simp [impreciseLowerProb, h𝒟]

@[simp, grind =]
lemma impreciseLowerProb_empty_index [MeasurableSpace Z] (P : D → Measure Z) (A : Set Z) :
    impreciseLowerProb (∅ : Set D) P A = 0 := by
  simp [impreciseLowerProb]

/-- Upper probability `sup_{d ∈ 𝒟} P_d(A)` over a family of probability distributions indexed by a
set `𝒟` of candidate data-generating mechanisms (`0` when `𝒟` is empty). -/
def impreciseUpperProb [MeasurableSpace Z] (𝒟 : Set D) (P : D → Measure Z) (A : Set Z) : ℝ :=
  by classical exact if 𝒟.Nonempty then sSup ((fun d : D ↦ (P d).real A) '' 𝒟) else 0

/-- Unfolding formula for `impreciseUpperProb`. -/
lemma impreciseUpperProb_def [MeasurableSpace Z] (𝒟 : Set D) (P : D → Measure Z) (A : Set Z) :
    impreciseUpperProb 𝒟 P A =
      (by classical exact if 𝒟.Nonempty then sSup ((fun d : D ↦ (P d).real A) '' 𝒟) else 0) := by
  rfl

@[simp, grind =]
lemma impreciseUpperProb_of_nonempty [MeasurableSpace Z] {𝒟 : Set D} (h𝒟 : 𝒟.Nonempty)
    (P : D → Measure Z) (A : Set Z) :
    impreciseUpperProb 𝒟 P A = sSup ((fun d : D ↦ (P d).real A) '' 𝒟) := by
  simp [impreciseUpperProb, h𝒟]

@[simp, grind =]
lemma impreciseUpperProb_empty_index [MeasurableSpace Z] (P : D → Measure Z) (A : Set Z) :
    impreciseUpperProb (∅ : Set D) P A = 0 := by
  simp [impreciseUpperProb]

end FalseConfidenceAndImprecise

/-! ### 2. Likelihood-Based Possibilistic IM Construction and Level Sets -/

section Construction

variable {Z TT : Type*}

/-- The relative likelihood `R(z, θ) = p_θ(z) / sup_ϑ p_ϑ(z)` associated with a likelihood family
`p : TT → Z → ℝ` at observed data `z` and parameter `θ`. -/
def relativeLikelihood (p : TT → Z → ℝ) (z : Z) (θ : TT) : ℝ :=
  ProbabilityTheory.relativeContour (fun ϑ ↦ p ϑ z) θ

/-- Unfolding formula for `relativeLikelihood`. -/
lemma relativeLikelihood_def (p : TT → Z → ℝ) (z : Z) (θ : TT) :
    relativeLikelihood p z θ = p θ z / sSup (Set.range fun ϑ ↦ p ϑ z) := by
  rfl

@[simp, grind =]
lemma relativeLikelihood_eq_relativeContour (p : TT → Z → ℝ) (z : Z) (θ : TT) :
    relativeLikelihood p z θ = ProbabilityTheory.relativeContour (fun ϑ ↦ p ϑ z) θ := by
  rfl

/-- The likelihood-based possibilistic IM contour `π_z(θ) = P_θ{ R(Z, θ) ≤ R(z, θ) }` obtained by
validifying the relative likelihood via the probability-to-possibility transform. -/
def possibilisticIMContour [MeasurableSpace Z] (P : TT → Measure Z) (p : TT → Z → ℝ)
    (z : Z) (θ : TT) : ℝ :=
  ProbabilityTheory.scoreContour P (relativeLikelihood p) z θ

/-- Unfolding formula for `possibilisticIMContour`. -/
lemma possibilisticIMContour_def [MeasurableSpace Z] (P : TT → Measure Z) (p : TT → Z → ℝ)
    (z : Z) (θ : TT) :
    possibilisticIMContour P p z θ =
      (P θ).real {w : Z | relativeLikelihood p w θ ≤ relativeLikelihood p z θ} := by
  rfl

@[simp, grind =]
lemma possibilisticIMContour_eq_scoreContour [MeasurableSpace Z] (P : TT → Measure Z)
    (p : TT → Z → ℝ) (z : Z) (θ : TT) :
    possibilisticIMContour P p z θ =
      ProbabilityTheory.scoreContour P (relativeLikelihood p) z θ := by
  rfl

/-- The possibility measure (upper probability) `Π_z(H) = sup_{θ ∈ H} π_z(θ)` of the
likelihood-based possibilistic IM. -/
def possibilisticIMUpper [MeasurableSpace Z] (P : TT → Measure Z) (p : TT → Z → ℝ)
    (z : Z) (H : Set TT) : ℝ :=
  ProbabilityTheory.possibilityMeasure (possibilisticIMContour P p z) H

/-- Unfolding formula for `possibilisticIMUpper`. -/
lemma possibilisticIMUpper_def [MeasurableSpace Z] (P : TT → Measure Z) (p : TT → Z → ℝ)
    (z : Z) (H : Set TT) :
    possibilisticIMUpper P p z H = sSup (possibilisticIMContour P p z '' H) := by
  rfl

@[simp, grind =]
lemma possibilisticIMUpper_eq_possibilityMeasure [MeasurableSpace Z] (P : TT → Measure Z)
    (p : TT → Z → ℝ) (z : Z) (H : Set TT) :
    possibilisticIMUpper P p z H =
      ProbabilityTheory.possibilityMeasure (possibilisticIMContour P p z) H := by
  rfl

/-- The necessity measure (lower probability) `∐_z(H) = 1 - Π_z(Hᶜ)` conjugate to the
likelihood-based possibilistic IM upper probability. -/
def possibilisticIMLower [MeasurableSpace Z] (P : TT → Measure Z) (p : TT → Z → ℝ)
    (z : Z) (H : Set TT) : ℝ :=
  1 - possibilisticIMUpper P p z Hᶜ

/-- Unfolding formula for `possibilisticIMLower`. -/
lemma possibilisticIMLower_def [MeasurableSpace Z] (P : TT → Measure Z) (p : TT → Z → ℝ)
    (z : Z) (H : Set TT) :
    possibilisticIMLower P p z H = 1 - possibilisticIMUpper P p z Hᶜ := by
  rfl

@[simp, grind =]
lemma possibilisticIMLower_apply [MeasurableSpace Z] (P : TT → Measure Z) (p : TT → Z → ℝ)
    (z : Z) (H : Set TT) :
    possibilisticIMLower P p z H =
      1 - ProbabilityTheory.possibilityMeasure (possibilisticIMContour P p z) Hᶜ := by
  rfl

/-- The weak upper `α`-level set `C_α(z) = {θ ∈ TT | α ≤ π_z(θ)}` of a data-dependent contour
`π : Z → TT → ℝ`. -/
def imConfidenceSet (π : Z → TT → ℝ) (α : ℝ) (z : Z) : Set TT :=
  {θ : TT | α ≤ π z θ}

/-- Unfolding formula for `imConfidenceSet`. -/
lemma imConfidenceSet_def (π : Z → TT → ℝ) (α : ℝ) (z : Z) :
    imConfidenceSet π α z = {θ : TT | α ≤ π z θ} := by
  rfl

@[simp, grind =]
lemma mem_imConfidenceSet_iff {π : Z → TT → ℝ} {α : ℝ} {z : Z} {θ : TT} :
    θ ∈ imConfidenceSet π α z ↔ α ≤ π z θ := by
  rfl

/-- The strong upper `α`-level set `{θ ∈ TT | α < π_z(θ)}` of a data-dependent contour
`π : Z → TT → ℝ`. -/
def imStrongCut (π : Z → TT → ℝ) (α : ℝ) (z : Z) : Set TT :=
  {θ : TT | α < π z θ}

/-- Unfolding formula for `imStrongCut`. -/
lemma imStrongCut_def (π : Z → TT → ℝ) (α : ℝ) (z : Z) :
    imStrongCut π α z = {θ : TT | α < π z θ} := by
  rfl

@[simp, grind =]
lemma mem_imStrongCut_iff {π : Z → TT → ℝ} {α : ℝ} {z : Z} {θ : TT} :
    θ ∈ imStrongCut π α z ↔ α < π z θ := by
  rfl

end Construction

/-! ### 3. Sampling-Based Reliability Predicates -/

section ValidityPredicates

variable {Z TT : Type*} [MeasurableSpace Z]

/-- Strong validity of a data-dependent possibility contour `π`: for every `α ∈ [0, 1]`,
`sup_{θ ∈ TT} P_θ{ π_Z(θ) ≤ α } ≤ α`. -/
def IsStronglyValidContour (P : TT → Measure Z) (π : Z → TT → ℝ) : Prop :=
  ∀ α ∈ Icc (0 : ℝ) 1, sSup (Set.range fun θ : TT ↦ (P θ).real {z : Z | π z θ ≤ α}) ≤ α

/-- Unfolding formula for `IsStronglyValidContour`. -/
lemma isStronglyValidContour_def (P : TT → Measure Z) (π : Z → TT → ℝ) :
    IsStronglyValidContour P π =
      ∀ α ∈ Icc (0 : ℝ) 1, sSup (Set.range fun θ : TT ↦ (P θ).real {z : Z | π z θ ≤ α}) ≤ α := by
  rfl

/-- On a family of probability measures, `IsStronglyValidContour` is equivalent to the pointwise
sublevel bound `(P θ).real {z | π z θ ≤ α} ≤ α` for all `α ∈ [0, 1]` and `θ : TT`. -/
@[simp, grind =]
theorem isStronglyValidContour_iff_forall {P : TT → Measure Z} [∀ θ, IsProbabilityMeasure (P θ)]
    {π : Z → TT → ℝ} :
    IsStronglyValidContour P π ↔
      ∀ α ∈ Icc (0 : ℝ) 1, ∀ θ : TT, (P θ).real {z : Z | π z θ ≤ α} ≤ α := by
  constructor
  · intro h α hα θ
    have hbdd : BddAbove (Set.range fun ϑ : TT ↦ (P ϑ).real {z : Z | π z ϑ ≤ α}) :=
      ⟨1, by rintro _ ⟨ϑ, rfl⟩; exact measureReal_le_one⟩
    exact (le_csSup hbdd ⟨θ, rfl⟩).trans (h α hα)
  · intro h α hα
    rcases isEmpty_or_nonempty TT with hE | hNE
    · rw [Set.range_eq_empty, Real.sSup_empty]
      exact hα.1
    · exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨θ, rfl⟩; exact h α hα θ)

/-- Hypothesis-wise validity of an upper-probability IM `upperProb : Z → Set TT → ℝ`: for every
`α ∈ [0, 1]` and `H ⊆ TT`, `sup_{θ ∈ H} P_θ{ upperProb Z H ≤ α } ≤ α`. -/
def IsValidUpperIM (P : TT → Measure Z) (upperProb : Z → Set TT → ℝ) : Prop :=
  ∀ α ∈ Icc (0 : ℝ) 1, ∀ H : Set TT,
    sSup ((fun θ : TT ↦ (P θ).real {z : Z | upperProb z H ≤ α}) '' H) ≤ α

/-- Unfolding formula for `IsValidUpperIM`. -/
lemma isValidUpperIM_def (P : TT → Measure Z) (upperProb : Z → Set TT → ℝ) :
    IsValidUpperIM P upperProb =
      ∀ α ∈ Icc (0 : ℝ) 1, ∀ H : Set TT,
        sSup ((fun θ : TT ↦ (P θ).real {z : Z | upperProb z H ≤ α}) '' H) ≤ α := by
  rfl

/-- On a family of probability measures, `IsValidUpperIM` is equivalent to the pointwise bound
`(P θ).real {z | upperProb z H ≤ α} ≤ α` for all `α ∈ [0, 1]`, `H ⊆ TT`, and `θ ∈ H`. -/
@[simp, grind =]
theorem isValidUpperIM_iff_forall {P : TT → Measure Z} [∀ θ, IsProbabilityMeasure (P θ)]
    {upperProb : Z → Set TT → ℝ} :
    IsValidUpperIM P upperProb ↔
      ∀ α ∈ Icc (0 : ℝ) 1, ∀ (H : Set TT), ∀ θ ∈ H,
        (P θ).real {z : Z | upperProb z H ≤ α} ≤ α := by
  constructor
  · intro h α hα H θ hθ
    have hbdd : BddAbove ((fun ϑ : TT ↦ (P ϑ).real {z : Z | upperProb z H ≤ α}) '' H) :=
      ⟨1, by rintro _ ⟨ϑ, -, rfl⟩; exact measureReal_le_one⟩
    exact (le_csSup hbdd ⟨θ, hθ, rfl⟩).trans (h α hα H)
  · intro h α hα H
    rcases H.eq_empty_or_nonempty with rfl | hH
    · simpa using hα.1
    · exact csSup_le (hH.image _) (by rintro _ ⟨θ, hθ, rfl⟩; exact h α hα H θ hθ)

/-- Uniform-in-hypotheses validity of an upper-probability IM `upperProb : Z → Set TT → ℝ`: for
every `α ∈ [0, 1]`, `sup_{θ ∈ TT} P_θ{ ∃ H ⊆ TT, θ ∈ H ∧ upperProb Z H ≤ α } ≤ α`. -/
def IsUniformlyValidUpperIM (P : TT → Measure Z) (upperProb : Z → Set TT → ℝ) : Prop :=
  ∀ α ∈ Icc (0 : ℝ) 1,
    sSup (Set.range fun θ : TT ↦
      (P θ).real {z : Z | ∃ H : Set TT, θ ∈ H ∧ upperProb z H ≤ α}) ≤ α

/-- Unfolding formula for `IsUniformlyValidUpperIM`. -/
lemma isUniformlyValidUpperIM_def (P : TT → Measure Z) (upperProb : Z → Set TT → ℝ) :
    IsUniformlyValidUpperIM P upperProb =
      ∀ α ∈ Icc (0 : ℝ) 1,
        sSup (Set.range fun θ : TT ↦
          (P θ).real {z : Z | ∃ H : Set TT, θ ∈ H ∧ upperProb z H ≤ α}) ≤ α := by
  rfl

/-- On a family of probability measures, `IsUniformlyValidUpperIM` is equivalent to the pointwise
simultaneous bound `(P θ).real {z | ∃ H, θ ∈ H ∧ upperProb z H ≤ α} ≤ α`. -/
@[simp, grind =]
theorem isUniformlyValidUpperIM_iff_forall {P : TT → Measure Z} [∀ θ, IsProbabilityMeasure (P θ)]
    {upperProb : Z → Set TT → ℝ} :
    IsUniformlyValidUpperIM P upperProb ↔
      ∀ α ∈ Icc (0 : ℝ) 1, ∀ θ : TT,
        (P θ).real {z : Z | ∃ H : Set TT, θ ∈ H ∧ upperProb z H ≤ α} ≤ α := by
  constructor
  · intro h α hα θ
    have hbdd : BddAbove (Set.range fun ϑ : TT ↦
        (P ϑ).real {z : Z | ∃ H : Set TT, ϑ ∈ H ∧ upperProb z H ≤ α}) :=
      ⟨1, by rintro _ ⟨ϑ, rfl⟩; exact measureReal_le_one⟩
    exact (le_csSup hbdd ⟨θ, rfl⟩).trans (h α hα)
  · intro h α hα
    rcases isEmpty_or_nonempty TT with hE | hNE
    · rw [Set.range_eq_empty, Real.sSup_empty]
      exact hα.1
    · exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨θ, rfl⟩; exact h α hα θ)

end ValidityPredicates

/-! ### 4. Marginal, Functional, Risk-Minimizer, and Conformal Predictive IMs -/

section MarginalAndBeyond

variable {Z TT Phi Lam : Type*}

/-- Extension-based marginal IM contour `π_z^{ex}(φ) = sup_{θ : g(θ) = φ} π_z(θ)` for a feature
`φ = g(θ)` of the full parameter `θ`. -/
def extensionMarginalContour (π : Z → TT → ℝ) (g : TT → Phi) (z : Z) (φ : Phi) : ℝ :=
  sSup (π z '' (g ⁻¹' {φ}))

/-- Unfolding formula for `extensionMarginalContour`. -/
lemma extensionMarginalContour_def (π : Z → TT → ℝ) (g : TT → Phi) (z : Z) (φ : Phi) :
    extensionMarginalContour π g z φ = sSup (π z '' (g ⁻¹' {φ})) := by
  rfl

@[simp, grind =]
lemma extensionMarginalContour_eq_possibilityMeasure (π : Z → TT → ℝ) (g : TT → Phi)
    (z : Z) (φ : Phi) :
    extensionMarginalContour π g z φ = ProbabilityTheory.possibilityMeasure (π z) (g ⁻¹' {φ}) := by
  rfl

/-- Relative profile likelihood `R^{pr}(z, φ) = sup_{θ : g(θ) = φ} R(z, θ)` for a feature
`φ = g(θ)`. -/
def relativeProfileLikelihood (p : TT → Z → ℝ) (g : TT → Phi) (z : Z) (φ : Phi) : ℝ :=
  sSup (relativeLikelihood p z '' (g ⁻¹' {φ}))

/-- Unfolding formula for `relativeProfileLikelihood`. -/
lemma relativeProfileLikelihood_def (p : TT → Z → ℝ) (g : TT → Phi) (z : Z) (φ : Phi) :
    relativeProfileLikelihood p g z φ = sSup (relativeLikelihood p z '' (g ⁻¹' {φ})) := by
  rfl

@[simp, grind =]
lemma relativeProfileLikelihood_eq_possibilityMeasure (p : TT → Z → ℝ) (g : TT → Phi)
    (z : Z) (φ : Phi) :
    relativeProfileLikelihood p g z φ =
      ProbabilityTheory.possibilityMeasure (relativeLikelihood p z) (g ⁻¹' {φ}) := by
  rfl

/-- Profile-based marginal possibilistic IM contour
`π_z^{pr}(φ) = sup_{θ : g(θ) = φ} P_θ{ R^{pr}(Z, φ) ≤ R^{pr}(z, φ) }`. -/
def profileMarginalContour [MeasurableSpace Z] (P : TT → Measure Z) (p : TT → Z → ℝ)
    (g : TT → Phi) (z : Z) (φ : Phi) : ℝ :=
  sSup ((fun θ : TT ↦
    (P θ).real {w : Z | relativeProfileLikelihood p g w φ ≤ relativeProfileLikelihood p g z φ}) ''
    (g ⁻¹' {φ}))

/-- Unfolding formula for `profileMarginalContour`. -/
lemma profileMarginalContour_def [MeasurableSpace Z] (P : TT → Measure Z) (p : TT → Z → ℝ)
    (g : TT → Phi) (z : Z) (φ : Phi) :
    profileMarginalContour P p g z φ =
      sSup ((fun θ : TT ↦
        (P θ).real {w : Z |
          relativeProfileLikelihood p g w φ ≤ relativeProfileLikelihood p g z φ}) ''
        (g ⁻¹' {φ})) := by
  rfl

/-- Full-parameter oracle profile contour
`π_z^{pr,★}(φ) = P_{θ_true}{ R^{pr}(Z, g(θ_true)) ≤ R^{pr}(z, φ) }`. -/
def oracleProfileContourFull [MeasurableSpace Z] (P : TT → Measure Z) (p : TT → Z → ℝ)
    (g : TT → Phi) (θ_true : TT) (z : Z) (φ : Phi) : ℝ :=
  (P θ_true).real {w : Z |
    relativeProfileLikelihood p g w (g θ_true) ≤ relativeProfileLikelihood p g z φ}

/-- Unfolding formula for `oracleProfileContourFull`. -/
lemma oracleProfileContourFull_def [MeasurableSpace Z] (P : TT → Measure Z) (p : TT → Z → ℝ)
    (g : TT → Phi) (θ_true : TT) (z : Z) (φ : Phi) :
    oracleProfileContourFull P p g θ_true z φ =
      (P θ_true).real {w : Z |
        relativeProfileLikelihood p g w (g θ_true) ≤ relativeProfileLikelihood p g z φ} := by
  rfl

/-- Split-parameter oracle profile contour
`π_z^{pr,★}(φ) = P_{(φ, lam_true)}{ R^{pr}(Z, φ) ≤ R^{pr}(z, φ) }` when `Θ = (Φ, Λ)`. -/
def oracleProfileContourSplit [MeasurableSpace Z] (P : Phi × Lam → Measure Z)
    (p : Phi × Lam → Z → ℝ) (lam_true : Lam) (z : Z) (φ : Phi) : ℝ :=
  (P (φ, lam_true)).real {w : Z |
    relativeProfileLikelihood p Prod.fst w φ ≤ relativeProfileLikelihood p Prod.fst z φ}

/-- Unfolding formula for `oracleProfileContourSplit`. -/
lemma oracleProfileContourSplit_def [MeasurableSpace Z] (P : Phi × Lam → Measure Z)
    (p : Phi × Lam → Z → ℝ) (lam_true : Lam) (z : Z) (φ : Phi) :
    oracleProfileContourSplit P p lam_true z φ =
      (P (φ, lam_true)).real {w : Z |
        relativeProfileLikelihood p Prod.fst w φ ≤ relativeProfileLikelihood p Prod.fst z φ} := by
  rfl

/-- Model-free functional possibilistic IM contour
`π_z(θ) = sup_{P ∈ 𝓜 : τ(P) = θ} P{ ρ(Z, θ) ≤ ρ(z, θ) }` associated with a specified model
class `𝓜 : Set (ProbabilityMeasure Z)`, functional `τ`, and ranking function `ρ`. -/
def functionalIMContour [MeasurableSpace Z] (𝓜 : Set (ProbabilityMeasure Z))
    (τ : ProbabilityMeasure Z → TT) (ρ : Z → TT → ℝ) (z : Z) (θ : TT) : ℝ :=
  sSup ((fun P : ProbabilityMeasure Z ↦ (P : Measure Z).real {w : Z | ρ w θ ≤ ρ z θ}) ''
    {P ∈ 𝓜 | τ P = θ})

/-- Unfolding formula for `functionalIMContour`. -/
lemma functionalIMContour_def [MeasurableSpace Z] (𝓜 : Set (ProbabilityMeasure Z))
    (τ : ProbabilityMeasure Z → TT) (ρ : Z → TT → ℝ) (z : Z) (θ : TT) :
    functionalIMContour 𝓜 τ ρ z θ =
      sSup ((fun P : ProbabilityMeasure Z ↦ (P : Measure Z).real {w : Z | ρ w θ ≤ ρ z θ}) ''
        {P ∈ 𝓜 | τ P = θ}) := by
  rfl

/-- Population risk `r(θ) = ∫ ℓ_θ(z) dP(z)` associated with a loss function `ℓ : TT → Z → ℝ`. -/
def populationRisk [MeasurableSpace Z] (P : Measure Z) (ℓ : TT → Z → ℝ) (θ : TT) : ℝ :=
  ∫ z, ℓ θ z ∂P

/-- Unfolding formula for `populationRisk`. -/
lemma populationRisk_def [MeasurableSpace Z] (P : Measure Z) (ℓ : TT → Z → ℝ) (θ : TT) :
    populationRisk P ℓ θ = ∫ z, ℓ θ z ∂P := by
  rfl

@[simp, grind =]
lemma populationRisk_apply [MeasurableSpace Z] (P : Measure Z) (ℓ : TT → Z → ℝ) (θ : TT) :
    populationRisk P ℓ θ = ∫ z, ℓ θ z ∂P := by
  rfl

/-- Empirical risk `r_{z^n}(θ) = n⁻¹ ∑_{i=1}^n ℓ_θ(z_i)` on a sample `z : Fin n → Z`. -/
def empiricalRisk {n : ℕ} (ℓ : TT → Z → ℝ) (z : Fin n → Z) (θ : TT) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ θ (z i)

/-- Unfolding formula for `empiricalRisk`. -/
lemma empiricalRisk_def {n : ℕ} (ℓ : TT → Z → ℝ) (z : Fin n → Z) (θ : TT) :
    empiricalRisk ℓ z θ = (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ θ (z i) := by
  rfl

@[simp, grind =]
lemma empiricalRisk_apply {n : ℕ} (ℓ : TT → Z → ℝ) (z : Fin n → Z) (θ : TT) :
    empiricalRisk ℓ z θ = (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ θ (z i) := by
  rfl

/-- Centered empirical risk ranking `ρ(z^n, θ) = -(r_{z^n}(θ) - r_{z^n}(θ̂_{z^n}))`. -/
def empiricalRiskRanking {n : ℕ} (ℓ : TT → Z → ℝ) (θHat : (Fin n → Z) → TT)
    (z : Fin n → Z) (θ : TT) : ℝ :=
  -(empiricalRisk ℓ z θ - empiricalRisk ℓ z (θHat z))

/-- Unfolding formula for `empiricalRiskRanking`. -/
lemma empiricalRiskRanking_def {n : ℕ} (ℓ : TT → Z → ℝ) (θHat : (Fin n → Z) → TT)
    (z : Fin n → Z) (θ : TT) :
    empiricalRiskRanking ℓ θHat z θ = -(empiricalRisk ℓ z θ - empiricalRisk ℓ z (θHat z)) := by
  rfl

@[simp, grind =]
lemma empiricalRiskRanking_self {n : ℕ} (ℓ : TT → Z → ℝ) (θHat : (Fin n → Z) → TT)
    (z : Fin n → Z) : empiricalRiskRanking ℓ θHat z (θHat z) = 0 := by
  simp [empiricalRiskRanking]

/-- Bootstrap plug-in possibilistic IM contour
`π_{z^n}(θ) = P̂_{z^n}^{⊗ n}{ ρ(Z^n, θ̂_{z^n}) ≤ ρ(z^n, θ) }` for risk minimizers. -/
def bootstrapRiskContour [MeasurableSpace Z] {n : ℕ} [NeZero n] (ℓ : TT → Z → ℝ)
    (θHat : (Fin n → Z) → TT) (z : Fin n → Z) (θ : TT) : ℝ :=
  (ProbabilityTheory.bootstrapSampleLaw (Fin n) z).real {w : Fin n → Z |
    empiricalRiskRanking ℓ θHat w (θHat z) ≤ empiricalRiskRanking ℓ θHat z θ}

/-- Unfolding formula for `bootstrapRiskContour`. -/
lemma bootstrapRiskContour_def [MeasurableSpace Z] {n : ℕ} [NeZero n] (ℓ : TT → Z → ℝ)
    (θHat : (Fin n → Z) → TT) (z : Fin n → Z) (θ : TT) :
    bootstrapRiskContour ℓ θHat z θ =
      (ProbabilityTheory.bootstrapSampleLaw (Fin n) z).real {w : Fin n → Z |
        empiricalRiskRanking ℓ θHat w (θHat z) ≤ empiricalRiskRanking ℓ θHat z θ} := by
  rfl

/-- Symmetry of a predictive conformity ranking `ρ : (Fin n → Z) → Z → ℝ` in its first `n`-tuple
argument under all permutations `σ ∈ Perm (Fin n)`. -/
def IsFirstArgSymmetric {n : ℕ} (ρ : (Fin n → Z) → Z → ℝ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (z : Fin n → Z) (y : Z), ρ (z ∘ σ) y = ρ z y

/-- Unfolding formula for `IsFirstArgSymmetric`. -/
lemma isFirstArgSymmetric_def {n : ℕ} (ρ : (Fin n → Z) → Z → ℝ) :
    IsFirstArgSymmetric ρ =
      ∀ (σ : Equiv.Perm (Fin n)) (z : Fin n → Z) (y : Z), ρ (z ∘ σ) y = ρ z y := by
  rfl

@[simp, grind =]
lemma isFirstArgSymmetric_iff {n : ℕ} {ρ : (Fin n → Z) → Z → ℝ} :
    IsFirstArgSymmetric ρ ↔
      ∀ (σ : Equiv.Perm (Fin n)) (z : Fin n → Z) (y : Z), ρ (z ∘ σ) y = ρ z y := by
  rfl

/-- Unconditional supremum predictive IM contour
`π_{z^n}^†(z_{n+1}) = sup_{P ∈ 𝓜} P{ ρ(Z^n, Z_{n+1}) ≤ ρ(z^n, z_{n+1}) }` over a model class `𝓜`
of joint distributions on `Z^{n+1}`. -/
def supPredictiveContour [MeasurableSpace Z] {n : ℕ}
    (𝓜 : Set (ProbabilityMeasure (Fin (n + 1) → Z))) (ρ : (Fin n → Z) → Z → ℝ)
    (z : Fin n → Z) (z_next : Z) : ℝ :=
  sSup ((fun P : ProbabilityMeasure (Fin (n + 1) → Z) ↦
    (P : Measure (Fin (n + 1) → Z)).real {w : Fin (n + 1) → Z |
      ρ (Fin.init w) (w (Fin.last n)) ≤ ρ z z_next}) '' 𝓜)

/-- Unfolding formula for `supPredictiveContour`. -/
lemma supPredictiveContour_def [MeasurableSpace Z] {n : ℕ}
    (𝓜 : Set (ProbabilityMeasure (Fin (n + 1) → Z))) (ρ : (Fin n → Z) → Z → ℝ)
    (z : Fin n → Z) (z_next : Z) :
    supPredictiveContour 𝓜 ρ z z_next =
      sSup ((fun P : ProbabilityMeasure (Fin (n + 1) → Z) ↦
        (P : Measure (Fin (n + 1) → Z)).real {w : Fin (n + 1) → Z |
          ρ (Fin.init w) (w (Fin.last n)) ≤ ρ z z_next}) '' 𝓜) := by
  rfl

/-- Permutation-averaged conditional predictive IM contour
`π_{z^n}(z_{n+1}) = ((n+1)!)⁻¹ ∑_{σ ∈ S_{n+1}} 1{ ρ(z^{σ(1:n)}, z_{σ(n+1)}) ≤ ρ(z^n, z_{n+1}) }`.
-/
def permPredictiveContour {n : ℕ} (ρ : (Fin n → Z) → Z → ℝ) (z : Fin n → Z) (z_next : Z) : ℝ :=
  let z_aug : Fin (n + 1) → Z := Fin.snoc z z_next
  ((by classical exact
    (Finset.univ.filter fun σ : Equiv.Perm (Fin (n + 1)) ↦
      ρ (Fin.init (z_aug ∘ σ)) ((z_aug ∘ σ) (Fin.last n)) ≤ ρ z z_next).card : ℕ) : ℝ) /
    (Nat.factorial (n + 1) : ℝ)

/-- Unfolding formula for `permPredictiveContour`. -/
lemma permPredictiveContour_def {n : ℕ} (ρ : (Fin n → Z) → Z → ℝ) (z : Fin n → Z) (z_next : Z) :
    permPredictiveContour ρ z z_next =
      (let z_aug : Fin (n + 1) → Z := Fin.snoc z z_next
       ((by classical exact
         (Finset.univ.filter fun σ : Equiv.Perm (Fin (n + 1)) ↦
           ρ (Fin.init (z_aug ∘ σ)) ((z_aug ∘ σ) (Fin.last n)) ≤ ρ z z_next).card : ℕ) : ℝ) /
         (Nat.factorial (n + 1) : ℝ)) := by
  rfl

/-- Leave-one-out conformal predictive IM contour (inductive/full conformal transducer)
`π_{z^n}(z_{n+1}) = (n + 1)⁻¹ ∑_{i=1}^{n+1} 1{ ρ(z_{-i}^{n+1}, z_i) ≤ ρ(z^n, z_{n+1}) }`. -/
def conformalPredictiveContour {n : ℕ} (ρ : (Fin n → Z) → Z → ℝ) (z : Fin n → Z)
    (z_next : Z) : ℝ :=
  let z_aug : Fin (n + 1) → Z := Fin.snoc z z_next
  ((by classical exact
    (Finset.univ.filter fun i : Fin (n + 1) ↦
      ρ (i.removeNth z_aug) (z_aug i) ≤ ρ z z_next).card : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)

/-- Unfolding formula for `conformalPredictiveContour`. -/
lemma conformalPredictiveContour_def {n : ℕ} (ρ : (Fin n → Z) → Z → ℝ) (z : Fin n → Z)
    (z_next : Z) :
    conformalPredictiveContour ρ z z_next =
      (let z_aug : Fin (n + 1) → Z := Fin.snoc z z_next
       ((by classical exact
         (Finset.univ.filter fun i : Fin (n + 1) ↦
           ρ (i.removeNth z_aug) (z_aug i) ≤ ρ z z_next).card : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
  rfl

end MarginalAndBeyond

end Papers.arxiv_2507_09007
