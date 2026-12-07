module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Momin Abbas, Ali Falahati, Hossein Goli,
   Mohammad Mohammadi Amiri, "Medix: Out-of-Distribution Detection from Unlabeled Wild Data via
   Robust Gradient Statistics", arXiv:2510.06505 (v2), https://arxiv.org/abs/2510.06505.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Nonparametric.CoordinateMedian
public import Mathlib.MeasureTheory.Measure.Real

/-!
# Problem Setup, Medix Filtering Objectives, and Error Rate Definitions

This module formalizes the foundational data setup, classifier and Stage-2 detector objectives,
population OOD evaluation metrics, reference InD gradient, element-wise median (EWM) deviation
objective, size-constrained ideal EWM filter, and inlier/outlier misclassification rates of Medix
(`arXiv:2510.06505v2`, Sections 2–4 and Appendix A.11).

## Main declarations

- `Papers.«arxiv-2510.06505».huberMixture`,
  `Papers.«arxiv-2510.06505».isProbabilityMeasure_huberMixture`:
  the Huber contamination law `(1 - π) P_in + π P_out` (`\label{huber}`).
- `Papers.«arxiv-2510.06505».falsePositiveRate`, `Papers.«arxiv-2510.06505».truePositiveRate`,
  `Papers.«arxiv-2510.06505».classificationAccuracy`, `Papers.«arxiv-2510.06505».empiricalInDRisk`,
  `Papers.«arxiv-2510.06505».IsInDERM`, `Papers.«arxiv-2510.06505».meanInDGradient`,
  `Papers.«arxiv-2510.06505».inlierDetectorLoss`, `Papers.«arxiv-2510.06505».outlierDetectorLoss`,
  `Papers.«arxiv-2510.06505».detectorLoss`: classifier ERM objective, reference InD mean gradient,
  population OOD metrics, and Stage-2 binary detector losses (`\label{eq::InD_prob}`,
  `\label{eq::loss_func}`, `\label{appendix:dimension_clear}`).
- `Papers.«arxiv-2510.06505».ewmDeviation`, `Papers.«arxiv-2510.06505».IsUnconstrainedEWMFilter`,
  `Papers.«arxiv-2510.06505».IsIdealEWMFilter`, `Papers.«arxiv-2510.06505».idealEWMFilter`,
  `Papers.«arxiv-2510.06505».inlierMisclassificationRate`,
  `Papers.«arxiv-2510.06505».outlierRetentionRate`,
  `Papers.«arxiv-2510.06505».card_sdiff_eq_card_inter_compl`: EWM deviation objective, unconstrained
  and size-constrained ideal filters (`\label{eq::problem}`, `\label{eq:ideal-filter}`), canonical
  measurable minimizer, error rates (`ERR_in`, `ERR_out`), and one-for-one displacement identity.

## Source correspondence

From `main.tex` (`arXiv:2510.06505v2`):

- Section 2 (`\label{huber}`, lines 257–296): `huberMixture`, `falsePositiveRate`,
  `truePositiveRate`, `classificationAccuracy`.
- Section 3.1 & Appendix A.11 (`\label{eq::InD_prob}`, `\label{eq::problem}`,
  `\label{appendix:dimension_clear}`, lines 309–352, 1069–1093): `empiricalInDRisk`, `IsInDERM`,
  `meanInDGradient`, `ewmDeviation`, `IsUnconstrainedEWMFilter`.
- Section 3.2 (`\label{eq::loss_func}`, lines 388–398): `inlierDetectorLoss`,
  `outlierDetectorLoss`, `detectorLoss`.
- Section 4 (`\label{eq:ideal-filter}`, lines 414–424, 480–485): `IsIdealEWMFilter`,
  `idealEWMFilter`, `inlierMisclassificationRate`, `outlierRetentionRate`,
  `card_sdiff_eq_card_inter_compl`, `inlierMisclassificationRate_le_ratio`.
-/

public section

namespace Papers.arxiv_2510_06505

open MeasureTheory ProbabilityTheory

/-! ### Section 2: Huber Contamination Mixture, ERM, and OOD Evaluation Metrics -/

section Preliminaries

variable {X Y Φ : Type*}

/-- The Huber contamination mixture measure `(1 - π) P_in + π P_out` (`\label{huber}`). -/
noncomputable def huberMixture [MeasurableSpace X] (P_in P_out : Measure X) (π : ℝ) : Measure X :=
  ENNReal.ofReal (1 - π) • P_in + ENNReal.ofReal π • P_out

/-- Unfolding lemma for `huberMixture`. -/
lemma huberMixture_def [MeasurableSpace X] (P_in P_out : Measure X) (π : ℝ) :
    huberMixture P_in P_out π = ENNReal.ofReal (1 - π) • P_in + ENNReal.ofReal π • P_out := by
  rfl

@[simp, grind =]
lemma huberMixture_apply [MeasurableSpace X] (P_in P_out : Measure X) (π : ℝ) (s : Set X) :
    huberMixture P_in P_out π s =
      ENNReal.ofReal (1 - π) * P_in s + ENNReal.ofReal π * P_out s := by
  simp [huberMixture_def]

/-- At zero contamination `π = 0`, `huberMixture P_in P_out 0` reduces to `P_in`. -/
@[simp]
theorem huberMixture_zero [MeasurableSpace X] (P_in P_out : Measure X) :
    huberMixture P_in P_out 0 = P_in := by
  ext s _
  simp [huberMixture_apply]

/-- At full contamination `π = 1`, `huberMixture P_in P_out 1` reduces to `P_out`. -/
@[simp]
theorem huberMixture_one [MeasurableSpace X] (P_in P_out : Measure X) :
    huberMixture P_in P_out 1 = P_out := by
  ext s _
  simp [huberMixture_apply]

/-- For `π ∈ [0, 1]` and probability measures `P_in`, `P_out`, `huberMixture P_in P_out π` is a
probability measure. -/
theorem isProbabilityMeasure_huberMixture [MeasurableSpace X] (P_in P_out : Measure X)
    [IsProbabilityMeasure P_in] [IsProbabilityMeasure P_out] {π : ℝ} (hπ : π ∈ Set.Icc 0 1) :
    IsProbabilityMeasure (huberMixture P_in P_out π) := by
  refine ⟨?_⟩
  rw [huberMixture_apply, measure_univ, measure_univ, mul_one, mul_one,
    ← ENNReal.ofReal_add (by linarith [hπ.2]) hπ.1]
  norm_num

/-- Population false positive rate `FPR(g) = P_out_test(g(x) > 0)` of a binary OOD detector `g`
thresholded at `0` (positive scores predict InD). -/
noncomputable def falsePositiveRate [MeasurableSpace X] (P_out_test : Measure X) (g : X → ℝ) : ℝ :=
  P_out_test.real {x | 0 < g x}

/-- Unfolding lemma for `falsePositiveRate`. -/
lemma falsePositiveRate_def [MeasurableSpace X] (P_out_test : Measure X) (g : X → ℝ) :
    falsePositiveRate P_out_test g = P_out_test.real {x | 0 < g x} := by
  rfl

/-- Population true positive rate `TPR(g) = P_in(g(x) > 0)` of a binary OOD detector `g`
thresholded at `0`. -/
noncomputable def truePositiveRate [MeasurableSpace X] (P_in : Measure X) (g : X → ℝ) : ℝ :=
  P_in.real {x | 0 < g x}

/-- Unfolding lemma for `truePositiveRate`. -/
lemma truePositiveRate_def [MeasurableSpace X] (P_in : Measure X) (g : X → ℝ) :
    truePositiveRate P_in g = P_in.real {x | 0 < g x} := by
  rfl

/-- Population classification accuracy `Acc(pred) = P_XY(pred(x) = y)` on `X × Y`. -/
noncomputable def classificationAccuracy [MeasurableSpace (X × Y)] (P_XY : Measure (X × Y))
    (pred : X → Y) : ℝ :=
  P_XY.real {p | pred p.1 = p.2}

/-- Unfolding lemma for `classificationAccuracy`. -/
lemma classificationAccuracy_def [MeasurableSpace (X × Y)] (P_XY : Measure (X × Y))
    (pred : X → Y) :
    classificationAccuracy P_XY pred = P_XY.real {p | pred p.1 = p.2} := by
  rfl

/-- `falsePositiveRate` takes values in `[0, 1]` under a probability measure. -/
theorem falsePositiveRate_mem_Icc [MeasurableSpace X] (P_out_test : Measure X)
    [IsProbabilityMeasure P_out_test] (g : X → ℝ) :
    falsePositiveRate P_out_test g ∈ Set.Icc 0 1 :=
  ⟨measureReal_nonneg, (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩

/-- `truePositiveRate` takes values in `[0, 1]` under a probability measure. -/
theorem truePositiveRate_mem_Icc [MeasurableSpace X] (P_in : Measure X)
    [IsProbabilityMeasure P_in] (g : X → ℝ) :
    truePositiveRate P_in g ∈ Set.Icc 0 1 :=
  ⟨measureReal_nonneg, (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩

/-- Empirical risk on a labeled InD sample `S_in : Fin n → X × Y` (`\label{eq::InD_prob}`). -/
noncomputable def empiricalInDRisk {n K : ℕ} (ell : (Fin K → ℝ) → Y → ℝ) (S_in : Fin n → X × Y)
    (f : X → Fin K → ℝ) : ℝ :=
  sampleMean fun i : Fin n ↦ ell (f (S_in i).1) (S_in i).2

/-- Unfolding lemma for `empiricalInDRisk`. -/
lemma empiricalInDRisk_def {n K : ℕ} (ell : (Fin K → ℝ) → Y → ℝ) (S_in : Fin n → X × Y)
    (f : X → Fin K → ℝ) :
    empiricalInDRisk ell S_in f =
      sampleMean fun i : Fin n ↦ ell (f (S_in i).1) (S_in i).2 := by
  rfl

@[simp, grind =]
lemma empiricalInDRisk_apply {n K : ℕ} (ell : (Fin K → ℝ) → Y → ℝ) (S_in : Fin n → X × Y)
    (f : X → Fin K → ℝ) :
    empiricalInDRisk ell S_in f =
      (∑ i : Fin n, ell (f (S_in i).1) (S_in i).2) / (n : ℝ) := by
  simp [empiricalInDRisk_def, sampleMean_apply]

/-- Empirical risk minimization optimality on `Φ_adm` (`\label{eq::InD_prob}`). -/
def IsInDERM {n K : ℕ} (ell : (Fin K → ℝ) → Y → ℝ) (S_in : Fin n → X × Y)
    (clf : Φ → X → Fin K → ℝ) (Φ_adm : Set Φ) (φ_star : Φ) : Prop :=
  φ_star ∈ Φ_adm ∧
    ∀ φ ∈ Φ_adm, empiricalInDRisk ell S_in (clf φ_star) ≤ empiricalInDRisk ell S_in (clf φ)

@[simp, grind =]
lemma isInDERM_iff {n K : ℕ} (ell : (Fin K → ℝ) → Y → ℝ) (S_in : Fin n → X × Y)
    (clf : Φ → X → Fin K → ℝ) (Φ_adm : Set Φ) (φ_star : Φ) :
    IsInDERM ell S_in clf Φ_adm φ_star ↔
      φ_star ∈ Φ_adm ∧
        ∀ φ ∈ Φ_adm, empiricalInDRisk ell S_in (clf φ_star) ≤ empiricalInDRisk ell S_in (clf φ) :=
  Iff.rfl

/-- Reference InD mean gradient `g_bar_in = (1 / n) ∑_{i=1}^n g_i` in `EuclideanSpace ℝ (Fin d)`
(`main.tex`, Eq. (3) and Appendix A.11 `\label{appendix:dimension_clear}`). -/
noncomputable def meanInDGradient {n d : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  finsetEuclideanMean Finset.univ g

/-- Unfolding lemma for `meanInDGradient`. -/
lemma meanInDGradient_def {n d : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin d)) :
    meanInDGradient g = finsetEuclideanMean Finset.univ g := by
  rfl

@[simp, grind =]
lemma meanInDGradient_ofLp {n d : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (meanInDGradient g).ofLp j = (∑ i : Fin n, (g i).ofLp j) / (n : ℝ) := by
  simp [meanInDGradient_def, finsetSampleMean_apply]

/-- Stage-2 empirical inlier classification loss `L^+_{S_in}(g) = E_{x ∈ S_in}[1{g(x) ≤ 0}]`
(`\label{eq::loss_func}`). -/
noncomputable def inlierDetectorLoss (S_in : Finset X) (g : X → ℝ) : ℝ :=
  ((S_in.filter fun x ↦ g x ≤ 0).card : ℝ) / (S_in.card : ℝ)

/-- Unfolding lemma for `inlierDetectorLoss`. -/
lemma inlierDetectorLoss_def (S_in : Finset X) (g : X → ℝ) :
    inlierDetectorLoss S_in g = ((S_in.filter fun x ↦ g x ≤ 0).card : ℝ) / (S_in.card : ℝ) := by
  rfl

/-- Stage-2 empirical candidate-outlier classification loss
`L^-_{S_out}(g) = E_{x ∈ S_out}[1{g(x) > 0}]` (`\label{eq::loss_func}`). -/
noncomputable def outlierDetectorLoss (S_out : Finset X) (g : X → ℝ) : ℝ :=
  ((S_out.filter fun x ↦ 0 < g x).card : ℝ) / (S_out.card : ℝ)

/-- Unfolding lemma for `outlierDetectorLoss`. -/
lemma outlierDetectorLoss_def (S_out : Finset X) (g : X → ℝ) :
    outlierDetectorLoss S_out g =
      ((S_out.filter fun x ↦ 0 < g x).card : ℝ) / (S_out.card : ℝ) := by
  rfl

/-- Combined Stage-2 binary OOD detector empirical loss `L_{S_in, S_out}(g) = L^+ + L^-`
(`\label{eq::loss_func}`). -/
noncomputable def detectorLoss (S_in S_out : Finset X) (g : X → ℝ) : ℝ :=
  inlierDetectorLoss S_in g + outlierDetectorLoss S_out g

/-- Unfolding lemma for `detectorLoss`. -/
lemma detectorLoss_def (S_in S_out : Finset X) (g : X → ℝ) :
    detectorLoss S_in S_out g = inlierDetectorLoss S_in g + outlierDetectorLoss S_out g := by
  rfl

/-- On nonempty `S_in` and `S_out`, `detectorLoss S_in S_out g = 0` iff `g` strictly separates
`S_in` (`0 < g x`) from `S_out` (`g x ≤ 0`) across the decision boundary `0`. -/
theorem detectorLoss_eq_zero_iff {S_in S_out : Finset X} (hIn : S_in.Nonempty)
    (hOut : S_out.Nonempty) (g : X → ℝ) :
    detectorLoss S_in S_out g = 0 ↔
      (∀ x ∈ S_in, 0 < g x) ∧ (∀ x ∈ S_out, g x ≤ 0) := by
  have hInPos : (0 : ℝ) < (S_in.card : ℝ) := Nat.cast_pos.mpr hIn.card_pos
  have hOutPos : (0 : ℝ) < (S_out.card : ℝ) := Nat.cast_pos.mpr hOut.card_pos
  have hInNN : 0 ≤ inlierDetectorLoss S_in g := by
    rw [inlierDetectorLoss_def]
    positivity
  have hOutNN : 0 ≤ outlierDetectorLoss S_out g := by
    rw [outlierDetectorLoss_def]
    positivity
  rw [detectorLoss_def, add_eq_zero_iff_of_nonneg hInNN hOutNN, inlierDetectorLoss_def,
    outlierDetectorLoss_def, div_eq_zero_iff, div_eq_zero_iff]
  simp only [ne_of_gt hInPos, ne_of_gt hOutPos, or_false, Nat.cast_eq_zero,
    Finset.card_eq_zero, Finset.filter_eq_empty_iff, not_le, not_lt]

end Preliminaries

/-! ### Sections 3 & 4: EWM Deviation Objective, Ideal Filter, and Error Rates -/

section DeterministicFiltering

variable {m d : ℕ}

/-- Euclidean `L2` deviation `‖EWM(G_S) - g_bar‖_2` of the element-wise median of wild gradients
over `S : Finset (Fin m)` from the InD reference gradient `g_bar` (`\label{eq::problem}`). -/
noncomputable def ewmDeviation (G : Fin m → EuclideanSpace ℝ (Fin d))
    (g_bar : EuclideanSpace ℝ (Fin d)) (S : Finset (Fin m)) : ℝ :=
  ‖coordinateSampleMedian S G - g_bar‖

/-- Unfolding lemma for `ewmDeviation`. -/
lemma ewmDeviation_def (G : Fin m → EuclideanSpace ℝ (Fin d)) (g_bar : EuclideanSpace ℝ (Fin d))
    (S : Finset (Fin m)) :
    ewmDeviation G g_bar S = ‖coordinateSampleMedian S G - g_bar‖ := by
  rfl

@[simp, grind =]
lemma ewmDeviation_apply (G : Fin m → EuclideanSpace ℝ (Fin d)) (g_bar : EuclideanSpace ℝ (Fin d))
    (S : Finset (Fin m)) :
    ewmDeviation G g_bar S = ‖coordinateSampleMedian S G - g_bar‖ := by
  rfl

/-- `ewmDeviation` is nonnegative. -/
theorem ewmDeviation_nonneg (G : Fin m → EuclideanSpace ℝ (Fin d))
    (g_bar : EuclideanSpace ℝ (Fin d)) (S : Finset (Fin m)) :
    0 ≤ ewmDeviation G g_bar S :=
  norm_nonneg _

/-- Borel measurability of `G ↦ ewmDeviation G g_bar S`. -/
@[fun_prop]
theorem measurable_ewmDeviation (g_bar : EuclideanSpace ℝ (Fin d)) (S : Finset (Fin m)) :
    Measurable (fun G : Fin m → EuclideanSpace ℝ (Fin d) ↦ ewmDeviation G g_bar S) := by
  have hfun : (fun G : Fin m → EuclideanSpace ℝ (Fin d) ↦ ewmDeviation G g_bar S) =
      fun G ↦ ‖coordinateSampleMedian S G - g_bar‖ := by
    rfl
  rw [hfun]
  exact (continuous_norm.comp (continuous_id.sub continuous_const)).measurable.comp
    (measurable_coordinateSampleMedian S)

/-- Unconstrained ideal EWM subset minimizer over nonempty subsets `S ⊆ S_wild`
(`\label{eq::problem}`). -/
def IsUnconstrainedEWMFilter (G : Fin m → EuclideanSpace ℝ (Fin d))
    (g_bar : EuclideanSpace ℝ (Fin d)) (S_star : Finset (Fin m)) : Prop :=
  S_star.Nonempty ∧
    ∀ S : Finset (Fin m), S.Nonempty → ewmDeviation G g_bar S_star ≤ ewmDeviation G g_bar S

@[simp, grind =]
lemma isUnconstrainedEWMFilter_iff (G : Fin m → EuclideanSpace ℝ (Fin d))
    (g_bar : EuclideanSpace ℝ (Fin d)) (S_star : Finset (Fin m)) :
    IsUnconstrainedEWMFilter G g_bar S_star ↔
      S_star.Nonempty ∧
        ∀ S : Finset (Fin m), S.Nonempty → ewmDeviation G g_bar S_star ≤ ewmDeviation G g_bar S :=
  Iff.rfl

/-- Ideal size-constrained EWM filter `S_star ∈ argmin_{|S| = M_in} ‖EWM(G_S) - g_bar‖_2`
(`\label{eq:ideal-filter}`). -/
def IsIdealEWMFilter (G : Fin m → EuclideanSpace ℝ (Fin d)) (g_bar : EuclideanSpace ℝ (Fin d))
    (M_in : ℕ) (S_star : Finset (Fin m)) : Prop :=
  S_star.card = M_in ∧
    ∀ S : Finset (Fin m), S.card = M_in → ewmDeviation G g_bar S_star ≤ ewmDeviation G g_bar S

@[simp, grind =]
lemma isIdealEWMFilter_iff (G : Fin m → EuclideanSpace ℝ (Fin d))
    (g_bar : EuclideanSpace ℝ (Fin d)) (M_in : ℕ) (S_star : Finset (Fin m)) :
    IsIdealEWMFilter G g_bar M_in S_star ↔
      S_star.card = M_in ∧
        ∀ S : Finset (Fin m), S.card = M_in →
          ewmDeviation G g_bar S_star ≤ ewmDeviation G g_bar S :=
  Iff.rfl

private noncomputable def argminFinsetList {α : Type*} (L : List α) (φ : α → ℝ) (default : α) :
    α :=
  match L with
  | [] => default
  | [a] => a
  | a :: b :: rest =>
      let best := argminFinsetList (b :: rest) φ default
      if φ a ≤ φ best then a else best

private lemma argminFinsetList_mem {α : Type*} {L : List α} (hL : L ≠ []) (φ : α → ℝ)
    (default : α) : argminFinsetList L φ default ∈ L := by
  induction L with
  | nil => contradiction
  | cons a tail ih =>
      cases tail with
      | nil => simp [argminFinsetList]
      | cons b rest =>
          simp only [argminFinsetList]
          split_ifs
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem a (ih (List.cons_ne_nil b rest))

private lemma argminFinsetList_le {α : Type*} {L : List α} (φ : α → ℝ) (default : α) :
    ∀ x ∈ L, φ (argminFinsetList L φ default) ≤ φ x := by
  induction L with
  | nil =>
      intro _ hx
      cases hx
  | cons a tail ih =>
      cases tail with
      | nil =>
          intro x hx
          simp only [List.mem_singleton] at hx
          subst hx
          simp [argminFinsetList]
      | cons b rest =>
          intro x hx
          simp only [argminFinsetList]
          set best := argminFinsetList (b :: rest) φ default
          rcases List.mem_cons.mp hx with rfl | htail
          · split_ifs with h
            · exact le_rfl
            · exact le_of_not_ge h
          · have hbest : φ best ≤ φ x := ih x htail
            split_ifs with h
            · exact h.trans hbest
            · exact hbest

private lemma measurable_argminFinsetList_pair {Ω' α : Type*} [MeasurableSpace Ω']
    [MeasurableSpace α] (L : List α) (φ : Ω' → α → ℝ) (hφ : ∀ a, Measurable fun ω ↦ φ ω a)
    (default : α) :
    Measurable (fun ω ↦ argminFinsetList L (φ ω) default) ∧
      Measurable (fun ω ↦ φ ω (argminFinsetList L (φ ω) default)) := by
  induction L with
  | nil =>
      exact ⟨measurable_const, hφ default⟩
  | cons a tail ih =>
      cases tail with
      | nil =>
          exact ⟨measurable_const, hφ a⟩
      | cons b rest =>
          rcases ih with ⟨hbest, hbestVal⟩
          have hE : MeasurableSet
              {ω | φ ω a ≤ φ ω (argminFinsetList (b :: rest) (φ ω) default)} :=
            measurableSet_le (hφ a) hbestVal
          refine ⟨?_, ?_⟩
          · change Measurable fun ω ↦
              if φ ω a ≤ φ ω (argminFinsetList (b :: rest) (φ ω) default) then a
              else argminFinsetList (b :: rest) (φ ω) default
            exact Measurable.ite hE measurable_const hbest
          · have hval : (fun ω ↦ φ ω (argminFinsetList (a :: b :: rest) (φ ω) default)) =
                fun ω ↦
                  if φ ω a ≤ φ ω (argminFinsetList (b :: rest) (φ ω) default) then φ ω a
                  else φ ω (argminFinsetList (b :: rest) (φ ω) default) := by
              ext ω
              simp only [argminFinsetList]
              split_ifs <;> rfl
            rw [hval]
            exact Measurable.ite hE (hφ a) hbestVal

/-- Canonical deterministic selector for the size-constrained ideal EWM filter
(`\label{eq:ideal-filter}`). -/
noncomputable def idealEWMFilter (G : Fin m → EuclideanSpace ℝ (Fin d))
    (g_bar : EuclideanSpace ℝ (Fin d)) (M_in : ℕ) : Finset (Fin m) :=
  argminFinsetList ((Finset.powersetCard M_in (Finset.univ : Finset (Fin m))).toList)
    (ewmDeviation G g_bar) ∅

/-- Whenever `M_in ≤ m`, `idealEWMFilter G g_bar M_in` satisfies `IsIdealEWMFilter`. -/
theorem isIdealEWMFilter_idealEWMFilter (G : Fin m → EuclideanSpace ℝ (Fin d))
    (g_bar : EuclideanSpace ℝ (Fin d)) {M_in : ℕ} (hM : M_in ≤ m) :
    IsIdealEWMFilter G g_bar M_in (idealEWMFilter G g_bar M_in) := by
  have hne_finset : (Finset.powersetCard M_in (Finset.univ : Finset (Fin m))).Nonempty := by
    rw [Finset.powersetCard_nonempty, Finset.card_univ, Fintype.card_fin]
    exact hM
  have hne_list : (Finset.powersetCard M_in (Finset.univ : Finset (Fin m))).toList ≠ [] :=
    mt Finset.toList_eq_nil.mp hne_finset.ne_empty
  have hmem := argminFinsetList_mem hne_list (ewmDeviation G g_bar) ∅
  rw [Finset.mem_toList, Finset.mem_powersetCard] at hmem
  refine ⟨hmem.2, fun S hScard ↦ ?_⟩
  apply argminFinsetList_le
  rw [Finset.mem_toList, Finset.mem_powersetCard]
  exact ⟨Finset.subset_univ S, hScard⟩

/-- Existence of a size-constrained ideal EWM filter whenever `M_in ≤ m`. -/
theorem exists_isIdealEWMFilter (G : Fin m → EuclideanSpace ℝ (Fin d))
    (g_bar : EuclideanSpace ℝ (Fin d)) {M_in : ℕ} (hM : M_in ≤ m) :
    ∃ S_star : Finset (Fin m), IsIdealEWMFilter G g_bar M_in S_star :=
  ⟨idealEWMFilter G g_bar M_in, isIdealEWMFilter_idealEWMFilter G g_bar hM⟩

/-- Borel measurability of `G ↦ idealEWMFilter G g_bar M_in` into `Finset (Fin m)`. -/
theorem measurable_idealEWMFilter [MeasurableSpace (Finset (Fin m))]
    (g_bar : EuclideanSpace ℝ (Fin d)) (M_in : ℕ) :
    Measurable (fun G : Fin m → EuclideanSpace ℝ (Fin d) ↦ idealEWMFilter G g_bar M_in) :=
  (measurable_argminFinsetList_pair _ _ (fun S ↦ measurable_ewmDeviation g_bar S) ∅).1

/-- Inlier misclassification rate `ERR_in = |I \ S_star| / |I|` (`main.tex`, line 423). -/
noncomputable def inlierMisclassificationRate (I S_star : Finset (Fin m)) : ℝ :=
  ((I \ S_star).card : ℝ) / (I.card : ℝ)

/-- Unfolding lemma for `inlierMisclassificationRate`. -/
lemma inlierMisclassificationRate_def (I S_star : Finset (Fin m)) :
    inlierMisclassificationRate I S_star = ((I \ S_star).card : ℝ) / (I.card : ℝ) := by
  rfl

@[simp, grind =]
lemma inlierMisclassificationRate_apply (I S_star : Finset (Fin m)) :
    inlierMisclassificationRate I S_star = ((I \ S_star).card : ℝ) / (I.card : ℝ) := by
  rfl

/-- Outlier retention (misclassification) rate `ERR_out = |S_star ∩ O| / |O|`
(`main.tex`, line 483). -/
noncomputable def outlierRetentionRate (O S_star : Finset (Fin m)) : ℝ :=
  ((S_star ∩ O).card : ℝ) / (O.card : ℝ)

/-- Unfolding lemma for `outlierRetentionRate`. -/
lemma outlierRetentionRate_def (O S_star : Finset (Fin m)) :
    outlierRetentionRate O S_star = ((S_star ∩ O).card : ℝ) / (O.card : ℝ) := by
  rfl

@[simp, grind =]
lemma outlierRetentionRate_apply (O S_star : Finset (Fin m)) :
    outlierRetentionRate O S_star = ((S_star ∩ O).card : ℝ) / (O.card : ℝ) := by
  rfl

/-- Exact displacement identity (`main.tex`, lines 474–476 and 1222–1225): when `|S_star| = |I|`,
every discarded true inlier is displaced one-for-one by a retained true outlier in `Iᶜ`, so
`|I \ S_star| = |S_star ∩ Iᶜ|`. -/
theorem card_sdiff_eq_card_inter_compl {I S_star : Finset (Fin m)} (hcard : S_star.card = I.card) :
    (I \ S_star).card = (S_star ∩ Iᶜ).card := by
  have hI : (I ∩ S_star).card + (I \ S_star).card = I.card :=
    Finset.card_inter_add_card_sdiff I S_star
  have hS : (S_star ∩ I).card + (S_star \ I).card = S_star.card :=
    Finset.card_inter_add_card_sdiff S_star I
  have hinter : (S_star ∩ I).card = (I ∩ S_star).card := by
    rw [Finset.inter_comm]
  have hcompl : S_star \ I = S_star ∩ Iᶜ := Finset.sdiff_eq_inter_compl S_star I
  rw [← hcompl]
  omega

/-- Ratio upper bound `ERR_in ≤ |O| / |I|` whenever `O = Iᶜ` and `|S_star| = |I|`. -/
theorem inlierMisclassificationRate_le_ratio {I S_star : Finset (Fin m)}
    (hcard : S_star.card = I.card) :
    inlierMisclassificationRate I S_star ≤ ((Iᶜ : Finset (Fin m)).card : ℝ) / (I.card : ℝ) := by
  rw [inlierMisclassificationRate_apply, card_sdiff_eq_card_inter_compl hcard]
  gcongr
  exact Finset.inter_subset_right

end DeterministicFiltering

end Papers.arxiv_2510_06505
